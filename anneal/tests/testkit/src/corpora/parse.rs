// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `//@` directive parser for fixture files.

use super::*;

/// Parse one declarative corpus file into zero-ambiguity [`FixtureCase`]
/// entries.
pub fn parse_fixture_file(
    suite: &str,
    file_path: &Path,
    content: &str,
) -> TestResult<Vec<FixtureCase>> {
    let lines: Vec<&str> = content.lines().collect();
    let mut sections: Vec<(String, usize, usize)> = Vec::new();
    let mut seen_names = BTreeSet::new();

    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("// === case:") {
            let name = rest
                .strip_suffix("===")
                .ok_or_else(|| {
                    format!(
                        "{}:{}: malformed `// === case: <name> ===` header",
                        file_path.display(),
                        idx + 1
                    )
                })?
                .trim();
            if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                return Err(format!(
                    "{}:{}: invalid case name {name:?}",
                    file_path.display(),
                    idx + 1
                ));
            }
            if !seen_names.insert(name.to_owned()) {
                return Err(format!(
                    "{}:{}: duplicate case name {name:?}",
                    file_path.display(),
                    idx + 1
                ));
            }
            if let Some(last) = sections.last_mut() {
                last.2 = idx;
            }
            sections.push((name.to_owned(), idx + 1, lines.len()));
        }
    }

    if let Some((_, first_case_start, _)) = sections.first() {
        let first_header_idx = first_case_start.saturating_sub(1);
        for (idx, line) in lines[..first_header_idx].iter().enumerate() {
            if line.trim().starts_with("//@") {
                return Err(format!(
                    "{}:{}: `//@` directive appears before the first `// === case: ... ===` header",
                    file_path.display(),
                    idx + 1
                ));
            }
        }
    } else {
        sections.push(("default".to_owned(), 0, lines.len()));
    }

    let mut cases = Vec::with_capacity(sections.len());
    for (name, start, end) in sections {
        let mut primary: Option<(usize, PrimaryExpectation)> = None;
        let mut kills_guard: Option<String> = None;
        let mut mir_contains = Vec::new();
        let mut mir_not_contains = Vec::new();
        let mut source_lines = Vec::new();

        for (offset, &line) in lines[start..end].iter().enumerate() {
            let line_idx = start + offset;
            let loc = format!("{}:{}: ({suite}::{name})", file_path.display(), line_idx + 1);
            let trimmed = line.trim();
            if let Some(directive) = trimmed.strip_prefix("//@") {
                let directive = directive.trim();
                if let Some(after) = directive.strip_prefix("kills-guard:") {
                    if kills_guard.is_some() {
                        return Err(format!("{loc}: duplicate `kills-guard` directive"));
                    }
                    let guard_id = after.trim();
                    if guard_id.is_empty()
                        || !guard_id
                            .chars()
                            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
                    {
                        return Err(format!("{loc}: invalid guard id {guard_id:?}"));
                    }
                    kills_guard = Some(guard_id.to_owned());
                } else if let Some(after) = directive.strip_prefix("mir-contains:") {
                    mir_contains.push(parse_quoted_non_empty(after, &loc)?);
                } else if let Some(after) = directive.strip_prefix("mir-not-contains:") {
                    mir_not_contains.push(parse_quoted_non_empty(after, &loc)?);
                } else {
                    let exp = parse_primary_directive(directive, &loc)?;
                    if primary.is_some() {
                        return Err(format!(
                            "{loc}: multiple primary expectation directives in one case"
                        ));
                    }
                    primary = Some((line_idx, exp));
                }
            } else {
                source_lines.push(line);
            }
        }

        let (primary_line_idx, expectation) = primary.ok_or_else(|| {
            format!(
                "{}:{}: ({suite}::{name}): missing primary expectation directive",
                file_path.display(),
                start + 1
            )
        })?;

        if matches!(
            expectation,
            PrimaryExpectation::Fail { stage: FailureStage::Capture, .. }
                | PrimaryExpectation::KnownBug { stage: FailureStage::Capture, .. }
        ) && (!mir_contains.is_empty() || !mir_not_contains.is_empty())
        {
            return Err(format!(
                "{}:{}: ({suite}::{name}): `mir-contains` / `mir-not-contains` cannot be used on `capture`-stage failures",
                file_path.display(),
                primary_line_idx + 1
            ));
        }

        let mut source = source_lines.join("\n");
        source.push('\n');
        cases.push(FixtureCase {
            suite: suite.to_owned(),
            name,
            file_path: file_path.to_path_buf(),
            primary_line_idx,
            expectation,
            kills_guard,
            mir_contains,
            mir_not_contains,
            source,
        });
    }

    Ok(cases)
}

pub(super) fn parse_primary_directive(
    directive: &str,
    loc: &str,
) -> TestResult<PrimaryExpectation> {
    if directive == "pass" {
        return Ok(PrimaryExpectation::Pass);
    }
    if let Some(rest) = directive.strip_prefix("fail(") {
        let (inside, after) = rest
            .split_once("):")
            .ok_or_else(|| format!("{loc}: malformed `fail(...)` directive"))?;
        let parts: Vec<&str> = inside.split(',').map(str::trim).collect();
        let stage = parse_stage_args(&parts, loc)?;
        let substring = parse_quoted_non_empty(after, loc)?;
        return Ok(PrimaryExpectation::Fail { stage, substring });
    }
    if let Some(rest) = directive.strip_prefix("known_bug(") {
        let (inside, after) = rest
            .split_once("):")
            .ok_or_else(|| format!("{loc}: malformed `known_bug(...)` directive"))?;
        let parts: Vec<&str> = inside.split(',').map(str::trim).collect();
        if parts.len() < 2 {
            return Err(format!("{loc}: `known_bug` requires `(#<issue>, <stage>)`"));
        }
        let issue_raw = parts[0]
            .strip_prefix('#')
            .ok_or_else(|| format!("{loc}: invalid issue reference {:?}", parts[0]))?;
        let issue: u32 = issue_raw
            .parse()
            .map_err(|_| format!("{loc}: invalid issue reference {:?}", parts[0]))?;
        if issue == 0 {
            return Err(format!("{loc}: invalid issue reference {:?}", parts[0]));
        }
        let stage = parse_stage_args(&parts[1..], loc)?;
        let substring = parse_quoted_non_empty(after, loc)?;
        return Ok(PrimaryExpectation::KnownBug { issue, stage, substring });
    }
    Err(format!("{loc}: unknown directive `//@ {directive}`"))
}

fn parse_quoted_non_empty(raw: &str, ctx: &str) -> TestResult<String> {
    let trimmed = raw.trim();
    let val: String = serde_json::from_str(trimmed)
        .map_err(|_| format!("{ctx}: expected non-empty string literal, got {trimmed:?}"))?;
    if val.is_empty() {
        return Err(format!("{ctx}: expected non-empty string literal"));
    }
    Ok(val)
}

fn parse_stage_args(args: &[&str], ctx: &str) -> TestResult<FailureStage> {
    match args {
        ["capture"] => Ok(FailureStage::Capture),
        ["capture", ..] => Err(format!("{ctx}: `capture` stage does not take a scope")),
        ["preflight"] => Ok(FailureStage::Preflight),
        ["preflight", ..] => Err(format!("{ctx}: `preflight` stage does not take a scope")),
        ["spec"] => Ok(FailureStage::Spec),
        ["spec", ..] => Err(format!("{ctx}: `spec` stage does not take a scope")),
        ["audit"] => Ok(FailureStage::Audit),
        ["audit", ..] => Err(format!("{ctx}: `audit` stage does not take a scope")),
        ["proof"] => Err(format!("{ctx}: `proof` stage requires a scope (`proof, <fn_or_crate>`)")),
        ["proof", scope] => {
            let scope = scope.trim();
            if scope.is_empty() || !scope.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                return Err(format!("{ctx}: invalid proof scope {scope:?}"));
            }
            Ok(FailureStage::Proof { scope: scope.to_owned() })
        }
        _ => Err(format!("{ctx}: unrecognized stage specification {args:?}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_fixture_primary_quoted_and_stage_edges() {
        let pf = |src| parse_fixture_file("s", Path::new("p.rs"), src);
        let ps = |args: &[&str]| parse_stage_args(args, "l");
        let d = pf("//@ pass\nfn f() {}").unwrap();
        assert_eq!((d.len(), &*d[0].name, &*d[0].source), (1, "default", "fn f() {}\n"));
        let mc = pf("// === case: a ===\n//@ fail(spec): \"e\"\n//@ mir-not-contains: \"n\"\n// === case: b ===\n//@ pass\n//@ kills-guard: g-1.a_2").unwrap();
        assert_eq!((mc.len(), &*mc[0].name, &*mc[1].name), (2, "a", "b"));
        assert_eq!(mc[0].mir_not_contains, ["n"]);
        assert_eq!(mc[1].kills_guard.as_deref(), Some("g-1.a_2"));
        for (ok, inp, n) in [
            (true, "// === case: a\n//@ pass", "malformed"),
            (true, "// === case: ===\n//@ pass", "invalid case"),
            (true, "// === case: a-b ===\n//@ pass", "invalid case"),
            (true, "// === case: d ===\n//@ pass\n// === case: d ===\n//@ pass", "duplicate case"),
            (true, "//@ pass\n// === case: a ===\n//@ pass", "before the first"),
            (true, "//@ kills-guard: a\n//@ kills-guard: b\n//@ pass", "duplicate `kills-guard`"),
            (true, "//@ kills-guard: bad id\n//@ pass", "invalid guard"),
            (true, "//@ pass\n//@ pass", "multiple primary"),
            (true, "fn f() {}", "missing primary"),
            (true, "//@ fail(capture): \"x\"\n//@ mir-contains: \"y\"", "`capture`"),
            (true, "//@ known_bug(#1, capture): \"x\"\n//@ mir-not-contains: \"y\"", "`capture`"),
            (false, "x", "unknown"),
            (false, "fail(spec) \"x\"", "malformed `fail"),
            (false, "known_bug(#1, spec) \"x\"", "malformed `known_bug"),
            (false, "known_bug(#1): \"x\"", "requires"),
            (false, "known_bug(1, spec): \"x\"", "invalid issue"),
            (false, "known_bug(#0, spec): \"x\"", "invalid issue"),
        ] {
            let err = if ok { pf(inp) } else { parse_primary_directive(inp, "l").map(|_| vec![]) }
                .unwrap_err();
            assert!(err.contains(n), "{inp} -> {err}");
        }
        assert_eq!(parse_quoted_non_empty(" \"ok\" ", "l").unwrap(), "ok");
        assert!(parse_quoted_non_empty("\"\"", "l").unwrap_err().contains("non-empty"));
        assert!(parse_quoted_non_empty("bad", "l").unwrap_err().contains("got \"bad\""));
        for s in ["capture", "preflight", "spec", "audit"] {
            assert!(ps(&[s]).is_ok());
            assert!(ps(&[s, "x"]).unwrap_err().contains("does not take"));
        }
        assert_eq!(ps(&["proof", "p_1"]).unwrap(), FailureStage::Proof { scope: "p_1".into() });
        assert!(ps(&["proof"]).unwrap_err().contains("requires"));
        assert!(ps(&["proof", ""]).unwrap_err().contains("invalid"));
        assert!(ps(&["proof", "a-b"]).unwrap_err().contains("invalid"));
        assert!(ps(&["other"]).unwrap_err().contains("unrecognized"));
    }
}
