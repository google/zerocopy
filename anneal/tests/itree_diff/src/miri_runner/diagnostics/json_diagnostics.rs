// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri JSON diagnostic parsing and UB/abort token authentication.

use super::*;

#[derive(Deserialize)]
struct RawMiriSpan {
    #[serde(default)]
    file_name: String,
}

#[derive(Deserialize)]
struct RawMiriChild {
    #[serde(default)]
    level: String,
    #[serde(default)]
    message: String,
    #[serde(default)]
    spans: Vec<RawMiriSpan>,
}

#[derive(Deserialize)]
struct RawMiriDiagnostic {
    #[serde(rename = "$message_type", default)]
    message_type: String,
    #[serde(default)]
    level: String,
    #[serde(default)]
    message: String,
    #[serde(default)]
    spans: Vec<RawMiriSpan>,
    #[serde(default)]
    children: Vec<RawMiriChild>,
    #[serde(default)]
    rendered: Option<String>,
}

fn diagnostic_mentions_token(diag: &RawMiriDiagnostic, token: &str) -> bool {
    diag.spans.iter().any(|s| s.file_name.contains(token))
        || diag.children.iter().any(|c| {
            c.message.contains(token) || c.spans.iter().any(|s| s.file_name.contains(token))
        })
        || diag.rendered.as_deref().is_some_and(|r| r.contains(token))
}

/// Detect Miri Undefined Behavior strictly from `--error-format=json`
/// compiler diagnostics, never accepting raw plain-text
/// `error: Undefined Behavior:` lines printed by guest code.
pub fn detect_miri_ub_line(stderr: &str) -> Option<String> {
    detect_authenticated_miri_ub_line(stderr, None)
}

fn parse_miri_json_diagnostics(stderr: &str) -> Vec<RawMiriDiagnostic> {
    let mut parsed_diags = Vec::new();
    for line in stderr.lines() {
        let trimmed = line.trim();
        let candidate = if trimmed.starts_with('{') {
            Some(trimmed)
        } else {
            // If guest code called `eprint!(...)` without a trailing newline
            // immediately before UB/abort, Miri appends its JSON diagnostic at
            // the end of that partial line.
            trimmed.find(r#"{"$message_type":"#).map(|idx| &trimmed[idx..])
        };
        if let Some(json_slice) = candidate
            && let Ok(diag) = serde_json::from_str::<RawMiriDiagnostic>(json_slice)
            && diag.message_type == "diagnostic"
        {
            parsed_diags.push(diag);
        }
    }
    parsed_diags
}

/// Token-authenticated variant of [`detect_miri_ub_line`].
pub fn detect_authenticated_miri_ub_line(
    stderr: &str,
    expected_remap_token: Option<&str>,
) -> Option<String> {
    if let Some(tok) = expected_remap_token
        && tok.trim().is_empty()
    {
        return None;
    }
    let parsed_diags = parse_miri_json_diagnostics(stderr);
    let has_compiler_abort_summary = parsed_diags
        .iter()
        .any(|d| d.level == "error" && d.message.starts_with("aborting due to "));
    if !has_compiler_abort_summary {
        return None;
    }
    for diag in &parsed_diags {
        let has_miri_ub_help = diag.children.iter().any(|c| {
            c.level == "help"
                && c.message
                    .contains("performed an invalid operation, and caused Undefined Behavior")
        });
        let token_ok = match expected_remap_token {
            Some(tok) => diagnostic_mentions_token(diag, tok),
            None => true,
        };
        if diag.level == "error"
            && diag.message.starts_with("Undefined Behavior:")
            && has_miri_ub_help
            && token_ok
        {
            return Some(format!("error: {}", diag.message.trim_end()));
        }
    }
    None
}

pub(super) fn detect_authenticated_miri_abort(
    stderr: &str,
    expected_remap_token: Option<&str>,
) -> bool {
    let parsed_diags = parse_miri_json_diagnostics(stderr);
    let has_summary = parsed_diags
        .iter()
        .any(|d| d.level == "error" && d.message.starts_with("aborting due to "));
    if has_summary {
        for diag in &parsed_diags {
            let is_abort = diag.level == "error"
                && (diag.message.starts_with("abnormal termination:")
                    || diag.message.contains("the program aborted execution"));
            let token_ok = match expected_remap_token {
                Some(tok) => !tok.trim().is_empty() && diagnostic_mentions_token(diag, tok),
                None => true,
            };
            if is_abort && token_ok {
                return true;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    const SUMMARY: &str =
        r#"{"$message_type":"diagnostic","level":"error","message":"aborting due to 1 error"}"#;

    #[test]
    fn parse_miri_json_diagnostics_extracts_midline_and_filters_message_type() {
        let stderr = format!(
            "partial guest eprint!{SUMMARY}\n\
             {{\"$message_type\":\"artifact\",\"artifact\":\"x\"}}\n\
             error: Undefined Behavior: fake plaintext\n"
        );
        let parsed = parse_miri_json_diagnostics(&stderr);
        assert_eq!(parsed.len(), 1);
        assert_eq!(parsed[0].message, "aborting due to 1 error");
    }

    #[test]
    fn diagnostic_mentions_token_checks_children_spans_and_rendered() {
        let diag = RawMiriDiagnostic {
            message_type: "diagnostic".into(),
            level: "error".into(),
            message: "msg".into(),
            spans: vec![],
            children: vec![RawMiriChild {
                level: "note".into(),
                message: "plain".into(),
                spans: vec![RawMiriSpan { file_name: "/tok_child/lib.rs".into() }],
            }],
            rendered: Some("note in /tok_rendered/main.rs".into()),
        };
        assert!(diagnostic_mentions_token(&diag, "tok_child"));
        assert!(diagnostic_mentions_token(&diag, "tok_rendered"));
        assert!(!diagnostic_mentions_token(&diag, "absent_tok"));
    }

    #[test]
    fn authenticated_ub_and_abort_detection_enforces_token_summary_and_variants() {
        let ub = concat!(
            r#"guest{"$message_type":"diagnostic","level":"error","#,
            r#""message":"Undefined Behavior: deref","#,
            r#""children":[{"level":"help","message":"performed an invalid operation, and caused Undefined Behavior"}],"#,
            r#""rendered":"   | in /tok_ub/src.rs"}"#
        );
        assert_eq!(detect_authenticated_miri_ub_line(ub, Some("tok_ub")), None);
        let ub_with_summary = format!("{ub}\n{SUMMARY}");
        assert_eq!(detect_authenticated_miri_ub_line(&ub_with_summary, Some("")), None);
        assert_eq!(detect_authenticated_miri_ub_line(&ub_with_summary, Some("   ")), None);
        assert_eq!(detect_authenticated_miri_ub_line(&ub_with_summary, Some("other")), None);
        assert_eq!(
            detect_authenticated_miri_ub_line(&ub_with_summary, Some("tok_ub")).as_deref(),
            Some("error: Undefined Behavior: deref")
        );

        for msg in ["abnormal termination: SIGABRT", "process: the program aborted execution"] {
            let ab = format!(
                r#"guest{{"$message_type":"diagnostic","level":"error","message":"{msg}","children":[{{"spans":[{{"file_name":"/tok_ab/   lib.rs"}}]}}]}}"#
            );
            assert!(!detect_authenticated_miri_abort(&ab, Some("tok_ab")));
            let ab_with_summary = format!("{ab}\n{SUMMARY}");
            assert!(!detect_authenticated_miri_abort(&ab_with_summary, Some("")));
            assert!(!detect_authenticated_miri_abort(&ab_with_summary, Some("   ")));
            assert!(!detect_authenticated_miri_abort(&ab_with_summary, Some("other")));
            assert!(detect_authenticated_miri_abort(&ab_with_summary, Some("tok_ab")), "{msg}");
        }
    }
}
