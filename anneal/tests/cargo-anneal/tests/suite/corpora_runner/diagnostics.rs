// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Attribution of capture, spec, and proof failures to fixture stages and
//! `Proof.lean` scopes.

use super::*;

fn is_root_proof_lean_file(file_name: &str) -> bool {
    let path = Path::new(file_name);
    if path.file_name() != Some(OsStr::new("Proof.lean")) {
        return false;
    }
    matches!(
        path.parent().and_then(|p| p.file_name()).and_then(|s| s.to_str()),
        None | Some("") | Some("target-src") | Some("in")
    )
}

fn is_root_spec_lean_file(file_name: &str) -> bool {
    let path = Path::new(file_name);
    if path.file_name() != Some(OsStr::new("Spec.lean")) {
        return false;
    }
    matches!(
        path.parent().and_then(|p| p.file_name()).and_then(|s| s.to_str()),
        None | Some("") | Some("target-src") | Some("in")
    )
}

/// Extracts `-- === scope: <name> ===` ... `-- === end-scope ===` 1-based
/// inclusive line ranges from a declarative `Proof.lean` file.
pub(super) fn extract_proof_line_ranges(proof_lean: &str) -> Vec<(usize, usize, String)> {
    let mut ranges = Vec::new();
    let mut active: Option<(usize, String)> = None;
    for (idx, line) in proof_lean.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("-- === scope:")
            && let Some(name) = rest.strip_suffix("===")
        {
            active = Some((line_no, name.trim().to_owned()));
        } else if trimmed == "-- === end-scope ==="
            && let Some((start, name)) = active.take()
        {
            ranges.push((start, line_no, name));
        }
    }
    ranges
}

/// Matches Lean JSON error diagnostics emitted on stdout back to the
/// originating root `Proof.lean` line scope, attributing errors outside root
/// `Proof.lean` (or unmapped lines) to `"crate"` scope.
pub(super) fn parse_proof_failure(
    detail: &str,
    fn_ranges: &[(usize, usize, String)],
) -> (String, String) {
    for line in detail.lines() {
        let Ok(msg) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if msg["severity"].as_str() != Some("error") {
            continue;
        }
        let in_proof_lean = msg["fileName"].as_str().is_some_and(is_root_proof_lean_file);
        if !in_proof_lean {
            continue;
        }
        let diag = msg["data"].as_str().unwrap_or(detail).to_owned();
        if let Some(err_line) = msg["pos"]["line"].as_u64() {
            let err_line = err_line as usize;
            if let Some((_, _, fn_name)) =
                fn_ranges.iter().find(|(start, end, _)| err_line >= *start && err_line <= *end)
            {
                return (fn_name.clone(), diag);
            }
        }
        return ("crate".to_owned(), diag);
    }
    ("crate".to_owned(), detail.to_owned())
}

fn find_spec_lean_error(detail: &str) -> Option<String> {
    for line in detail.lines() {
        let Ok(msg) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if msg["severity"].as_str() == Some("error")
            && msg["fileName"].as_str().is_some_and(is_root_spec_lean_file)
        {
            return Some(msg["data"].as_str().unwrap_or(detail).to_owned());
        }
    }
    None
}

fn format_capture_failure(detail: &str) -> String {
    let Ok(json) = serde_json::from_str::<serde_json::Value>(detail) else {
        return detail.to_owned();
    };
    let mut lines = Vec::new();
    if let Some(items) = json["unsupported"].as_array() {
        for item in items {
            let path = item["path"].as_str().unwrap_or("");
            let reason = item["reason"].as_str().unwrap_or("");
            if !path.is_empty() && !reason.is_empty() {
                lines.push(format!("{path}: {reason}"));
            } else if !reason.is_empty() {
                lines.push(reason.to_owned());
            }
        }
    }
    if let Some(diags) = json["diagnostics"].as_array() {
        for diag in diags {
            if let Some(msg) = diag.as_str() {
                lines.push(msg.to_owned());
            }
        }
    }
    if lines.is_empty() { detail.to_owned() } else { lines.join("\n") }
}

pub(super) fn translate_verify_run(
    run: &anneal_testkit::ExecutedRun<VerifyReceipt>,
    proof_ranges: &[(usize, usize, String)],
    artifacts_dir: Option<&Path>,
) -> CaseExpectationResult {
    let mir_lean = artifacts_dir
        .map(|d| d.join("capture/Captured.lean"))
        .filter(|p| p.is_file())
        .and_then(|p| fs::read_to_string(p).ok());

    match &run.output {
        VerifyReceipt::Verified(_) => CaseExpectationResult::Passed {
            mir_lean,
            output_text: String::from_utf8_lossy(&run.process.stdout).into_owned(),
        },
        VerifyReceipt::Failed(f) => {
            let failure = match f.phase.as_str() {
                "capture" => Some(StageFailure {
                    stage: FailureStage::Capture,
                    diagnostic: format_capture_failure(&f.detail),
                }),
                "preflight" => Some(StageFailure {
                    stage: FailureStage::Preflight,
                    diagnostic: f.detail.clone(),
                }),
                "audit" => {
                    if f.detail.starts_with("policy:") && f.detail.contains("in specification") {
                        Some(StageFailure {
                            stage: FailureStage::Preflight,
                            diagnostic: f.detail.clone(),
                        })
                    } else if let Some(spec_err) = find_spec_lean_error(&f.detail) {
                        Some(StageFailure { stage: FailureStage::Spec, diagnostic: spec_err })
                    } else {
                        let (scope, msg) = parse_proof_failure(&f.detail, proof_ranges);
                        let stage = if msg.starts_with("policy:") && msg.contains("audit") {
                            FailureStage::Audit
                        } else {
                            FailureStage::Proof { scope }
                        };
                        Some(StageFailure { stage, diagnostic: msg })
                    }
                }
                _ => {
                    Some(StageFailure { stage: FailureStage::Audit, diagnostic: f.detail.clone() })
                }
            };
            CaseExpectationResult::Failed {
                message: format!("{}/{}: {}", f.status, f.phase, f.detail),
                failure,
                mir_lean,
            }
        }
    }
}

#[test]
fn root_proof_and_spec_lean_file_filters() {
    for ok in ["Proof.lean", "target-src/Proof.lean", "in/Proof.lean"] {
        assert!(is_root_proof_lean_file(ok), "expected proof root accept: {ok}");
        assert!(!is_root_spec_lean_file(ok), "expected spec reject: {ok}");
    }
    for ok in ["Spec.lean", "target-src/Spec.lean", "in/Spec.lean"] {
        assert!(is_root_spec_lean_file(ok), "expected spec root accept: {ok}");
        assert!(!is_root_proof_lean_file(ok), "expected proof reject: {ok}");
    }
    for bad in ["sub/Proof.lean", "sub/Spec.lean", "Other.lean", ""] {
        assert!(!is_root_proof_lean_file(bad), "expected proof reject: {bad}");
        assert!(!is_root_spec_lean_file(bad), "expected spec reject: {bad}");
    }
}

#[test]
fn extract_ranges_and_parse_proof_failure_map_boundaries() {
    let src =
        "header\n  -- === scope: alpha ===\n  sorry\n-- === end-scope ===\n-- === scope: open\n";
    let ranges = extract_proof_line_ranges(src);
    assert_eq!(ranges, vec![(2, 4, "alpha".to_owned())]);

    let start_log = concat!(
        "not json\n",
        "{\"severity\":\"warning\",\"fileName\":\"Proof.lean\",\"pos\":{\"line\":2},\"data\":\"warn\"}\n",
        "{\"severity\":\"error\",\"fileName\":\"sub/Proof.lean\",\"pos\":{\"line\":2},\"data\":\"sub\"}\n",
        "{\"severity\":\"error\",\"fileName\":\"target-src/Proof.lean\",\"pos\":{\"line\":2},\"data\":\"at_start\"}\n",
    );
    assert_eq!(
        parse_proof_failure(start_log, &ranges),
        ("alpha".to_owned(), "at_start".to_owned())
    );

    let end_log = "{\"severity\":\"error\",\"fileName\":\"in/Proof.lean\",\"pos\":{\"line\":4},\"data\":\"at_end\"}";
    assert_eq!(parse_proof_failure(end_log, &ranges), ("alpha".to_owned(), "at_end".to_owned()));

    for outside in [
        "{\"severity\":\"error\",\"fileName\":\"Proof.lean\",\"pos\":{\"line\":5},\"data\":\"oob\"}",
        "{\"severity\":\"error\",\"fileName\":\"Proof.lean\",\"data\":\"no_pos\"}",
    ] {
        let (scope, _) = parse_proof_failure(outside, &ranges);
        assert_eq!(scope, "crate", "{outside}");
    }
    assert_eq!(
        parse_proof_failure("plain text", &ranges),
        ("crate".to_owned(), "plain text".to_owned())
    );
}

#[test]
fn find_spec_error_and_format_capture_failure_cover_fallbacks() {
    let spec_log = concat!(
        "not json\n",
        "{\"severity\":\"warning\",\"fileName\":\"Spec.lean\",\"data\":\"warn\"}\n",
        "{\"severity\":\"error\",\"fileName\":\"sub/Spec.lean\",\"data\":\"sub\"}\n",
        "{\"severity\":\"error\",\"fileName\":\"in/Spec.lean\",\"data\":\"bad spec\"}\n",
    );
    assert_eq!(find_spec_lean_error(spec_log), Some("bad spec".to_owned()));
    assert_eq!(find_spec_lean_error("plain err\n{\"severity\":\"warning\"}"), None);

    let cap_json = serde_json::json!({
        "unsupported": [
            { "path": "foo.rs", "reason": "unsupported A" },
            { "path": "", "reason": "reason only" },
            { "path": "ignored.rs", "reason": "" }
        ],
        "diagnostics": ["extra diag"]
    })
    .to_string();
    assert_eq!(format_capture_failure(&cap_json), "foo.rs: unsupported A\nreason only\nextra diag");
    assert_eq!(format_capture_failure("{}"), "{}");
    assert_eq!(format_capture_failure("raw capture"), "raw capture");
}
