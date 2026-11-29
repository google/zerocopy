// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Diagnostic origin and isolated-harness path checks for Miri JSON
//! stderr parsing.

use super::super::Value;

pub(super) fn is_forged_plain_diagnostic_line(line: &str) -> bool {
    let trimmed = line.trim();
    trimmed.contains("error: Undefined Behavior:")
        || trimmed.contains("error: abnormal termination:")
        || trimmed.contains("error: unsupported operation:")
        || trimmed.contains("error: internal compiler error:")
}

pub(super) fn is_abort_summary_message(msg: &str) -> bool {
    msg.starts_with("aborting due to ") && msg.contains("previous error")
}

fn normalize_diag_path(path: &str) -> String {
    path.replace('\\', "/")
}

fn path_matches_isolated_harness(path: &str) -> bool {
    let norm = normalize_diag_path(path);
    norm == "h/harness.rs" || norm.ends_with("/h/harness.rs")
}

fn is_harness_like_diag_path(path: &str) -> bool {
    let norm = normalize_diag_path(path);
    let base = norm.rsplit('/').next().unwrap_or("");
    base == "harness.rs"
        || base.starts_with("harness_")
        || base.starts_with("fuzz_miri_harness_")
        || norm.starts_with("sec_")
        || norm.contains("/sec_")
}

fn backtrace_note_references_active_harness(msg: &str) -> bool {
    if !msg.starts_with("stack backtrace:") {
        return false;
    }
    msg.lines().any(|line| {
        let Some(rest) = line.trim().strip_prefix("at ") else {
            return false;
        };
        let mut path_part = rest.split_once(": ").map_or(rest, |(head, _)| head);
        for _ in 0..2 {
            if let Some((head, tail)) = path_part.rsplit_once(':')
                && !tail.is_empty()
                && tail.bytes().all(|b| b.is_ascii_digit())
            {
                path_part = head;
            } else {
                break;
            }
        }
        path_matches_isolated_harness(path_part.trim())
    })
}

pub(super) fn validate_diagnostic_origin(obj: &Value, msg: &str) -> Result<(), String> {
    let Some(spans) = obj.get("spans").and_then(Value::as_array) else {
        return Err("missing diagnostic spans array".to_owned());
    };
    let Some(children) = obj.get("children").and_then(Value::as_array) else {
        return Err("missing diagnostic children array".to_owned());
    };
    if !obj.get("rendered").is_some_and(Value::is_string) {
        return Err("missing diagnostic rendered text".to_owned());
    }
    let mut saw_active_harness = false;
    for span in spans {
        let Some(fname) = span.get("file_name").and_then(Value::as_str) else {
            return Err("diagnostic span missing file_name".to_owned());
        };
        if path_matches_isolated_harness(fname) {
            saw_active_harness = true;
        } else if is_harness_like_diag_path(fname) {
            return Err(format!("diagnostic span `{fname}` does not match isolated harness path"));
        }
    }
    for child in children {
        if child.get("level").and_then(Value::as_str) == Some("note")
            && let Some(cmsg) = child.get("message").and_then(Value::as_str)
            && backtrace_note_references_active_harness(cmsg)
        {
            saw_active_harness = true;
        }
    }
    if !msg.starts_with("internal compiler error:") && !saw_active_harness {
        return Err("diagnostic lacked stack frame or span from active isolated harness".to_owned());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn plain_diagnostic_and_abort_summary_helpers_match_expected_messages() {
        for line in [
            "  error: Undefined Behavior: out-of-bounds  ",
            "error: abnormal termination: panic",
            "error: unsupported operation: inline assembly",
            "error: internal compiler error: unexpected panic",
        ] {
            assert!(is_forged_plain_diagnostic_line(line), "expected match for {line:?}");
        }
        assert!(!is_forged_plain_diagnostic_line("error: mismatched types"));
        assert!(!is_forged_plain_diagnostic_line("note: Undefined Behavior"));

        assert!(is_abort_summary_message("aborting due to 2 previous errors"));
        assert!(!is_abort_summary_message("error: aborting due to 1 previous error"));
        assert!(!is_abort_summary_message("aborting due to fatal error"));
    }

    #[test]
    fn diag_path_normalization_isolated_and_harness_like_checks() {
        assert_eq!(normalize_diag_path(r"a\h\harness.rs"), "a/h/harness.rs");
        assert!(path_matches_isolated_harness("h/harness.rs"));
        assert!(path_matches_isolated_harness("/tmp/work/h/harness.rs"));
        assert!(path_matches_isolated_harness(r"a\h\harness.rs"));
        assert!(!path_matches_isolated_harness("harness.rs"));
        assert!(!path_matches_isolated_harness("xh/harness.rs"));

        for path in [
            "harness.rs",
            "harness_foo.rs",
            "fuzz_miri_harness_1.rs",
            "sec_0/foo.rs",
            "a/sec_1/foo.rs",
            r"a\sec_1\foo.rs",
            r"dir\harness_2.rs",
        ] {
            assert!(is_harness_like_diag_path(path), "expected harness-like: {path}");
        }
        for path in ["src/lib.rs", "a/my_sec_1/foo.rs", "a/my_harness.rs"] {
            assert!(!is_harness_like_diag_path(path), "unexpected harness-like: {path}");
        }
    }

    #[test]
    fn backtrace_note_parses_active_harness_frames() {
        assert!(backtrace_note_references_active_harness(
            "stack backtrace:\n  0: foo\n  at /tmp/h/harness.rs:12:5: something",
        ));
        assert!(backtrace_note_references_active_harness("stack backtrace:\n  at h\\harness.rs:9"));
        assert!(!backtrace_note_references_active_harness(
            "note: stack backtrace:\n  at /tmp/h/harness.rs:12:5: something",
        ));
        assert!(!backtrace_note_references_active_harness(
            "stack backtrace:\n  at /tmp/other/harness.rs:12:5: something",
        ));
        assert!(!backtrace_note_references_active_harness(
            "stack backtrace:\n  at /tmp/h/harness.rs:bad:5",
        ));
    }

    #[test]
    fn validate_diagnostic_origin_enforces_schema_paths_backtraces_and_ice_exemption() {
        let e = validate_diagnostic_origin(&json!({}), "ub").unwrap_err();
        assert!(e.contains("missing diagnostic spans array"), "{e}");

        let e = validate_diagnostic_origin(&json!({"spans": []}), "ub").unwrap_err();
        assert!(e.contains("missing diagnostic children array"), "{e}");

        let e =
            validate_diagnostic_origin(&json!({"spans": [], "children": []}), "ub").unwrap_err();
        assert!(e.contains("missing diagnostic rendered text"), "{e}");

        let e = validate_diagnostic_origin(
            &json!({"spans": [{}], "children": [], "rendered": "x"}),
            "ub",
        )
        .unwrap_err();
        assert!(e.contains("diagnostic span missing file_name"), "{e}");

        for bad in [
            "harness.rs",
            "harness_foo.rs",
            "fuzz_miri_harness_1.rs",
            "sec_0/foo.rs",
            "a/sec_1/foo.rs",
        ] {
            let e = validate_diagnostic_origin(
                &json!({
                    "spans": [{"file_name": "h/harness.rs"}, {"file_name": bad}],
                    "children": [],
                    "rendered": "x"
                }),
                "ub",
            )
            .unwrap_err();
            assert!(e.contains("does not match isolated harness path"), "{bad}: {e}");
        }

        let e = validate_diagnostic_origin(
            &json!({"spans": [{"file_name": "std/ptr.rs"}], "children": [], "rendered": "x"}),
            "ub",
        )
        .unwrap_err();
        assert!(e.contains("lacked stack frame or span"), "{e}");

        let e = validate_diagnostic_origin(
            &json!({
                "spans": [{"file_name": "std/ptr.rs"}],
                "children": [{"level": "help", "message": "stack backtrace:\n  at /tmp/h/harness.rs:1:1: x"}],
                "rendered": "x"
            }),
            "ub",
        )
        .unwrap_err();
        assert!(e.contains("lacked stack frame or span"), "{e}");

        assert!(validate_diagnostic_origin(
            &json!({"spans": [{"file_name": r"a\h\harness.rs"}], "children": [], "rendered": "x"}),
            "ub",
        )
        .is_ok());

        assert!(validate_diagnostic_origin(
            &json!({
                "spans": [{"file_name": "std/ptr.rs"}],
                "children": [{"level": "note", "message": "stack backtrace:\n  at /tmp/h/harness.rs:12:5: something"}],
                "rendered": "x"
            }),
            "ub",
        )
        .is_ok());

        assert!(
            validate_diagnostic_origin(
                &json!({"spans": [], "children": [], "rendered": "ice"}),
                "internal compiler error: broken",
            )
            .is_ok()
        );
    }
}
