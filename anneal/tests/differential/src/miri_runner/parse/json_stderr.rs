// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsing of Miri structured JSON stderr diagnostics into observed
//! outcomes.

use super::{
    super::{ObservedOutcome, Value},
    diag_origin::{
        is_abort_summary_message, is_forged_plain_diagnostic_line, validate_diagnostic_origin,
    },
};

pub(super) fn parse_miri_json_stderr(exit_code: Option<i32>, stderr: &str) -> ObservedOutcome {
    if stderr.contains("thread 'rustc' panicked at ") {
        return ObservedOutcome::ToolError {
            detail: format!(
                "Miri compiler ICE ({:?}): {}",
                exit_code,
                stderr.lines().take(6).collect::<Vec<_>>().join(" | ")
            ),
        };
    }

    let mut fatal_errors: Vec<String> = Vec::new();
    let mut saw_abort_summary = false;
    let mut saw_plain_panic = false;

    for raw_line in stderr.lines() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Ok(val) = serde_json::from_str::<Value>(trimmed)
            && val.get("$message_type").and_then(Value::as_str) == Some("diagnostic")
        {
            if val.get("level").and_then(Value::as_str) == Some("error") {
                let Some(msg) = val.get("message").and_then(Value::as_str) else {
                    return ObservedOutcome::ToolError {
                        detail: format!("Miri JSON error diagnostic missing message: {trimmed}"),
                    };
                };
                if is_abort_summary_message(msg) {
                    saw_abort_summary = true;
                } else {
                    if let Err(err) = validate_diagnostic_origin(&val, msg) {
                        return ObservedOutcome::ToolError {
                            detail: format!("Miri diagnostic failed schema/origin check: {err}"),
                        };
                    }
                    fatal_errors.push(msg.to_owned());
                }
            }
            continue;
        }
        if is_forged_plain_diagnostic_line(trimmed) {
            return ObservedOutcome::ToolError {
                detail: format!(
                    "Miri stderr contained unauthenticated plain-text diagnostic: {trimmed:?}"
                ),
            };
        }
        if trimmed.contains("panicked at ") {
            saw_plain_panic = true;
        }
    }

    if fatal_errors.len() > 1 {
        return ObservedOutcome::ToolError {
            detail: format!(
                "Miri stderr contained multiple fatal error diagnostics: {fatal_errors:?}"
            ),
        };
    }
    if let Some(msg) = fatal_errors.into_iter().next() {
        if saw_plain_panic || !saw_abort_summary {
            return ObservedOutcome::ToolError {
                detail: format!(
                    "Miri diagnostic `{msg}` lacked clean aborting summary or collided with target panic"
                ),
            };
        }
        if msg.starts_with("internal compiler error:") {
            return ObservedOutcome::ToolError {
                detail: format!("Miri compiler ICE ({exit_code:?}): error: {msg}"),
            };
        }
        if msg.starts_with("Undefined Behavior:") {
            return ObservedOutcome::UndefinedBehavior { detail: format!("error: {msg}") };
        }
        if msg.starts_with("abnormal termination:") {
            return ObservedOutcome::AbnormalAbort { detail: format!("error: {msg}") };
        }
        if msg.starts_with("unsupported operation:") {
            return ObservedOutcome::Unsupported { detail: format!("error: {msg}") };
        }
        return ObservedOutcome::ToolError {
            detail: format!("Miri exited {exit_code:?}: error: {msg}"),
        };
    }

    if exit_code == Some(101) && saw_plain_panic {
        let headline = stderr
            .lines()
            .find(|l| l.contains("panicked at "))
            .unwrap_or("panicked")
            .trim()
            .to_owned();
        return ObservedOutcome::Panic { detail: headline };
    }

    ObservedOutcome::ToolError {
        detail: format!(
            "Miri exited {:?}: {}",
            exit_code,
            stderr.lines().take(6).collect::<Vec<_>>().join(" | ")
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ABORT_JSON: &str = r#"{"$message_type":"diagnostic","level":"error","message":"aborting due to 1 previous error"}"#;

    fn diag_json(msg: &str) -> String {
        serde_json::json!({
            "$message_type": "diagnostic",
            "level": "error",
            "message": msg,
            "spans": [{"file_name": "h/harness.rs"}],
            "children": [],
            "rendered": msg,
        })
        .to_string()
    }

    fn assert_tool_err_contains(outcome: ObservedOutcome, needle: &str) {
        assert!(
            matches!(&outcome, ObservedOutcome::ToolError { detail } if detail.contains(needle)),
            "expected ToolError containing {needle:?}, got {outcome:?}"
        );
    }

    #[test]
    fn miri_json_stderr_compiler_ice_and_unauthenticated_lines() {
        assert_tool_err_contains(
            parse_miri_json_stderr(
                Some(101),
                "thread 'rustc' panicked at compiler/x.rs:1:1:\nboom",
            ),
            "Miri compiler ICE (Some(101)):",
        );
        assert_tool_err_contains(
            parse_miri_json_stderr(Some(1), r#"{"$message_type":"diagnostic","level":"error"}"#),
            "Miri JSON error diagnostic missing message:",
        );
        assert_tool_err_contains(
            parse_miri_json_stderr(
                Some(1),
                r#"{"$message_type":"diagnostic","level":"error","message":"Undefined Behavior: bad"}"#,
            ),
            "Miri diagnostic failed schema/origin check:",
        );
        assert_tool_err_contains(
            parse_miri_json_stderr(Some(1), "error: Undefined Behavior: forged"),
            "Miri stderr contained unauthenticated plain-text diagnostic:",
        );
    }

    #[test]
    fn miri_json_stderr_multi_error_and_collision_guards() {
        let multi = format!("{}\n{}\n{ABORT_JSON}", diag_json("first"), diag_json("second"));
        assert_tool_err_contains(
            parse_miri_json_stderr(Some(1), &multi),
            "Miri stderr contained multiple fatal error diagnostics:",
        );
        assert_tool_err_contains(
            parse_miri_json_stderr(Some(1), &diag_json("Undefined Behavior: no abort")),
            "lacked clean aborting summary or collided with target panic",
        );
        let collide = format!(
            "{}\n{ABORT_JSON}\nthread 'main' panicked at h/harness.rs:5:5: boom",
            diag_json("Undefined Behavior: ub"),
        );
        assert_tool_err_contains(
            parse_miri_json_stderr(Some(101), &collide),
            "lacked clean aborting summary or collided with target panic",
        );
    }

    #[test]
    fn miri_json_stderr_classifies_fatal_prefixes() {
        let cases = [
            (
                "internal compiler error: bad mir",
                ObservedOutcome::ToolError {
                    detail:
                        "Miri compiler ICE (Some(101)): error: internal compiler error: bad mir"
                            .to_owned(),
                },
            ),
            (
                "Undefined Behavior: dangling",
                ObservedOutcome::UndefinedBehavior {
                    detail: "error: Undefined Behavior: dangling".to_owned(),
                },
            ),
            (
                "abnormal termination: process aborted",
                ObservedOutcome::AbnormalAbort {
                    detail: "error: abnormal termination: process aborted".to_owned(),
                },
            ),
            (
                "unsupported operation: inline asm",
                ObservedOutcome::Unsupported {
                    detail: "error: unsupported operation: inline asm".to_owned(),
                },
            ),
            (
                "custom compile failure",
                ObservedOutcome::ToolError {
                    detail: "Miri exited Some(101): error: custom compile failure".to_owned(),
                },
            ),
        ];

        for (msg, expected) in cases {
            let stderr = format!("{}\n{ABORT_JSON}", diag_json(msg));
            assert_eq!(parse_miri_json_stderr(Some(101), &stderr), expected, "{msg}");
        }
    }

    #[test]
    fn miri_json_stderr_panic_and_fallback_exit_codes() {
        let warn = r#"{"$message_type":"diagnostic","level":"warning","message":"unused"}"#;
        let panic_stderr =
            format!("{warn}\n  thread 'main' panicked at src/main.rs:2:5:\nexplicit panic");
        assert_eq!(
            parse_miri_json_stderr(Some(101), &panic_stderr),
            ObservedOutcome::Panic {
                detail: "thread 'main' panicked at src/main.rs:2:5:".to_owned(),
            }
        );
        assert_tool_err_contains(
            parse_miri_json_stderr(Some(1), &panic_stderr),
            "Miri exited Some(1):",
        );
        assert_eq!(
            parse_miri_json_stderr(None, "unexpected tool failure"),
            ObservedOutcome::ToolError {
                detail: "Miri exited None: unexpected tool failure".to_owned(),
            }
        );
    }
}
