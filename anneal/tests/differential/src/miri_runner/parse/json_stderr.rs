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
