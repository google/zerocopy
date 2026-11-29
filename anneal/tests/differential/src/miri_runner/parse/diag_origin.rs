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
