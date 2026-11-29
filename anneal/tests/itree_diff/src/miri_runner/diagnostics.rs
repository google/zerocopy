// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri `--error-format=json` diagnostic parsing, remap-token
//! authentication, and run-output classification.

use super::*;

#[path = "diagnostics/json_diagnostics.rs"]
mod json_diagnostics;
#[path = "diagnostics/run_output.rs"]
mod run_output;

pub use self::{
    json_diagnostics::{detect_authenticated_miri_ub_line, detect_miri_ub_line},
    run_output::{
        parse_miri_run_output, parse_miri_run_output_authenticated,
        parse_miri_run_output_with_expected_args,
    },
};

pub(super) fn generate_miri_auth_token(canon_tmp: &Path) -> String {
    static MIRI_AUTH_COUNTER: AtomicU64 = AtomicU64::new(0);
    let seq = MIRI_AUTH_COUNTER.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_nanos();
    let mut hasher = Sha256::new();
    hasher.update(b"anneal-itree-miri-auth-v1\0");
    hasher.update(std::process::id().to_le_bytes());
    hasher.update(seq.to_le_bytes());
    hasher.update(nanos.to_le_bytes());
    hasher.update(canon_tmp.to_string_lossy().as_bytes());
    let hex = sha256_hex(&hasher.finalize());
    format!("__anneal_miri_auth_{}__", &hex[..24])
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    fn assert_valid_miri_auth_token(token: &str) {
        assert_eq!(token.len(), 45, "unexpected token length: {token:?}");
        assert!(token.starts_with("__anneal_miri_auth_"), "bad prefix: {token:?}");
        assert!(token.ends_with("__"), "bad suffix: {token:?}");
        let inner = &token["__anneal_miri_auth_".len()..token.len() - 2];
        assert_eq!(inner.len(), 24);
        assert!(
            inner.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
            "token inner slice must be lowercase hex: {token:?}"
        );
    }

    #[test]
    fn generate_miri_auth_token_format_uniqueness_and_path_sensitivity() {
        let path_a = Path::new("/tmp/anneal-miri-a");
        let mut seen = BTreeSet::new();
        for _ in 0..32 {
            let tok = generate_miri_auth_token(path_a);
            assert_valid_miri_auth_token(&tok);
            assert!(seen.insert(tok), "duplicate token emitted for same canon_tmp");
        }
        assert_eq!(seen.len(), 32);

        let tok_b = generate_miri_auth_token(Path::new("/tmp/anneal-miri-b"));
        assert_valid_miri_auth_token(&tok_b);
        assert!(!seen.contains(&tok_b));
    }

    #[test]
    fn generate_miri_auth_token_integrates_with_ub_detection_and_run_output() {
        let tok1 = generate_miri_auth_token(Path::new("/tmp/anneal-miri-ub-a"));
        let tok2 = generate_miri_auth_token(Path::new("/tmp/anneal-miri-ub-b"));
        assert_valid_miri_auth_token(&tok1);
        assert_valid_miri_auth_token(&tok2);
        assert_ne!(tok1, tok2);

        let ub_diag = serde_json::json!({
            "$message_type": "diagnostic",
            "level": "error",
            "message": "Undefined Behavior: reading out-of-bounds memory",
            "spans": [{ "file_name": format!("{tok1}/src/main.rs") }],
            "children": [{
                "level": "help",
                "message": "the program performed an invalid operation, and caused Undefined Behavior"
            }]
        });
        let summary_diag = serde_json::json!({
            "$message_type": "diagnostic",
            "level": "error",
            "message": "aborting due to 1 previous error"
        });
        let stderr = format!("{ub_diag}\n{summary_diag}\n");

        assert_eq!(
            detect_authenticated_miri_ub_line(&stderr, Some(&tok1)),
            Some("error: Undefined Behavior: reading out-of-bounds memory".to_owned())
        );
        assert_eq!(detect_authenticated_miri_ub_line(&stderr, Some(&tok2)), None);

        let ok_run = parse_miri_run_output_authenticated(
            "miri",
            Some(1),
            None,
            "",
            &stderr,
            5,
            None,
            Some(&tok1),
        );
        assert_eq!(ok_run.tool_error, None);
        assert_eq!(
            ok_run.outcome,
            TerminalOutcome::FaultUb {
                detail: "error: Undefined Behavior: reading out-of-bounds memory".to_owned(),
            }
        );

        let spoofed_run = parse_miri_run_output_authenticated(
            "miri",
            Some(1),
            None,
            "",
            &stderr,
            5,
            None,
            Some(&tok2),
        );
        assert!(spoofed_run.tool_error.is_some());
        assert!(matches!(spoofed_run.outcome, TerminalOutcome::CaptureRefused { .. }));
    }
}
