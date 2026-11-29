// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri exit-status, signal, stdout, and stderr classification.

use super::{json_diagnostics::detect_authenticated_miri_abort, *};

/// Parse Miri exit status, signal, stdout, and `--error-format=json` stderr
/// into an [`AuthorityRunResult`].
pub fn parse_miri_run_output(
    auth_name: &str,
    exit_code: Option<i32>,
    signal: Option<i32>,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
) -> AuthorityRunResult {
    parse_miri_run_output_authenticated(
        auth_name, exit_code, signal, stdout, stderr, elapsed_ms, None, None,
    )
}

/// Entry-count-checked variant of [`parse_miri_run_output`].
#[allow(clippy::too_many_arguments)]
pub fn parse_miri_run_output_with_expected_args(
    auth_name: &str,
    exit_code: Option<i32>,
    signal: Option<i32>,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
    expected_entry_slots: Option<usize>,
) -> AuthorityRunResult {
    parse_miri_run_output_authenticated(
        auth_name,
        exit_code,
        signal,
        stdout,
        stderr,
        elapsed_ms,
        expected_entry_slots,
        None,
    )
}

/// Authenticated variant of [`parse_miri_run_output_with_expected_args`] that
/// additionally requires Miri's structured `--error-format=json` diagnostic to
/// reference the per-invocation `--remap-path-prefix` `expected_remap_token`
/// (which interpreted guest code under Miri isolation cannot observe or forge).
#[allow(clippy::too_many_arguments)]
pub fn parse_miri_run_output_authenticated(
    auth_name: &str,
    exit_code: Option<i32>,
    signal: Option<i32>,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
    expected_entry_slots: Option<usize>,
    expected_remap_token: Option<&str>,
) -> AuthorityRunResult {
    let exited_zero = exit_code == Some(0) && signal.is_none();

    // Require Miri's nonzero exit code (without a fatal signal crash) AND an
    // authenticated `--error-format=json` Miri compiler diagnostic (carrying
    // Miri's UB help child, the companion `aborting due to ...` compiler
    // summary, and `expected_remap_token` when provided) so subject `eprintln!`
    // + `std::process::exit(1)` can never spoof Undefined Behavior.
    if !exited_zero
        && exit_code.is_some()
        && signal.is_none()
        && let Some(ub_line) = detect_authenticated_miri_ub_line(stderr, expected_remap_token)
    {
        let entry_mem_digest = match parse_pre_entry_slots_stdout(
            auth_name,
            stdout,
            stderr,
            expected_entry_slots,
        ) {
            Ok(Some(slots)) => Some(crate::outcome::compute_boundary_mem_digest(&slots)),
            Ok(None) if expected_entry_slots.is_some() => {
                return AuthorityRunResult::tool_error(
                    auth_name,
                    format!(
                        "{auth_name} UB output missing `{PRE_ENTRY_JSON_PREFIX}` line; stdout={stdout:?}, stderr={stderr:?}"
                    ),
                );
            }
            Ok(None) => None,
            Err(detail) => return AuthorityRunResult::tool_error(auth_name, detail),
        };
        return AuthorityRunResult {
            authority: auth_name.to_string(),
            outcome: TerminalOutcome::FaultUb { detail: ub_line },
            spine: ObservableSpine::default(),
            caller_frame_law: CallerFrameLaw::all_satisfied(),
            tool_error: None,
            raw_diagnostics: stderr.to_string(),
            elapsed_ms,
            post_only_mem_digest: false,
            entry_mem_digest,
        };
    }

    if exited_zero {
        return match parse_trace_json_stdout_with_expected_args(
            auth_name,
            stdout,
            stderr,
            elapsed_ms,
            expected_entry_slots,
        ) {
            Ok(res) => res,
            Err(detail) => AuthorityRunResult::tool_error(auth_name, detail),
        };
    }

    // Scheduled `std::process::abort()` inside Miri flushes
    // `ANNEAL_ITREE_PRE_ABORT:` before Miri reports abnormal termination.
    let miri_aborted_diag = detect_authenticated_miri_abort(stderr, expected_remap_token);
    if (miri_aborted_diag || signal == Some(6))
        && stdout.lines().any(|l| l.trim().starts_with(PRE_ABORT_JSON_PREFIX))
    {
        return match parse_pre_abort_stdout_with_expected_args(
            auth_name,
            stdout,
            stderr,
            elapsed_ms,
            expected_entry_slots,
        ) {
            Ok(res) => res,
            Err(detail) => AuthorityRunResult::tool_error(auth_name, detail),
        };
    }

    AuthorityRunResult::tool_error(
        auth_name,
        format!(
            "Miri failed (exit={exit_code:?}, signal={signal:?}): stdout={stdout:?}, stderr={stderr:?}"
        ),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn auth_ub_stderr() -> String {
        let ub = concat!(
            r#"{"$message_type":"diagnostic","level":"error","#,
            r#""message":"Undefined Behavior: test","#,
            r#""spans":[{"file_name":"tok123"}],"children":["#,
            r#"{"level":"help","message":"this indicates a bug: "#,
            r#"performed an invalid operation, and "#,
            r#"caused Undefined Behavior","spans":[]}]}"#,
        );
        let sum = concat!(
            r#"{"$message_type":"diagnostic","level":"error","#,
            r#""message":"aborting due to 1 previous error"}"#,
        );
        format!("{ub}\n{sum}\n")
    }

    #[test]
    fn ub_rejects_fatal_signal_and_requires_pre_entry_when_expected() {
        let stderr = auth_ub_stderr();
        let slot = r#"{"boundary_slots":[[1]]}"#;
        let pre = format!("{PRE_ENTRY_JSON_PREFIX}{slot}");
        let parse = |exit_code, signal, stdout, expected| {
            parse_miri_run_output_authenticated(
                "miri",
                exit_code,
                signal,
                stdout,
                &stderr,
                1,
                expected,
                Some("tok123"),
            )
        };

        // Fatal signal with authenticated UB stderr must remain a tool error.
        let sig_res = parse(Some(1), Some(11), &pre, Some(1));
        assert!(sig_res.tool_error.is_some(), "{sig_res:?}");
        assert!(!matches!(sig_res.outcome, TerminalOutcome::FaultUb { .. }));
        assert!(parse(None, Some(11), &pre, Some(1)).tool_error.is_some());

        // Expected entry slots missing `PRE_ENTRY` line must fail closed.
        let miss = parse(Some(1), None, "", Some(1));
        let err = miss.tool_error.expect("missing PRE_ENTRY must error");
        assert!(err.contains(PRE_ENTRY_JSON_PREFIX), "{err}");

        // Omitting `expected_entry_slots` allows UB without `PRE_ENTRY`.
        let unexp = parse(Some(1), None, "", None);
        assert!(unexp.tool_error.is_none(), "{unexp:?}");
        assert!(matches!(unexp.outcome, TerminalOutcome::FaultUb { .. }));
        assert_eq!(unexp.entry_mem_digest, None);

        // Present 1-slot `PRE_ENTRY` yields `FaultUb` with entry digest.
        let pwe = parse_miri_run_output_with_expected_args;
        let ok = pwe("miri", Some(1), None, &pre, &stderr, 1, Some(1));
        assert!(ok.tool_error.is_none(), "{ok:?}");
        assert!(matches!(ok.outcome, TerminalOutcome::FaultUb { .. }));
        assert!(ok.entry_mem_digest.is_some());
    }

    #[test]
    fn sigabrt_parses_pre_abort_without_json_diag() {
        let abort_payload = concat!(
            r#"{"outcome_kind":"aborted","boundary_slots":[[48]],"#,
            r#""caller_locals_preserved":true,"#,
            r#""untouched_alloc_bytes_preserved":true,"#,
            r#""padding_mask_respected":true,"violations":[],"#,
            r#""events":[]}"#,
        );
        let stdout = format!("{PRE_ABORT_JSON_PREFIX}{abort_payload}\n");
        let res = parse_miri_run_output("miri", None, Some(6), &stdout, "", 1);
        assert!(res.tool_error.is_none(), "{res:?}");
        assert!(matches!(res.outcome, TerminalOutcome::Aborted { .. }));
    }
}
