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
