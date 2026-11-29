// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Classifying a compiled harness run (exit status, signal, and output) into
//! an `AuthorityRunResult`.

use super::*;

/// Map native `rustc` binary exit code and Unix signal into an
/// [`AuthorityRunResult`].
///
/// Only exit code `0` with a unique `ANNEAL_ITREE_TRACE_JSON:` line or the
/// platform's `std::process::abort()` termination (`SIGABRT` `6` on Unix, or
/// Windows/CRT fast-fail abort exit codes on non-Unix hosts) paired with a
/// unique `ANNEAL_ITREE_PRE_ABORT:` sentinel maps to a domain outcome;
/// `exit(101)`, `SIGKILL` (`9`), `SIGSEGV` (`11`), `SIGBUS` (`7`), `SIGILL`
/// (`4`), and un-marked aborts all fail closed as `ToolError`.
pub fn parse_rustc_run_output(
    auth_name: &str,
    exit_code: Option<i32>,
    signal: Option<i32>,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
) -> AuthorityRunResult {
    parse_rustc_run_output_with_expected_args(
        auth_name, exit_code, signal, stdout, stderr, elapsed_ms, None,
    )
}

/// Entry-count-checked variant of [`parse_rustc_run_output`].
#[allow(clippy::too_many_arguments)]
pub fn parse_rustc_run_output_with_expected_args(
    auth_name: &str,
    exit_code: Option<i32>,
    signal: Option<i32>,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
    expected_entry_slots: Option<usize>,
) -> AuthorityRunResult {
    parse_rustc_run_output_for_platform_and_args(
        auth_name,
        exit_code,
        signal,
        stdout,
        stderr,
        elapsed_ms,
        cfg!(unix),
        expected_entry_slots,
    )
}

/// Platform-parameterized variant of [`parse_rustc_run_output`] so unit tests
/// can verify both Unix (`SIGABRT`) and non-Unix (Windows/CRT abort exit code)
/// scheduled-abort classification deterministically.
pub fn parse_rustc_run_output_for_platform(
    auth_name: &str,
    exit_code: Option<i32>,
    signal: Option<i32>,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
    is_unix: bool,
) -> AuthorityRunResult {
    parse_rustc_run_output_for_platform_and_args(
        auth_name, exit_code, signal, stdout, stderr, elapsed_ms, is_unix, None,
    )
}

#[allow(clippy::too_many_arguments)]
fn parse_rustc_run_output_for_platform_and_args(
    auth_name: &str,
    exit_code: Option<i32>,
    signal: Option<i32>,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
    is_unix: bool,
    expected_entry_slots: Option<usize>,
) -> AuthorityRunResult {
    if exit_code == Some(0) && signal.is_none() {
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

    let is_platform_abort = if is_unix {
        signal == Some(6)
    } else {
        signal.is_none() && is_non_unix_abort_exit_code(exit_code)
    };
    if is_platform_abort && stdout.lines().any(|l| l.trim().starts_with(PRE_ABORT_JSON_PREFIX)) {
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
            "unexpected host binary termination (exit={exit_code:?}, signal={signal:?}): stdout={stdout:?}, stderr={stderr:?}"
        ),
    )
}

fn is_non_unix_abort_exit_code(exit_code: Option<i32>) -> bool {
    const WIN_STATUS_STACK_BUFFER_OVERRUN: i32 = 0xC000_0409u32 as i32;
    const WIN_STATUS_ILLEGAL_INSTRUCTION: i32 = 0xC000_001Du32 as i32;
    const WIN_STATUS_BREAKPOINT: i32 = 0x8000_0003u32 as i32;
    const CRT_ABORT_EXIT_CODE: i32 = 3;
    matches!(
        exit_code,
        Some(
            WIN_STATUS_STACK_BUFFER_OVERRUN
                | WIN_STATUS_ILLEGAL_INSTRUCTION
                | WIN_STATUS_BREAKPOINT
                | CRT_ABORT_EXIT_CODE
        )
    )
}
