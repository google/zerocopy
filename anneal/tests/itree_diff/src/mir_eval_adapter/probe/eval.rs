// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Subprocess execution and argument formatting for `anneal-mir-eval`.

use std::{env, ffi::OsString, path::Path, time::Instant};

use anneal_testkit::Termination;

use super::{MIR_EVAL_TIMEOUT_SECS, MirEvalAdapter, build_mir_eval_invocation_with_env};
use crate::{
    mir_eval_adapter::protocol::parse_mir_eval_output_with_fuel_and_shape,
    outcome::{AuthorityRunResult, CallerFrameLaw, TerminalOutcome, TraceVal},
    rustc_runner::run_supervised_with_prefix,
    spec::ReturnShape,
    trace_observer::ObservableSpine,
};

impl MirEvalAdapter {
    /// Invoke `anneal-mir-eval eval <capture.json> --body <body_id> --fuel
    /// <fuel> [--arg ...] --json`.
    pub fn eval_captured(
        &self,
        capture_json: &Path,
        body_id: usize,
        fuel: u64,
        args: &[TraceVal],
    ) -> AuthorityRunResult {
        self.eval_captured_for_shape(capture_json, body_id, fuel, args, None)
    }

    /// Shape-aware variant of [`Self::eval_captured`] normalizing `Val::Ptr`
    /// results consistently with [`ReturnShape::OpaquePtr`] and conservatively
    /// skipping unmodeled `Val::Bytes` / non-`OpaquePtr` pointer return shapes
    /// rather than faulting with `ToolError`.
    pub fn eval_captured_for_shape(
        &self,
        capture_json: &Path,
        body_id: usize,
        fuel: u64,
        args: &[TraceVal],
        ret_shape: Option<&ReturnShape>,
    ) -> AuthorityRunResult {
        let start = Instant::now();
        let mut cli_args = vec![
            OsString::from("eval"),
            capture_json.as_os_str().to_os_string(),
            OsString::from("--body"),
            OsString::from(body_id.to_string()),
            OsString::from("--fuel"),
            OsString::from(fuel.to_string()),
            OsString::from("--json"),
        ];
        for arg in args {
            match format_eval_arg(arg) {
                Ok(formatted) => {
                    cli_args.push(OsString::from("--arg"));
                    cli_args.push(OsString::from(formatted));
                }
                Err(reason) => {
                    return AuthorityRunResult {
                        authority: "anneal-mir-eval".to_string(),
                        outcome: TerminalOutcome::CaptureRefused { reason },
                        spine: ObservableSpine::default(),
                        caller_frame_law: CallerFrameLaw::all_satisfied(),
                        tool_error: None,
                        raw_diagnostics: String::new(),
                        elapsed_ms: start.elapsed().as_millis() as u64,
                        post_only_mem_digest: false,
                        entry_mem_digest: None,
                    };
                }
            }
        }

        let inv =
            build_mir_eval_invocation_with_env(&self.binary, &cli_args, None, |k| env::var_os(k));
        let out = match run_supervised_with_prefix(
            "anneal-itree-mireval-",
            &inv,
            None,
            MIR_EVAL_TIMEOUT_SECS,
        ) {
            Ok(o) => o,
            Err(e) => return AuthorityRunResult::tool_error("anneal-mir-eval", e),
        };
        let elapsed_ms = start.elapsed().as_millis() as u64;

        let exit_code = match out.termination {
            Termination::Exited(status) => status.code(),
            Termination::TimedOut(status) => {
                return AuthorityRunResult::tool_error(
                    "anneal-mir-eval",
                    format!("timed out after {MIR_EVAL_TIMEOUT_SECS}s ({status})"),
                );
            }
            Termination::LaunchFailed(err) => {
                return AuthorityRunResult::tool_error(
                    "anneal-mir-eval",
                    format!("spawn {}: {err}", self.binary.display()),
                );
            }
        };
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        parse_mir_eval_output_with_fuel_and_shape(
            exit_code,
            &stdout,
            &stderr,
            fuel,
            elapsed_ms,
            ret_shape,
            Some(args.len()),
        )
    }
}

fn format_eval_arg(val: &TraceVal) -> Result<String, String> {
    match val {
        TraceVal::Scalar { kind, bits } => Ok(kind.to_mir_eval_arg(*bits)),
        TraceVal::Bool { value } => Ok(format!("bool:{value}")),
        TraceVal::Char { scalar } => Ok(format!("char:U+{scalar:04X}")),
        TraceVal::Ordering { value } => Ok(format!("ordering:{}", value.as_str())),
        TraceVal::Unit => Ok("unit:()".to_string()),
        TraceVal::Enum { variant_index, .. } => Ok(format!("variant:{variant_index}")),
        TraceVal::Tuple { .. } | TraceVal::PaddedBytes { .. } => {
            Err(format!("unsupported anneal-mir-eval CLI argument shape: {val:?}"))
        }
    }
}
