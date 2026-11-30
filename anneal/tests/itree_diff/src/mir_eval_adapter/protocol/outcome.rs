// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Exit-code and terminal-outcome validation for `anneal-mir-eval` JSON output.

use super::{value::convert_eval_val, *};
use crate::{
    outcome::{
        CallerFrameLaw, TerminalOutcome, compute_boundary_mem_digest,
        validate_boundary_slots_for_outcome,
    },
    trace_observer::ObservableSpine,
};

mod fault;

#[allow(clippy::too_many_arguments)]
pub(in crate::mir_eval_adapter) fn parse_mir_eval_output_with_fuel_and_shape(
    exit_code: Option<i32>,
    stdout: &str,
    stderr: &str,
    fuel: u64,
    elapsed_ms: u64,
    ret_shape: Option<&ReturnShape>,
    expected_entry_slots: Option<usize>,
) -> AuthorityRunResult {
    let trimmed_err = stderr.trim();
    if !matches!(exit_code, Some(0 | 2 | 3 | 4)) {
        return AuthorityRunResult::tool_error(
            "anneal-mir-eval",
            format!("unexpected exit code {exit_code:?}: {trimmed_err}"),
        );
    }

    let trace: RawEvalTrace = match serde_json::from_str(stdout) {
        Ok(t) => t,
        Err(e) => {
            return AuthorityRunResult::tool_error(
                "anneal-mir-eval",
                format!("malformed JSON: {e}; raw={stdout:?}"),
            );
        }
    };

    let explicit_slots = trace.boundary_slots;
    let mut post_only_mem_digest = false;
    let mut entry_mem_digest = None;

    let outcome = match trace.outcome {
        RawEvalOutcome::Returned(RawEvalTerminal::Returned { ret }) => {
            if exit_code != Some(0) {
                return AuthorityRunResult::tool_error(
                    "anneal-mir-eval",
                    format!("protocol mismatch: Returned JSON with exit code {exit_code:?}"),
                );
            }
            match convert_eval_val(ret, ret_shape) {
                Ok(Some(v)) => {
                    let mem_digest = if let Some(slots) = &explicit_slots {
                        if let Err(detail) = validate_boundary_slots_for_outcome(
                            "anneal-mir-eval",
                            "returned",
                            Some(&v),
                            expected_entry_slots,
                            slots,
                        ) {
                            return AuthorityRunResult::tool_error("anneal-mir-eval", detail);
                        }
                        let entry_len = slots.len().saturating_sub(1);
                        if expected_entry_slots.is_some() || entry_len > 0 {
                            entry_mem_digest =
                                Some(compute_boundary_mem_digest(&slots[..entry_len]));
                        }
                        compute_boundary_mem_digest(slots)
                    } else {
                        post_only_mem_digest = true;
                        let rb = v.encode_boundary_bytes();
                        let mut post_slot = Vec::with_capacity(1 + rb.len());
                        post_slot.push(Some(0x10));
                        post_slot.extend(rb);
                        compute_boundary_mem_digest(&[post_slot])
                    };
                    TerminalOutcome::Returned { ret: v, mem_digest }
                }
                Ok(None) => {
                    if let Some(slots) = &explicit_slots {
                        if let Err(detail) = validate_boundary_slots_for_outcome(
                            "anneal-mir-eval",
                            "returned",
                            None,
                            expected_entry_slots,
                            slots,
                        ) {
                            return AuthorityRunResult::tool_error("anneal-mir-eval", detail);
                        }
                        let entry_len = slots.len().saturating_sub(1);
                        if expected_entry_slots.is_some() || entry_len > 0 {
                            entry_mem_digest =
                                Some(compute_boundary_mem_digest(&slots[..entry_len]));
                        }
                    }
                    TerminalOutcome::CaptureRefused {
                        reason: "unsupported return value shape in anneal-mir-eval output"
                            .to_string(),
                    }
                }
                Err(detail) => return AuthorityRunResult::tool_error("anneal-mir-eval", detail),
            }
        }
        RawEvalOutcome::Returned(RawEvalTerminal::Unwound {}) => {
            if exit_code != Some(0) {
                return AuthorityRunResult::tool_error(
                    "anneal-mir-eval",
                    format!("protocol mismatch: Unwound JSON with exit code {exit_code:?}"),
                );
            }
            let mem_digest = if let Some(slots) = &explicit_slots {
                if let Err(detail) = validate_boundary_slots_for_outcome(
                    "anneal-mir-eval",
                    "unwound",
                    None,
                    expected_entry_slots,
                    slots,
                ) {
                    return AuthorityRunResult::tool_error("anneal-mir-eval", detail);
                }
                let entry_len = slots.len().saturating_sub(1);
                if expected_entry_slots.is_some() || entry_len > 0 {
                    entry_mem_digest = Some(compute_boundary_mem_digest(&slots[..entry_len]));
                }
                compute_boundary_mem_digest(slots)
            } else {
                post_only_mem_digest = true;
                compute_boundary_mem_digest(&[vec![Some(0x20)]])
            };
            TerminalOutcome::Unwound { mem_digest }
        }
        RawEvalOutcome::Aborted(_) => {
            if exit_code != Some(4) {
                return AuthorityRunResult::tool_error(
                    "anneal-mir-eval",
                    format!(
                        "protocol mismatch: Aborted JSON with exit code {exit_code:?} (expected 4)"
                    ),
                );
            }
            let mem_digest = if let Some(slots) = &explicit_slots {
                if let Err(detail) = validate_boundary_slots_for_outcome(
                    "anneal-mir-eval",
                    "aborted",
                    None,
                    expected_entry_slots,
                    slots,
                ) {
                    return AuthorityRunResult::tool_error("anneal-mir-eval", detail);
                }
                let entry_len = slots.len().saturating_sub(1);
                if expected_entry_slots.is_some() || entry_len > 0 {
                    entry_mem_digest = Some(compute_boundary_mem_digest(&slots[..entry_len]));
                }
                compute_boundary_mem_digest(slots)
            } else {
                post_only_mem_digest = true;
                compute_boundary_mem_digest(&[vec![Some(0x30)]])
            };
            TerminalOutcome::Aborted { mem_digest }
        }
        RawEvalOutcome::Fault(f) => match fault::parse_fault_outcome(
            f,
            exit_code,
            explicit_slots.as_deref(),
            expected_entry_slots,
            &mut entry_mem_digest,
            &mut post_only_mem_digest,
        ) {
            Ok(out) => out,
            Err(detail) => return AuthorityRunResult::tool_error("anneal-mir-eval", detail),
        },
        RawEvalOutcome::OutOfFuel => {
            if exit_code != Some(3) {
                return AuthorityRunResult::tool_error(
                    "anneal-mir-eval",
                    format!(
                        "protocol mismatch: OutOfFuel JSON with exit code {exit_code:?} (expected 3)"
                    ),
                );
            }
            if let Some(slots) = &explicit_slots
                && let Err(detail) = validate_boundary_slots_for_outcome(
                    "anneal-mir-eval",
                    "diverged",
                    None,
                    expected_entry_slots,
                    slots,
                )
            {
                return AuthorityRunResult::tool_error("anneal-mir-eval", detail);
            }
            TerminalOutcome::Diverged { fuel }
        }
    };

    AuthorityRunResult {
        authority: "anneal-mir-eval".to_string(),
        outcome,
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: stderr.to_string(),
        elapsed_ms,
        post_only_mem_digest,
        entry_mem_digest,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::TraceVal;

    fn parse(code: Option<i32>, json: &str, exp: Option<usize>) -> AuthorityRunResult {
        parse_mir_eval_output_with_fuel_and_shape(code, json, " err ", 77, 12, None, exp)
    }

    fn ret_v(v: &str, extra: &str) -> String {
        format!(
            r#"{{"outcome":{{"kind":"returned","value":{{"kind":"returned","ret":{v}}}}}{extra}}}"#
        )
    }
    const UNW: &str = r#"{"outcome":{"kind":"returned","value":{"kind":"unwound"}}}"#;

    #[test]
    fn returned_unwound_aborted_and_out_of_fuel_outcomes_match_protocol() {
        let r = parse(
            Some(0),
            &ret_v(r#"{"kind":"unit"}"#, r#","boundary_slots":[[1],[16]]"#),
            Some(1),
        );
        assert!(r.tool_error.is_none() && !r.post_only_mem_digest && r.elapsed_ms == 12);
        assert_eq!(r.raw_diagnostics, " err ");
        assert_eq!(r.entry_mem_digest, Some(compute_boundary_mem_digest(&[vec![Some(1)]])));
        assert!(matches!(r.outcome, TerminalOutcome::Returned { ret: TraceVal::Unit, .. }));
        let o = parse(Some(0), &ret_v(r#"{"kind":"bytes","value":null}"#, ""), None);
        assert!(o.tool_error.is_none());
        assert!(matches!(o.outcome, TerminalOutcome::CaptureRefused { .. }));
        let u = parse(Some(0), UNW, None);
        assert!(u.post_only_mem_digest && matches!(u.outcome, TerminalOutcome::Unwound { .. }));
        let a = parse(Some(4), r#"{"outcome":{"kind":"aborted","value":null}}"#, None);
        assert!(a.post_only_mem_digest && matches!(a.outcome, TerminalOutcome::Aborted { .. }));
        let oof = parse(Some(3), r#"{"outcome":{"kind":"out_of_fuel"}}"#, None);
        assert_eq!(oof.outcome, TerminalOutcome::Diverged { fuel: 77 });
    }

    #[test]
    fn exit_code_mismatch_bad_exit_and_malformed_json_return_tool_error() {
        let bad = parse(Some(1), "", None).tool_error.unwrap();
        assert!(bad.contains("unexpected exit code") && bad.contains("err"));
        assert!(parse(None, "", None).tool_error.unwrap().contains("unexpected exit code"));
        assert!(parse(Some(0), "{bad", None).tool_error.unwrap().contains("malformed JSON"));
        let ret_u = ret_v(r#"{"kind":"unit"}"#, "");
        for (code, json, needle) in [
            (Some(3), ret_u.as_str(), "Returned JSON"),
            (Some(2), UNW, "Unwound JSON"),
            (Some(0), r#"{"outcome":{"kind":"aborted","value":null}}"#, "Aborted JSON"),
            (Some(0), r#"{"outcome":{"kind":"out_of_fuel"}}"#, "OutOfFuel JSON"),
        ] {
            assert!(parse(code, json, None).tool_error.unwrap().contains(needle), "{needle}");
        }
        let bs = parse(Some(0), &ret_v(r#"{"kind":"unit"}"#, r#","boundary_slots":[]"#), Some(3));
        assert!(bs.tool_error.is_some());
    }
}
