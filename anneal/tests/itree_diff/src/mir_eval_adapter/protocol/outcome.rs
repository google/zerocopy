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
        RawEvalOutcome::Fault(f) => match f.kind.as_str() {
            "undefined" => {
                if exit_code != Some(2) {
                    return AuthorityRunResult::tool_error(
                        "anneal-mir-eval",
                        format!(
                            "protocol mismatch: undefined JSON with exit code {exit_code:?} (expected 2)"
                        ),
                    );
                }
                if let Some(slots) = &explicit_slots {
                    if let Err(detail) = validate_boundary_slots_for_outcome(
                        "anneal-mir-eval",
                        "fault_undefined",
                        None,
                        expected_entry_slots,
                        slots,
                    ) {
                        return AuthorityRunResult::tool_error("anneal-mir-eval", detail);
                    }
                    if expected_entry_slots.is_some() || !slots.is_empty() {
                        entry_mem_digest = Some(compute_boundary_mem_digest(slots));
                    }
                } else {
                    post_only_mem_digest = true;
                }
                TerminalOutcome::FaultUb { detail: f.reason }
            }
            "unsupported" => {
                if exit_code != Some(3) {
                    return AuthorityRunResult::tool_error(
                        "anneal-mir-eval",
                        format!(
                            "protocol mismatch: unsupported JSON with exit code {exit_code:?} (expected 3)"
                        ),
                    );
                }
                if let Some(slots) = &explicit_slots
                    && let Err(detail) = validate_boundary_slots_for_outcome(
                        "anneal-mir-eval",
                        "fault_unsupported",
                        None,
                        expected_entry_slots,
                        slots,
                    )
                {
                    return AuthorityRunResult::tool_error("anneal-mir-eval", detail);
                }
                TerminalOutcome::CaptureRefused { reason: f.reason }
            }
            other => {
                return AuthorityRunResult::tool_error(
                    "anneal-mir-eval",
                    format!("unknown fault kind {other:?}"),
                );
            }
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
