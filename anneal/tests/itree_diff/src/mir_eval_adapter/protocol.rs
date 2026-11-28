// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `anneal-mir-eval` JSON protocol and its strict validation.

use serde::Deserialize;

use crate::{
    outcome::{
        AuthorityRunResult, CallerFrameLaw, IntKind, OrderingVal, TerminalOutcome, TraceVal,
        compute_boundary_mem_digest, validate_boundary_slots_for_outcome,
    },
    spec::ReturnShape,
    trace_observer::ObservableSpine,
};

#[derive(Deserialize)]
struct RawEvalTrace {
    outcome: RawEvalOutcome,
    #[serde(default)]
    boundary_slots: Option<Vec<Vec<Option<u8>>>>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
enum RawEvalOutcome {
    Returned(RawEvalTerminal),
    Aborted(serde::de::IgnoredAny),
    Fault(RawEvalFault),
    OutOfFuel,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum RawEvalTerminal {
    Returned { ret: RawEvalVal },
    Unwound {},
}

#[derive(Deserialize)]
struct RawEvalFault {
    kind: String,
    reason: String,
}

#[derive(Deserialize)]
struct RawEvalPtr {
    alloc_id: Option<u64>,
    offset_bytes: u64,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum RawEvalTagRepr {
    ZeroSized,
    Scalar { width: String },
}

#[derive(Deserialize)]
struct RawEvalEnumTy {
    #[serde(default)]
    discriminants: Vec<String>,
    #[serde(default)]
    tag_repr: Option<RawEvalTagRepr>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
enum RawEvalVal {
    Scalar(RawEvalScalar),
    Ptr(RawEvalPtr),
    Bool(bool),
    Char(char),
    Ordering(String),
    Unit,
    EnumVal {
        #[serde(default)]
        ty: Option<RawEvalEnumTy>,
        variant: usize,
    },
    Tuple(Vec<RawEvalVal>),
    Bytes(serde::de::IgnoredAny),
    #[serde(other)]
    Other,
}

#[derive(Deserialize)]
struct RawEvalScalar {
    width: String,
    signed: bool,
    bits: String,
}

/// Parse `anneal-mir-eval eval --json` output into an [`AuthorityRunResult`],
/// cross-checking exit codes (`0` Returned/Unwound, `2` Undefined, `3`
/// Unsupported/OutOfFuel, `4` Aborted) and deriving `mem_digest` strictly from
/// `mir_eval`'s own JSON output (never synthesizing from harness inputs).
pub fn parse_mir_eval_output(
    exit_code: Option<i32>,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
) -> AuthorityRunResult {
    parse_mir_eval_output_with_fuel_and_shape(exit_code, stdout, stderr, 0, elapsed_ms, None, None)
}

/// Entry-count- and shape-parameterized variant of [`parse_mir_eval_output`].
#[allow(clippy::too_many_arguments)]
pub fn parse_mir_eval_output_with_expected_args(
    exit_code: Option<i32>,
    stdout: &str,
    stderr: &str,
    fuel: u64,
    elapsed_ms: u64,
    ret_shape: Option<&ReturnShape>,
    expected_entry_slots: Option<usize>,
) -> AuthorityRunResult {
    parse_mir_eval_output_with_fuel_and_shape(
        exit_code,
        stdout,
        stderr,
        fuel,
        elapsed_ms,
        ret_shape,
        expected_entry_slots,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn parse_mir_eval_output_with_fuel_and_shape(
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

fn convert_eval_val(
    val: RawEvalVal,
    ret_shape: Option<&ReturnShape>,
) -> Result<Option<TraceVal>, String> {
    match val {
        RawEvalVal::Scalar(s) => {
            let kind = IntKind::from_width_signed(&s.width, s.signed).ok_or_else(|| {
                format!("unknown scalar width/signed ({}, {})", s.width, s.signed)
            })?;
            let bits = parse_bits_string(&s.bits)?;
            Ok(Some(TraceVal::Scalar { kind, bits: kind.mask_bits(bits) }))
        }
        RawEvalVal::Ptr(p) => match ret_shape {
            None | Some(ReturnShape::OpaquePtr) => match p.alloc_id {
                Some(_) if p.offset_bytes <= isize::MAX as u64 => {
                    Ok(Some(TraceVal::Scalar { kind: IntKind::Usize, bits: 1 }))
                }
                Some(_) => Ok(None),
                None => Ok(Some(TraceVal::Scalar {
                    kind: IntKind::Usize,
                    bits: u128::from(p.offset_bytes != 0),
                })),
            },
            Some(_) => Ok(None),
        },
        RawEvalVal::Bool(value) => Ok(Some(TraceVal::Bool { value })),
        RawEvalVal::Char(c) => Ok(Some(TraceVal::Char { scalar: c as u32 })),
        RawEvalVal::Ordering(s) => {
            let value = match s.as_str() {
                "less" | "Less" => OrderingVal::Less,
                "equal" | "Equal" => OrderingVal::Equal,
                "greater" | "Greater" => OrderingVal::Greater,
                other => return Err(format!("unknown Ordering variant {other:?}")),
            };
            Ok(Some(TraceVal::Ordering { value }))
        }
        RawEvalVal::Unit => Ok(Some(TraceVal::Unit)),
        RawEvalVal::EnumVal { ty, variant } => {
            let tag_bytes = ty.as_ref().and_then(|ety| match &ety.tag_repr {
                Some(RawEvalTagRepr::ZeroSized) => Some(0),
                Some(RawEvalTagRepr::Scalar { width }) => {
                    IntKind::from_width_signed(width, false).map(IntKind::byte_width)
                }
                None => None,
            });
            let discriminant = match ty {
                Some(ety) if !ety.discriminants.is_empty() => {
                    let raw = ety.discriminants.get(variant).ok_or_else(|| {
                        format!(
                            "out-of-bounds EnumVal variant {variant} (len={})",
                            ety.discriminants.len()
                        )
                    })?;
                    parse_bits_string(raw)?
                }
                _ => variant as u128,
            };
            Ok(Some(TraceVal::Enum {
                type_name: String::new(),
                variant_name: String::new(),
                variant_index: variant,
                discriminant,
                tag_bytes,
            }))
        }
        RawEvalVal::Tuple(fields) => {
            let mut converted = Vec::with_capacity(fields.len());
            for f in fields {
                match convert_eval_val(f, Some(&ReturnShape::Unit))? {
                    Some(v) => converted.push(v),
                    None => return Ok(None),
                }
            }
            Ok(Some(TraceVal::Tuple { fields: converted }))
        }
        RawEvalVal::Bytes(_) => Ok(None),
        RawEvalVal::Other => Err("unsupported value variant in anneal-mir-eval output".to_string()),
    }
}

fn parse_bits_string(raw: &str) -> Result<u128, String> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16).map_err(|e| format!("parse hex bits {raw:?}: {e}"))
    } else {
        trimmed.parse::<u128>().map_err(|e| format!("parse decimal bits {raw:?}: {e}"))
    }
}
