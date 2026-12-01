// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! JSON output parser and scalar validator for `anneal-mir-eval`.

use serde::Deserialize;

use crate::verdict::{IntKind, MirValue, ObservedOutcome, OrderingKind};

#[derive(Deserialize)]
struct RawStepTrace {
    #[serde(default)]
    body_id: Option<usize>,
    #[serde(default)]
    identity: Option<String>,
    outcome: RawOutcome,
}

#[derive(Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
enum RawOutcome {
    Returned(RawTerminalOut),
    Aborted {},
    Fault(RawFaultDetail),
    OutOfFuel,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum RawTerminalOut {
    Returned { ret: RawVal },
    Unwound {},
}

#[derive(Deserialize)]
struct RawFaultDetail {
    kind: String,
    reason: String,
}

#[derive(Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
enum RawVal {
    Scalar(RawScalarVal),
    Bool(bool),
    Char(char),
    Ordering(String),
    Unit,
    EnumVal {
        variant: usize,
    },
    Tuple(Vec<RawVal>),
    #[serde(other)]
    Other,
}

#[derive(Deserialize)]
struct RawScalarVal {
    width: String,
    signed: bool,
    bits: String,
}

/// Parse `anneal-mir-eval eval --json` output into an [`ObservedOutcome`],
/// cross-checking exit codes (`0` Returned, `2` Undefined, `3`
/// Unsupported/OutOfFuel, `4` Aborted).
pub fn parse_mir_eval_output(
    exit_code: Option<i32>,
    stdout: &str,
    stderr: &str,
) -> ObservedOutcome {
    parse_mir_eval_output_with_body(exit_code, stdout, stderr, None).0
}

/// Parse `anneal-mir-eval eval --json` output into `(outcome, body_id)`,
/// optionally validating that the trace's top-level `body_id` and `identity`
/// match `expected_body`.
pub fn parse_mir_eval_output_with_body(
    exit_code: Option<i32>,
    stdout: &str,
    stderr: &str,
    expected_body: Option<(usize, &str)>,
) -> (ObservedOutcome, Option<usize>) {
    if !matches!(exit_code, Some(0 | 2 | 3 | 4)) {
        return (
            ObservedOutcome::ToolError {
                detail: format!("anneal-mir-eval failed (exit {exit_code:?}): {}", stderr.trim()),
            },
            None,
        );
    }

    let trace: RawStepTrace = match serde_json::from_str(stdout) {
        Ok(parsed) => parsed,
        Err(e) => {
            return (
                ObservedOutcome::ToolError { detail: format!("parse anneal-mir-eval JSON: {e}") },
                None,
            );
        }
    };

    if let Some((exp_id, exp_ident)) = expected_body
        && (trace.body_id != Some(exp_id) || trace.identity.as_deref() != Some(exp_ident))
    {
        return (
            ObservedOutcome::ToolError {
                detail: format!(
                    "anneal-mir-eval body identity mismatch: expected ({exp_id}, {exp_ident:?}), got ({:?}, {:?})",
                    trace.body_id, trace.identity
                ),
            },
            None,
        );
    }

    let outcome = match trace.outcome {
        RawOutcome::Returned(RawTerminalOut::Returned { ret }) => {
            if exit_code != Some(0) {
                return (
                    ObservedOutcome::ToolError {
                        detail: format!(
                            "anneal-mir-eval protocol mismatch: Returned JSON with exit code {exit_code:?}"
                        ),
                    },
                    None,
                );
            }
            match convert_val(ret) {
                Ok(value) => ObservedOutcome::Returned { value },
                Err(detail) => ObservedOutcome::ToolError { detail },
            }
        }
        RawOutcome::Returned(RawTerminalOut::Unwound {}) => {
            if exit_code != Some(0) {
                return (
                    ObservedOutcome::ToolError {
                        detail: format!(
                            "anneal-mir-eval protocol mismatch: Unwound JSON with exit code {exit_code:?}"
                        ),
                    },
                    None,
                );
            }
            ObservedOutcome::Unwound { detail: "anneal-mir-eval unwound".to_owned() }
        }
        RawOutcome::Aborted {} => {
            if exit_code != Some(4) {
                return (
                    ObservedOutcome::ToolError {
                        detail: format!(
                            "anneal-mir-eval protocol mismatch: Aborted JSON with exit code {exit_code:?} (expected 4)"
                        ),
                    },
                    None,
                );
            }
            ObservedOutcome::AbnormalAbort {
                detail: "anneal-mir-eval aborted (UnwindAction::Terminate)".to_owned(),
            }
        }
        RawOutcome::Fault(f) => match f.kind.as_str() {
            "undefined" => {
                if exit_code != Some(2) {
                    return (
                        ObservedOutcome::ToolError {
                            detail: format!(
                                "anneal-mir-eval protocol mismatch: undefined JSON with exit code {exit_code:?} (expected 2)"
                            ),
                        },
                        None,
                    );
                }
                ObservedOutcome::UndefinedBehavior { detail: f.reason }
            }
            "unsupported" => {
                if exit_code != Some(3) {
                    return (
                        ObservedOutcome::ToolError {
                            detail: format!(
                                "anneal-mir-eval protocol mismatch: unsupported JSON with exit code {exit_code:?} (expected 3)"
                            ),
                        },
                        None,
                    );
                }
                ObservedOutcome::Unsupported { detail: f.reason }
            }
            other => ObservedOutcome::ToolError {
                detail: format!("unknown anneal-mir-eval fault kind {other:?}: {}", f.reason),
            },
        },
        RawOutcome::OutOfFuel => {
            if exit_code != Some(3) {
                return (
                    ObservedOutcome::ToolError {
                        detail: format!(
                            "anneal-mir-eval protocol mismatch: out_of_fuel JSON with exit code {exit_code:?} (expected 3)"
                        ),
                    },
                    None,
                );
            }
            ObservedOutcome::OutOfFuel { detail: "anneal-mir-eval hit fuel limit".to_owned() }
        }
    };
    let emitted_id =
        if matches!(outcome, ObservedOutcome::ToolError { .. }) { None } else { trace.body_id };
    (outcome, emitted_id)
}

fn check_canonical_bits(int_kind: IntKind, raw_bits: &str) -> Result<u128, String> {
    let bits =
        raw_bits.parse::<u128>().map_err(|e| format!("invalid scalar bits {raw_bits:?}: {e}"))?;
    if bits > int_kind.mask() {
        return Err(format!(
            "non-canonical bits {bits} exceed {} mask {} in anneal-mir-eval result",
            int_kind.rust_name(),
            int_kind.mask()
        ));
    }
    Ok(bits)
}

fn convert_val(val: RawVal) -> Result<MirValue, String> {
    match val {
        RawVal::Scalar(sv) => {
            let int_kind = IntKind::from_lean_parts(&sv.width, sv.signed)?;
            let bits = check_canonical_bits(int_kind, &sv.bits)?;
            Ok(MirValue::Int { int_kind, bits })
        }
        RawVal::Bool(value) => Ok(MirValue::Bool { value }),
        RawVal::Char(c) => Ok(MirValue::Char { scalar: c as u32 }),
        RawVal::Ordering(raw) => Ok(MirValue::Ordering { value: OrderingKind::parse(&raw)? }),
        RawVal::Unit => Ok(MirValue::Unit),
        RawVal::EnumVal { variant } => Ok(MirValue::Enum {
            enum_type: String::new(),
            variant: format!("variant#{variant}"),
            variant_index: variant,
        }),
        RawVal::Tuple(fields) if fields.len() == 2 => {
            let mut it = fields.into_iter();
            match (it.next(), it.next()) {
                (Some(RawVal::Scalar(sv)), Some(RawVal::Bool(overflow))) => {
                    let int_kind = IntKind::from_lean_parts(&sv.width, sv.signed)?;
                    let bits = check_canonical_bits(int_kind, &sv.bits)?;
                    Ok(MirValue::OverflowPair { int_kind, bits, overflow })
                }
                _ => Err("unsupported non-OverflowPair tuple in anneal-mir-eval result".to_owned()),
            }
        }
        RawVal::Tuple(_) | RawVal::Other => {
            Err("unsupported return value variant from anneal-mir-eval".to_owned())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn parse_edges_and_canonical_bits() {
        let c = |s| check_canonical_bits(IntKind::U8, s);
        assert!(c("255") == Ok(255) && c("256").is_err() && c("x").is_err());
        let p = |c, s| parse_mir_eval_output_with_body(Some(c), s, "e", None);
        let err = |c, s| matches!(p(c, s).0, ObservedOutcome::ToolError { .. });
        let u = r#"{"body_id":4,"outcome":{"kind":"returned","value":{"kind":"unwound"}}}"#;
        let f = r#"{"body_id":4,"outcome":{"kind":"out_of_fuel"}}"#;
        let b = r#"{"body_id":4,"outcome":{"kind":"fault","value":{"kind":"bogus","reason":"r"}}}"#;
        assert!(err(1, "{}") && err(0, "{") && err(2, u) && err(0, f));
        assert!(matches!(p(2, b), (ObservedOutcome::ToolError { .. }, None)));
        assert!(matches!(p(0, u), (ObservedOutcome::Unwound { .. }, Some(4))));
        assert!(matches!(p(3, f), (ObservedOutcome::OutOfFuel { .. }, Some(4))));
    }
}
