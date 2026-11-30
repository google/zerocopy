// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `anneal-mir-eval` JSON protocol and its strict validation.

use serde::Deserialize;

use crate::{outcome::AuthorityRunResult, spec::ReturnShape};

mod outcome;
mod value;

pub(super) use outcome::parse_mir_eval_output_with_fuel_and_shape;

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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::TerminalOutcome;

    #[test]
    fn deserializes_trace_outcomes_terminals_faults_and_defaults() {
        let trace_def: RawEvalTrace =
            serde_json::from_str(r#"{"outcome":{"kind":"out_of_fuel"}}"#).unwrap();
        assert!(trace_def.boundary_slots.is_none());
        assert!(matches!(trace_def.outcome, RawEvalOutcome::OutOfFuel));

        let ret_trace: RawEvalTrace = serde_json::from_str(
            r#"{
                "outcome":{"kind":"returned","value":{"kind":"returned","ret":{"kind":"unit"}}},
                "boundary_slots":[[null,255]]
            }"#,
        )
        .unwrap();
        assert_eq!(ret_trace.boundary_slots, Some(vec![vec![None, Some(255)]]));
        assert!(matches!(
            ret_trace.outcome,
            RawEvalOutcome::Returned(RawEvalTerminal::Returned { ret: RawEvalVal::Unit })
        ));

        let unw: RawEvalOutcome =
            serde_json::from_str(r#"{"kind":"returned","value":{"kind":"unwound"}}"#).unwrap();
        assert!(matches!(unw, RawEvalOutcome::Returned(RawEvalTerminal::Unwound {})));

        let abort: RawEvalOutcome =
            serde_json::from_str(r#"{"kind":"aborted","value":{"ignored":[1,2]}}"#).unwrap();
        assert!(matches!(abort, RawEvalOutcome::Aborted(_)));

        let fault: RawEvalOutcome = serde_json::from_str(
            r#"{"kind":"fault","value":{"kind":"oob","reason":"out of bounds"}}"#,
        )
        .unwrap();
        assert!(matches!(
            fault,
            RawEvalOutcome::Fault(RawEvalFault { ref kind, ref reason })
                if kind == "oob" && reason == "out of bounds"
        ));
    }

    #[test]
    fn deserializes_all_eval_value_variants_enum_ty_and_other_fallback() {
        let s: RawEvalScalar =
            serde_json::from_str(r#"{"width":"i32","signed":true,"bits":"42"}"#).unwrap();
        assert_eq!((s.width.as_str(), s.signed, s.bits.as_str()), ("i32", true, "42"));
        assert!(
            serde_json::from_str::<RawEvalScalar>(r#"{"width":"i32","signed":true,"bits":42}"#)
                .is_err()
        );

        let ptr: RawEvalPtr =
            serde_json::from_str(r#"{"alloc_id":null,"offset_bytes":8}"#).unwrap();
        assert_eq!((ptr.alloc_id, ptr.offset_bytes), (None, 8));

        let vals: Vec<RawEvalVal> = serde_json::from_str(
            r#"[
                {"kind":"scalar","value":{"width":"u8","signed":false,"bits":"0x0f"}},
                {"kind":"ptr","value":{"alloc_id":3,"offset_bytes":4}},
                {"kind":"bool","value":true},
                {"kind":"char","value":"z"},
                {"kind":"ordering","value":"Less"},
                {"kind":"unit"},
                {"kind":"enum_val","value":{"variant":2}},
                {"kind":"enum_val","value":{"ty":{"discriminants":["0x1","2"],"tag_repr":{"kind":"zero_sized"}},"variant":1}},
                {"kind":"enum_val","value":{"ty":{"tag_repr":{"kind":"scalar","width":"u8"}},"variant":0}},
                {"kind":"tuple","value":[{"kind":"unit"}]},
                {"kind":"bytes","value":{"raw":[1,2,3]}},
                {"kind":"future_unit_variant"}
            ]"#,
        )
        .unwrap();
        assert!(matches!(vals[0], RawEvalVal::Scalar(_)));
        assert!(matches!(
            vals[1],
            RawEvalVal::Ptr(RawEvalPtr { alloc_id: Some(3), offset_bytes: 4 })
        ));
        assert!(matches!(vals[2], RawEvalVal::Bool(true)));
        assert!(matches!(vals[3], RawEvalVal::Char('z')));
        assert!(matches!(vals[4], RawEvalVal::Ordering(ref o) if o == "Less"));
        assert!(matches!(vals[5], RawEvalVal::Unit));
        assert!(matches!(vals[6], RawEvalVal::EnumVal { ty: None, variant: 2 }));
        assert!(matches!(
            vals[7],
            RawEvalVal::EnumVal {
                ty: Some(RawEvalEnumTy {
                    ref discriminants,
                    tag_repr: Some(RawEvalTagRepr::ZeroSized),
                }),
                variant: 1,
            } if discriminants == &["0x1", "2"]
        ));
        assert!(matches!(
            vals[8],
            RawEvalVal::EnumVal {
                ty: Some(RawEvalEnumTy {
                    ref discriminants,
                    tag_repr: Some(RawEvalTagRepr::Scalar { ref width }),
                }),
                variant: 0,
            } if discriminants.is_empty() && width == "u8"
        ));
        assert!(matches!(
            vals[9],
            RawEvalVal::Tuple(ref fs) if matches!(fs.as_slice(), [RawEvalVal::Unit])
        ));
        assert!(matches!(vals[10], RawEvalVal::Bytes(_)));
        assert!(matches!(vals[11], RawEvalVal::Other));
    }

    #[test]
    fn wrapper_entry_points_forward_fuel_shape_and_expected_slots() {
        let unit =
            r#"{"outcome":{"kind":"returned","value":{"kind":"returned","ret":{"kind":"unit"}}}}"#;
        let r0 = parse_mir_eval_output(Some(0), unit, "", 5);
        assert_eq!(r0.elapsed_ms, 5);
        assert!(matches!(r0.outcome, TerminalOutcome::Returned { .. }));

        let oof = r#"{"outcome":{"kind":"out_of_fuel"}}"#;
        let r_fuel = parse_mir_eval_output_with_expected_args(Some(3), oof, "", 77, 9, None, None);
        assert!(matches!(r_fuel.outcome, TerminalOutcome::Diverged { fuel: 77 }));

        let slotted = r#"{"outcome":{"kind":"returned","value":{"kind":"returned","ret":{"kind":"ptr","value":{"alloc_id":1,"offset_bytes":0}}}},"boundary_slots":[[1],[16,1,0,0,0,0,0,0,0]]}"#;
        let wrap = |shape, slots| {
            parse_mir_eval_output_with_expected_args(Some(0), slotted, "", 0, 1, shape, slots)
        };
        let ok = wrap(Some(&ReturnShape::OpaquePtr), Some(1));
        assert!(ok.tool_error.is_none(), "{:?}", ok.tool_error);
        assert!(matches!(
            wrap(Some(&ReturnShape::Unit), Some(1)).outcome,
            TerminalOutcome::CaptureRefused { .. }
        ));
        assert!(wrap(Some(&ReturnShape::OpaquePtr), Some(2)).tool_error.is_some());
    }
}
