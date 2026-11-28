// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Category 6: negative UB, conservative over-approximation, and
//! disclosed-gap cases.

use super::*;

pub(super) fn push_negative_cases(cases: &mut Vec<TraceTestCase>) {
    // -----------------------------------------------------------------------
    // Category 6: Negative UB / Conservative Over-Approx / Disclosed Gaps (6)
    // -----------------------------------------------------------------------
    cases.push(TraceTestCase {
        id: "cat6_unreachable_ub".to_string(),
        category: CaseCategory::NegativeUbAndOverApprox,
        pure_rust_source: CAT6_NEG_SRC.to_string(),
        traced_rust_source: None,
        entry_fn: "unreachable_ub".to_string(),
        rust_arg_exprs: vec!["0u32".to_string()],
        lean_args: vec![TraceVal::u32(0)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "cat6_neg".to_string(),
            select_fn: "unreachable_ub".to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 128,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: ExpectedCaseClass::UndefinedBehavior,
        expected_ub: Some(
            ExpectedUbSpec::new(
                UbFaultClass::UnreachableOrNoUnwind,
                "entering unreachable code",
                None,
            )
            .with_lean_refusal_marker(
                "unsupported terminator: Trusted.MirSemantics.FaultKind.unsupported",
            )
            .with_mir_eval_marker("executed Unreachable terminator"),
        ),
        expected_conservative: None,
        disclosed_gap: None,
    });
    cases.push(TraceTestCase {
        id: "cat6_mir_unreachable_ub".to_string(),
        category: CaseCategory::NegativeUbAndOverApprox,
        pure_rust_source: CAT6_NEG_SRC.to_string(),
        traced_rust_source: None,
        entry_fn: "unreachable_ub".to_string(),
        rust_arg_exprs: vec!["0u32".to_string()],
        lean_args: vec![TraceVal::u32(0)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::SyntheticMirAst {
            program_lean_expr: lean_prog_unreachable_ub(),
            external_callees: Vec::new(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 128,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: ExpectedCaseClass::UndefinedBehavior,
        expected_ub: Some(ExpectedUbSpec::new(
            UbFaultClass::UnreachableOrNoUnwind,
            "entering unreachable code",
            Some("entering unreachable code"),
        )),
        expected_conservative: None,
        disclosed_gap: None,
    });
    cases.push(TraceTestCase {
        id: "cat6_shift_overflow_ub".to_string(),
        category: CaseCategory::NegativeUbAndOverApprox,
        pure_rust_source: CAT6_NEG_SRC.to_string(),
        traced_rust_source: None,
        entry_fn: "shift_overflow_ub".to_string(),
        rust_arg_exprs: vec!["1u32".to_string(), "32u32".to_string()],
        lean_args: vec![TraceVal::u32(1), TraceVal::u32(32)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::SyntheticMirAst {
            program_lean_expr: lean_prog_shl_unchecked_ub(),
            external_callees: Vec::new(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 128,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: ExpectedCaseClass::UndefinedBehavior,
        expected_ub: Some(ExpectedUbSpec::new(
            UbFaultClass::UncheckedShiftOverflow,
            "unchecked_shl",
            Some("unchecked shift overflow"),
        )),
        expected_conservative: None,
        disclosed_gap: None,
    });
    cases.push(TraceTestCase {
        id: "cat6_div_by_zero_probe".to_string(),
        category: CaseCategory::NegativeUbAndOverApprox,
        pure_rust_source: CAT6_NEG_SRC.to_string(),
        traced_rust_source: None,
        entry_fn: "div_by_zero_probe".to_string(),
        rust_arg_exprs: vec!["9u32".to_string(), "0u32".to_string()],
        lean_args: vec![TraceVal::u32(9), TraceVal::u32(0)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "cat6_neg".to_string(),
            select_fn: "div_by_zero_probe".to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 128,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: ExpectedCaseClass::Unwind,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    });
    cases.push(TraceTestCase {
        id: "cat6_oob_index_probe".to_string(),
        category: CaseCategory::NegativeUbAndOverApprox,
        pure_rust_source: CAT6_NEG_SRC.to_string(),
        traced_rust_source: None,
        entry_fn: "oob_index_probe".to_string(),
        rust_arg_exprs: vec!["9usize".to_string()],
        lean_args: vec![TraceVal::usize_val(9)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "cat6_neg".to_string(),
            select_fn: "oob_index_probe".to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 128,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: ExpectedCaseClass::ConservativeOverApprox,
        expected_ub: None,
        expected_conservative: Some(ExpectedConservativeSpec::new(
            ConservativeRefKind::Unwound,
            "unsupported place projection `Index(",
        )),
        disclosed_gap: None,
    });
    cases.push(TraceTestCase {
        id: "cat6_caller_raw_ptr_aliasing_gap".to_string(),
        category: CaseCategory::NegativeUbAndOverApprox,
        pure_rust_source: CAT6_NEG_SRC.to_string(),
        traced_rust_source: None,
        entry_fn: "caller_raw_ptr_aliasing_gap".to_string(),
        rust_arg_exprs: vec!["7u32".to_string()],
        lean_args: vec![TraceVal::u32(7)],
        ret_shape: ReturnShape::OpaquePtr,
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "cat6_neg".to_string(),
            select_fn: "caller_raw_ptr_aliasing_gap".to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 128,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: ExpectedCaseClass::DisclosedGap,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: Some(DisclosedGapSpec::new(
            DisclosedGapKind::CallerRawPtrAliasing,
            "does not model Rust's pointer aliasing rules",
        )),
    });
}
