// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Categories 1-3: single-body scalar, struct and enum, and control-flow
//! cases.

use super::*;

pub(super) fn push_scalar_cases(cases: &mut Vec<TraceTestCase>) {
    // -----------------------------------------------------------------------
    // Category 1: Multi-arg scalar & bitwise (5 cases — real captured MIR)
    // -----------------------------------------------------------------------
    cases.push(captured_u32_case(
        "cat1_clamp_u32_range",
        CaseCategory::ScalarBitwise,
        "cat1_scalar",
        CAT1_SCALAR_SRC,
        None,
        "clamp_u32_range",
        &[42, 10, 30],
        SpineCompareMode::ObsErasedCallsOnly,
    ));
    cases.push(captured_u32_case(
        "cat1_rotate_xor_mix",
        CaseCategory::ScalarBitwise,
        "cat1_scalar",
        CAT1_SCALAR_SRC,
        None,
        "rotate_xor_mix",
        &[0x1234_5678, 0x9ABC_DEF0, 3],
        SpineCompareMode::ObsErasedCallsOnly,
    ));
    cases.push(captured_u32_case(
        "cat1_checked_affine_step",
        CaseCategory::ScalarBitwise,
        "cat1_scalar",
        CAT1_SCALAR_SRC,
        None,
        "checked_affine_step",
        &[100, 7, 55],
        SpineCompareMode::ObsErasedCallsOnly,
    ));
    cases.push(TraceTestCase {
        id: "cat1_signed_abs_diff".to_string(),
        category: CaseCategory::ScalarBitwise,
        pure_rust_source: CAT1_SCALAR_SRC.to_string(),
        traced_rust_source: None,
        entry_fn: "signed_abs_diff".to_string(),
        rust_arg_exprs: vec!["-15i32".to_string(), "27i32".to_string()],
        lean_args: vec![TraceVal::i32(-15), TraceVal::i32(27)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "cat1_scalar".to_string(),
            select_fn: "signed_abs_diff".to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 256,
        spine_mode: SpineCompareMode::ObsErasedCallsOnly,
        expected_class: ExpectedCaseClass::Agree,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    });
    cases.push(captured_u32_case(
        "cat1_bitfield_extract",
        CaseCategory::ScalarBitwise,
        "cat1_scalar",
        CAT1_SCALAR_SRC,
        None,
        "bitfield_extract",
        &[0xABCD_1234, 4, 0x0FFF],
        SpineCompareMode::ObsErasedCallsOnly,
    ));
}

pub(super) fn push_struct_and_enum_cases(cases: &mut Vec<TraceTestCase>) {
    // -----------------------------------------------------------------------
    // Category 2: Padded #[repr(C)] structs & fieldless enums (4 cases)
    // -----------------------------------------------------------------------
    cases.push(TraceTestCase {
        id: "cat2_c_like_enum_dispatch".to_string(),
        category: CaseCategory::PaddedAggregatesAndEnums,
        pure_rust_source: CAT2_ENUM_SRC.to_string(),
        traced_rust_source: Some(CAT2_ENUM_TRACED_SRC.to_string()),
        entry_fn: "c_like_enum_dispatch".to_string(),
        rust_arg_exprs: vec![
            "subject::DispatchMode::Xor".to_string(),
            "0xF0F0u32".to_string(),
            "0x0FF0u32".to_string(),
        ],
        lean_args: vec![
            TraceVal::Enum {
                type_name: "DispatchMode".to_string(),
                variant_name: "Xor".to_string(),
                variant_index: 2,
                discriminant: 2,
                tag_bytes: Some(1),
            },
            TraceVal::u32(0xF0F0),
            TraceVal::u32(0x0FF0),
        ],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "cat2_enum".to_string(),
            select_fn: "c_like_enum_dispatch".to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 256,
        spine_mode: SpineCompareMode::ObsErasedCallsOnly,
        expected_class: ExpectedCaseClass::Agree,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    });
    cases.push(TraceTestCase {
        id: "cat2_repr_c_padded_header".to_string(),
        category: CaseCategory::PaddedAggregatesAndEnums,
        pure_rust_source: CAT2_PADDED_PURE_SRC.to_string(),
        traced_rust_source: Some(CAT2_PADDED_TRACED_SRC.to_string()),
        entry_fn: "repr_c_padded_header".to_string(),
        rust_arg_exprs: vec!["1u8".to_string(), "100u32".to_string(), "23u32".to_string()],
        lean_args: vec![TraceVal::u8(1), TraceVal::u32(100), TraceVal::u32(23)],
        ret_shape: ReturnShape::PaddedStruct { type_name: "PaddedHeader".to_string() },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "cat2_padded".to_string(),
            select_fn: "repr_c_padded_header".to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 256,
        spine_mode: SpineCompareMode::ObsErasedCallsOnly,
        expected_class: ExpectedCaseClass::ConservativeOverApprox,
        expected_ub: None,
        expected_conservative: Some(ExpectedConservativeSpec::new(
            ConservativeRefKind::Returned,
            "unsupported type: PaddedHeader",
        )),
        disclosed_gap: None,
    });
    cases.push(TraceTestCase {
        id: "cat2_nested_padded_pair_sum".to_string(),
        category: CaseCategory::PaddedAggregatesAndEnums,
        pure_rust_source: CAT2_PADDED_PURE_SRC.to_string(),
        traced_rust_source: Some(CAT2_PADDED_TRACED_SRC.to_string()),
        entry_fn: "nested_padded_pair_sum".to_string(),
        rust_arg_exprs: vec![
            "1u8".to_string(),
            "7u32".to_string(),
            "13u32".to_string(),
            "3u32".to_string(),
        ],
        lean_args: vec![TraceVal::u8(1), TraceVal::u32(7), TraceVal::u32(13), TraceVal::u32(3)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "cat2_padded".to_string(),
            select_fn: "nested_padded_pair_sum".to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 256,
        spine_mode: SpineCompareMode::ObsErasedCallsOnly,
        expected_class: ExpectedCaseClass::ConservativeOverApprox,
        expected_ub: None,
        expected_conservative: Some(ExpectedConservativeSpec::new(
            ConservativeRefKind::Returned,
            "unsupported type: NestedPair",
        )),
        disclosed_gap: None,
    });
    cases.push(TraceTestCase {
        id: "cat2_option_u32_map_or".to_string(),
        category: CaseCategory::PaddedAggregatesAndEnums,
        pure_rust_source: CAT2_PADDED_PURE_SRC.to_string(),
        traced_rust_source: Some(CAT2_PADDED_TRACED_SRC.to_string()),
        entry_fn: "option_u32_map_or".to_string(),
        rust_arg_exprs: vec![
            "true".to_string(),
            "40u32".to_string(),
            "99u32".to_string(),
            "2u32".to_string(),
        ],
        lean_args: vec![
            TraceVal::bool_val(true),
            TraceVal::u32(40),
            TraceVal::u32(99),
            TraceVal::u32(2),
        ],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "cat2_padded".to_string(),
            select_fn: "option_u32_map_or".to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 256,
        spine_mode: SpineCompareMode::ObsErasedCallsOnly,
        expected_class: ExpectedCaseClass::ConservativeOverApprox,
        expected_ub: None,
        expected_conservative: Some(ExpectedConservativeSpec::new(
            ConservativeRefKind::Returned,
            "unsupported type: MaybeU32",
        )),
        disclosed_gap: None,
    });
}

pub(super) fn push_control_flow_cases(cases: &mut Vec<TraceTestCase>) {
    // -----------------------------------------------------------------------
    // Category 3: Multi-block branching & loop CFGs (5 cases — real captured
    // MIR cross-checked under `SpineCompareMode::FullBranchesAndCalls`)
    // -----------------------------------------------------------------------
    cases.push(captured_u32_case(
        "cat3_match_four_way_tag",
        CaseCategory::BranchLoopCfg,
        "cat3_cfg",
        CAT3_CFG_SRC,
        Some(CAT3_CFG_TRACED_SRC),
        "match_four_way_tag",
        &[2, 9, 25],
        SpineCompareMode::FullBranchesAndCalls,
    ));
    cases.push(captured_u32_case(
        "cat3_short_circuit_guard_chain",
        CaseCategory::BranchLoopCfg,
        "cat3_cfg",
        CAT3_CFG_SRC,
        Some(CAT3_CFG_TRACED_SRC),
        "short_circuit_guard_chain",
        &[3, 7, 15],
        SpineCompareMode::FullBranchesAndCalls,
    ));
    cases.push(captured_u32_case(
        "cat3_while_loop_accumulate",
        CaseCategory::BranchLoopCfg,
        "cat3_cfg",
        CAT3_CFG_SRC,
        Some(CAT3_CFG_TRACED_SRC),
        "while_loop_accumulate",
        &[5, 4],
        SpineCompareMode::FullBranchesAndCalls,
    ));
    cases.push(TraceTestCase {
        id: "cat3_early_return_search_4".to_string(),
        category: CaseCategory::BranchLoopCfg,
        pure_rust_source: CAT3_CFG_SRC.to_string(),
        traced_rust_source: Some(CAT3_CFG_TRACED_SRC.to_string()),
        entry_fn: "early_return_search_4".to_string(),
        rust_arg_exprs: vec![
            "11u32".to_string(),
            "22u32".to_string(),
            "33u32".to_string(),
            "44u32".to_string(),
            "33u32".to_string(),
        ],
        lean_args: vec![
            TraceVal::u32(11),
            TraceVal::u32(22),
            TraceVal::u32(33),
            TraceVal::u32(44),
            TraceVal::u32(33),
        ],
        ret_shape: ReturnShape::Scalar { kind: IntKind::I32 },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "cat3_cfg".to_string(),
            select_fn: "early_return_search_4".to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 256,
        spine_mode: SpineCompareMode::FullBranchesAndCalls,
        expected_class: ExpectedCaseClass::Agree,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    });
    cases.push(captured_u32_case(
        "cat3_nested_if_else_matrix",
        CaseCategory::BranchLoopCfg,
        "cat3_cfg",
        CAT3_CFG_SRC,
        Some(CAT3_CFG_TRACED_SRC),
        "nested_if_else_matrix",
        &[3, 1, 100],
        SpineCompareMode::FullBranchesAndCalls,
    ));
}
