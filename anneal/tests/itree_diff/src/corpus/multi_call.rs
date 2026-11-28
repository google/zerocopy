// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Categories 4 and 5: multi-call chains and metamorphic inlining pairs.

use super::*;

pub(super) fn push_call_chain_cases(cases: &mut Vec<TraceTestCase>) {
    // -----------------------------------------------------------------------
    // Category 4: Multi-step & multi-call chains (8 cases — captured leaf
    // callees + scheduled ReturnBytes, Unwind cleanup, real Abort, & invalid
    // ReturnBytes UB)
    // -----------------------------------------------------------------------
    cases.push(TraceTestCase {
        id: "cat4_call_once_and_postprocess".to_string(),
        category: CaseCategory::MultiCallChain,
        pure_rust_source: CAT4_HELPERS_PURE_SRC.to_string(),
        traced_rust_source: Some(CAT4_MULTICALL_TRACED_SRC.to_string()),
        entry_fn: "call_once_and_postprocess".to_string(),
        rust_arg_exprs: vec!["10u32".to_string(), "5u32".to_string()],
        lean_args: vec![TraceVal::u32(10), TraceVal::u32(5)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::MultiCallWithCapturedCallees {
            crate_name: "cat4_helpers".to_string(),
            captured_callees: vec!["ext_transform_u32".to_string()],
            caller_identity: "call_once_and_postprocess".to_string(),
            caller_lean_body: lean_body_call_once_and_postprocess(),
            external_callees: Vec::new(),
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
    cases.push(TraceTestCase {
        id: "cat4_call_twice_sequential".to_string(),
        category: CaseCategory::MultiCallChain,
        pure_rust_source: CAT4_HELPERS_PURE_SRC.to_string(),
        traced_rust_source: Some(CAT4_MULTICALL_TRACED_SRC.to_string()),
        entry_fn: "call_twice_sequential".to_string(),
        rust_arg_exprs: vec!["4u32".to_string(), "6u32".to_string()],
        lean_args: vec![TraceVal::u32(4), TraceVal::u32(6)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::MultiCallWithCapturedCallees {
            crate_name: "cat4_helpers".to_string(),
            captured_callees: vec!["ext_transform_u32".to_string()],
            caller_identity: "call_twice_sequential".to_string(),
            caller_lean_body: lean_body_call_twice_sequential(),
            external_callees: Vec::new(),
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
        id: "cat4_call_in_branch_arms".to_string(),
        category: CaseCategory::MultiCallChain,
        pure_rust_source: CAT4_HELPERS_PURE_SRC.to_string(),
        traced_rust_source: Some(CAT4_MULTICALL_TRACED_SRC.to_string()),
        entry_fn: "call_in_branch_arms".to_string(),
        rust_arg_exprs: vec!["3u32".to_string(), "11u32".to_string(), "7u32".to_string()],
        lean_args: vec![TraceVal::u32(3), TraceVal::u32(11), TraceVal::u32(7)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::MultiCallWithCapturedCallees {
            crate_name: "cat4_helpers".to_string(),
            captured_callees: vec!["ext_transform_u32".to_string(), "ext_combine_u32".to_string()],
            caller_identity: "call_in_branch_arms".to_string(),
            caller_lean_body: lean_body_call_in_branch_arms(),
            external_callees: Vec::new(),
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
        id: "cat4_call_in_bounded_loop_3x".to_string(),
        category: CaseCategory::MultiCallChain,
        pure_rust_source: CAT4_HELPERS_PURE_SRC.to_string(),
        traced_rust_source: Some(CAT4_MULTICALL_TRACED_SRC.to_string()),
        entry_fn: "call_in_bounded_loop_3x".to_string(),
        rust_arg_exprs: vec!["2u32".to_string()],
        lean_args: vec![TraceVal::u32(2)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::MultiCallWithCapturedCallees {
            crate_name: "cat4_helpers".to_string(),
            captured_callees: vec!["ext_transform_u32".to_string()],
            caller_identity: "call_in_bounded_loop_3x".to_string(),
            caller_lean_body: lean_body_call_in_bounded_loop_3x(),
            external_callees: Vec::new(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 512,
        spine_mode: SpineCompareMode::ObsErasedCallsOnly,
        expected_class: ExpectedCaseClass::Agree,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    });
    {
        let mut unwind_sched = EnvSchedule::default();
        unwind_sched.push_callee(
            "ext_may_panic_u32",
            EnvAction::Unwind { message: "simulated external callee panic".to_string() },
        );
        cases.push(TraceTestCase {
            id: "cat4_callee_panic_unwind_cleanup".to_string(),
            category: CaseCategory::MultiCallChain,
            pure_rust_source: CAT4_HELPERS_PURE_SRC.to_string(),
            traced_rust_source: Some(CAT4_MULTICALL_TRACED_SRC.to_string()),
            entry_fn: "callee_panic_unwind_cleanup".to_string(),
            rust_arg_exprs: vec!["0xDEADu32".to_string(), "17u32".to_string()],
            lean_args: vec![TraceVal::u32(0xDEAD), TraceVal::u32(17)],
            ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
            lean_program_spec: LeanProgramSpec::SyntheticMirAst {
                program_lean_expr: lean_prog_unwind_cleanup(),
                external_callees: vec!["ext_may_panic_u32".to_string()],
            },
            metamorphic_inlined_twin: None,
            env_schedule: unwind_sched,
            fuel: 256,
            spine_mode: SpineCompareMode::FullBranchesAndCalls,
            expected_class: ExpectedCaseClass::Unwind,
            expected_ub: None,
            expected_conservative: None,
            disclosed_gap: None,
        });
    }
    {
        let mut ret_sched = EnvSchedule::default();
        ret_sched.push_callee(
            "ext_transform_u32",
            EnvAction::ReturnBytes(777u32.to_le_bytes().to_vec()),
        );
        cases.push(TraceTestCase {
            id: "cat4_scheduled_return_bytes_override".to_string(),
            category: CaseCategory::MultiCallChain,
            pure_rust_source: CAT4_HELPERS_PURE_SRC.to_string(),
            traced_rust_source: Some(CAT4_MULTICALL_TRACED_SRC.to_string()),
            entry_fn: "call_twice_sequential".to_string(),
            rust_arg_exprs: vec!["4u32".to_string(), "6u32".to_string()],
            lean_args: vec![TraceVal::u32(4), TraceVal::u32(6)],
            ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
            lean_program_spec: LeanProgramSpec::MultiCallWithCapturedCallees {
                crate_name: "cat4_helpers".to_string(),
                captured_callees: vec!["ext_transform_u32".to_string()],
                caller_identity: "call_twice_sequential".to_string(),
                caller_lean_body: lean_body_call_twice_sequential(),
                external_callees: vec!["ext_transform_u32".to_string()],
            },
            metamorphic_inlined_twin: None,
            env_schedule: ret_sched,
            fuel: 256,
            spine_mode: SpineCompareMode::FullBranchesAndCalls,
            expected_class: ExpectedCaseClass::Agree,
            expected_ub: None,
            expected_conservative: None,
            disclosed_gap: None,
        });
    }
    {
        let mut abort_sched = EnvSchedule::default();
        abort_sched.push_callee(
            "ext_may_panic_u32",
            EnvAction::Abort { reason: "halt_boundary".to_string() },
        );
        cases.push(TraceTestCase {
            id: "cat4_scheduled_abort_no_drop".to_string(),
            category: CaseCategory::MultiCallChain,
            pure_rust_source: CAT4_HELPERS_PURE_SRC.to_string(),
            traced_rust_source: Some(CAT4_MULTICALL_TRACED_SRC.to_string()),
            entry_fn: "callee_abort_skips_drops".to_string(),
            rust_arg_exprs: vec!["1u32".to_string(), "17u32".to_string()],
            lean_args: vec![TraceVal::u32(1), TraceVal::u32(17)],
            ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
            lean_program_spec: LeanProgramSpec::SyntheticMirAst {
                program_lean_expr: lean_prog_unwind_cleanup(),
                external_callees: vec!["ext_may_panic_u32".to_string()],
            },
            metamorphic_inlined_twin: None,
            env_schedule: abort_sched,
            fuel: 256,
            spine_mode: SpineCompareMode::ObsErasedCallsOnly,
            expected_class: ExpectedCaseClass::Abort,
            expected_ub: None,
            expected_conservative: None,
            disclosed_gap: None,
        });
    }
    {
        let mut bad_bool_sched = EnvSchedule::default();
        bad_bool_sched.push_callee("ext_oracle_bool", EnvAction::ReturnBytes(vec![2u8]));
        cases.push(TraceTestCase {
            id: "cat4_scheduled_invalid_bool_return_ub".to_string(),
            category: CaseCategory::MultiCallChain,
            pure_rust_source: CAT4_HELPERS_PURE_SRC.to_string(),
            traced_rust_source: Some(CAT4_MULTICALL_TRACED_SRC.to_string()),
            entry_fn: "call_bool_oracle_select".to_string(),
            rust_arg_exprs: vec!["5u32".to_string(), "100u32".to_string(), "200u32".to_string()],
            lean_args: vec![TraceVal::u32(5), TraceVal::u32(100), TraceVal::u32(200)],
            ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
            lean_program_spec: LeanProgramSpec::MultiCallWithCapturedCallees {
                crate_name: "cat4_helpers".to_string(),
                captured_callees: vec!["ext_oracle_bool".to_string()],
                caller_identity: "call_bool_oracle_select".to_string(),
                caller_lean_body: lean_body_call_bool_oracle_select(),
                external_callees: vec!["ext_oracle_bool".to_string()],
            },
            metamorphic_inlined_twin: None,
            env_schedule: bad_bool_sched,
            fuel: 256,
            spine_mode: SpineCompareMode::OutcomeOnly,
            expected_class: ExpectedCaseClass::UndefinedBehavior,
            expected_ub: Some(
                ExpectedUbSpec::new(
                    UbFaultClass::ScheduledReturnDecode,
                    "callee `ext_oracle_bool` scheduled ReturnBytes invalid",
                    Some("invalid scheduled ReturnBytes for ext_oracle_bool"),
                )
                .with_lean_refusal_marker(
                    "external callee unsupported in StrictVerbatim: ext_oracle_bool",
                ),
            ),
            expected_conservative: None,
            disclosed_gap: None,
        });
    }
}

pub(super) fn push_inlining_cases(cases: &mut Vec<TraceTestCase>) {
    // -----------------------------------------------------------------------
    // Category 5: Metamorphic Inlining Duality Pairs (5 cases)
    // -----------------------------------------------------------------------
    cases.push(metamorphic_case(
        "cat5_pipeline_two_helpers",
        "pipeline_two_helpers",
        "pipeline_two_helpers_inlined",
        &[19, 77],
        vec!["helper_add_const".to_string(), "helper_xor_fold".to_string()],
        lean_body_pipeline_two_helpers(),
    ));
    cases.push(metamorphic_case(
        "cat5_diamond_helper_dag",
        "diamond_helper_dag",
        "diamond_helper_dag_inlined",
        &[23],
        vec!["helper_add_const".to_string(), "helper_xor_fold".to_string()],
        lean_body_diamond_helper_dag(),
    ));
    cases.push(metamorphic_case(
        "cat5_conditional_helper_dispatch",
        "conditional_helper_dispatch",
        "conditional_helper_dispatch_inlined",
        &[1, 35, 19],
        vec!["helper_add_const".to_string(), "helper_xor_fold".to_string()],
        lean_body_conditional_helper_dispatch(),
    ));
    cases.push(metamorphic_case(
        "cat5_stateful_counter_pair",
        "stateful_counter_pair",
        "stateful_counter_pair_inlined",
        &[8, 3],
        vec!["helper_step_counter".to_string()],
        lean_body_stateful_counter_pair(),
    ));
    cases.push(metamorphic_case(
        "cat5_recursive_depth_2_unroll",
        "recursive_depth_2_unroll",
        "recursive_depth_2_unroll_inlined",
        &[3, 10],
        vec!["helper_depth_step".to_string()],
        lean_body_recursive_depth_2_unroll(),
    ));
}
