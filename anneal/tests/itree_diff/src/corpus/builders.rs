// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Case builders and hand-written Lean `Trusted.MirAst.Body` programs that
//! `curated_corpus` assembles into trace test cases.

#[path = "builders/metamorphic_and_ub_programs.rs"]
mod metamorphic_and_ub_programs;
#[path = "builders/multi_call_bodies.rs"]
mod multi_call_bodies;

pub(super) use self::{
    metamorphic_and_ub_programs::{
        lean_body_conditional_helper_dispatch, lean_body_diamond_helper_dag,
        lean_body_pipeline_two_helpers, lean_body_recursive_depth_2_unroll,
        lean_body_stateful_counter_pair, lean_prog_shl_unchecked_ub, lean_prog_unreachable_ub,
    },
    multi_call_bodies::{
        lean_body_call_bool_oracle_select, lean_body_call_in_bounded_loop_3x,
        lean_body_call_in_branch_arms, lean_body_call_once_and_postprocess,
        lean_body_call_twice_sequential, lean_prog_unwind_cleanup,
    },
};
use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn captured_u32_case(
    id: &str,
    category: CaseCategory,
    crate_name: &str,
    src: &str,
    traced_src: Option<&str>,
    fn_name: &str,
    args: &[u32],
    spine_mode: SpineCompareMode,
) -> TraceTestCase {
    TraceTestCase {
        id: id.to_string(),
        category,
        pure_rust_source: src.to_string(),
        traced_rust_source: traced_src.map(ToString::to_string),
        entry_fn: fn_name.to_string(),
        rust_arg_exprs: args.iter().map(|v| format!("{v}u32")).collect(),
        lean_args: args.iter().copied().map(TraceVal::u32).collect(),
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: crate_name.to_string(),
            select_fn: fn_name.to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 512,
        spine_mode,
        expected_class: ExpectedCaseClass::Agree,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    }
}

pub(super) fn metamorphic_case(
    id: &str,
    entry_fn: &str,
    inlined_fn: &str,
    args: &[u32],
    captured_callees: Vec<String>,
    caller_lean_body: String,
) -> TraceTestCase {
    TraceTestCase {
        id: id.to_string(),
        category: CaseCategory::MetamorphicInliningDuality,
        pure_rust_source: CAT5_HELPERS_PURE_SRC.to_string(),
        traced_rust_source: Some(CAT5_TRACED_SRC.to_string()),
        entry_fn: entry_fn.to_string(),
        rust_arg_exprs: args.iter().map(|v| format!("{v}u32")).collect(),
        lean_args: args.iter().copied().map(TraceVal::u32).collect(),
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::MultiCallWithCapturedCallees {
            crate_name: "cat5_helpers".to_string(),
            captured_callees,
            caller_identity: entry_fn.to_string(),
            caller_lean_body,
            external_callees: Vec::new(),
        },
        metamorphic_inlined_twin: Some(MetamorphicTwin {
            crate_name: "cat5_inlined".to_string(),
            pure_rust_source: CAT5_INLINED_TWINS_SRC.to_string(),
            entry_fn: inlined_fn.to_string(),
        }),
        env_schedule: EnvSchedule::default(),
        fuel: 512,
        spine_mode: SpineCompareMode::ObsErasedCallsOnly,
        expected_class: ExpectedCaseClass::Agree,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    }
}
