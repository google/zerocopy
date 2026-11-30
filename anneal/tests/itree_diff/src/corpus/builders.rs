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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn captured_u32_case_populates_fields_and_optional_traced_src() {
        let plain = captured_u32_case(
            "c1",
            CaseCategory::ScalarBitwise,
            "krate",
            "pure()",
            None,
            "entry",
            &[7, 42],
            SpineCompareMode::FullBranchesAndCalls,
        );
        assert_eq!(plain.id, "c1");
        assert!(matches!(plain.category, CaseCategory::ScalarBitwise));
        assert_eq!(plain.pure_rust_source, "pure()");
        assert_eq!(plain.traced_rust_source, None);
        assert_eq!(plain.entry_fn, "entry");
        assert_eq!(plain.rust_arg_exprs, vec!["7u32", "42u32"]);
        assert_eq!(plain.lean_args, vec![TraceVal::u32(7), TraceVal::u32(42)]);
        assert_eq!(plain.ret_shape, ReturnShape::Scalar { kind: IntKind::U32 });
        assert!(matches!(
            &plain.lean_program_spec,
            LeanProgramSpec::CapturedRust { crate_name, select_fn }
                if crate_name == "krate" && select_fn == "entry"
        ));
        assert!(plain.metamorphic_inlined_twin.is_none());
        assert_eq!((plain.fuel, plain.spine_mode), (512, SpineCompareMode::FullBranchesAndCalls));
        assert!(matches!(plain.expected_class, ExpectedCaseClass::Agree));

        let traced = captured_u32_case(
            "c2",
            CaseCategory::BranchLoopCfg,
            "krate",
            "pure()",
            Some("traced()"),
            "entry",
            &[],
            SpineCompareMode::ObsErasedCallsOnly,
        );
        assert_eq!(traced.traced_rust_source.as_deref(), Some("traced()"));
    }

    #[test]
    fn metamorphic_case_populates_multi_call_spec_and_inlined_twin() {
        let c = metamorphic_case(
            "m1",
            "outer",
            "outer_inlined",
            &[3, 9],
            vec!["leaf".to_string()],
            "body".to_string(),
        );
        assert_eq!(c.id, "m1");
        assert!(matches!(c.category, CaseCategory::MetamorphicInliningDuality));
        assert_eq!(c.pure_rust_source, CAT5_HELPERS_PURE_SRC);
        assert_eq!(c.traced_rust_source.as_deref(), Some(CAT5_TRACED_SRC));
        assert_eq!(c.entry_fn, "outer");
        assert_eq!(c.rust_arg_exprs, vec!["3u32", "9u32"]);
        assert_eq!(c.lean_args, vec![TraceVal::u32(3), TraceVal::u32(9)]);
        assert!(matches!(
            &c.lean_program_spec,
            LeanProgramSpec::MultiCallWithCapturedCallees {
                crate_name,
                captured_callees,
                caller_identity,
                caller_lean_body,
                external_callees,
            } if crate_name == "cat5_helpers"
                && captured_callees == &["leaf"]
                && caller_identity == "outer"
                && caller_lean_body == "body"
                && external_callees.is_empty()
        ));
        let twin = c.metamorphic_inlined_twin.as_ref().expect("twin");
        assert_eq!(
            (&*twin.crate_name, &*twin.pure_rust_source, &*twin.entry_fn),
            ("cat5_inlined", CAT5_INLINED_TWINS_SRC, "outer_inlined")
        );
        assert_eq!((c.fuel, c.spine_mode), (512, SpineCompareMode::ObsErasedCallsOnly));
    }
}
