// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Deadline clamping and coupled parameter fixpoint shrinker unit tests.

use super::*;
use crate::r#gen::{GenArithOp, GenCategory, GenParam, GenType};

pub(super) fn shrink_program_with_deadline_clamps_slow_oracle_and_halts_on_budget() {
    let prog = GenProgram {
        case_id: "deadline_probe".to_owned(),
        fn_name: "deadline_probe".to_owned(),
        master_seed: 19,
        case_index: 0,
        category: GenCategory::BoundaryEdgeCase,
        is_unsafe: false,
        params: vec![GenParam {
            ty: GenType::Int(IntKind::U32),
            value: MirValue::Int { int_kind: IntKind::U32, bits: 100 },
        }],
        locals: vec![],
        body: vec![],
        ret_ty: GenType::Int(IntKind::U32),
        ret_expr: GenExpr::Param(0),
        fuel: 100,
    };

    let started = Instant::now();
    let mut calls = 0usize;
    let (_min, trace) = shrink_program_with_deadline(
        &prog,
        &ShrinkConfig { max_steps: 256, max_duration_secs: 1 },
        |cand, deadline| {
            calls += 1;
            if cand.ret_expr == GenExpr::Param(0)
                && matches!(
                    cand.params.first().map(|a| &a.value),
                    Some(MirValue::Int { bits: 100, .. })
                )
            {
                return ShrinkOutcome::Preserved;
            }
            // Simulate a stalled child leg whose supervisor clamps its
            // timeout to `deadline`.
            let rem = deadline.saturating_duration_since(Instant::now());
            std::thread::sleep(rem);
            ShrinkOutcome::Inconclusive
        },
    );
    assert!(
        started.elapsed() < Duration::from_secs(3),
        "shrinker failed to stop promptly at 1s deadline: {:?}",
        started.elapsed()
    );
    assert_eq!(calls, 2, "must halt immediately after the stalled candidate hits deadline");
    assert!(!trace.converged_1_minimal);
}

pub(super) fn shrink_param_values_reaches_fixpoint_across_interacting_parameters() {
    let prog = GenProgram {
        case_id: "coupled_params".to_owned(),
        fn_name: "coupled_params".to_owned(),
        master_seed: 23,
        case_index: 0,
        category: GenCategory::BoundaryEdgeCase,
        is_unsafe: false,
        params: vec![
            GenParam {
                ty: GenType::Int(IntKind::U32),
                value: MirValue::Int { int_kind: IntKind::U32, bits: 8 },
            },
            GenParam {
                ty: GenType::Int(IntKind::U32),
                value: MirValue::Int { int_kind: IntKind::U32, bits: 8 },
            },
        ],
        locals: vec![],
        body: vec![],
        ret_ty: GenType::Int(IntKind::U32),
        ret_expr: GenExpr::BinArith {
            op: GenArithOp::Add,
            ty: IntKind::U32,
            lhs: Box::new(GenExpr::Param(0)),
            rhs: Box::new(GenExpr::Param(1)),
        },
        fuel: 100,
    };

    // Alternating staircase: reducing `p1` unlocks reducing `p0`, which in
    // turn unlocks reducing `p1` down to `(0, 0)`.
    let allowed = [(8u128, 8u128), (8, 4), (4, 4), (4, 2), (2, 2), (2, 1), (1, 1), (1, 0), (0, 0)];
    let (min, trace) =
        shrink_program(&prog, &ShrinkConfig { max_steps: 256, max_duration_secs: 10 }, |cand| {
            let p0 = match cand.params.first().map(|p| &p.value) {
                Some(MirValue::Int { bits, .. }) => *bits,
                _ => return false,
            };
            let p1 = match cand.params.get(1).map(|p| &p.value) {
                Some(MirValue::Int { bits, .. }) => *bits,
                _ => return false,
            };
            matches!(
                &cand.ret_expr,
                GenExpr::BinArith { lhs, rhs, .. }
                    if matches!(lhs.as_ref(), GenExpr::Param(0))
                        && matches!(rhs.as_ref(), GenExpr::Param(1))
            ) && allowed.contains(&(p0, p1))
        });
    assert!(trace.converged_1_minimal);
    assert_eq!(min.params[0].value, MirValue::Int { int_kind: IntKind::U32, bits: 0 });
    assert_eq!(min.params[1].value, MirValue::Int { int_kind: IntKind::U32, bits: 0 });
}
