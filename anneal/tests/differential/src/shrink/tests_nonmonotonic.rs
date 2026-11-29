// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Non-convergence, non-monotonic integer narrowing, and inconclusive cache
//! shrinker unit tests.

use super::*;
use crate::r#gen::{GenCategory, GenParam, GenType};

pub(super) fn shrinker_returns_non_converged_when_initial_predicate_is_false(prog: GenProgram) {
    let (out, trace) = shrink_program(&prog, &ShrinkConfig::default(), |_| false);
    assert!(!trace.converged_1_minimal);
    assert_eq!(out, prog);
    assert_eq!(trace.oracle_runs, 1);
}

pub(super) fn nonmonotonic_int_narrowing_reaches_u64_high_bit_threshold_under_80_steps_and_tracks_inconclusive()
 {
    let threshold = 1u64 << 63;
    let prog = GenProgram {
        case_id: "u64_narrow".to_owned(),
        fn_name: "u64_narrow".to_owned(),
        master_seed: 7,
        case_index: 0,
        category: GenCategory::BoundaryEdgeCase,
        is_unsafe: false,
        params: vec![GenParam {
            ty: GenType::Int(IntKind::U64),
            value: MirValue::Int {
                int_kind: IntKind::U64,
                bits: u128::from(0xFFFF_FFFF_FFFF_FFF0u64),
            },
        }],
        locals: vec![],
        body: vec![],
        ret_ty: GenType::Int(IntKind::I64),
        ret_expr: GenExpr::Cast {
            expr: Box::new(GenExpr::Param(0)),
            src_ty: GenType::Int(IntKind::U64),
            dst_ty: GenType::Int(IntKind::I64),
        },
        fuel: 100,
    };

    let (min_prog, trace) = shrink_program(&prog, &ShrinkConfig::default(), |p| {
        p.params.first().is_some_and(|a| {
            matches!(
                a.value,
                MirValue::Int { int_kind: IntKind::U64, bits } if bits >= u128::from(threshold)
            )
        })
    });
    assert!(trace.converged_1_minimal, "expected convergence: {trace:#?}");
    assert_eq!(
        min_prog.params[0].value,
        MirValue::Int { int_kind: IntKind::U64, bits: u128::from(threshold) }
    );
    assert!(
        trace.steps_evaluated < 80,
        "expected non-monotonic narrowing in < 80 steps, got {}",
        trace.steps_evaluated
    );

    // Verify `ShrinkOutcome::Inconclusive` is never cached and forces
    // `converged_1_minimal = false`.
    let mut zero_probe_calls = 0usize;
    let mut oracle = MemoizedOracle::new(
        |p: &GenProgram| match p.params[0].value {
            MirValue::Int { bits: 0, .. } => {
                zero_probe_calls += 1;
                ShrinkOutcome::Inconclusive
            }
            MirValue::Int { bits, .. } if bits >= u128::from(threshold) => ShrinkOutcome::Preserved,
            _ => ShrinkOutcome::NotPreserved,
        },
        &ShrinkConfig::default(),
    );
    let mut cand_zero = prog.clone();
    cand_zero.params[0].value = MirValue::Int { int_kind: IntKind::U64, bits: 0 };
    assert_eq!(oracle.eval(&cand_zero), Some(false));
    assert_eq!(oracle.eval(&cand_zero), Some(false));
    assert!(oracle.had_inconclusive);
    assert_eq!(oracle.cache_hits, 0);
    drop(oracle);
    assert_eq!(zero_probe_calls, 2, "Inconclusive probes must not be memo-cached");

    let (_min_inc, inc_trace) = shrink_program(&prog, &ShrinkConfig::default(), |p| {
        match p.params.first().map(|a| &a.value) {
            Some(MirValue::Int { bits: 0, .. }) => ShrinkOutcome::Inconclusive,
            Some(MirValue::Int { bits, .. }) if *bits >= u128::from(threshold) => {
                ShrinkOutcome::Preserved
            }
            _ => ShrinkOutcome::NotPreserved,
        }
    });
    assert!(
        !inc_trace.converged_1_minimal,
        "any Inconclusive probe must force converged_1_minimal = false"
    );
}

pub(super) fn nonmonotonic_int_narrowing_finds_smaller_islands_when_midpoints_fail() {
    let make_u32_prog = |initial: u128| GenProgram {
        case_id: "nonmono_u32".to_owned(),
        fn_name: "nonmono_u32".to_owned(),
        master_seed: 11,
        case_index: 0,
        category: GenCategory::BoundaryEdgeCase,
        is_unsafe: false,
        params: vec![GenParam {
            ty: GenType::Int(IntKind::U32),
            value: MirValue::Int { int_kind: IntKind::U32, bits: initial },
        }],
        locals: vec![],
        body: vec![],
        ret_ty: GenType::Int(IntKind::U32),
        ret_expr: GenExpr::Param(0),
        fuel: 100,
    };

    // Failure holds at 100 and 8, but not at midpoint 50.
    let prog_8 = make_u32_prog(100);
    let (min_8, trace_8) = shrink_program(&prog_8, &ShrinkConfig::default(), |p| {
        matches!(
            p.params.first().map(|a| &a.value),
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 8 | 100 })
        )
    });
    assert!(trace_8.converged_1_minimal);
    assert_eq!(min_8.params[0].value, MirValue::Int { int_kind: IntKind::U32, bits: 8 });

    // Failure holds at 100 and single-bit-clear 68 (`100 & !(1 << 5)`), so
    // all probes <= 64 (including 0..=12 and midpoint 50) return false.
    let (min_68, trace_68) = shrink_program(&prog_8, &ShrinkConfig::default(), |p| {
        matches!(
            p.params.first().map(|a| &a.value),
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 68 | 100 })
        )
    });
    assert!(trace_68.converged_1_minimal);
    assert_eq!(min_68.params[0].value, MirValue::Int { int_kind: IntKind::U32, bits: 68 });

    // Negative signed island: holds at -100 and -8, not at -50.
    let neg_100_bits = 0u128.wrapping_sub(100) & IntKind::I32.mask();
    let neg_8_bits = 0u128.wrapping_sub(8) & IntKind::I32.mask();
    let prog_neg = GenProgram {
        case_id: "nonmono_i32".to_owned(),
        fn_name: "nonmono_i32".to_owned(),
        master_seed: 12,
        case_index: 0,
        category: GenCategory::BoundaryEdgeCase,
        is_unsafe: false,
        params: vec![GenParam {
            ty: GenType::Int(IntKind::I32),
            value: MirValue::Int { int_kind: IntKind::I32, bits: neg_100_bits },
        }],
        locals: vec![],
        body: vec![],
        ret_ty: GenType::Int(IntKind::I32),
        ret_expr: GenExpr::Param(0),
        fuel: 100,
    };
    let (min_neg, trace_neg) = shrink_program(&prog_neg, &ShrinkConfig::default(), |p| {
        matches!(
            p.params.first().map(|a| &a.value),
            Some(MirValue::Int { int_kind: IntKind::I32, bits })
                if *bits == neg_100_bits || *bits == neg_8_bits
        )
    });
    assert!(trace_neg.converged_1_minimal);
    assert_eq!(min_neg.params[0].value, MirValue::Int { int_kind: IntKind::I32, bits: neg_8_bits });
}
