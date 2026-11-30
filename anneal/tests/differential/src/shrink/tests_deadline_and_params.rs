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

fn oracle_probe_prog(case_id: &str, seed: u64, param_val: u128, ret_expr: GenExpr) -> GenProgram {
    GenProgram {
        case_id: case_id.to_owned(),
        fn_name: "oracle_probe".to_owned(),
        master_seed: seed,
        case_index: 0,
        category: GenCategory::BoundaryEdgeCase,
        is_unsafe: false,
        params: vec![GenParam {
            ty: GenType::Int(IntKind::U32),
            value: MirValue::Int { int_kind: IntKind::U32, bits: param_val },
        }],
        locals: vec![],
        body: vec![],
        ret_ty: GenType::Int(IntKind::U32),
        ret_expr,
        fuel: 100,
    }
}

#[test]
fn memoized_oracle_caches_outcomes_by_source_and_args_and_counts_steps() {
    assert_eq!(ShrinkConfig::default(), ShrinkConfig { max_steps: 256, max_duration_secs: 90 });
    assert_eq!(true.into_shrink_outcome(), ShrinkOutcome::Preserved);
    assert_eq!(false.into_shrink_outcome(), ShrinkOutcome::NotPreserved);
    assert_eq!(ShrinkOutcome::Inconclusive.into_shrink_outcome(), ShrinkOutcome::Inconclusive);

    let p_a = oracle_probe_prog("a", 1, 7, GenExpr::Param(0));
    let p_a_meta = oracle_probe_prog("b", 99, 7, GenExpr::Param(0));
    let p_arg = oracle_probe_prog("a", 1, 9, GenExpr::Param(0));
    let p_src = oracle_probe_prog(
        "a",
        1,
        7,
        GenExpr::Lit(MirValue::Int { int_kind: IntKind::U32, bits: 0 }),
    );
    assert_eq!(program_cache_key(&p_a), program_cache_key(&p_a_meta));
    assert_ne!(program_cache_key(&p_a), program_cache_key(&p_arg));
    assert_ne!(program_cache_key(&p_a), program_cache_key(&p_src));

    let mut calls = 0usize;
    let mut oracle = MemoizedOracle::new(
        |cand| {
            calls += 1;
            let is_seven = matches!(
                cand.params.first().map(|p| &p.value),
                Some(MirValue::Int { bits: 7, .. })
            );
            (is_seven && cand.ret_expr == GenExpr::Param(0)).into_shrink_outcome()
        },
        &ShrinkConfig::default(),
    );
    assert_eq!(oracle.eval(&p_a), Some(true));
    assert_eq!(oracle.eval(&p_a_meta), Some(true));
    assert_eq!(oracle.eval(&p_arg), Some(false));
    assert_eq!(oracle.eval(&p_arg), Some(false));
    assert_eq!(oracle.eval(&p_src), Some(false));
    let stats = (oracle.oracle_runs, oracle.cache_hits, oracle.total_steps());
    assert_eq!((stats, calls), ((3, 2, 5), 3));
}

#[test]
fn memoized_oracle_skips_caching_inconclusive_and_enforces_deadlines() {
    let p = oracle_probe_prog("inc", 5, 1, GenExpr::Param(0));
    let mut calls = 0usize;
    let cfg = ShrinkConfig { max_steps: 8, max_duration_secs: 0 };
    let mut oracle = MemoizedOracle::new(
        |_| {
            calls += 1;
            if calls == 1 { ShrinkOutcome::Inconclusive } else { ShrinkOutcome::Preserved }
        },
        &cfg,
    );
    assert!(oracle.deadline() > Instant::now() + Duration::from_millis(500));
    assert_eq!(oracle.eval(&p), Some(false));
    assert!(oracle.had_inconclusive);
    assert!(!oracle.budget_exhausted);
    assert_eq!(oracle.eval(&p), Some(true));
    assert_eq!(oracle.eval(&p), Some(true));
    let stats = (oracle.oracle_runs, oracle.cache_hits);
    assert_eq!((stats, calls), ((2, 1), 2));

    let past = Instant::now() - Duration::from_secs(1);
    let mut expired_calls = 0usize;
    let mut expired = MemoizedOracle::new_until(
        |_| {
            expired_calls += 1;
            ShrinkOutcome::Preserved
        },
        &cfg,
        past,
    );
    assert_eq!(expired.deadline(), past);
    assert_eq!(expired.eval(&p), None);
    assert!(expired.budget_exhausted);
    assert_eq!(expired_calls, 0);
}

#[test]
fn memoized_oracle_prefers_cache_hit_over_max_steps_exhaustion() {
    let p_a = oracle_probe_prog("a", 1, 7, GenExpr::Param(0));
    let p_b = oracle_probe_prog("b", 2, 8, GenExpr::Param(0));
    let mut calls = 0usize;
    let mut oracle = MemoizedOracle::new(
        |_| {
            calls += 1;
            ShrinkOutcome::Preserved
        },
        &ShrinkConfig { max_steps: 1, max_duration_secs: 30 },
    );
    assert_eq!(oracle.eval(&p_a), Some(true));
    assert_eq!(oracle.eval(&p_a), Some(true));
    assert!(!oracle.budget_exhausted);
    assert_eq!(oracle.eval(&p_b), None);
    assert!(oracle.budget_exhausted);
    let stats = (oracle.oracle_runs, oracle.cache_hits);
    assert_eq!((stats, calls), ((1, 1), 1));
}
