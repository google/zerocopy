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

#[test]
fn rank_and_narrowing_cover_scalar_enum_and_high_popcount() {
    use GenExpr::{BinArith, Lit, Local, Param};
    use IntKind::{I8, U8, U64};
    use OrderingKind::{Equal, Greater, Less};

    use crate::r#gen::{GenArithOp, GenEnumKind};
    let (vr, iv, er, n) = (value_rank, int_value_rank, expr_rank, value_narrowing_candidates);
    let mv = |int_kind, bits| MirValue::Int { int_kind, bits };
    let ord = |value| MirValue::Ordering { value };
    let ch = |scalar| MirValue::Char { scalar };
    let tag = |i| GenEnumKind::SignedTag.mir_value(i);
    let ovf = |overflow| vr(&MirValue::OverflowPair { int_kind: I8, bits: 5, overflow });
    let (bt, bf) = (MirValue::Bool { value: true }, MirValue::Bool { value: false });
    assert!(vr(&MirValue::Unit) == (0, 0, 0) && vr(&bf) == (0, 0, 0) && vr(&bt) == (0, 1, 0));
    assert!(vr(&ord(Equal)) == (0, 0, 0) && vr(&ord(Less)) == (0, 1, 0));
    assert!(vr(&ord(Greater)) == (0, 2, 0) && vr(&tag(2)) == (0, 2, 0));
    assert!(vr(&ch(0)) == (0, 0, 0) && vr(&ch(0x41)) == (0, 1, 0) && vr(&ch(0x42)) == (1, 0x42, 0));
    assert!(iv(I8, 0) == (0, 0, 0) && iv(I8, 1) == (0, 1, 0) && iv(I8, 0xFF) == (0, 2, 0));
    assert!(
        vr(&mv(I8, 5)) == (1, 5, 0) && vr(&mv(I8, 0xFB)) == (1, 5, 1) && iv(U8, 5) == (1, 5, 0)
    );
    assert!(ovf(false) == (1, 5, 0) && ovf(true) == (1, 5, 1));
    let bin =
        BinArith { op: GenArithOp::Add, ty: U8, lhs: Box::new(Param(0)), rhs: Box::new(Local(0)) };
    assert!(er(&Lit(mv(I8, 5))) == (1, 5, 0) && er(&bin) == (10, 3, 0));
    assert!(er(&Param(2)) == (4, 2, 0) && er(&Local(1)) == (5, 1, 0));

    assert!(n(&bt) == [bf.clone()] && n(&bf).is_empty());
    assert_eq!(n(&ord(Greater)), [ord(Equal), ord(Less)]);
    let chc = n(&ch(0xE000));
    assert!([0, 0x41, 0x7000, 0xD7FF].iter().all(|&s| chc.contains(&ch(s))));
    assert!(n(&tag(0)).is_empty() && n(&tag(2)) == [tag(0), tag(1)]);
    let (pos5, i8_min, hi) = (mv(I8, 5), mv(I8, 0x80), 0x0003_FFFF_u128);
    let (pos5_c, i8_c, u64_c) = (n(&pos5), n(&i8_min), int_narrowing_candidates(U64, hi));
    assert!(pos5_c.contains(&mv(I8, 0xFF)));
    assert!([127, 12, 0xFF].iter().all(|&b| i8_c.contains(&mv(I8, b))));
    assert!(u64_c.contains(&mv(U64, hi & !(1 << 14))) && u64_c.contains(&mv(U64, hi & !(1 << 2))));
    assert!(!u64_c.contains(&mv(U64, hi & !(1 << 9))));
    for (o, cs) in [(pos5, pos5_c), (i8_min, i8_c), (mv(U64, hi), u64_c)] {
        assert!(cs.windows(2).all(|w| vr(&w[0]) <= vr(&w[1]) && w[0] != w[1]));
        assert!(cs.iter().all(|c| vr(c) < vr(&o)));
    }
}

#[test]
fn canonical_literals_and_expr_simplifications_cover_compound_shapes() {
    use GenExpr::{BinArith, BoolLogic, Cast, Lit, Local, MatchInt, Param, Shift, Unary};
    use GenType::{Bool, Char, Enum, Int, Ordering, Unit};
    use IntKind::{I8, I32, U8, U32};

    use crate::r#gen::{GenArithOp, GenBoolBinOp, GenEnumKind, GenLocal, GenShiftOp, GenUnOp};
    let (bx, i32_t, cl) = (Box::new, Int(I32), canonical_literals);
    let mv = |int_kind, bits| MirValue::Int { int_kind, bits };
    let b = |value| Lit(MirValue::Bool { value });
    assert!(cl(Int(I8)).len() == 4 && cl(Int(U8)).len() == 3 && cl(Bool).len() == 2);
    assert!(cl(Char).len() == 2 && cl(Ordering).len() == 3 && cl(Unit) == [MirValue::Unit]);
    assert_eq!(cl(Enum(GenEnumKind::SignedTag)), [GenEnumKind::SignedTag.mir_value(0)]);

    let ps = [GenParam { ty: i32_t, value: mv(I32, 1) }];
    let ls = [GenLocal { ty: i32_t, init: Lit(mv(I32, 0)) }];
    let s = |e: &GenExpr| expr_simplifications(e, &ps, &ls);
    let (p0, l0, l42, l43) = (Param(0), Local(0), Lit(mv(I32, 42)), Lit(mv(I32, 43)));
    let add = BinArith { op: GenArithOp::Add, ty: I32, lhs: bx(l42.clone()), rhs: bx(l43.clone()) };
    let sh = Shift {
        op: GenShiftOp::Shl,
        lhs_ty: I32,
        rhs_ty: U32,
        lhs: bx(l42.clone()),
        rhs: bx(Lit(mv(U32, 1))),
    };
    let un = Unary { op: GenUnOp::Neg, ty: i32_t, operand: bx(l42.clone()) };
    let not_t = Unary { op: GenUnOp::Not, ty: Bool, operand: bx(b(true)) };
    let bl = BoolLogic { op: GenBoolBinOp::And, lhs: bx(not_t.clone()), rhs: bx(b(false)) };
    let mi = MatchInt {
        scrutinee: bx(p0.clone()),
        scrutinee_ty: I32,
        ty: i32_t,
        arms: vec![(1, p0.clone()), (2, l0.clone())],
        otherwise: bx(Lit(mv(I32, 0))),
    };
    let c1 = Cast { expr: bx(l42.clone()), src_ty: i32_t, dst_ty: i32_t };
    let ord_l = Lit(MirValue::Ordering { value: OrderingKind::Less });
    let c2 = Cast { expr: bx(ord_l.clone()), src_ty: Ordering, dst_ty: i32_t };
    assert!(
        s(&add).contains(&l42)
            && s(&add).contains(&l43)
            && s(&add).contains(&p0)
            && s(&add).contains(&l0)
            && s(&sh).contains(&l42)
            && s(&un).contains(&l42)
    );
    assert!(s(&bl).contains(&not_t) && s(&c1).contains(&l42) && !s(&c2).contains(&ord_l));
    assert!(s(&mi).iter().any(|e| matches!(e, MatchInt { arms, .. } if arms.len() == 1)));
}
