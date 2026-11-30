// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! UB ratio sampling, statement bounds, range, and u128 folding unit tests.

use super::*;

pub(super) fn sub_percent_nonzero_ub_ratio_preserves_forced_and_sampled_probes() {
    let sub_pct_cfg =
        GenConfig { master_seed: 20_261_124, max_stmts: 4, ub_ratio: 0.001, default_fuel: 1_500 };
    let small = generate_campaign(&sub_pct_cfg, 8);
    assert_eq!(small[2].category, GenCategory::TargetedUbProbe);

    let sampled_tail_probes = (4..5_000)
        .filter(|&idx| {
            let mut rng = SplitMix64::for_case(sub_pct_cfg.master_seed, idx);
            choose_category(&mut rng, &sub_pct_cfg, idx) == GenCategory::TargetedUbProbe
        })
        .count();
    assert!(
        sampled_tail_probes > 0,
        "expected random tail to sample TargetedUbProbe at ub_ratio=0.001"
    );

    let tiny_pos_cfg = GenConfig { ub_ratio: f64::MIN_POSITIVE, ..sub_pct_cfg };
    assert_eq!(generate_case(&tiny_pos_cfg, 2).category, GenCategory::TargetedUbProbe);

    let zero_cfg = GenConfig { ub_ratio: 0.0, ..sub_pct_cfg };
    let zero_cases = generate_campaign(&zero_cfg, 64);
    assert!(zero_cases.iter().all(|p| p.category != GenCategory::TargetedUbProbe));
}

pub(super) fn max_stmts_bounds_total_nested_and_mixer_statements_across_all_categories() {
    fn count_rendered_body_stmts(prog: &GenProgram) -> usize {
        let mut out = String::new();
        let mut loop_counter = 0usize;
        for s in &prog.body {
            s.render_into(&mut out, 0, &mut loop_counter);
        }
        let mut count = 0usize;
        for raw in out.lines() {
            let t = raw.trim();
            if t.is_empty() || t == "{" || t == "}" || t == "} else {" {
                continue;
            }
            if t.ends_with("{ continue; }") || t.ends_with("{ break; }") {
                count += 2;
            } else {
                count += 1;
            }
        }
        count
    }

    assert_eq!(GenStmt::MoveReinit { local: 0, expr: GenExpr::Local(0) }.stmt_count(), 3);

    for max_stmts in 1..=20 {
        let cfg =
            GenConfig { master_seed: 20_261_125, max_stmts, ub_ratio: 0.25, default_fuel: 1_500 };
        let progs = generate_campaign(&cfg, 64);
        for p in &progs {
            let count = p.total_stmt_count();
            let rendered = count_rendered_body_stmts(p);
            assert_eq!(
                count, rendered,
                "{} stmt_count ({count}) != rendered body stmts ({rendered})",
                p.case_id
            );
            assert!(
                rendered <= max_stmts,
                "{} ({:?}) emitted {rendered} rendered body statements > max_stmts={max_stmts}",
                p.case_id,
                p.category
            );
        }
    }
}

pub(super) fn gen_range_reduces_full_u64_before_narrowing() {
    // High 32 bits nonzero while low 32 bits are zero: truncating to u32
    // before `% 3` returns 0, whereas full u64 modulo preserves 1 and 2.
    let word = 0x0000_0001_0000_0000_u64;
    assert_eq!(word % 3, 1);
    assert_eq!(gen_range_from_word(word, 3), 1);
    let word2 = 0x0000_0002_0000_0000_u64;
    assert_eq!(word2 % 3, 2);
    assert_eq!(gen_range_from_word(word2, 3), 2);
    assert_eq!(gen_range_from_word(word2, 0), 0);
    assert_eq!(gen_range_from_word(word2, 1), 0);
}

pub(super) fn u128_mix_expr_folds_sign_extended_negative_locals_without_checked_add() {
    // Negative signed locals and signed enums sign-extend near
    // `u128::MAX`, so checked `+` in the epilogue accumulator would
    // overflow and panic on otherwise returning `SafeAdmitted` cases.
    fn eval_u128_checked_fold(expr: &GenExpr, vals: &[u128]) -> Result<u128, &'static str> {
        match expr {
            GenExpr::Lit(MirValue::Int { int_kind: IntKind::U128, bits }) => Ok(*bits),
            GenExpr::Local(idx) => Ok(vals[*idx]),
            GenExpr::Cast { expr, dst_ty: GenType::Int(IntKind::U128), .. } => {
                eval_u128_checked_fold(expr, vals)
            }
            GenExpr::BinArith { op, ty: IntKind::U128, lhs, rhs } => {
                let a = eval_u128_checked_fold(lhs, vals)?;
                let b = eval_u128_checked_fold(rhs, vals)?;
                match op {
                    GenArithOp::Add => a.checked_add(b).ok_or("checked u128 add overflow"),
                    GenArithOp::BitXor => Ok(a ^ b),
                    _ => Err("unexpected mix op"),
                }
            }
            _ => Err("unexpected expr node in u128 mix fold"),
        }
    }

    let locals = [
        GenLocal {
            ty: GenType::Int(IntKind::I64),
            init: GenExpr::Lit(MirValue::Int { int_kind: IntKind::I64, bits: IntKind::I64.mask() }),
        },
        GenLocal {
            ty: GenType::Int(IntKind::I128),
            init: GenExpr::Lit(MirValue::Int { int_kind: IntKind::I128, bits: u128::MAX - 1 }),
        },
        GenLocal { ty: GenType::Bool, init: GenExpr::Lit(MirValue::Bool { value: true }) },
        GenLocal {
            ty: GenType::Int(IntKind::U16),
            init: GenExpr::Lit(MirValue::Int { int_kind: IntKind::U16, bits: 7 }),
        },
        GenLocal {
            ty: GenType::Enum(GenEnumKind::SignedTag),
            init: GenExpr::Lit(MirValue::Enum {
                enum_type: "GenSignedTag".to_owned(),
                variant: "NegFive".to_owned(),
                variant_index: 0,
            }),
        },
    ];
    let mix_expr = build_initial_u128_mix_expr(&locals);
    let rendered = mix_expr.render();
    assert!(!rendered.contains(" + "), "mix expr must never use checked +: {rendered}");
    assert!(rendered.contains(" ^ "), "mix expr must use bitwise ^: {rendered}");

    // Indices 0..5 match:
    // [i64(-1), i128(-2), bool(true), u16(7), SignedTag::NegFive(-5)].
    let sign_ext_vals =
        [(-1_i64 as i128) as u128, (-2_i128) as u128, 1_u128, 7_u128, (-5_i16 as i128) as u128];
    let expected_xor = sign_ext_vals[0]
        ^ sign_ext_vals[1]
        ^ sign_ext_vals[2]
        ^ sign_ext_vals[3]
        ^ sign_ext_vals[4];
    assert_eq!(eval_u128_checked_fold(&mix_expr, &sign_ext_vals), Ok(expected_xor));

    // Check `materialize_u128_mix_expr` both inline and statement modes
    // plus real generated `SafeAdmitted` programs never use `+` in mix.
    let mut mat_locals = locals.to_vec();
    let mut mat_body = Vec::new();
    let mat_expr = materialize_u128_mix_expr(&mut mat_locals, &mut mat_body, true);
    assert_eq!(mat_body.len(), 1);
    match &mat_body[0] {
        GenStmt::Assign { expr, .. } => assert_eq!(expr, &mix_expr),
        other => panic!("expected Assign mixer stmt, got {other:?}"),
    }
    assert!(!mat_expr.render().contains(" + "));
    for prog in generate_campaign(&GenConfig::default(), 64)
        .into_iter()
        .filter(|p| p.category == GenCategory::SafeAdmitted)
    {
        let fold = build_initial_u128_mix_expr(&prog.locals);
        assert!(
            !fold.render().contains(" + "),
            "{}: build_initial_u128_mix_expr must not contain `+`: {}",
            prog.case_id,
            fold.render()
        );
    }
}

#[test]
fn gen_expr_ast_queries_and_remap() {
    let bx = Box::new;
    let u32_v = MirValue::Int { int_kind: IntKind::U32, bits: 1 };
    let (u32_t, i32_t) = (GenType::Int(IntKind::U32), GenType::Int(IntKind::I32));
    let params = [
        GenParam { ty: GenType::Bool, value: MirValue::Bool { value: true } },
        GenParam { ty: u32_t, value: u32_v.clone() },
    ];
    let locals = [
        GenLocal { ty: u32_t, init: GenExpr::Lit(u32_v.clone()) },
        GenLocal { ty: GenType::Bool, init: GenExpr::Lit(MirValue::Bool { value: false }) },
    ];
    let add = GenExpr::BinArith {
        op: GenArithOp::Add,
        ty: IntKind::U32,
        lhs: bx(GenExpr::Param(1)),
        rhs: bx(GenExpr::Local(0)),
    };
    let cast = GenExpr::Cast { expr: bx(add), src_ty: u32_t, dst_ty: i32_t };
    let un = GenExpr::Unary { op: GenUnOp::Neg, ty: i32_t, operand: bx(cast) };
    let z = GenExpr::Lit(MirValue::Int { int_kind: IntKind::I32, bits: 0 });
    let cmp = GenExpr::Cmp { op: GenCmpOp::Lt, lhs: bx(un), rhs: bx(z) };
    let mut expr =
        GenExpr::BoolLogic { op: GenBoolBinOp::And, lhs: bx(cmp), rhs: bx(GenExpr::Local(1)) };
    assert_eq!(
        (expr.node_count(), expr.ty(&params, &locals), expr.uses_unsafe()),
        (9, GenType::Bool, false)
    );
    assert_eq!(
        (GenExpr::Param(1).ty(&params, &locals), GenExpr::Local(1).ty(&params, &locals)),
        (u32_t, GenType::Bool)
    );

    let refs = |e: &GenExpr| {
        let (mut ps, mut ls) = (BTreeSet::new(), BTreeSet::new());
        e.collect_refs(&mut ps, &mut ls);
        (ps, ls)
    };
    assert_eq!(refs(&expr), (BTreeSet::from([1]), BTreeSet::from([0, 1])));

    let unchk = GenExpr::SysrootNum {
        op: GenSysrootNumOp::UncheckedAdd,
        ty: IntKind::U32,
        lhs: bx(GenExpr::Param(1)),
        rhs: bx(GenExpr::Lit(u32_v)),
        guarded: true,
    };
    assert_eq!(unchk.node_count(), 3);
    assert!(unchk.uses_unsafe() && unchk.ty(&params, &locals) == u32_t);

    expr.remap_indices(&[None, Some(0)], &[Some(2), Some(0)]);
    assert_eq!(refs(&expr), (BTreeSet::from([0]), BTreeSet::from([0, 2])));
}

#[test]
fn gen_stmt_and_program_counts_unsafe_and_remap() {
    let mut stmt = GenStmt::IfElse {
        cond: GenExpr::Local(1),
        then_body: vec![GenStmt::Assign { local: 0, expr: GenExpr::Param(1) }],
        else_body: vec![GenStmt::HintUnreachable],
    };
    assert_eq!((stmt.stmt_count(), stmt.node_count(), stmt.uses_unsafe()), (3, 5, true));
    let srefs = |s: &GenStmt| {
        let (mut ps, mut ls) = (BTreeSet::new(), BTreeSet::new());
        s.collect_refs(&mut ps, &mut ls);
        (ps, ls)
    };
    assert_eq!(srefs(&stmt), (BTreeSet::from([1]), BTreeSet::from([0, 1])));
    stmt.remap_indices(&[None, Some(0)], &[Some(3), Some(0)]);
    assert_eq!(srefs(&stmt), (BTreeSet::from([0]), BTreeSet::from([0, 3])));

    let u32_v = MirValue::Int { int_kind: IntKind::U32, bits: 1 };
    let u32_t = GenType::Int(IntKind::U32);
    let safe_if = GenStmt::IfElse {
        cond: GenExpr::Lit(MirValue::Bool { value: true }),
        then_body: vec![GenStmt::Assign { local: 0, expr: GenExpr::Param(0) }],
        else_body: vec![GenStmt::Abort],
    };
    assert!(!safe_if.uses_unsafe());
    let mut prog = generate_case(&GenConfig::default(), 0);
    prog.is_unsafe = false;
    prog.params = vec![GenParam { ty: u32_t, value: u32_v.clone() }];
    prog.locals = vec![GenLocal { ty: u32_t, init: GenExpr::Lit(u32_v) }];
    prog.body = vec![safe_if];
    prog.ret_expr = GenExpr::Param(0);
    assert_eq!((prog.total_stmt_count(), prog.node_count()), (3, 9));
    assert!(!prog.has_syntactic_unsafe() && !prog.needs_unsafe());
    prog.is_unsafe = true;
    assert!(!prog.has_syntactic_unsafe() && prog.needs_unsafe());
    prog.is_unsafe = false;
    prog.body.push(GenStmt::HintUnreachable);
    assert!(prog.has_syntactic_unsafe() && prog.needs_unsafe());
}
