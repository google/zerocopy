// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Determinism, campaign category coverage, and live return unit tests.

use super::*;

pub(super) fn splitmix64_case_generation_is_deterministic_and_independent() {
    let cfg = GenConfig { master_seed: 4242, max_stmts: 6, ub_ratio: 0.25, default_fuel: 500 };
    let a = generate_case(&cfg, 17);
    let b = generate_case(&cfg, 17);
    assert_eq!(a, b);
    assert_eq!(a.render_standalone(), b.render_standalone());

    let c = generate_case(&cfg, 18);
    assert_ne!(a.render_fn_item(), c.render_fn_item());

    assert!(GenConfig { max_stmts: 0, ..cfg.clone() }.validate().is_err());
    assert!(GenConfig { max_stmts: 21, ..cfg.clone() }.validate().is_err());
    assert!(GenConfig { ub_ratio: 0.90, ..cfg.clone() }.validate().is_err());
    assert!(GenConfig { default_fuel: 0, ..cfg }.validate().is_err());

    // Find a ScopeControl loop-variant case and verify effective fuel
    // is capped at `min(default_fuel, 40)` both above and below `40`.
    let hi_cfg =
        GenConfig { master_seed: 20_261_124, max_stmts: 6, ub_ratio: 0.20, default_fuel: 1_500 };
    let lo_cfg = GenConfig { default_fuel: 12, ..hi_cfg };
    let mut saw_loop_scope = false;
    for idx in 0..64 {
        let hi_p = generate_case(&hi_cfg, idx);
        if hi_p.category == GenCategory::ScopeControl && hi_p.fuel != hi_cfg.default_fuel {
            assert_eq!(hi_p.fuel, 40);
            let lo_p = generate_case(&lo_cfg, idx);
            assert_eq!(lo_p.fuel, 12);
            saw_loop_scope = true;
            break;
        }
    }
    assert!(saw_loop_scope, "expected ScopeControl fuel-exhaustion case");
}

pub(super) fn campaign_covers_all_four_categories_and_renders_valid_rust_items() {
    let cfg = GenConfig::default();
    let progs = generate_campaign(&cfg, 64);
    assert_eq!(progs.len(), 64);

    let safe = progs.iter().filter(|p| p.category == GenCategory::SafeAdmitted).count();
    let boundary = progs.iter().filter(|p| p.category == GenCategory::BoundaryEdgeCase).count();
    let ub = progs.iter().filter(|p| p.category == GenCategory::TargetedUbProbe).count();
    let scope = progs.iter().filter(|p| p.category == GenCategory::ScopeControl).count();

    assert!(safe > 0, "expected SafeAdmitted cases");
    assert!(boundary > 0, "expected BoundaryEdgeCase cases");
    assert!(ub > 0, "expected TargetedUbProbe cases");
    assert!(scope > 0, "expected ScopeControl cases");

    let refs: Vec<&GenProgram> = progs.iter().collect();
    let batch_src = render_batch_crate(&refs);
    assert!(batch_src.contains("#![allow("));
    assert!(!batch_src.contains("core_intrinsics"));
    assert!(batch_src.contains("pub enum GenSignedTag"));
    assert!(batch_src.contains("pub enum GenZstUnit"));
    for p in &progs {
        assert!(batch_src.contains(&format!("fn {}(", p.fn_name)));
        assert!(p.node_count() >= 1);
    }
}

pub(super) fn safe_admitted_programs_keep_locals_live_in_return_and_use_non_copy_move_reinit() {
    let cfg =
        GenConfig { master_seed: 20_261_124, max_stmts: 8, ub_ratio: 0.20, default_fuel: 1_500 };
    let progs = generate_campaign(&cfg, 200);
    let safe_progs: Vec<&GenProgram> =
        progs.iter().filter(|p| p.category == GenCategory::SafeAdmitted).collect();
    assert!(!safe_progs.is_empty());

    let unit_returns = progs
        .iter()
        .filter(|p| p.category.counts_toward_admission() && p.ret_ty == GenType::Unit)
        .count();
    let eligible = progs.iter().filter(|p| p.category.counts_toward_admission()).count();
    assert!(
        (unit_returns as f64) <= (eligible as f64) * 0.02 + 1.0,
        "unit return rate too high: {unit_returns}/{eligible}"
    );

    let mut saw_move_reinit = false;
    for p in safe_progs {
        assert_ne!(p.ret_ty, GenType::Unit, "SafeAdmitted must return a value");
        let mix_idx = p.locals.len() - 1;
        assert_eq!(p.locals[mix_idx].ty, GenType::Int(IntKind::U128));
        let mut p_ret = BTreeSet::new();
        let mut l_ret = BTreeSet::new();
        p.ret_expr.collect_refs(&mut p_ret, &mut l_ret);
        assert!(
            l_ret.contains(&mix_idx),
            "{}: return expression must consume u128 mixer local v{mix_idx}",
            p.case_id
        );

        let mut p_body = BTreeSet::new();
        let mut l_body = BTreeSet::new();
        for s in &p.body {
            s.collect_refs(&mut p_body, &mut l_body);
        }
        for idx in 0..mix_idx {
            assert!(
                l_body.contains(&idx),
                "{}: local v{idx} missing from post-body u128 mixer fold",
                p.case_id
            );
        }
        let rendered = p.render_fn_item();
        assert!(
            rendered.contains(">> (64u32)"),
            "{}: expected u128 high-bit xor-fold in rendered function",
            p.case_id
        );
        fn check_stmt_moves(s: &GenStmt, locals: &[GenLocal], saw: &mut bool) {
            match s {
                GenStmt::MoveReinit { local, .. } => {
                    *saw = true;
                    assert!(
                        matches!(
                            locals[*local].ty,
                            GenType::Enum(GenEnumKind::SignedTag | GenEnumKind::UnsignedTag)
                        ),
                        "MoveReinit must target a non-Copy, non-ZST multi-variant enum local"
                    );
                }
                GenStmt::IfElse { then_body, else_body, .. } => {
                    for inner in then_body.iter().chain(else_body.iter()) {
                        check_stmt_moves(inner, locals, saw);
                    }
                }
                GenStmt::WhileLoop { body, .. } => {
                    for inner in body {
                        check_stmt_moves(inner, locals, saw);
                    }
                }
                _ => {}
            }
        }
        for s in &p.body {
            check_stmt_moves(s, &p.locals, &mut saw_move_reinit);
        }
    }
    assert!(saw_move_reinit, "expected SafeAdmitted campaign to emit MoveReinit");
}
