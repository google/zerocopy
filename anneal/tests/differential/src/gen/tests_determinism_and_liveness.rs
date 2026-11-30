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

#[test]
fn gen_config_validate_and_splitmix64_cover_bounds_and_draws() {
    assert!(GenConfig::default().validate().is_ok());
    assert!(
        GenConfig { master_seed: 0, max_stmts: 1, ub_ratio: 0.0, default_fuel: 1 }
            .validate()
            .is_ok()
    );
    assert!(GenConfig { max_stmts: 20, ub_ratio: 0.85, ..Default::default() }.validate().is_ok());
    for bad in [
        GenConfig { max_stmts: 0, ..Default::default() },
        GenConfig { max_stmts: 21, ..Default::default() },
        GenConfig { ub_ratio: -0.01, ..Default::default() },
        GenConfig { ub_ratio: 0.86, ..Default::default() },
        GenConfig { ub_ratio: f64::NAN, ..Default::default() },
        GenConfig { ub_ratio: f64::INFINITY, ..Default::default() },
        GenConfig { default_fuel: 0, ..Default::default() },
    ] {
        assert!(bad.validate().is_err(), "{bad:?}");
    }

    let mut rng_coin = SplitMix64::for_case(11, 2);
    for _ in 0..32 {
        assert!(!rng_coin.coin(0, 10));
        assert!(!rng_coin.coin(1, 0));
        assert!(rng_coin.coin(5, 5));
        assert!(rng_coin.coin(7, 5));
    }
    let half = (0..64).filter(|_| rng_coin.coin(1, 2)).count();
    assert!(half > 0 && half < 64, "expected coin(1, 2) mix, got {half}/64");

    let mut a = SplitMix64::for_case(7, 3);
    let mut b = SplitMix64::for_case(7, 3);
    let w128 = a.next_u128();
    let hi = b.next_u64();
    let lo = b.next_u64();
    assert_ne!(hi, 0);
    assert_ne!(lo, 0);
    assert_eq!(w128, (u128::from(hi) << 64) | u128::from(lo));

    let choices = [10, 20, 30];
    let picked: BTreeSet<i32> = (0..16).map(|_| *a.pick(&choices)).collect();
    assert!(picked.len() >= 2 && picked.iter().all(|v| choices.contains(v)));
}

#[test]
fn gen_types_enums_boundary_bits_and_program_sha256_render_cleanly() {
    for (ty, name, def) in [
        (GenType::Int(IntKind::I16), "i16", MirValue::Int { int_kind: IntKind::I16, bits: 0 }),
        (GenType::Bool, "bool", MirValue::Bool { value: false }),
        (GenType::Char, "char", MirValue::Char { scalar: 65 }),
        (
            GenType::Ordering,
            "core::cmp::Ordering",
            MirValue::Ordering { value: OrderingKind::Equal },
        ),
        (GenType::Unit, "()", MirValue::Unit),
        (
            GenType::Enum(GenEnumKind::SignedTag),
            "GenSignedTag",
            MirValue::Enum {
                enum_type: "GenSignedTag".into(),
                variant: "NegFive".into(),
                variant_index: 0,
            },
        ),
    ] {
        assert_eq!(ty.rust_name(), name);
        assert_eq!(ty.default_mir_value(), def);
    }

    assert_eq!(
        GenEnumKind::UnsignedTag.mir_value(4),
        MirValue::Enum {
            enum_type: "GenUnsignedTag".into(),
            variant: "Beta".into(),
            variant_index: 1
        }
    );
    assert_eq!(
        GenEnumKind::SoloRepr.mir_value(2),
        MirValue::Enum {
            enum_type: "GenSoloRepr".into(),
            variant: "Only".into(),
            variant_index: 0
        }
    );
    assert_eq!(
        GenEnumKind::ZstUnit.mir_value(3),
        MirValue::Enum { enum_type: "GenZstUnit".into(), variant: "Only".into(), variant_index: 0 }
    );

    let i8_b = boundary_bits_for_int(IntKind::I8);
    assert_eq!(i8_b.iter().collect::<BTreeSet<_>>().len(), i8_b.len());
    for need in [0u128, 1, 2, 7, 8, 11, 127, 128, 129, 248, 254, 255] {
        assert!(i8_b.contains(&need), "missing {need} in {i8_b:?}");
    }
    assert_eq!(boundary_bits_for_int(IntKind::U8), vec![0, 1, 2, 255, 254, 7, 8, 11]);
    let u128_b = boundary_bits_for_int(IntKind::U128);
    assert!(
        u128_b.contains(&u128::MAX) && u128_b.contains(&(u128::MAX - 1)) && u128_b.contains(&131)
    );

    let cfg = GenConfig::default();
    let p0 = generate_case(&cfg, 0);
    let mut p0_mod = p0.clone();
    let sha = p0.program_sha256();
    assert_eq!(sha.len(), 64);
    assert!(sha.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f')));
    assert_eq!(sha, generate_case(&cfg, 0).program_sha256());
    p0_mod.body.push(GenStmt::Abort);
    assert_ne!(sha, p0_mod.program_sha256());

    let p1 = generate_case(&cfg, 1);
    let batch = render_batch_crate(&[&p0, &p1]);
    assert!(batch.contains(&p0.render_fn_item()) && batch.contains(&p1.render_fn_item()));
}
