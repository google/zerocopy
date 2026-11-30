// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit tests for zero-tolerance fuzz admission and UB coverage gates.

use super::{tests::make_case, *};
use crate::verdict::IntKind;

pub(super) fn spurious_lean_ub_and_admitted_authority_ub_fail_zero_tolerance_gates() {
    let ret_1 =
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 1 } };
    let ub = ObservedOutcome::UndefinedBehavior { detail: "dividing by zero".to_owned() };
    let ok_case =
        make_case(GenCategory::SafeAdmitted, ret_1.clone(), ret_1.clone(), Some(ret_1.clone()));
    let bad_spurious =
        make_case(GenCategory::SafeAdmitted, ret_1.clone(), ub.clone(), Some(ret_1.clone()));

    let m = compute_fuzz_metrics(&[ok_case.clone(), bad_spurious], 1.0);
    assert_eq!(m.admission_eligible_cases, 2);
    assert_eq!(m.admitted_cases, 1, "spurious Lean UB must not count as admitted");
    assert_eq!(m.spurious_lean_ub_count, 1);
    assert_eq!(
        m.conservative_over_approx_count, 0,
        "spurious Lean UB must not inflate conservative_over_approx_count"
    );
    assert!(m.disclosed_gaps.is_empty());
    let gate = check_fuzz_gates(&m, 0.50, 0.0, 6);
    assert!(
        gate.as_deref().is_some_and(|g| g.contains("spurious Lean UB")),
        "expected zero-tolerance spurious Lean UB gate failure, got {gate:?}"
    );

    // A SafeAdmitted or BoundaryEdgeCase program that triggers Miri UB must
    // NOT count as admitted even if Lean also reports UB, and must fail
    // `admitted_authority_ub_count == 0`.
    let accidental_ub =
        make_case(GenCategory::SafeAdmitted, ub.clone(), ub.clone(), Some(ret_1.clone()));
    let m_ub = compute_fuzz_metrics(&[ok_case, accidental_ub], 1.0);
    assert_eq!(m_ub.admission_eligible_cases, 2);
    assert_eq!(m_ub.admitted_cases, 1, "accidental Miri UB on SafeAdmitted is not admitted");
    assert_eq!(m_ub.admitted_authority_ub_count, 1);
    let ub_gate = check_fuzz_gates(&m_ub, 0.50, 0.0, 6);
    assert!(
        ub_gate.as_deref().is_some_and(|g| g.contains("SafeAdmitted/BoundaryEdgeCase")),
        "expected admitted_authority_ub_count gate failure, got {ub_gate:?}"
    );

    // Sub-percent positive `ub_ratio` (e.g. `0.001`) generates a real
    // `TargetedUbProbe` on `cases >= 3` and passes `check_fuzz_gates`; tiny
    // 1-2 case runs before slot 2 also stay non-vacuous without failing.
    let sub_cfg =
        GenConfig { master_seed: 20_261_124, max_stmts: 4, ub_ratio: 0.001, default_fuel: 1_500 };
    let sub_progs = generate_campaign(&sub_cfg, 8);
    let sub_reports: Vec<FuzzCaseReport> = sub_progs
        .iter()
        .map(|p| {
            if p.category == GenCategory::TargetedUbProbe {
                let u =
                    ObservedOutcome::UndefinedBehavior { detail: "dividing by zero".to_owned() };
                make_case(p.category, u.clone(), u, Some(ret_1.clone()))
            } else {
                make_case(p.category, ret_1.clone(), ret_1.clone(), Some(ret_1.clone()))
            }
        })
        .collect();
    let m_sub = compute_fuzz_metrics(&sub_reports, 1.0);
    assert!(m_sub.targeted_ub_probes >= 1);
    assert_eq!(check_fuzz_gates(&m_sub, 0.90, 0.001, 4), None);

    let m_two = compute_fuzz_metrics(&sub_reports[..2], 1.0);
    assert_eq!(m_two.targeted_ub_probes, 0);
    assert_eq!(check_fuzz_gates(&m_two, 0.90, 0.001, 4), None);

    // If any TargetedUbProbe stops producing UB (even when both legs
    // agree on returning a value), both `check_fuzz_gates` and
    // `FuzzReport::is_passing` must fail closed.
    let ub_agreed = make_case(GenCategory::TargetedUbProbe, ub.clone(), ub, Some(ret_1.clone()));
    let broken_ub_probe =
        make_case(GenCategory::TargetedUbProbe, ret_1.clone(), ret_1.clone(), Some(ret_1.clone()));
    let partial_cases = vec![
        make_case(GenCategory::SafeAdmitted, ret_1.clone(), ret_1.clone(), Some(ret_1.clone())),
        make_case(GenCategory::SafeAdmitted, ret_1.clone(), ret_1.clone(), Some(ret_1)),
        ub_agreed,
        broken_ub_probe,
    ];
    let partial_m = compute_fuzz_metrics(&partial_cases, 1.0);
    assert_eq!(partial_m.targeted_ub_probes, 2);
    assert_eq!(partial_m.ub_probes_agreed_count, 1);
    let partial_gate = check_fuzz_gates(&partial_m, 0.90, 0.20, 4);
    assert!(
        partial_gate.as_deref().is_some_and(|g| g.contains("1/2 TargetedUbProbe")),
        "expected partial TargetedUbProbe coverage failure, got {partial_gate:?}"
    );
    let forged_partial_rep = FuzzReport {
        schema: "anneal-differential-fuzz/v1".to_owned(),
        alpha_notice: ALPHA_NOTICE.to_owned(),
        mir_dialect: "profile_v1".to_owned(),
        seed: 1,
        max_stmts: 4,
        ub_ratio: 0.20,
        fuel: 1_500,
        capture_bin_source: "explicit".to_owned(),
        capture_bin_sha256: "a".repeat(64),
        prebuilt_overlay: "none".to_owned(),
        legs: vec![
            "rustc_compiled".to_owned(),
            "miri".to_owned(),
            "lean_step_core_captured".to_owned(),
        ],
        min_admission_rate: 0.90,
        metrics: partial_m,
        gate_error: None,
        cases: partial_cases,
    };
    assert!(!forged_partial_rep.is_passing());
}

#[test]
fn miri_ub_bucket_classify_and_predicate_helpers_cover_boundaries() {
    use GenCategory::{BoundaryEdgeCase as Bnd, SafeAdmitted as S, TargetedUbProbe as T};
    use MiriUbBucket as B;
    use ObservedOutcome::*;

    for (d, exp) in [
        ("DIVIDING BY ZERO", B::DivisionByZero),
        ("divisor of zero", B::DivisionByZero),
        ("overflow in signed", B::SignedDivOverflow),
        ("calculating the remainder with overflow", B::SignedDivOverflow),
        ("dividing MIN by -1", B::SignedDivOverflow),
        ("arithmetic overflow", B::ArithmeticOverflow),
        ("overflowing add", B::ArithmeticOverflow),
        ("overflowing sub", B::ArithmeticOverflow),
        ("overflowing mul", B::ArithmeticOverflow),
        ("overflowing shift", B::OversizedShift),
        ("entering unreachable code", B::Unreachable),
        ("invalid value", B::InvalidValue),
        ("invalid discriminant", B::InvalidValue),
        ("reading uninitialized bytes", B::Uninitialized),
        ("uninit byte", B::Uninitialized),
        ("dangling pointer", B::Other),
    ] {
        assert_eq!(B::classify(d), exp, "{d:?}");
    }

    let r = Returned { value: MirValue::Bool { value: true } };
    let u = UndefinedBehavior { detail: "ub".into() };
    let s = Unsupported { detail: "u".into() };
    let t = ToolError { detail: "err".into() };
    let e_ok = make_case(T, u.clone(), u.clone(), None).evaluation;
    let e_co = make_case(T, u.clone(), s.clone(), None).evaluation;
    let e_bd = make_case(S, r.clone(), u.clone(), None).evaluation;
    let (adm, miss, shk) =
        (is_admitted_authority_ub, is_missed_targeted_ub_probe, is_shrinkable_case);
    assert!(adm(S, &u) && adm(Bnd, &u) && !adm(T, &u) && !adm(S, &r));
    assert!(!miss(T, &u, &e_ok) && miss(T, &r, &e_ok) && miss(T, &u, &e_co) && !miss(S, &r, &e_bd));
    assert!(shk(S, &u, &e_ok) && shk(T, &r, &e_ok) && shk(S, &r, &e_bd) && !shk(S, &r, &e_ok));

    let (p, w, a, f) = (
        Panic { detail: "p".into() },
        Unwound { detail: "u".into() },
        AbnormalAbort { detail: "a".into() },
        OutOfFuel { detail: "f".into() },
    );
    let ok = is_miri_ub_free_outcome;
    assert!(ok(&r) && ok(&p) && ok(&w) && ok(&a) && !ok(&u) && !ok(&s) && !ok(&f) && !ok(&t));

    let clean = make_case(S, r.clone(), r.clone(), Some(r));
    assert!(!report_has_any_tool_error(&clean));
    for set in [
        |c: &mut FuzzCaseReport, v| c.miri = v,
        |c: &mut FuzzCaseReport, v| c.mir_eval = Some(v),
        |c: &mut FuzzCaseReport, v| c.lean = v,
        |c: &mut FuzzCaseReport, v| c.rustc = Some(v),
    ] {
        let mut c = clean.clone();
        set(&mut c, t.clone());
        assert!(report_has_any_tool_error(&c));
    }
    let mut cap_rej = clean;
    cap_rej.lean = t.clone();
    cap_rej.capture_rejected = Some("rejected".into());
    assert!(!report_has_any_tool_error(&cap_rej));
    assert!(!report_has_any_tool_error(&make_case(T, u.clone(), u, Some(t))));
}

#[test]
fn validate_fuzz_options_checks_all_bounds_and_conflicts() {
    let mut opts = FuzzOptions::default();
    assert_eq!(
        validate_fuzz_options(&opts).unwrap(),
        GenConfig { master_seed: 20_261_124, max_stmts: 6, ub_ratio: 0.20, default_fuel: 1_500 }
    );
    for edge in [0.0, 1.0] {
        opts.min_admission_rate = edge;
        assert!(validate_fuzz_options(&opts).is_ok());
    }
    let d = FuzzOptions::default;
    for bad in [-0.01, 1.01, f64::NAN, f64::INFINITY] {
        assert!(validate_fuzz_options(&FuzzOptions { min_admission_rate: bad, ..d() }).is_err());
    }
    for bad_opts in [
        FuzzOptions { cases: 0, ..d() },
        FuzzOptions { mir_eval_bin: Some("a".into()), mir_eval_manifest: Some("b".into()), ..d() },
        FuzzOptions { max_stmts: 0, ..d() },
        FuzzOptions { ub_ratio: 0.90, ..d() },
        FuzzOptions { fuel: 0, ..d() },
    ] {
        assert!(validate_fuzz_options(&bad_opts).is_err());
    }
}

#[test]
fn compute_fuzz_metrics_and_is_passing_aggregate_categories_and_zero_cases() {
    let empty = compute_fuzz_metrics(&[], 0.0);
    assert_eq!((empty.total_cases, empty.admission_rate, empty.wall_clock_sec), (0, 0.0, 0.0));

    let ret = ObservedOutcome::Returned { value: MirValue::Bool { value: false } };
    let ub = ObservedOutcome::UndefinedBehavior { detail: "dividing by zero".into() };
    let unsup = ObservedOutcome::Unsupported { detail: "unsupported".into() };
    let cases = vec![
        make_case(GenCategory::SafeAdmitted, ret.clone(), ret.clone(), Some(ret.clone())),
        make_case(GenCategory::BoundaryEdgeCase, ret.clone(), ret.clone(), Some(ret.clone())),
        make_case(GenCategory::TargetedUbProbe, ub.clone(), ub, Some(ret.clone())),
        make_case(GenCategory::ScopeControl, ret.clone(), unsup, Some(ret)),
    ];
    let m = compute_fuzz_metrics(&cases, 2.5);
    assert_eq!(
        (m.total_cases, m.safe_admitted_cases, m.boundary_edge_cases, m.targeted_ub_probes),
        (4, 1, 1, 1)
    );
    assert_eq!(
        (m.scope_control_cases, m.admission_eligible_cases, m.admitted_cases, m.admission_rate),
        (1, 2, 2, 1.0)
    );
    assert_eq!(
        (m.bi_fault_equiv_count, m.ub_probes_agreed_count, m.conservative_over_approx_count),
        (3, 1, 1)
    );
    assert_eq!((m.rustc_agreed_count, m.rustc_ignored_ub_count, m.wall_clock_sec), (3, 1, 2.5));

    let mut rep = FuzzReport {
        schema: "anneal-differential-fuzz/v1".into(),
        alpha_notice: ALPHA_NOTICE.into(),
        mir_dialect: "profile_v1".into(),
        seed: 1,
        max_stmts: 6,
        ub_ratio: 0.2,
        fuel: 1_500,
        capture_bin_source: "explicit".into(),
        capture_bin_sha256: "a".repeat(64),
        prebuilt_overlay: "none".into(),
        legs: vec!["rustc_compiled".into(), "miri".into()],
        min_admission_rate: 0.9,
        metrics: m,
        gate_error: None,
        cases,
    };
    assert!(rep.is_passing());
    rep.cases[0].rustc = None;
    assert!(!rep.is_passing());
}
