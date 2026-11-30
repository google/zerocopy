// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for Stage-2 fuzz oracle-agreement taxonomy and `rustc` UB authority
//! gating.

use super::*;

pub(super) fn stage2_fuzz_agreement_taxonomy_and_rustc_ub_authority_rule() {
    let eq = evaluate_fuzz_case(&ret_u32(9), &ret_u32(9), Some(&ret_u32(9)), None, None);
    assert_eq!(eq.agreement, OracleAgreementClass::BiFaultEquivAgreement);
    assert_eq!(eq.rustc_status, RustcCheckStatus::Agreed);
    assert!(eq.disclosed_gap.is_none());

    // Strict UB authority rule: Miri UB yields `IgnoredDueToMiriUb` when
    // Leg 0 is active or pre-populated; disabling Leg 0 keeps `NotRun`.
    let ub_skipped = evaluate_fuzz_case_with_rustc_leg(
        &ObservedOutcome::UndefinedBehavior { detail: "div by zero".to_owned() },
        &ObservedOutcome::UndefinedBehavior { detail: "undefined".to_owned() },
        None,
        None,
        None,
        true,
    );
    assert_eq!(ub_skipped.agreement, OracleAgreementClass::BiFaultEquivAgreement);
    assert_eq!(ub_skipped.rustc_status, RustcCheckStatus::IgnoredDueToMiriUb);
    assert!(!ub_skipped.is_spurious_lean_ub);

    let ub_disabled = evaluate_fuzz_case(
        &ObservedOutcome::UndefinedBehavior { detail: "div by zero".to_owned() },
        &ObservedOutcome::UndefinedBehavior { detail: "undefined".to_owned() },
        None,
        None,
        None,
    );
    assert_eq!(ub_disabled.rustc_status, RustcCheckStatus::NotRun);

    let ub_ok = evaluate_fuzz_case(
        &ObservedOutcome::UndefinedBehavior { detail: "div by zero".to_owned() },
        &ObservedOutcome::UndefinedBehavior { detail: "undefined".to_owned() },
        Some(&ret_u32(0)),
        None,
        None,
    );
    assert_eq!(ub_ok.agreement, OracleAgreementClass::BiFaultEquivAgreement);
    assert_eq!(ub_ok.rustc_status, RustcCheckStatus::IgnoredDueToMiriUb);
    assert!(!ub_ok.is_spurious_lean_ub);

    // Compiled rustc disagreeing with Miri on a UB-free case is an
    // AuthorityDisagreement.
    let auth_disagree =
        evaluate_fuzz_case(&ret_u32(9), &ret_u32(9), Some(&ret_u32(10)), None, None);
    assert_eq!(auth_disagree.agreement, OracleAgreementClass::AuthorityDisagreement);
    assert!(matches!(auth_disagree.rustc_status, RustcCheckStatus::Disagreement { .. }));
    assert!(auth_disagree.agreement.is_hard_failure());

    // Missed UB is P0 UnsoundAcceptCritical (never suppressible as a gap).
    let missed_ub = evaluate_fuzz_case(
        &ObservedOutcome::UndefinedBehavior { detail: "div by zero".to_owned() },
        &ret_u32(0),
        Some(&ObservedOutcome::AbnormalAbort { detail: "SIGFPE".to_owned() }),
        None,
        None,
    );
    assert_eq!(missed_ub.agreement, OracleAgreementClass::UnsoundAcceptCritical);
    assert!(missed_ub.disclosed_gap.is_none());
    assert!(missed_ub.agreement.is_hard_failure());

    // Value mismatch is P0 UnsoundAcceptCritical.
    let val_mismatch = evaluate_fuzz_case(&ret_u32(7), &ret_u32(8), Some(&ret_u32(7)), None, None);
    assert_eq!(val_mismatch.agreement, OracleAgreementClass::UnsoundAcceptCritical);
    assert!(val_mismatch.agreement.is_hard_failure());

    // Conservative unsupported / fuel exhaustion preserve forward
    // simulation only, and Leg 3 OutOfFuel agrees with Lean OutOfFuel.
    let fuel = evaluate_fuzz_case(
        &ret_u32(1),
        &ObservedOutcome::OutOfFuel { detail: "fuel".to_owned() },
        Some(&ret_u32(1)),
        Some(&ObservedOutcome::OutOfFuel { detail: "mir-eval fuel".to_owned() }),
        None,
    );
    assert_eq!(fuel.agreement, OracleAgreementClass::ConservativeOverApproxForwardSimOnly);
    assert_eq!(fuel.disclosed_gap, Some(DisclosedGapKind::FuelExhausted));
    assert!(!fuel.is_shrinkable_failure());

    // Lean false-positive UB on UB-free Miri execution flags
    // `is_spurious_lean_ub`, carries no disclosed conservative gap, and
    // triggers a shrinkable gate failure.
    let spurious_ub = evaluate_fuzz_case(
        &ret_u32(1),
        &ObservedOutcome::UndefinedBehavior { detail: "oversized shift".to_owned() },
        Some(&ret_u32(1)),
        None,
        None,
    );
    assert!(spurious_ub.is_spurious_lean_ub);
    assert!(spurious_ub.disclosed_gap.is_none());
    assert!(spurious_ub.is_shrinkable_failure());

    // Miri authority `Unsupported` / `OutOfFuel` must be caught before
    // `capture_rejected` can mask it as conservative.
    let miri_unsup_masked = evaluate_fuzz_case(
        &ObservedOutcome::Unsupported { detail: "foreign call".to_owned() },
        &ObservedOutcome::Unsupported { detail: "capture rejected".to_owned() },
        None,
        None,
        Some("unsupported item"),
    );
    assert_eq!(miri_unsup_masked.agreement, OracleAgreementClass::AuthorityDisagreement);

    // Explicit `ObservedOutcome::Unwound` maps cleanly without substring
    // matching on `AbnormalAbort`.
    let unwound_agree = evaluate_fuzz_case(
        &ObservedOutcome::Panic { detail: "panicked".to_owned() },
        &ObservedOutcome::Unwound { detail: "TerminalOut.unwound".to_owned() },
        Some(&ObservedOutcome::Panic { detail: "panicked".to_owned() }),
        Some(&ObservedOutcome::Unwound { detail: "mir-eval unwound".to_owned() }),
        None,
    );
    assert_eq!(unwound_agree.agreement, OracleAgreementClass::BiFaultEquivAgreement);

    let unsup = evaluate_fuzz_case(
        &ObservedOutcome::AbnormalAbort { detail: "aborted".to_owned() },
        &ObservedOutcome::Unsupported { detail: "abort call".to_owned() },
        Some(&ObservedOutcome::AbnormalAbort { detail: "signal 6".to_owned() }),
        None,
        None,
    );
    assert_eq!(unsup.agreement, OracleAgreementClass::ConservativeOverApproxForwardSimOnly);
    assert_eq!(unsup.disclosed_gap, Some(DisclosedGapKind::UnbridgedSemantics));
    assert_eq!(unsup.rustc_status, RustcCheckStatus::Agreed);

    // Leg 3 mir_eval disagreement with Lean triggers AuthorityDisagreement
    // when the primary Miri-vs-Lean pair agreed.
    let leg3_div =
        evaluate_fuzz_case(&ret_u32(7), &ret_u32(7), Some(&ret_u32(7)), Some(&ret_u32(99)), None);
    assert_eq!(leg3_div.agreement, OracleAgreementClass::AuthorityDisagreement);

    // Primary Miri-vs-Lean P0 unsoundness (`UnsoundAcceptCritical`) and
    // `is_spurious_lean_ub` take precedence over Leg 3 (`anneal-mir-eval`).
    let ub_missed_with_leg3 = evaluate_fuzz_case(
        &ObservedOutcome::UndefinedBehavior { detail: "dividing by zero".to_owned() },
        &ret_u32(0),
        Some(&ret_u32(0)),
        Some(&ObservedOutcome::UndefinedBehavior { detail: "dividing by zero".to_owned() }),
        None,
    );
    assert_eq!(ub_missed_with_leg3.agreement, OracleAgreementClass::UnsoundAcceptCritical);

    let val_mis_with_leg3 =
        evaluate_fuzz_case(&ret_u32(7), &ret_u32(8), Some(&ret_u32(7)), Some(&ret_u32(7)), None);
    assert_eq!(val_mis_with_leg3.agreement, OracleAgreementClass::UnsoundAcceptCritical);

    let spurious_ub_with_leg3 = evaluate_fuzz_case(
        &ret_u32(7),
        &ObservedOutcome::UndefinedBehavior { detail: "overflowing shift".to_owned() },
        Some(&ret_u32(7)),
        Some(&ret_u32(7)),
        None,
    );
    assert!(spurious_ub_with_leg3.is_spurious_lean_ub);
}

#[test]
fn terminal_outcome_and_class_str_contracts() {
    use ObservedOutcome as O;
    use TerminalOutcome as T;
    let ok = |o: O, t| assert_eq!(o.to_terminal_outcome(), Ok(t));
    ok(O::Returned { value: int_u32(3) }, T::Returned { value: int_u32(3) });
    ok(O::Panic { detail: "p".into() }, T::Unwound { detail: "p".into() });
    ok(O::Unwound { detail: "u".into() }, T::Unwound { detail: "u".into() });
    ok(O::AbnormalAbort { detail: "a".into() }, T::Aborted { detail: "a".into() });
    ok(O::UndefinedBehavior { detail: "ub".into() }, T::UndefinedBehavior { detail: "ub".into() });
    ok(O::Unsupported { detail: "s".into() }, T::Unsupported { detail: "s".into() });
    ok(O::InitUnsupported { detail: "i".into() }, T::Unsupported { detail: "i".into() });
    ok(O::OutOfFuel { detail: "f".into() }, T::OutOfFuel { detail: "f".into() });
    assert_eq!(O::ToolError { detail: "e".into() }.to_terminal_outcome(), Err("e".into()));

    for (cls, hard, s) in [
        (OracleAgreementClass::BiFaultEquivAgreement, false, "bi_fault_equiv_agreement"),
        (
            OracleAgreementClass::ConservativeOverApproxForwardSimOnly,
            false,
            "conservative_over_approx_forward_sim_only",
        ),
        (OracleAgreementClass::UnsoundAcceptCritical, true, "unsound_accept_critical"),
        (OracleAgreementClass::AuthorityDisagreement, true, "authority_disagreement"),
    ] {
        assert_eq!((cls.is_hard_failure(), cls.as_str()), (hard, s));
    }
    for (gap, s) in [
        (DisclosedGapKind::SelectedUnitScope, "selected_unit_scope"),
        (DisclosedGapKind::CallerRawPtrAliasing, "caller_raw_ptr_aliasing"),
        (DisclosedGapKind::UnbridgedSemantics, "unbridged_semantics"),
        (DisclosedGapKind::FuelExhausted, "fuel_exhausted"),
    ] {
        assert_eq!(gap.as_str(), s);
    }
}

#[test]
fn check_rustc_against_miri_untested_branches() {
    let panic = ObservedOutcome::Panic { detail: "p".into() };
    let unw = ObservedOutcome::Unwound { detail: "u".into() };
    let abort = ObservedOutcome::AbnormalAbort { detail: "a".into() };
    let tool = ObservedOutcome::ToolError { detail: "t".into() };
    let ub = ObservedOutcome::UndefinedBehavior { detail: "ub".into() };
    let r1 = ret_u32(1);

    assert_eq!(check_rustc_against_miri(&panic, Some(&unw), true), RustcCheckStatus::Agreed);
    assert_eq!(check_rustc_against_miri(&abort, Some(&abort), true), RustcCheckStatus::Agreed);
    assert_eq!(check_rustc_against_miri(&r1, None, true), RustcCheckStatus::NotRun);
    assert_eq!(check_rustc_against_miri(&ub, None, false), RustcCheckStatus::NotRun);
    assert!(matches!(
        check_rustc_against_miri(&panic, Some(&abort), true),
        RustcCheckStatus::Disagreement { .. }
    ));
    assert!(matches!(
        check_rustc_against_miri(&tool, Some(&r1), true),
        RustcCheckStatus::Disagreement { ref detail } if detail.contains("Miri tool error")
    ));
    assert!(matches!(
        check_rustc_against_miri(&r1, Some(&tool), true),
        RustcCheckStatus::Disagreement { ref detail } if detail.contains("compiled rustc tool error")
    ));
}

#[test]
fn evaluate_fuzz_case_untested_matrix_and_leg3_edges() {
    let r1 = ret_u32(1);
    let panic = ObservedOutcome::Panic { detail: "p".into() };
    let abort = ObservedOutcome::AbnormalAbort { detail: "a".into() };
    let ub = ObservedOutcome::UndefinedBehavior { detail: "ub".into() };
    let tool = ObservedOutcome::ToolError { detail: "t".into() };
    let init_u = ObservedOutcome::InitUnsupported { detail: "i".into() };
    let fuel = ObservedOutcome::OutOfFuel { detail: "f".into() };
    let eval = |m, l, e, c| evaluate_fuzz_case(m, l, None, e, c);

    let eq_abort = eval(&abort, &abort, None, None);
    assert_eq!(eq_abort.agreement, OracleAgreementClass::BiFaultEquivAgreement);
    assert!(!eq_abort.agreement.is_hard_failure());
    for (m, l, e, c) in [
        (&tool, &r1, None, Some("cap")),
        (&r1, &tool, None, None),
        (&r1, &init_u, None, None),
        (&r1, &r1, Some(&tool), None),
        (&r1, &fuel, Some(&r1), None),
    ] {
        assert_eq!(eval(m, l, e, c).agreement, OracleAgreementClass::AuthorityDisagreement);
    }
    for (m, l) in [
        (&ub, &panic),
        (&ub, &abort),
        (&panic, &r1),
        (&abort, &r1),
        (&panic, &abort),
        (&abort, &panic),
        (&r1, &panic),
        (&r1, &abort),
    ] {
        assert_eq!(eval(m, l, None, None).agreement, OracleAgreementClass::UnsoundAcceptCritical);
    }
    let sp = eval(&panic, &ub, None, None);
    assert!((sp.is_spurious_lean_ub, sp.is_shrinkable_failure()) == (true, true));
}
