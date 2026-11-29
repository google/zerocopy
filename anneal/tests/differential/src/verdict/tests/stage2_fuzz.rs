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
