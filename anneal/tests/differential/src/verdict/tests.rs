// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for the verdict algebra, canonical MIR values, and suite metrics.

use super::*;

mod metrics_and_encoding;
mod stage2_fuzz;
mod ub_and_leg3_precedence;

pub(super) fn int_u32(v: u32) -> MirValue {
    MirValue::Int { int_kind: IntKind::U32, bits: u128::from(v) }
}

pub(super) fn ret_u32(v: u32) -> ObservedOutcome {
    ObservedOutcome::Returned { value: int_u32(v) }
}

#[test]
fn pass_agreement_and_mismatch_classified() {
    let ok = evaluate_case(
        Expectation::Pass,
        Some(&int_u32(42)),
        None,
        None,
        &ret_u32(42),
        &ret_u32(42),
        Some(&ret_u32(42)),
    );
    assert_eq!(ok, Verdict::AgreeValue { value: int_u32(42) });
    assert!(ok.is_ok());

    let mismatch = evaluate_case(
        Expectation::Pass,
        Some(&int_u32(42)),
        None,
        None,
        &ret_u32(42),
        &ret_u32(43),
        None,
    );
    assert!(matches!(mismatch, Verdict::ValueMismatch { .. }));
    assert!(!mismatch.is_ok());

    let leg3_div = evaluate_case(
        Expectation::Pass,
        Some(&int_u32(42)),
        None,
        None,
        &ret_u32(42),
        &ret_u32(42),
        Some(&ret_u32(99)),
    );
    assert!(matches!(leg3_div, Verdict::LegDivergence { .. }));
    assert!(!leg3_div.is_ok());
}

#[test]
fn missed_ub_or_panic_is_unsound() {
    let missed_ub = evaluate_case(
        Expectation::UnsupportedControl,
        None,
        None,
        None,
        &ObservedOutcome::UndefinedBehavior { detail: "div by zero".to_owned() },
        &ret_u32(0),
        None,
    );
    assert!(matches!(missed_ub, Verdict::UnsoundMissedFault { .. }));
    assert!(!missed_ub.is_ok());

    let missed_panic = evaluate_case(
        Expectation::Pass,
        None,
        None,
        None,
        &ObservedOutcome::Panic { detail: "panicked at explicit panic".to_owned() },
        &ret_u32(0),
        None,
    );
    assert!(matches!(missed_panic, Verdict::UnsoundMissedFault { .. }));
    assert!(!missed_panic.is_ok());

    let unexpected_unwind = evaluate_case(
        Expectation::Pass,
        None,
        None,
        None,
        &ObservedOutcome::Panic { detail: "panicked at explicit panic".to_owned() },
        &ObservedOutcome::AbnormalAbort { detail: "TerminalOut.unwound".to_owned() },
        Some(&ObservedOutcome::AbnormalAbort { detail: "unwound".to_owned() }),
    );
    assert!(matches!(unexpected_unwind, Verdict::LegDivergence { .. }));
    assert!(!unexpected_unwind.is_ok());
}

#[test]
fn conservative_unsupported_requires_step_time_and_control_expectation() {
    let disallowed = evaluate_case(
        Expectation::Pass,
        Some(&int_u32(1)),
        None,
        None,
        &ret_u32(1),
        &ObservedOutcome::Unsupported { detail: "unmodeled call".to_owned() },
        None,
    );
    assert!(matches!(disallowed, Verdict::ConservativeRejection { .. }));
    assert!(!disallowed.is_ok());

    let init_rej = evaluate_case(
        Expectation::UnsupportedControl,
        None,
        None,
        None,
        &ObservedOutcome::AbnormalAbort { detail: "aborted".to_owned() },
        &ObservedOutcome::InitUnsupported { detail: "initStateBy unsupported".to_owned() },
        Some(&ObservedOutcome::Unsupported { detail: "init".to_owned() }),
    );
    assert!(matches!(init_rej, Verdict::LegDivergence { .. }));
    assert!(!init_rej.is_ok());

    let allowed = evaluate_case(
        Expectation::UnsupportedControl,
        None,
        None,
        Some(ExpectedMiriOutcome::AbnormalAbort),
        &ObservedOutcome::AbnormalAbort { detail: "aborted".to_owned() },
        &ObservedOutcome::Unsupported { detail: "unsupported terminator".to_owned() },
        Some(&ObservedOutcome::Unsupported { detail: "unsupported terminator".to_owned() }),
    );
    assert!(matches!(allowed, Verdict::SoundConservativeAbstraction { .. }));
    assert!(allowed.is_ok());

    let wrong_miri_pin = evaluate_case(
        Expectation::UnsupportedControl,
        None,
        None,
        Some(ExpectedMiriOutcome::AbnormalAbort),
        &ret_u32(2),
        &ObservedOutcome::Unsupported { detail: "unsupported terminator".to_owned() },
        None,
    );
    assert!(matches!(wrong_miri_pin, Verdict::LegDivergence { .. }));
    assert!(!wrong_miri_pin.is_ok());

    let miri_init_err = evaluate_case(
        Expectation::UnsupportedControl,
        None,
        None,
        None,
        &ObservedOutcome::InitUnsupported { detail: "unexpected Miri init error".to_owned() },
        &ObservedOutcome::Unsupported { detail: "unsupported terminator".to_owned() },
        None,
    );
    assert!(matches!(miri_init_err, Verdict::LegDivergence { .. }));
    assert!(!miri_init_err.is_ok());
}

#[test]
fn ub_cause_substring_and_false_positive_checked() {
    ub_and_leg3_precedence::ub_cause_substring_and_false_positive_checked();
}

#[test]
fn red_flags_reject_empty_missing_polarities_or_zero_kernel_checks() {
    metrics_and_encoding::red_flags_reject_empty_missing_polarities_or_zero_kernel_checks();
}

#[test]
fn observed_outcome_json_has_no_duplicate_kind_keys_and_round_trips() {
    metrics_and_encoding::observed_outcome_json_has_no_duplicate_kind_keys_and_round_trips();
}

#[test]
fn scalar_range_validation_enforced() {
    metrics_and_encoding::scalar_range_validation_enforced();
}

#[test]
fn stage2_fuzz_agreement_taxonomy_and_rustc_ub_authority_rule() {
    stage2_fuzz::stage2_fuzz_agreement_taxonomy_and_rustc_ub_authority_rule();
}

#[test]
fn primary_miri_vs_lean_failures_take_precedence_over_leg3_disagreement() {
    ub_and_leg3_precedence::primary_miri_vs_lean_failures_take_precedence_over_leg3_disagreement();
}
