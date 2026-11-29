// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for UB cause matching, spurious-UB rejection, and primary-vs-Leg-3
//! failure precedence.

use super::*;

pub(super) fn ub_cause_substring_and_false_positive_checked() {
    let wrong_cause = evaluate_case(
        Expectation::Ub,
        None,
        Some("overflow in signed division"),
        None,
        &ObservedOutcome::UndefinedBehavior {
            detail: "error: Undefined Behavior: dividing by zero".to_owned(),
        },
        &ObservedOutcome::UndefinedBehavior { detail: "undefined".to_owned() },
        None,
    );
    assert!(matches!(wrong_cause, Verdict::LegDivergence { .. }));

    let right_cause = evaluate_case(
        Expectation::Ub,
        None,
        Some("dividing by zero"),
        None,
        &ObservedOutcome::UndefinedBehavior {
            detail: "error: Undefined Behavior: dividing by zero".to_owned(),
        },
        &ObservedOutcome::UndefinedBehavior { detail: "undefined".to_owned() },
        None,
    );
    assert_eq!(right_cause, Verdict::AgreeUndefinedBehavior);

    let false_pos = evaluate_case(
        Expectation::Pass,
        Some(&int_u32(7)),
        None,
        None,
        &ret_u32(7),
        &ObservedOutcome::UndefinedBehavior { detail: "spurious UB".to_owned() },
        None,
    );
    assert!(matches!(false_pos, Verdict::LegDivergence { .. }));
    assert!(!false_pos.is_ok());
}

pub(super) fn primary_miri_vs_lean_failures_take_precedence_over_leg3_disagreement() {
    // Missed Miri UB in Lean must stay `UnsoundMissedFault` even when Leg 3
    // (`anneal-mir-eval`) agrees with Miri (disagreeing with Lean).
    let missed_ub = evaluate_case(
        Expectation::Ub,
        None,
        Some("dividing by zero"),
        None,
        &ObservedOutcome::UndefinedBehavior {
            detail: "Undefined Behavior: dividing by zero".to_owned(),
        },
        &ret_u32(0),
        Some(&ObservedOutcome::UndefinedBehavior { detail: "ub".to_owned() }),
    );
    assert!(matches!(missed_ub, Verdict::UnsoundMissedFault { .. }), "{missed_ub:?}");

    // Value mismatch between Miri and Lean must stay `ValueMismatch` even
    // when Leg 3 agrees with Miri.
    let val_mismatch = evaluate_case(
        Expectation::Pass,
        Some(&int_u32(7)),
        None,
        None,
        &ret_u32(7),
        &ret_u32(9),
        Some(&ret_u32(7)),
    );
    assert!(matches!(val_mismatch, Verdict::ValueMismatch { .. }), "{val_mismatch:?}");

    // Disallowed step-time `.unsupported` in Lean must stay
    // `ConservativeRejection` even when Leg 3 returned a value.
    let cons_rej = evaluate_case(
        Expectation::Pass,
        Some(&int_u32(7)),
        None,
        None,
        &ret_u32(7),
        &ObservedOutcome::Unsupported { detail: "step unsupported".to_owned() },
        Some(&ret_u32(7)),
    );
    assert!(matches!(cons_rej, Verdict::ConservativeRejection { .. }), "{cons_rej:?}");

    // When Miri and Lean agree, a Leg 3 disagreement still triggers
    // `LegDivergence`.
    let leg3_div = evaluate_case(
        Expectation::Pass,
        Some(&int_u32(7)),
        None,
        None,
        &ret_u32(7),
        &ret_u32(7),
        Some(&ret_u32(9)),
    );
    assert!(matches!(leg3_div, Verdict::LegDivergence { .. }), "{leg3_div:?}");
}
