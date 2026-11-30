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

#[test]
fn evaluate_case_pass_expected_value_abort_panic_and_tool_error_matrix() {
    let (r0, r1, r2, r5) = (ret_u32(0), ret_u32(1), ret_u32(2), ret_u32(5));
    let (i5, i7) = (int_u32(5), int_u32(7));
    let panic = ObservedOutcome::Panic { detail: "boom".to_owned() };
    let abort = ObservedOutcome::AbnormalAbort { detail: "sigabrt".to_owned() };
    let unwound = ObservedOutcome::Unwound { detail: "unwind".to_owned() };
    let ub = ObservedOutcome::UndefinedBehavior { detail: "ub".to_owned() };
    let tool = ObservedOutcome::ToolError { detail: "io".to_owned() };
    let fuel = ObservedOutcome::OutOfFuel { detail: "step".to_owned() };
    let init_u = ObservedOutcome::InitUnsupported { detail: "init".to_owned() };

    let eval = |exp, er, m, l, e| evaluate_case(exp, er, None, None, m, l, e);
    assert_eq!(
        eval(Expectation::Pass, Some(&i7), &r5, &r5, None),
        Verdict::ValueMismatch {
            expected: Some(int_u32(7)),
            miri: int_u32(5),
            lean: Box::new(ret_u32(5)),
        }
    );
    assert_eq!(
        eval(Expectation::Pass, Some(&i5), &r5, &r5, None),
        Verdict::AgreeValue { value: int_u32(5) }
    );
    for m in [&panic, &abort, &unwound] {
        assert!(matches!(
            eval(Expectation::Pass, None, m, &r0, Some(&tool)),
            Verdict::UnsoundMissedFault { .. }
        ));
    }
    for (exp, m, l) in [
        (Expectation::Ub, &r5, &r5),
        (Expectation::Pass, &init_u, &r5),
        (Expectation::Pass, &ub, &ub),
        (Expectation::Pass, &panic, &ub),
        (Expectation::Pass, &panic, &panic),
        (Expectation::Pass, &abort, &abort),
        (Expectation::Pass, &unwound, &unwound),
    ] {
        let v = eval(exp, None, m, l, None);
        assert!(matches!(v, Verdict::LegDivergence { .. }), "{v:?}");
        assert!(!v.is_ok());
    }
    for (m, l, e, pfx) in [
        (&tool, &r1, None, "tool error: "),
        (&r1, &fuel, None, "out of fuel: "),
        (&r1, &r1, Some(&tool), "tool error: "),
        (&r1, &r1, Some(&fuel), "out of fuel: "),
    ] {
        let v = eval(Expectation::Pass, None, m, l, e);
        let ok = matches!(v, Verdict::LegDivergence { ref detail } if detail.starts_with(pfx));
        assert!(ok, "{v:?}");
    }
    assert!(matches!(
        eval(Expectation::Pass, None, &r1, &r2, Some(&tool)),
        Verdict::ValueMismatch { .. }
    ));
}

#[test]
fn evaluate_case_init_unsupported_vs_unsupported_and_expected_miri_boundaries() {
    let init_u = ObservedOutcome::InitUnsupported { detail: "init".to_owned() };
    let step_u = ObservedOutcome::Unsupported { detail: "step".to_owned() };
    let panic = ObservedOutcome::Panic { detail: "panic".to_owned() };
    let abort = ObservedOutcome::AbnormalAbort { detail: "abort".to_owned() };
    let unwound = ObservedOutcome::Unwound { detail: "unwound".to_owned() };
    let ub = ObservedOutcome::UndefinedBehavior { detail: "ub".to_owned() };

    let uc = Expectation::UnsupportedControl;
    for exp in [Expectation::Pass, Expectation::Ub, uc] {
        let v = evaluate_case(exp, None, None, None, &ret_u32(1), &init_u, Some(&step_u));
        assert!(matches!(v, Verdict::LegDivergence { .. }), "{v:?}");
    }
    for exp in [Expectation::Pass, Expectation::Ub] {
        let v = evaluate_case(exp, None, None, None, &ret_u32(1), &step_u, None);
        assert!(matches!(v, Verdict::ConservativeRejection { .. }), "{v:?}");
        assert!(!v.is_ok());
    }
    for (pin, m) in [
        (Some(ExpectedMiriOutcome::Returned), &ret_u32(1)),
        (Some(ExpectedMiriOutcome::Ub), &ub),
        (Some(ExpectedMiriOutcome::Panic), &panic),
        (Some(ExpectedMiriOutcome::AbnormalAbort), &abort),
        (None, &unwound),
        (Some(ExpectedMiriOutcome::Unsupported), &step_u),
    ] {
        let v = evaluate_case(uc, None, None, pin, m, &step_u, Some(&step_u));
        assert!(matches!(v, Verdict::SoundConservativeAbstraction { .. }), "{v:?}");
        assert!(v.is_ok());
    }
    for (pin, m, e) in [
        (Some(ExpectedMiriOutcome::Returned), &panic, Some(&step_u)),
        (None, &init_u, Some(&step_u)),
        (None, &ret_u32(1), Some(&ret_u32(1))),
    ] {
        let v = evaluate_case(uc, None, None, pin, m, &step_u, e);
        assert!(matches!(v, Verdict::LegDivergence { .. }), "{v:?}");
    }
}

#[test]
fn suite_metrics_from_outcomes_and_verdict_is_ok_all_variants() {
    let pass = Verdict::AgreeValue { value: int_u32(1) };
    let ub = Verdict::AgreeUndefinedBehavior;
    let cons_ok = Verdict::SoundConservativeAbstraction {
        miri: Box::new(ret_u32(1)),
        lean_detail: "step".to_owned(),
    };
    let missed = Verdict::UnsoundMissedFault {
        miri: Box::new(ObservedOutcome::Panic { detail: "p".to_owned() }),
        lean: Box::new(ret_u32(0)),
    };
    let mismatch = Verdict::ValueMismatch {
        expected: Some(int_u32(2)),
        miri: int_u32(1),
        lean: Box::new(ret_u32(3)),
    };
    let cons_rej = Verdict::ConservativeRejection { detail: "rej".to_owned() };
    let div = Verdict::LegDivergence { detail: "div".to_owned() };

    let cases = [
        (&pass, true),
        (&ub, true),
        (&cons_ok, true),
        (&missed, false),
        (&mismatch, false),
        (&cons_rej, false),
        (&div, false),
    ];
    for (v, ok) in cases {
        assert_eq!(v.is_ok(), ok, "{v:?}");
    }

    let mut items: Vec<_> = cases.iter().map(|(v, _)| (*v, true)).collect();
    items.extend([(&pass, false), (&ub, false)]);
    assert_eq!(
        SuiteMetrics::from_outcomes(items),
        SuiteMetrics {
            compared_count: 9,
            pass_agreed_count: 2,
            ub_agreed_count: 2,
            conservative_unsupported_count: 1,
            kernel_checked_pass_count: 1,
            kernel_checked_ub_count: 1,
            unsound_missed_fault_count: 1,
            value_mismatch_count: 1,
            unexpected_conservative_count: 1,
            leg_divergence_count: 1,
        }
    );
}
