// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit tests for fuzz failure-signature normalization and discrimination.

use super::{tests::make_case, *};
use crate::verdict::{IntKind, evaluate_fuzz_case};

pub(super) fn failure_signature_rejects_tool_errors_and_separates_mismatch_modes() {
    let ret_7 =
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } };
    let ret_8 =
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 8 } };
    let ub_div0 = ObservedOutcome::UndefinedBehavior {
        detail: "Undefined Behavior: dividing by zero".to_owned(),
    };
    let ub_min_ovf = ObservedOutcome::UndefinedBehavior {
        detail: "Undefined Behavior: overflow in signed remainder".to_owned(),
    };
    let tool_err = ObservedOutcome::ToolError { detail: "timeout".to_owned() };

    let mut val_mis =
        make_case(GenCategory::SafeAdmitted, ret_7.clone(), ret_8.clone(), Some(ret_7.clone()));
    // Differing UB/Unwound/Unsupported detail strings between Lean and
    // `anneal-mir-eval` must NOT set `mir_eval_mismatch`.
    val_mis.lean = ObservedOutcome::Unwound { detail: "TerminalOut.unwound".to_owned() };
    val_mis.mir_eval = Some(ObservedOutcome::Unwound { detail: "mir_eval::unwound".to_owned() });
    val_mis.evaluation = evaluate_fuzz_case(
        &val_mis.miri,
        &val_mis.lean,
        val_mis.rustc.as_ref(),
        val_mis.mir_eval.as_ref(),
        None,
    );

    let missed_div0 = make_case(
        GenCategory::TargetedUbProbe,
        ub_div0.clone(),
        ret_7.clone(),
        Some(ret_7.clone()),
    );
    let missed_ovf =
        make_case(GenCategory::TargetedUbProbe, ub_min_ovf, ret_7.clone(), Some(ret_7.clone()));
    let spurious_ub =
        make_case(GenCategory::SafeAdmitted, ret_7.clone(), ub_div0.clone(), Some(ret_7.clone()));
    let miri_tool_fail = make_case(GenCategory::SafeAdmitted, tool_err, ret_7.clone(), None);

    let sig_val = failure_signature_of(&val_mis).expect("spurious unwind signature");
    assert!(
        sig_val.mir_eval_mismatch.is_none(),
        "matching Unwound legs must agree despite detail text"
    );
    let sig_div0 = failure_signature_of(&missed_div0).expect("missed div0 UB signature");
    let sig_ovf = failure_signature_of(&missed_ovf).expect("missed signed overflow signature");
    let sig_spur = failure_signature_of(&spurious_ub).expect("spurious UB signature");
    assert_ne!(sig_val, sig_div0, "value/unwind mismatch must never shrink to missed UB");
    assert_ne!(
        sig_div0, sig_ovf,
        "signed overflow UB must not drift into division-by-zero UB during shrinking"
    );
    assert_ne!(sig_val, sig_spur);
    assert!(
        failure_signature_of(&miri_tool_fail).is_none(),
        "ToolError must never match a shrink signature"
    );

    // When Miri hits UB, a host `rustc` timeout/trap (`ToolError` masked as
    // `IgnoredDueToMiriUb`) must still yield a shrinkable UB signature.
    let ub_with_rustc_hang = make_case(
        GenCategory::TargetedUbProbe,
        ub_div0,
        ret_7,
        Some(ObservedOutcome::ToolError { detail: "host UB timed out".to_owned() }),
    );
    assert!(
        failure_signature_of(&ub_with_rustc_hang).is_some(),
        "ignored rustc ToolError on Miri UB must remain shrinkable"
    );
}

pub(super) fn failure_signature_preserves_secondary_leg_mismatch_subtypes() {
    let ret_7 =
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } };
    let ret_8 =
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 8 } };
    let panic_out = ObservedOutcome::Panic { detail: "panicked at shrink probe".to_owned() };
    let abort_out = ObservedOutcome::AbnormalAbort { detail: "SIGABRT".to_owned() };

    // Leg 0 (`rustc`) compiled-value mismatch must stay distinct from
    // compiled panic/unwind and compiled abort while Miri and Lean return.
    let rustc_val_mis =
        make_case(GenCategory::SafeAdmitted, ret_7.clone(), ret_7.clone(), Some(ret_8.clone()));
    let rustc_panic_mis =
        make_case(GenCategory::SafeAdmitted, ret_7.clone(), ret_7.clone(), Some(panic_out.clone()));
    let rustc_abort_mis =
        make_case(GenCategory::SafeAdmitted, ret_7.clone(), ret_7.clone(), Some(abort_out.clone()));
    let sig_rustc_val =
        failure_signature_of(&rustc_val_mis).expect("rustc value mismatch signature");
    let sig_rustc_panic =
        failure_signature_of(&rustc_panic_mis).expect("rustc panic mismatch signature");
    let sig_rustc_abort =
        failure_signature_of(&rustc_abort_mis).expect("rustc abort mismatch signature");
    assert_eq!(sig_rustc_val.rustc_mismatch, Some(SecondaryMismatchKind::ReturnedValue));
    assert_ne!(sig_rustc_val, sig_rustc_panic);
    assert_ne!(sig_rustc_val, sig_rustc_abort);
    assert_ne!(sig_rustc_panic, sig_rustc_abort);

    // Leg 3 (`anneal-mir-eval`) return-value mismatch, unwind, UB buckets,
    // step-time unsupported, init-unsupported, and out-of-fuel must all
    // yield pairwise-distinct shrink signatures.
    let make_mir_eval_case = |ev: ObservedOutcome| {
        let mut c =
            make_case(GenCategory::SafeAdmitted, ret_7.clone(), ret_7.clone(), Some(ret_7.clone()));
        c.evaluation = evaluate_fuzz_case(&c.miri, &c.lean, c.rustc.as_ref(), Some(&ev), None);
        c.mir_eval = Some(ev);
        failure_signature_of(&c).expect("mir_eval mismatch must be shrinkable")
    };
    let mir_eval_sigs = [
        make_mir_eval_case(ret_8),
        make_mir_eval_case(panic_out),
        make_mir_eval_case(abort_out),
        make_mir_eval_case(ObservedOutcome::UndefinedBehavior {
            detail: "dividing by zero".to_owned(),
        }),
        make_mir_eval_case(ObservedOutcome::UndefinedBehavior {
            detail: "overflow in signed remainder".to_owned(),
        }),
        make_mir_eval_case(ObservedOutcome::Unsupported { detail: "unsupported".to_owned() }),
        make_mir_eval_case(ObservedOutcome::InitUnsupported { detail: "init".to_owned() }),
        make_mir_eval_case(ObservedOutcome::OutOfFuel { detail: "fuel".to_owned() }),
    ];
    assert_eq!(mir_eval_sigs[0].mir_eval_mismatch, Some(SecondaryMismatchKind::ReturnedValue));
    for i in 0..mir_eval_sigs.len() {
        for j in (i + 1)..mir_eval_sigs.len() {
            assert_ne!(
                mir_eval_sigs[i], mir_eval_sigs[j],
                "mir_eval mismatch subtype {i} and {j} collided"
            );
        }
    }

    // Spurious Lean UB failures preserve normalized `lean_ub_bucket` so an
    // oversized-shift false positive cannot shrink into division-by-zero,
    // and primary `UnsoundAcceptCritical` cases ignore secondary Leg-3
    // `mir_eval` UB buckets in `FailureSignature`.
    let ret_val =
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } };
    let spurious_shift = make_case(
        GenCategory::SafeAdmitted,
        ret_val.clone(),
        ObservedOutcome::UndefinedBehavior { detail: "overflowing shift".to_owned() },
        Some(ret_val.clone()),
    );
    let spurious_div0 = make_case(
        GenCategory::SafeAdmitted,
        ret_val.clone(),
        ObservedOutcome::UndefinedBehavior { detail: "dividing by zero".to_owned() },
        Some(ret_val.clone()),
    );
    let sig_shift = failure_signature_of(&spurious_shift).unwrap();
    let sig_div0 = failure_signature_of(&spurious_div0).unwrap();
    assert_eq!(sig_shift.lean_ub_bucket, Some(MiriUbBucket::OversizedShift));
    assert_eq!(sig_div0.lean_ub_bucket, Some(MiriUbBucket::DivisionByZero));
    assert_ne!(sig_shift, sig_div0);

    let mut primary_unsound_with_leg3 = make_case(
        GenCategory::TargetedUbProbe,
        ObservedOutcome::UndefinedBehavior { detail: "dividing by zero".to_owned() },
        ret_val.clone(),
        Some(ret_val.clone()),
    );
    let leg3_ub = ObservedOutcome::UndefinedBehavior { detail: "dividing by zero".to_owned() };
    primary_unsound_with_leg3.evaluation = evaluate_fuzz_case(
        &primary_unsound_with_leg3.miri,
        &primary_unsound_with_leg3.lean,
        primary_unsound_with_leg3.rustc.as_ref(),
        Some(&leg3_ub),
        None,
    );
    primary_unsound_with_leg3.mir_eval = Some(leg3_ub);
    let sig_primary = failure_signature_of(&primary_unsound_with_leg3).unwrap();
    assert_eq!(sig_primary.agreement, OracleAgreementClass::UnsoundAcceptCritical);
    assert_eq!(sig_primary.mir_eval_mismatch, None);
}

#[test]
fn miri_ub_bucket_terminal_tag_and_ub_free_classification() {
    use MiriUbBucket as B;
    use ObservedOutcome as O;
    use TerminalKindTag as K;
    use TerminalOutcome as T;
    assert_eq!(B::classify("DIVISOR of ZERO"), B::DivisionByZero);
    assert_eq!(B::classify("dividing MIN by -1"), B::SignedDivOverflow);
    assert_eq!(B::classify("ARITHMETIC overflow"), B::ArithmeticOverflow);
    assert_eq!(B::classify("OVERFLOWING shift"), B::OversizedShift);
    assert_eq!(B::classify("entered UNREACHABLE code"), B::Unreachable);
    assert_eq!(B::classify("invalid discriminant"), B::InvalidValue);
    assert_eq!(B::classify("reading uninit data"), B::Uninitialized);
    assert_eq!(B::classify("dangling pointer"), B::Other);

    let u1 = MirValue::Int { int_kind: IntKind::U32, bits: 1 };
    let z = String::new;
    assert_eq!(K::from_terminal(&T::Returned { value: u1 }), K::Returned);
    assert_eq!(K::from_terminal(&T::Unwound { detail: z() }), K::Unwound);
    assert_eq!(K::from_terminal(&T::Aborted { detail: z() }), K::Aborted);
    assert_eq!(K::from_terminal(&T::UndefinedBehavior { detail: z() }), K::UndefinedBehavior);
    assert_eq!(K::from_terminal(&T::Unsupported { detail: z() }), K::Unsupported);
    assert_eq!(K::from_terminal(&T::OutOfFuel { detail: z() }), K::OutOfFuel);

    let f = is_miri_ub_free_outcome;
    assert!(f(&O::Returned { value: MirValue::Unit }));
    assert!(f(&O::Panic { detail: z() }));
    assert!(f(&O::Unwound { detail: z() }));
    assert!(f(&O::AbnormalAbort { detail: z() }));
    assert!(!f(&O::UndefinedBehavior { detail: z() }));
    assert!(!f(&O::Unsupported { detail: z() }));
    assert!(!f(&O::InitUnsupported { detail: z() }));
    assert!(!f(&O::OutOfFuel { detail: z() }));
    assert!(!f(&O::ToolError { detail: z() }));
}

#[test]
fn report_tool_error_rustc_resolution_and_minimized_verification() {
    let r1 = ObservedOutcome::Returned { value: MirValue::Unit };
    let tool = ObservedOutcome::ToolError { detail: "io".into() };
    let clean = make_case(GenCategory::SafeAdmitted, r1.clone(), r1.clone(), Some(r1.clone()));
    let has_e = report_has_any_tool_error;
    assert!(!has_e(&clean));
    assert!(has_e(&FuzzCaseReport { miri: tool.clone(), ..clean.clone() }));
    assert!(has_e(&FuzzCaseReport { rustc: Some(tool.clone()), ..clean.clone() }));
    assert!(has_e(&FuzzCaseReport { mir_eval: Some(tool.clone()), ..clean.clone() }));
    let mut lean_cap = make_case(GenCategory::SafeAdmitted, r1.clone(), tool, Some(r1.clone()));
    assert!(has_e(&lean_cap));
    lean_cap.capture_rejected = Some("cap".into());
    assert!(!has_e(&lean_cap));

    let map = BTreeMap::from([("k0".into(), (r1, Some("ev".into())))]);
    assert_eq!(resolve_rustc_case_outcome(None, "k0"), (None, None, false));
    assert_eq!(resolve_rustc_case_outcome(Some(&map), "k0").1.as_deref(), Some("ev"));
    assert!(resolve_rustc_case_outcome(Some(&map), "k1").2);
    let min_v = FuzzMinimizedVerification::from_case_report(lean_cap);
    assert_eq!(min_v.capture_rejected.as_deref(), Some("cap"));
}

#[test]
fn validate_options_and_report_is_passing_boundaries() {
    let r1 = ObservedOutcome::Returned { value: MirValue::Unit };
    let c_ok = make_case(GenCategory::SafeAdmitted, r1.clone(), r1.clone(), Some(r1));
    let val = validate_fuzz_options;
    assert!(val(&FuzzOptions::default()).is_ok());
    assert!(val(&FuzzOptions { cases: 0, ..Default::default() }).is_err());
    assert!(val(&FuzzOptions { min_admission_rate: 1.1, ..Default::default() }).is_err());
    let p = Some("a".into());
    assert!(
        val(&FuzzOptions { mir_eval_bin: p.clone(), mir_eval_manifest: p, ..Default::default() })
            .is_err()
    );

    let rep: FuzzReport = serde_json::from_value(serde_json::json!({
        "schema": "s", "alpha_notice": "a", "mir_dialect": "profile_v1", "seed": 1,
        "capture_bin_source": "b", "capture_bin_sha256": "0", "prebuilt_overlay": "o",
        "legs": ["rustc_compiled"], "min_admission_rate": 0.9, "gate_error": null,
        "metrics": compute_fuzz_metrics(std::slice::from_ref(&c_ok), 0.1), "cases": [c_ok],
    }))
    .unwrap();
    assert!(rep.is_passing());
    assert!(!FuzzReport { mir_dialect: "profile_v2".into(), ..rep.clone() }.is_passing());
    assert!(!FuzzReport { gate_error: Some("e".into()), ..rep.clone() }.is_passing());
    assert!(!FuzzReport { min_admission_rate: 1.01, ..rep }.is_passing());
}
