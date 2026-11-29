// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for shrinker failure signatures, fixed points, and fuzzers.

use anneal_itree_diff::fuzzer::MAX_FUZZ_PROGRAM_STEPS;

use super::*;

pub(super) fn run_shrinker_pins_failure_signature_and_reaches_combined_fixed_point() {
    let seq = vec![1, 2, 3, 4, 5, 6, 7, 8, 9];
    let pred = |s: &[i32]| {
        let p3 = s.iter().position(|&x| x == 3);
        let p7 = s.iter().position(|&x| x == 7);
        matches!((p3, p7), (Some(a), Some(b)) if a < b)
    };
    let out1 = shrink_sequence_1_minimal(&seq, pred);
    let out2 = shrink_sequence_1_minimal(&seq, pred);
    assert_eq!(out1, out2);
    assert_eq!(out1.minimized, vec![3, 7]);

    // Verify ShrinkFailureSignature rejects ToolError and separates missed_ub
    // from terminal_outcome_mismatch.
    let ub_leg = AuthorityRunResult {
        authority: "miri".to_string(),
        outcome: TerminalOutcome::FaultUb { detail: "ub".to_string() },
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 1,
        post_only_mem_digest: false,
        entry_mem_digest: None,
    };
    let ret_leg = AuthorityRunResult {
        authority: "lean".to_string(),
        outcome: TerminalOutcome::Returned {
            ret: TraceVal::u32(1),
            mem_digest: compute_boundary_mem_digest(&[]),
        },
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 1,
        post_only_mem_digest: false,
        entry_mem_digest: None,
    };
    let tool_err_leg = AuthorityRunResult::tool_error("lean", "timeout");
    let missed_ub_sig = ShrinkFailureSignature::from_verdict_and_legs(
        &TraceVerdict::UnsoundAccept { detail: "miri detected UB while lean accepted".to_string() },
        Some(&ub_leg),
        Some(&ret_leg),
    )
    .unwrap();
    let val_mismatch_sig = ShrinkFailureSignature::from_verdict_and_legs(
        &TraceVerdict::UnsoundAccept { detail: "terminal outcome mismatch".to_string() },
        Some(&ret_leg),
        Some(&ret_leg),
    )
    .unwrap();
    assert_ne!(missed_ub_sig, val_mismatch_sig);
    let twin_o0_o2_sig = ShrinkFailureSignature::from_verdict_and_legs(
        &TraceVerdict::UnsoundAccept {
            detail: "metamorphic_duality: source-inlined twin rustc O0 vs O2 mismatch: None"
                .to_string(),
        },
        Some(&ret_leg),
        Some(&ret_leg),
    )
    .unwrap();
    assert_eq!(twin_o0_o2_sig.mismatch_category, "metamorphic_duality");
    assert_eq!(twin_o0_o2_sig.metamorphic_relations, vec!["inlined_rustc_o0_vs_o2"]);

    // Distinct metamorphic failure relations and distinct twin-leg outcome
    // summaries MUST produce distinct `ShrinkFailureSignature`s under
    // `from_case_report`, so shrinking never drifts between e.g.
    // `lean_called_vs_inlined` and `inlined_rustc_o0_vs_o2` or `returned` vs
    // `unwound` twin legs.
    let ok_dual = RustcDualResult {
        o0: ret_leg.clone(),
        o2: ret_leg.clone(),
        parity_ok: true,
        skipped_for_ub: false,
        mismatch_detail: None,
    };
    let mut bad_twin_dual = ok_dual.clone();
    bad_twin_dual.parity_ok = false;
    bad_twin_dual.mismatch_detail = Some("O0 != O2".to_string());
    let mut ret_two_leg = ret_leg.clone();
    ret_two_leg.outcome = TerminalOutcome::Returned {
        ret: TraceVal::u32(2),
        mem_digest: compute_boundary_mem_digest(&[]),
    };
    let mut unwound_leg = ret_leg.clone();
    unwound_leg.outcome = TerminalOutcome::Unwound { mem_digest: compute_boundary_mem_digest(&[]) };

    let mk_meta_report = |receipt: MetamorphicDualityReceipt| CaseReport {
        case_id: "meta_sig".to_string(),
        category: CaseCategory::FuzzGenerated,
        expected_class: ExpectedCaseClass::Agree,
        verdict: TraceVerdict::UnsoundAccept { detail: receipt.detail.clone() },
        expectation_violation: None,
        rustc_dual: ok_dual.clone(),
        miri: Some(ret_leg.clone()),
        lean: Some(ret_leg.clone()),
        lean_strict_probe: None,
        mir_eval: None,
        metamorphic: Some(receipt),
    };
    let rec_lean_twin = evaluate_metamorphic_duality(
        &ok_dual,
        Some(&ret_leg),
        &ret_leg,
        &ok_dual,
        Some(&ret_leg),
        ret_two_leg,
    );
    let rec_rustc_twin = evaluate_metamorphic_duality(
        &ok_dual,
        Some(&ret_leg),
        &ret_leg,
        &bad_twin_dual,
        Some(&ret_leg),
        ret_leg.clone(),
    );
    let rec_unwound_twin = evaluate_metamorphic_duality(
        &ok_dual,
        Some(&ret_leg),
        &ret_leg,
        &ok_dual,
        Some(&ret_leg),
        unwound_leg,
    );
    let sig_lean_twin =
        ShrinkFailureSignature::from_case_report(&mk_meta_report(rec_lean_twin)).unwrap();
    let sig_rustc_twin =
        ShrinkFailureSignature::from_case_report(&mk_meta_report(rec_rustc_twin)).unwrap();
    let sig_unwound_twin =
        ShrinkFailureSignature::from_case_report(&mk_meta_report(rec_unwound_twin)).unwrap();
    assert_ne!(sig_lean_twin, sig_rustc_twin);
    assert_ne!(sig_lean_twin, sig_unwound_twin);

    // Also verify `validate_strict_multicall_probe` rejects `StrictVerbatim`
    // acceptance whenever `CompositionalITree` exercised a `.call` boundary.
    let mut called_primary = ret_leg.clone();
    called_primary.spine.events.push(ObservableEvent::CallEnter {
        callee: "ext_step".to_string(),
        arg_bytes: vec![],
        arg_reprs: vec![],
    });
    let refused_probe = AuthorityRunResult {
        authority: "lean-strict".to_string(),
        outcome: TerminalOutcome::CaptureRefused { reason: "unsupported call".to_string() },
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 1,
        post_only_mem_digest: false,
        entry_mem_digest: None,
    };
    let conservative_verdict = TraceVerdict::ConservativeOverApprox {
        reason: "unsupported call".to_string(),
        undeclared_ub_fault: false,
        ub_refutation_disallowed: false,
    };
    assert!(
        validate_strict_multicall_probe(&called_primary, &refused_probe, &conservative_verdict)
            .is_none()
    );
    assert!(matches!(
        validate_strict_multicall_probe(&called_primary, &ret_leg, &TraceVerdict::Agree),
        Some(TraceVerdict::UnsoundAccept { .. })
    ));
    assert!(validate_strict_multicall_probe(&ret_leg, &ret_leg, &TraceVerdict::Agree).is_none());
    assert!(
        ShrinkFailureSignature::from_verdict_and_legs(
            &TraceVerdict::ToolError { authority: "lean".to_string(), detail: "err".to_string() },
            Some(&ub_leg),
            Some(&tool_err_leg),
        )
        .is_none()
    );

    // Combined fixed-point check: when `input_x > 50`, two HelperCalls are
    // required; once Stage 2 lowers `input_x <= 50` (down to `10`), a second
    // outer iteration deletes the second HelperCall to reach true 1-min!
    let batch = generate_fuzz_batch(0x1234_5678, 6);
    let mut prog = batch[2].clone();
    prog.input_x = 500;
    prog.input_y = 300;
    prog.steps = vec![
        FuzzStep::HelperCall { callee_idx: 1, bias: 25 },
        FuzzStep::HelperCall { callee_idx: 2, bias: 30 },
        FuzzStep::BranchMix { then_imm: 11, else_imm: 19 },
    ];
    let coupled_pred = |p: &anneal_itree_diff::fuzzer::FuzzProgram| {
        let h1 = p.steps.iter().any(|s| matches!(s, FuzzStep::HelperCall { callee_idx: 1, .. }));
        let h2 = p.steps.iter().any(|s| matches!(s, FuzzStep::HelperCall { callee_idx: 2, .. }));
        if p.input_x > 50 { h1 && h2 } else { p.input_x >= 10 && h1 }
    };
    let budget_cut = shrink_fuzz_program_with_budget(
        &prog,
        ShrinkBudget { max_evals: 3, max_duration: Duration::from_secs(60) },
        coupled_pred,
    );
    assert!(budget_cut.succeeded);
    assert!(budget_cut.budget_exhausted);
    assert!(!budget_cut.is_one_minimal, "budget cutoff must not claim 1-minimality");
    assert_eq!(budget_cut.predicate_evaluations, 3);

    let shrunk = shrink_fuzz_program(&prog, coupled_pred);
    assert!(shrunk.succeeded && shrunk.is_one_minimal && !shrunk.budget_exhausted);
    assert_eq!(shrunk.minimized.steps.len(), 1, "expected second ddmin pass after input shrink");
    assert_eq!(shrunk.minimized.input_x, 10);
    assert_eq!(shrunk.minimized.input_y, 0);

    let tmp = tempfile::tempdir().unwrap();
    let witness_path = tmp.path().join("witness.json");
    let witness = WitnessArtifact::from_shrink(
        "synthetic_divergence",
        TraceVerdict::UnsoundAccept { detail: "minimized synthetic witness".to_string() },
        TraceVerdict::UnsoundAccept { detail: "original synthetic witness".to_string() },
        shrunk,
    );
    witness.write_json(&witness_path).unwrap();
    let reloaded: WitnessArtifact =
        serde_json::from_str(&fs::read_to_string(&witness_path).unwrap()).unwrap();
    assert_eq!(reloaded.case_id, "synthetic_divergence");
    assert_eq!(
        reloaded.verdict,
        TraceVerdict::UnsoundAccept { detail: "minimized synthetic witness".to_string() }
    );
    assert_eq!(
        reloaded.original_verdict,
        TraceVerdict::UnsoundAccept { detail: "original synthetic witness".to_string() }
    );
    assert_eq!(reloaded.shrink.minimized_steps, 1);
}

pub(super) fn run_fuzzer_determinism_and_all_five_mutators() {
    let b1 = generate_fuzz_batch(0xBEEF_CAFE, 12);
    let b2 = generate_fuzz_batch(0xBEEF_CAFE, 12);
    assert_eq!(b1, b2, "fuzzer must be strictly deterministic per seed");

    let mut seen = Vec::new();
    for p in &b1 {
        assert!(
            (1..=2).contains(&p.applied_mutators.len()),
            "expected 1..=2 applied mutators, got {:?}",
            p.applied_mutators
        );
        for m in &p.applied_mutators {
            if !seen.contains(m) {
                seen.push(*m);
            }
        }
    }
    for m in MutatorKind::ALL {
        assert!(seen.contains(&m), "missing mutator {m:?} in batch");
    }
}

pub(super) fn run_fuzz_program_validate_rejects_out_of_range_bounds() {
    let mut prog = generate_fuzz_batch(0xBEEF_CAFE, 1).pop().unwrap();
    assert!(prog.validate().is_ok());
    prog.applied_mutators = vec![MutatorKind::PaddingPerturber; MAX_FUZZ_PROGRAM_STEPS + 1];
    assert!(prog.validate().unwrap_err().contains("applied_mutators"));
    prog.applied_mutators.clear();
    prog.steps = vec![FuzzStep::UnwindProbe { trigger_unwind: false }; MAX_FUZZ_PROGRAM_STEPS + 1];
    assert!(prog.validate().unwrap_err().contains("step count"));
}
