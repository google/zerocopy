// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure in-memory shrink failure-signature UB pinning and two-tier
//! fast-leg/confirmation tests.

use super::*;

pub(super) fn shrink_failure_signature_pins_ub_classes_and_blocks_cross_ub_drift() {
    let ret_val = TerminalOutcome::Returned {
        ret: TraceVal::u32(0),
        mem_digest: compute_boundary_mem_digest(&[]),
    };
    let ptr_ub_rep = mk_ub_case_report(
        "ptr_ub",
        "Undefined Behavior: Tree Borrows: write access through <1234> is forbidden",
        ret_val.clone(),
        TraceVerdict::UnsoundAccept { detail: "miri detected UB while lean accepted".to_string() },
    );
    let uninit_ub_rep = mk_ub_case_report(
        "uninit_ub",
        "Undefined Behavior: constructing invalid value at .0: encountered 2, expected a boolean",
        ret_val.clone(),
        TraceVerdict::UnsoundAccept { detail: "miri detected UB while lean accepted".to_string() },
    );

    let sig_ptr = ShrinkFailureSignature::from_case_report(&ptr_ub_rep).unwrap();
    let sig_uninit = ShrinkFailureSignature::from_case_report(&uninit_ub_rep).unwrap();
    assert_eq!(sig_ptr.ref_ub_class, Some(UbFaultClass::PointerOrMemoryAccess));
    assert_eq!(sig_uninit.ref_ub_class, Some(UbFaultClass::InvalidValueOrUninit));
    assert_eq!(sig_ptr.lean_fault_site_kind, "returned");
    assert_ne!(sig_ptr, sig_uninit, "signature must distinguish distinct Miri UB classes");

    // Verify Lean fault site kind distinguishes `unchecked_shift` vs
    // `assign_or_mem_deref`.
    let spurious_shift = CaseReport {
        case_id: "spur_shift".to_string(),
        category: CaseCategory::FuzzGenerated,
        expected_class: ExpectedCaseClass::Agree,
        verdict: TraceVerdict::ConservativeOverApprox {
            reason: "spurious".to_string(),
            ub_refutation_disallowed: true,
            undeclared_ub_fault: true,
        },
        expectation_violation: None,
        rustc_dual: RustcDualResult {
            o0: mk_auth("rustc-O0", ret_val.clone()),
            o2: mk_auth("rustc-O2", ret_val.clone()),
            parity_ok: true,
            skipped_for_ub: false,
            mismatch_detail: None,
        },
        miri: Some(mk_auth("miri", ret_val.clone())),
        lean: Some(mk_auth(
            "lean",
            TerminalOutcome::FaultUb {
                detail: "unchecked shift overflow: Trusted.MirSemantics.FaultKind.undefined"
                    .to_string(),
            },
        )),
        lean_strict_probe: None,
        mir_eval: None,
        metamorphic: None,
    };
    let mut spurious_mem = spurious_shift.clone();
    spurious_mem.lean = Some(mk_auth(
        "lean",
        TerminalOutcome::FaultUb {
            detail: "pointer or memory access undefined: Trusted.MirSemantics.FaultKind.undefined"
                .to_string(),
        },
    ));
    let sig_shift = ShrinkFailureSignature::from_case_report(&spurious_shift).unwrap();
    let sig_mem = ShrinkFailureSignature::from_case_report(&spurious_mem).unwrap();
    assert_eq!(sig_shift.lean_ub_class, Some(UbFaultClass::UncheckedShiftOverflow));
    assert_eq!(sig_shift.lean_fault_site_kind, "unchecked_shift");
    assert_eq!(sig_mem.lean_ub_class, Some(UbFaultClass::PointerOrMemoryAccess));
    assert_eq!(sig_mem.lean_fault_site_kind, "assign_or_mem_deref");
    assert_ne!(sig_shift, sig_mem);

    // Verify shrinking blocks drift from PointerOrMemoryAccess into
    // InvalidValueOrUninit!
    let mut prog = generate_fuzz_batch(0x4242, 1)[0].clone();
    prog.input_x = 128;
    prog.input_y = 64;
    prog.steps = vec![
        FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 5 },
        FuzzStep::HelperCall { callee_idx: 2, bias: 11 },
    ];
    let (witness, tool_err) = shrink_and_build_witness_with_budget(
        "ub_drift_guard",
        &prog,
        &ptr_ub_rep.verdict,
        &sig_ptr,
        ShrinkBudget::default(),
        |cand| {
            // If `input_x < 16` or `HelperCall` is removed, simulate
            // drifting into a different Miri UB class
            // (`InvalidValueOrUninit`)!
            let has_call = cand.steps.iter().any(|s| matches!(s, FuzzStep::HelperCall { .. }));
            if has_call && cand.input_x >= 16 { ptr_ub_rep.clone() } else { uninit_ub_rep.clone() }
        },
    );
    assert!(tool_err.is_none(), "expected clean convergence: {tool_err:?}");
    assert!(witness.shrink.converged_1_minimal);
    assert_eq!(witness.shrink.minimized.input_x, 16);
    assert_eq!(witness.shrink.minimized.input_y, 0);
    assert_eq!(witness.shrink.minimized.steps.len(), 1);
    assert!(matches!(witness.shrink.minimized.steps[0], FuzzStep::HelperCall { .. }));
    assert_eq!(
        witness.signature.as_ref().and_then(|s| s.ref_ub_class),
        Some(UbFaultClass::PointerOrMemoryAccess)
    );
}

pub(super) fn two_tier_fast_leg_first_short_circuits_and_confirms_final_fixpoint() {
    let ret_val = TerminalOutcome::Returned {
        ret: TraceVal::u32(1),
        mem_digest: compute_boundary_mem_digest(&[]),
    };
    let target_rep = mk_ub_case_report(
        "fast_leg",
        "Undefined Behavior: pointer dereference failed: out-of-bounds",
        ret_val,
        TraceVerdict::UnsoundAccept { detail: "miri detected UB while lean accepted".to_string() },
    );
    let sig = ShrinkFailureSignature::from_case_report(&target_rep).unwrap();
    assert_eq!(FastLegStrategy::select(&sig, true, true, true), FastLegStrategy::MiriUbFirst);

    let mut prog = generate_fuzz_batch(0x7777, 1)[0].clone();
    prog.input_x = 240;
    prog.input_y = 120;
    prog.steps = vec![
        FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 19 },
        FuzzStep::BranchMix { then_imm: 7, else_imm: 9 },
        FuzzStep::BoundedLoop { iters: 4, step_imm: 3 },
        FuzzStep::HelperCall { callee_idx: 1, bias: 21 },
    ];

    let mut fast_calls = 0usize;
    let mut full_calls = 0usize;
    let res = shrink_fuzz_program_two_tier_with_budget(
        &prog,
        ShrinkBudget::default(),
        FastLegStrategy::MiriUbFirst,
        |cand| {
            fast_calls += 1;
            // Fast leg (Miri UB) fails unless `input_x >= 32` AND
            // `HelperCall` remains.
            cand.input_x >= 32
                && cand.steps.iter().any(|s| matches!(s, FuzzStep::HelperCall { .. }))
        },
        |cand| {
            full_calls += 1;
            cand.input_x >= 32
                && cand.steps.iter().any(|s| matches!(s, FuzzStep::HelperCall { .. }))
        },
    );

    assert!(res.succeeded && res.is_one_minimal && res.converged_1_minimal);
    assert_eq!(res.minimized.input_x, 32);
    assert_eq!(res.minimized.input_y, 0);
    assert_eq!(res.minimized.steps.len(), 1);
    assert!(res.pass_stats.fast_leg_rejections > 0, "expected fast-leg rejections");
    assert!(
        full_calls < fast_calls,
        "expected Tier-2 full oracle calls ({full_calls}) strictly below Tier-1 calls ({fast_calls})"
    );
    assert!(res.pass_stats.final_full_confirmations >= 1);

    // Tier-2 full confirmation must still reject candidates where Tier-1 fast
    // leg accepts (`true`) but Tier-2 full oracle rejects (`false`).
    let two_tier_mismatch = shrink_fuzz_program_two_tier_with_budget(
        &prog,
        ShrinkBudget::default(),
        FastLegStrategy::MiriUbFirst,
        |cand| {
            cand.input_x >= 32
                && cand.steps.iter().any(|s| matches!(s, FuzzStep::HelperCall { .. }))
        },
        |cand| {
            cand.input_x >= 128
                && cand.steps.iter().any(|s| matches!(s, FuzzStep::HelperCall { .. }))
        },
    );
    assert!(two_tier_mismatch.succeeded && two_tier_mismatch.is_one_minimal);
    assert_eq!(two_tier_mismatch.minimized.input_x, 128);
}
