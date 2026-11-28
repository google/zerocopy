// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Correspondence non-backsliding.

use super::*;

/// Verifies Pass 2 non-backsliding enforcement (`--require-correspondence`):
/// missing correspondence directories, `verifyCorrespondenceClaims` across all
/// 38 required claims (including `CorrespondenceAtChoicesClaim`,
/// `FaultEquivalenceAtChoicesClaim`, `OperandMachine.evalOperand` wiring,
/// `RefStepSoundForAllowedStepClaim`, `BytesCodecMatchesMiriClaim`, and the
/// `D14`–`D17` `char`/`cmp`, cast, overflow, and call canaries), and
/// `verifyRefEvaluatorIndependence`
/// (all 39 required live `ExecutionMachine` Miri primitives on
/// `[evalRefStep, initRefState]` unmasked by `RefAllowedStep`,
/// `ExecutionMachine.AllowedStep` on `RefAllowedStep`, module-level import
/// isolation and modular placement checks on isolated
/// `Trusted.Correspondence.*` evaluator submodules, and rejection of
/// disallowed `Trusted` declarations).
#[test]
fn enforces_correspondence_non_backsliding() {
    // 1. When `require_correspondence` is enabled and correspondence
    // directories are absent, `Checker::run` rejects in `"correspondence"`.
    let fix_missing_corr = TempFixture::new(None);
    let mut checker = fix_missing_corr.checker();
    checker.set_require_mir_wp(false);
    checker.set_require_correspondence(true);
    assert_policy_rejection(
        checker.run(),
        "correspondence",
        "missing required correspondence directories",
    );

    // 2. Pass 2 (`InspectorRequest::CorrespondenceAudit`) enforces
    // `verifyCorrespondenceClaims` (required constant references across all 38
    // claims and exact claim-type proof checking) and
    // `verifyRefEvaluatorIndependence` (39 live `ExecutionMachine` Miri
    // primitives on `[evalRefStep, initRefState]` without `RefAllowedStep`
    // masking, `AllowedStep` on `RefAllowedStep`, fail-closed module-level
    // import isolation and modular placement checks on isolated
    // `Trusted.Correspondence.*` evaluator submodules, and closed
    // module-origin isolation across both cones).
    let mut harness = CorrespondenceHarness::new();

    let valid_proofs = claims::weakened_claims_fail_closed(&mut harness);
    ref_evaluator::ref_evaluator_independence(&mut harness, valid_proofs);
    module_isolation::module_isolation_and_placement(&mut harness);
}

#[path = "pass2_correspondence_non_backsliding/claims.rs"]
mod claims;
#[path = "pass2_correspondence_non_backsliding/module_isolation.rs"]
mod module_isolation;
#[path = "pass2_correspondence_non_backsliding/ref_evaluator.rs"]
mod ref_evaluator;
