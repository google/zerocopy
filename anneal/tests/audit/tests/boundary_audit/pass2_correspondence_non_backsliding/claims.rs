// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Weakened correspondence, choice, wiring, canary, and codec claims
//! fail closed.

use super::*;

#[path = "claims/d11_to_d13_canaries.rs"]
mod d11_to_d13_canaries;
#[path = "claims/d14_to_d17_canaries.rs"]
mod d14_to_d17_canaries;

pub(super) fn weakened_claims_fail_closed(harness: &mut CorrespondenceHarness) -> ProofsSpec {
    // 2a. Weakened `CorrespondenceClaim` (drops `WellFormed`).
    harness.compile_trusted(
        &[],
        "Trusted.Correspondence",
        "prelude\nimport Init.Core\n\
         namespace Trusted.Correspondence\n\
         def CorrespondenceClaim : Prop := True\n\
         end Trusted.Correspondence\n",
    );
    harness.compile_corr_proof(
        &["Trusted.Correspondence"],
        "Anneal.MirCorrespondenceProof",
        "prelude\nimport Trusted.Correspondence\n\
         namespace Anneal.MirCorrespondenceProof\n\
         theorem correspondence_claim_holds : Trusted.Correspondence.CorrespondenceClaim := True.intro\n\
         end Anneal.MirCorrespondenceProof\n",
    );
    harness.assert_default_rejected(
        "claim Trusted.Correspondence.CorrespondenceClaim body must reference Trusted.MirSemantics.WellFormed",
    );

    // 2a-ii. Weakened choices, wiring, canary, and codec claims fail closed.
    let valid_claims_text = ClaimsSpec::valid().render();
    let valid_proofs = ProofsSpec::valid();
    let claim_weakenings: Vec<(ClaimsSpec, ProofsSpec, &str)> = vec![
        (
            ClaimsSpec { corr_choices: Some("True".to_string()), ..ClaimsSpec::valid() },
            ProofsSpec { corr_choices: "True.intro".to_string(), ..valid_proofs.clone() },
            "claim Trusted.Correspondence.CorrespondenceAtChoicesClaim body must reference Trusted.MirSemantics.WellFormed",
        ),
        (
            ClaimsSpec { fault_choices: Some("True".to_string()), ..ClaimsSpec::valid() },
            ProofsSpec { fault_choices: "True.intro".to_string(), ..valid_proofs.clone() },
            "claim Trusted.Correspondence.FaultEquivalenceAtChoicesClaim body must reference Trusted.MirSemantics.ReachesResultAtChoices",
        ),
        (
            ClaimsSpec {
                wiring: Some(
                    "Miri.Interpreter.ExecutionMachine.step = Miri.Interpreter.ExecutionMachine.stepHooks ∧\n\
                     Miri.Interpreter.Step.step = Miri.Interpreter.ExecutionMachine.withValidation ∧\n\
                     Miri.Interpreter.ExecutionMachine.operandHooks = Miri.Interpreter.evalOperand ∧\n\
                     Miri.Interpreter.MachineHooks.takeLastPendingMoveDeinit = Miri.Interpreter.MachineHooks.recordPendingMoveDeinit ∧\n\
                     Miri.Interpreter.FnArg.copyFnArg = Miri.Interpreter.Call.deinitInPlaceArg"
                        .to_string(),
                ),
                ..ClaimsSpec::valid()
            },
            ProofsSpec {
                wiring: "⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩".to_string(),
                ..valid_proofs.clone()
            },
            "claim Trusted.Correspondence.MiriMoveDeinitWiringClaim body must reference Miri.Interpreter.OperandMachine.evalOperand",
        ),
        (
            ClaimsSpec { d6: Some("True".to_string()), ..ClaimsSpec::valid() },
            ProofsSpec { d6: "True.intro".to_string(), ..valid_proofs.clone() },
            "claim Trusted.Correspondence.CanaryD6UseAfterMoveUbClaim body must reference Trusted.Correspondence.progUseAfterMoveD6",
        ),
        (
            ClaimsSpec { ref_step_allowed: Some("True".to_string()), ..ClaimsSpec::valid() },
            ProofsSpec { ref_step_allowed: "True.intro".to_string(), ..valid_proofs.clone() },
            "claim Trusted.Correspondence.RefStepSoundForAllowedStepClaim body must reference Trusted.Correspondence.RefStep",
        ),
        (
            ClaimsSpec::valid().with_replace(
                VALID_BYTES_CODEC_DEF,
                "def BytesCodecMatchesMiriClaim : Prop :=\n\
                 Miri.Memory.Allocation.writeScalar = Miri.Memory.Allocation.readScalar\n",
            ),
            ProofsSpec { bytes_codec: "Eq.refl _".to_string(), ..valid_proofs.clone() },
            "claim Trusted.Correspondence.BytesCodecMatchesMiriClaim body must reference Trusted.MirSemantics.encodeVal",
        ),
    ];
    for (claims, proofs, expected) in claim_weakenings {
        harness.publish(&claims, &proofs);
        harness.assert_default_rejected(expected);
    }

    d11_to_d13_canaries::weakened_d11_to_d13_fail_closed(
        harness,
        &valid_claims_text,
        &valid_proofs,
    );
    d14_to_d17_canaries::weakened_d14_to_d17_fail_closed(harness, &valid_proofs);
    valid_proofs
}
