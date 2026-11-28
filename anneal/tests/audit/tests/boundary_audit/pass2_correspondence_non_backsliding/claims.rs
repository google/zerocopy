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

    // Weakening D11–D13 canary claims by dropping required fixtures/predicates.
    for (claim, valid_def, old_tok, replacement_tok, dropped) in [
        (
            "CanaryD11EnumDiscriminantAndConstOkClaim",
            VALID_D11_DEF,
            "Trusted.MirSemantics.progEnumExplicitReprU8",
            "Trusted.MirSemantics.progEnumSignedTagIsize",
            "Trusted.MirSemantics.progEnumExplicitReprU8",
        ),
        (
            "CanaryD11EnumDiscriminantAndConstOkClaim",
            VALID_D11_DEF,
            "Trusted.MirSemantics.progEnumSignedTagIsize",
            "Trusted.MirSemantics.progEnumExplicitReprU8",
            "Trusted.MirSemantics.progEnumSignedTagIsize",
        ),
        (
            "CanaryD11EnumDiscriminantAndConstOkClaim",
            VALID_D11_DEF,
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.MirSemantics.WellFormed",
        ),
        (
            "CanaryD11EnumDiscriminantAndConstOkClaim",
            VALID_D11_DEF,
            "Trusted.MirSemantics.Behavior",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
        ),
        (
            "CanaryD11EnumDiscriminantAndConstOkClaim",
            VALID_D11_DEF,
            "RefWellFormed",
            "RefBehavior",
            "Trusted.Correspondence.RefWellFormed",
        ),
        (
            "CanaryD11EnumDiscriminantAndConstOkClaim",
            VALID_D11_DEF,
            "RefBehavior",
            "RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
        ),
        (
            "CanaryD11EnumDiscriminantAndConstOkClaim",
            VALID_D11_DEF,
            "encodeProg = encodeProg",
            "Trusted.MirSemantics.progEnumExplicitReprU8 = Trusted.MirSemantics.progEnumExplicitReprU8",
            "Trusted.Correspondence.encodeProg",
        ),
        (
            "CanaryD12ZstEnumMoveAndDiscrOkClaim",
            VALID_D12_DEF,
            "Trusted.MirSemantics.progZstSingleEnumImplicitRet",
            "Trusted.MirSemantics.progZstSingleEnumMoveAndDiscr",
            "Trusted.MirSemantics.progZstSingleEnumImplicitRet",
        ),
        (
            "CanaryD12ZstEnumMoveAndDiscrOkClaim",
            VALID_D12_DEF,
            "Trusted.MirSemantics.progZstSingleEnumMoveAndDiscr",
            "Trusted.MirSemantics.progZstSingleEnumImplicitRet",
            "Trusted.MirSemantics.progZstSingleEnumMoveAndDiscr",
        ),
        (
            "CanaryD12ZstEnumMoveAndDiscrOkClaim",
            VALID_D12_DEF,
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.MirSemantics.WellFormed",
        ),
        (
            "CanaryD12ZstEnumMoveAndDiscrOkClaim",
            VALID_D12_DEF,
            "Trusted.MirSemantics.Behavior",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
        ),
        (
            "CanaryD12ZstEnumMoveAndDiscrOkClaim",
            VALID_D12_DEF,
            "RefWellFormed",
            "RefBehavior",
            "Trusted.Correspondence.RefWellFormed",
        ),
        (
            "CanaryD12ZstEnumMoveAndDiscrOkClaim",
            VALID_D12_DEF,
            "RefBehavior",
            "RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
        ),
        (
            "CanaryD12ZstEnumMoveAndDiscrOkClaim",
            VALID_D12_DEF,
            "encodeProg = encodeProg",
            "Trusted.MirSemantics.progZstSingleEnumImplicitRet = Trusted.MirSemantics.progZstSingleEnumImplicitRet",
            "Trusted.Correspondence.encodeProg",
        ),
        (
            "CanaryD13EnumInvalidTagAndUninitUbClaim",
            VALID_D13_DEF,
            "Trusted.MirSemantics.progEnumInvalidTagConstUb",
            "Trusted.MirSemantics.progEnumUninitDiscrUb",
            "Trusted.MirSemantics.progEnumInvalidTagConstUb",
        ),
        (
            "CanaryD13EnumInvalidTagAndUninitUbClaim",
            VALID_D13_DEF,
            "Trusted.MirSemantics.progEnumUninitDiscrUb",
            "Trusted.MirSemantics.progEnumInvalidTagConstUb",
            "Trusted.MirSemantics.progEnumUninitDiscrUb",
        ),
        (
            "CanaryD13EnumInvalidTagAndUninitUbClaim",
            VALID_D13_DEF,
            "Trusted.MirSemantics.ReachesResult",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.ReachesResult",
        ),
        (
            "CanaryD13EnumInvalidTagAndUninitUbClaim",
            VALID_D13_DEF,
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.ReachesResult",
            "Trusted.MirSemantics.WellFormed",
        ),
        (
            "CanaryD13EnumInvalidTagAndUninitUbClaim",
            VALID_D13_DEF,
            "RefReachesOutcome",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.Correspondence.RefReachesOutcome",
        ),
        (
            "CanaryD13EnumInvalidTagAndUninitUbClaim",
            VALID_D13_DEF,
            "encodeProg = encodeProg",
            "Trusted.MirSemantics.progEnumInvalidTagConstUb = Trusted.MirSemantics.progEnumInvalidTagConstUb",
            "Trusted.Correspondence.encodeProg",
        ),
    ] {
        assert_eq!(valid_claims_text.matches(valid_def).count(), 1, "synthetic {claim} drifted");
        assert_eq!(valid_def.matches(old_tok).count(), 1, "expected unique {old_tok} in {claim}");
        let weakened_def = valid_def.replace(old_tok, replacement_tok);
        harness.publish(&ClaimsSpec::valid().with_replace(valid_def, weakened_def), &valid_proofs);
        harness.assert_default_rejected(&format!(
            "claim Trusted.Correspondence.{claim} body must reference {dropped}"
        ));
    }

    // Weakening D14–D17 canary claims fails closed.
    for (claim, valid_conjunct, weakened_conjunct, dropped) in [
        (
            "CanaryD14CharCmpAndSwitchOkClaim",
            "Trusted.MirAst.BinOp.cmp = Trusted.MirAst.MirTy.char ∧",
            "Trusted.MirAst.MirTy.char = Trusted.MirAst.MirTy.char ∧",
            "Trusted.MirAst.BinOp.cmp",
        ),
        (
            "CanaryD15IntToIntCastClaim",
            "Trusted.MirSemantics.mkIntToIntCastProg = Trusted.MirAst.MirTy.char ∧",
            "Trusted.MirAst.MirTy.char = Trusted.MirAst.MirTy.char ∧",
            "Trusted.MirSemantics.mkIntToIntCastProg",
        ),
        (
            "CanaryD16WithOverflowOkClaim",
            "Trusted.MirAst.BinOp.addWithOverflow = Trusted.MirAst.BinOp.subWithOverflow ∧",
            "Trusted.MirAst.BinOp.subWithOverflow = Trusted.MirAst.BinOp.subWithOverflow ∧",
            "Trusted.MirAst.BinOp.addWithOverflow",
        ),
        (
            "CanaryD17CallAndSysrootCallClaim",
            "progDirectCallD17 = progSysrootUncheckedAddOkD17 ∧",
            "progSysrootUncheckedAddOkD17 = progSysrootUncheckedAddOkD17 ∧",
            "Trusted.Correspondence.progDirectCallD17",
        ),
        (
            "CanaryD17CallAndSysrootCallClaim",
            "queryU16_19 = Trusted.MirSemantics.queryEmpty ∧",
            "queryU16_19 = queryU16_19 ∧",
            "Trusted.MirSemantics.queryEmpty",
        ),
        (
            "CanaryD17AssertPanicAbortClaim",
            "Trusted.MirAst.PanicStrategy.abort = Trusted.MirAst.PanicStrategy.unwind ∧",
            "Trusted.MirAst.PanicStrategy.unwind = Trusted.MirAst.PanicStrategy.unwind ∧",
            "Trusted.MirAst.PanicStrategy.abort",
        ),
    ] {
        harness.publish(
            &ClaimsSpec::valid().with_replace(valid_conjunct, weakened_conjunct),
            &valid_proofs,
        );
        harness.assert_default_rejected(&format!(
            "claim Trusted.Correspondence.{claim} body must reference {dropped}"
        ));
    }
    valid_proofs
}
