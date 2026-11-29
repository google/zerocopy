// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `Anneal.MirCorrespondenceProof` proofs spec.

/// Declarative spec for `Anneal.MirCorrespondenceProof`.
#[derive(Clone, Debug)]
pub struct ProofsSpec {
    pub corr_choices: String,
    pub fault_choices: String,
    pub wiring: String,
    pub d6: String,
    pub ref_step_allowed: String,
    pub bytes_codec: String,
}

impl ProofsSpec {
    pub fn valid() -> Self {
        Self {
            corr_choices: "⟨True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, Eq.refl _⟩".to_string(),
            fault_choices: "⟨True.intro, True.intro, Eq.refl _⟩".to_string(),
            wiring: "⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩".to_string(),
            d6: "⟨Eq.refl _, True.intro, True.intro, True.intro⟩".to_string(),
            ref_step_allowed: "⟨True.intro, Eq.refl _⟩".to_string(),
            bytes_codec: "⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩".to_string(),
        }
    }

    pub fn render(&self) -> String {
        format!(
            "prelude\nimport Trusted.Correspondence\n\
             namespace Anneal.MirCorrespondenceProof\n\
             open Trusted.Correspondence\n\
             theorem correspondence_claim_holds : CorrespondenceClaim :=\n\
               ⟨True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, Eq.refl _⟩\n\
             theorem fault_equivalence_claim_holds : FaultEquivalenceClaim :=\n\
               ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem correspondence_at_choices_claim_holds : CorrespondenceAtChoicesClaim :=\n\
               {corr_choices}\n\
             theorem fault_equivalence_at_choices_claim_holds : FaultEquivalenceAtChoicesClaim :=\n\
               {fault_choices}\n\
             theorem miri_move_deinit_wiring_claim_holds : MiriMoveDeinitWiringClaim :=\n\
               {wiring}\n\
             theorem decodeProg_encodeProg : DecodeProgEncodeProgClaim := Eq.refl _\n\
             theorem encodeProg_types_canonical : EncodeProgTypesCanonicalClaim := Eq.refl _\n\
             theorem encodeStmt_no_dormant_noops : EncodeStmtNoDormantNoopsClaim := Eq.refl _\n\
             theorem encodeRvalue_binaryOp_iff : EncodeRvalueBinaryOpIffClaim := Eq.refl _\n\
             theorem encodeRvalue_unaryOp_iff : EncodeRvalueUnaryOpIffClaim := Eq.refl _\n\
             theorem encodeStmt_assign_iff : EncodeStmtAssignIffClaim := ⟨Eq.refl _, Eq.refl _⟩\n\
             theorem state_unique_of_simulationInv : StateUniqueOfSimulationInvClaim := True.intro\n\
             theorem refState_unique_of_simulationInv : RefStateUniqueOfSimulationInvClaim := True.intro\n\
             theorem initRefState_sim : InitRefStateSimClaim := ⟨Eq.refl _, Eq.refl _, True.intro⟩\n\
             theorem evalRefStep_eq : EvalRefStepEqClaim := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩\n\
             theorem sim_of_refStep : SimOfRefStepClaim := ⟨Eq.refl _, True.intro, True.intro, True.intro⟩\n\
             theorem sim_of_refReaches : SimOfRefReachesClaim := ⟨Eq.refl _, True.intro, True.intro, True.intro⟩\n\
             theorem refWellFormed_of_wellFormed : RefWellFormedOfWellFormedClaim := ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem refBehavior_of_behavior : RefBehaviorOfBehaviorClaim := ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem behavior_of_refBehavior : BehaviorOfRefBehaviorClaim := ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem behavior_iff_refBehavior : BehaviorIffRefBehaviorClaim := ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem diverges_iff_refDiverges : DivergesIffRefDivergesClaim := ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem canary_D6_use_after_move_ub : CanaryD6UseAfterMoveUbClaim := {d6}\n\
             theorem canary_D7a_binop_copy_then_move_ok : CanaryD7aBinopCopyThenMoveOkClaim :=\n\
               ⟨Eq.refl _, True.intro, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D7b_binop_move_then_copy_ub : CanaryD7bBinopMoveThenCopyUbClaim :=\n\
               ⟨Eq.refl _, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D7c_binop_move_then_move_ub : CanaryD7cBinopMoveThenMoveUbClaim :=\n\
               ⟨Eq.refl _, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D8_self_move_ok : CanaryD8SelfMoveOkClaim :=\n\
               ⟨Eq.refl _, True.intro, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D9_move_unit_zst_ok : CanaryD9MoveUnitZstOkClaim :=\n\
               ⟨Eq.refl _, True.intro, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D10_add_unchecked_overflow_ub : CanaryD10AddUncheckedOverflowUbClaim :=\n\
               ⟨Eq.refl _, Eq.refl _, True.intro, True.intro, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D11_enum_discriminant_and_const_ok : CanaryD11EnumDiscriminantAndConstOkClaim :=\n\
               ⟨Eq.refl _, Eq.refl _, True.intro, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D12_zst_enum_move_and_discr_ok : CanaryD12ZstEnumMoveAndDiscrOkClaim :=\n\
               ⟨Eq.refl _, Eq.refl _, True.intro, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D13_enum_invalid_tag_and_uninit_ub : CanaryD13EnumInvalidTagAndUninitUbClaim :=\n\
               ⟨Eq.refl _, Eq.refl _, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D14_char_cmp_and_switch_ok : CanaryD14CharCmpAndSwitchOkClaim :=\n\
               ⟨Eq.refl _, Eq.refl _, Eq.refl _, True.intro, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D15_int_to_int_cast : CanaryD15IntToIntCastClaim :=\n\
               ⟨Eq.refl _, Eq.refl _, True.intro, True.intro, True.intro, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D16_with_overflow_ok : CanaryD16WithOverflowOkClaim :=\n\
               ⟨Eq.refl _, Eq.refl _, Eq.refl _, True.intro, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D17_call_and_sysroot_call : CanaryD17CallAndSysrootCallClaim :=\n\
               ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, True.intro, True.intro, True.intro, True.intro, True.intro, True.intro⟩\n\
             theorem canary_D17_assert_panic_abort : CanaryD17AssertPanicAbortClaim :=\n\
               ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, Eq.refl _⟩\n\
             theorem refStep_sound_for_allowedStep_holds : RefStepSoundForAllowedStepClaim :=\n\
               {ref_step_allowed}\n\
             theorem bytes_codec_matches_miri : BytesCodecMatchesMiriClaim :=\n\
               {bytes_codec}\n\
             end Anneal.MirCorrespondenceProof\n",
            corr_choices = self.corr_choices,
            fault_choices = self.fault_choices,
            wiring = self.wiring,
            d6 = self.d6,
            ref_step_allowed = self.ref_step_allowed,
            bytes_codec = self.bytes_codec,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_proof_spec_renders_header_all_theorems_and_trailer() {
        let spec = ProofsSpec::valid();
        let rendered = spec.render();
        assert!(rendered.starts_with(
            "prelude\nimport Trusted.Correspondence\n\
             namespace Anneal.MirCorrespondenceProof\n\
             open Trusted.Correspondence\n"
        ));
        assert!(rendered.ends_with("\nend Anneal.MirCorrespondenceProof\n"));
        assert_eq!(rendered.lines().filter(|l| l.starts_with("theorem ")).count(), 39);
        assert!(!rendered.contains("sorry"));
        for field in [
            &spec.corr_choices,
            &spec.fault_choices,
            &spec.wiring,
            &spec.d6,
            &spec.ref_step_allowed,
            &spec.bytes_codec,
        ] {
            assert!(rendered.contains(field.as_str()), "missing field `{field}`");
        }
        assert!(
            rendered
                .contains("theorem decodeProg_encodeProg : DecodeProgEncodeProgClaim := Eq.refl _")
        );
    }

    #[test]
    fn render_substitutes_all_six_custom_and_invalid_field_overrides() {
        let custom = ProofsSpec {
            corr_choices: "CUST_CORR".to_string(),
            fault_choices: "CUST_FAULT".to_string(),
            wiring: "CUST_WIRING".to_string(),
            d6: "CUST_D6".to_string(),
            ref_step_allowed: "CUST_REF_STEP".to_string(),
            bytes_codec: "CUST_BYTES".to_string(),
        };
        let rendered = custom.render();
        for expected in [
            "theorem correspondence_at_choices_claim_holds : CorrespondenceAtChoicesClaim :=\nCUST_CORR\n",
            "theorem fault_equivalence_at_choices_claim_holds : FaultEquivalenceAtChoicesClaim :=\nCUST_FAULT\n",
            "theorem miri_move_deinit_wiring_claim_holds : MiriMoveDeinitWiringClaim :=\nCUST_WIRING\n",
            "theorem canary_D6_use_after_move_ub : CanaryD6UseAfterMoveUbClaim := CUST_D6\n",
            "theorem refStep_sound_for_allowedStep_holds : RefStepSoundForAllowedStepClaim :=\nCUST_REF_STEP\n",
            "theorem bytes_codec_matches_miri : BytesCodecMatchesMiriClaim :=\nCUST_BYTES\n",
        ] {
            assert!(rendered.contains(expected), "missing expected override `{expected}`");
        }
    }

    #[test]
    fn render_preserves_injected_theorem_and_invalid_override_verbatim() {
        let mut spec = ProofsSpec::valid();
        spec.bytes_codec = "sorry\ntheorem injected_claim : True := True.intro".to_string();
        let rendered = spec.render();
        assert_eq!(rendered.lines().filter(|l| l.starts_with("theorem ")).count(), 40);
        assert!(rendered.contains("BytesCodecMatchesMiriClaim :=\nsorry\ntheorem injected_claim"));
        assert!(rendered.contains(&spec.corr_choices));
    }
}
