// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `requireClaimProof` rules for parameterized `MirWp` claims and proofs.

use super::*;

/// Verifies every rejection branch of `requireClaimProof` (parameterized mode,
/// `argName? = some _`) in `TrustedBoundary.lean` (missing claim, missing
/// theorem, non-theorem proof, wrong-module proof, weakened/wrong-type proof,
/// non-definition claim, wrong-module claim, and claim bodies missing required
/// semantic constants) against a passing synthetic baseline.
#[test]
fn enforces_mir_wp_param_claim_proof_rules() {
    // Baseline: the unmutated synthetic fixture passes with default
    // `require_mir_wp == true`.
    let baseline = materialize_mir_wp(&MirWpFixtureSpec::valid());
    let mut checker = baseline.checker();
    let report = checker.run().unwrap();
    assert_eq!(report.get("replay"), Some(&json!(true)));

    // Missing `WpSoundnessClaim` from `Trusted.MirSemantics`.
    let mut missing_wp_claim = MirWpFixtureSpec::valid();
    missing_wp_claim.wp_soundness_claim = None;
    missing_wp_claim.wp_soundness_proof = None;
    expect_mir_wp_audit_policy_err(
        &missing_wp_claim,
        "missing required claim Trusted.MirSemantics.WpSoundnessClaim",
    );

    // Missing `wellFormed_and_spec_of_wp`.
    let mut missing_wp_thm = MirWpFixtureSpec::valid();
    missing_wp_thm.wp_soundness_proof = None;
    expect_mir_wp_audit_policy_err(
        &missing_wp_thm,
        "missing required theorem Anneal.MirWp.wellFormed_and_spec_of_wp",
    );

    // Missing `reaches_fault_and_exclusive_of_wpFault`.
    let mut missing_fault_thm = MirWpFixtureSpec::valid();
    missing_fault_thm.wp_fault_soundness_proof = None;
    expect_mir_wp_audit_policy_err(
        &missing_fault_thm,
        "missing required theorem Anneal.MirWp.reaches_fault_and_exclusive_of_wpFault",
    );

    // Non-theorem proof (`def` instead of `theorem`).
    let mut def_instead_of_thm = MirWpFixtureSpec::valid();
    def_instead_of_thm.wp_soundness_proof =
        Some("def wellFormed_and_spec_of_wp : Nat := 0".to_string());
    expect_mir_wp_audit_policy_err(
        &def_instead_of_thm,
        "expected Anneal.MirWp.wellFormed_and_spec_of_wp to be a theorem",
    );

    // Proof defined in `Anneal.Wp` instead of `Anneal.MirWp`.
    let mut wrong_proof_mod = MirWpFixtureSpec::valid();
    wrong_proof_mod.wp_soundness_proof = None;
    wrong_proof_mod.anneal_extra = "\
        namespace Anneal.MirWp\n\
        theorem wellFormed_and_spec_of_wp : \
            Trusted.MirSemantics.WpSoundnessClaim Anneal.MirWp.wpProg := \
          And.intro True.intro (And.intro True.intro True.intro)\n\
        end Anneal.MirWp"
        .to_string();
    expect_mir_wp_audit_policy_err(
        &wrong_proof_mod,
        "expected Anneal.MirWp.wellFormed_and_spec_of_wp to be defined in \
         Anneal.MirWp, found Anneal.Wp",
    );

    // Weakened / wrong-type proof (`True` instead of
    // `WpSoundnessClaim wpProg`).
    let mut weakened_wp_thm = MirWpFixtureSpec::valid();
    weakened_wp_thm.wp_soundness_proof =
        Some("theorem wellFormed_and_spec_of_wp : True := True.intro".to_string());
    expect_mir_wp_audit_policy_err(
        &weakened_wp_thm,
        "theorem Anneal.MirWp.wellFormed_and_spec_of_wp must prove \
         Trusted.MirSemantics.WpSoundnessClaim Anneal.MirWp.wpProg directly",
    );

    // Non-definition claim (`inductive` instead of `def`).
    let mut non_def_claim = MirWpFixtureSpec::valid();
    non_def_claim.wp_soundness_claim =
        Some("inductive WpSoundnessClaim (_f : Nat) : Prop where\n  | intro".to_string());
    non_def_claim.wp_soundness_proof = Some(
        "theorem wellFormed_and_spec_of_wp : \
         Trusted.MirSemantics.WpSoundnessClaim Anneal.MirWp.wpProg := \
         Trusted.MirSemantics.WpSoundnessClaim.intro"
            .to_string(),
    );
    expect_mir_wp_audit_policy_err(
        &non_def_claim,
        "expected Trusted.MirSemantics.WpSoundnessClaim to be a definition",
    );

    // Claim defined in `Trusted.MirAst` instead of `Trusted.MirSemantics`.
    let mut wrong_claim_mod = MirWpFixtureSpec::valid();
    wrong_claim_mod.wp_soundness_claim = None;
    wrong_claim_mod.mir_ast_extra = "\
        namespace Trusted.MirSemantics\n\
        def WpSoundnessClaim (_f : Nat) : Prop := True\n\
        end Trusted.MirSemantics"
        .to_string();
    wrong_claim_mod.wp_soundness_proof = Some(
        "theorem wellFormed_and_spec_of_wp : \
         Trusted.MirSemantics.WpSoundnessClaim Anneal.MirWp.wpProg := True.intro"
            .to_string(),
    );
    expect_mir_wp_audit_policy_err(
        &wrong_claim_mod,
        "expected Trusted.MirSemantics.WpSoundnessClaim to be defined in \
         Trusted.MirSemantics, found Trusted.MirAst",
    );

    // Claim body missing required `SatisfiesPost` reference
    // (`TrustedBoundary.lean` `requireClaimProof` `reqConsts` check).
    let mut missing_req_const = MirWpFixtureSpec::valid();
    missing_req_const.wp_soundness_claim =
        Some("def WpSoundnessClaim (_f : Nat) : Prop := And Diverges Behavior".to_string());
    missing_req_const.wp_soundness_proof = Some(
        "theorem wellFormed_and_spec_of_wp : \
         Trusted.MirSemantics.WpSoundnessClaim Anneal.MirWp.wpProg := \
         And.intro True.intro True.intro"
            .to_string(),
    );
    expect_mir_wp_audit_policy_err(
        &missing_req_const,
        "claim Trusted.MirSemantics.WpSoundnessClaim body must reference \
         Trusted.MirSemantics.SatisfiesPost",
    );

    // Claim body missing required `Diverges` reference (prevents silently
    // weakening the audited WP claim to partial correctness).
    let mut missing_diverges_const = MirWpFixtureSpec::valid();
    missing_diverges_const.wp_soundness_claim =
        Some("def WpSoundnessClaim (_f : Nat) : Prop := And SatisfiesPost Behavior".to_string());
    missing_diverges_const.wp_soundness_proof = Some(
        "theorem wellFormed_and_spec_of_wp : \
         Trusted.MirSemantics.WpSoundnessClaim Anneal.MirWp.wpProg := \
         And.intro True.intro True.intro"
            .to_string(),
    );
    expect_mir_wp_audit_policy_err(
        &missing_diverges_const,
        "claim Trusted.MirSemantics.WpSoundnessClaim body must reference \
         Trusted.MirSemantics.Diverges",
    );

    // Fault claim body missing required `Diverges` reference.
    let mut missing_fault_diverges_const = MirWpFixtureSpec::valid();
    missing_fault_diverges_const.wp_fault_soundness_claim = Some(
        "def WpFaultSoundnessClaim (_f : Nat) : Prop := And ReachesResult WellFormed".to_string(),
    );
    missing_fault_diverges_const.wp_fault_soundness_proof = Some(
        "theorem reaches_fault_and_exclusive_of_wpFault : \
         Trusted.MirSemantics.WpFaultSoundnessClaim Anneal.MirWp.wpFaultProg := \
         And.intro True.intro True.intro"
            .to_string(),
    );
    expect_mir_wp_audit_policy_err(
        &missing_fault_diverges_const,
        "claim Trusted.MirSemantics.WpFaultSoundnessClaim body must reference \
         Trusted.MirSemantics.Diverges",
    );

    // Fault claim body missing required `WellFormed` reference.
    let mut missing_fault_req_const = MirWpFixtureSpec::valid();
    missing_fault_req_const.wp_fault_soundness_claim = Some(
        "def WpFaultSoundnessClaim (_f : Nat) : Prop := And ReachesResult Diverges".to_string(),
    );
    missing_fault_req_const.wp_fault_soundness_proof = Some(
        "theorem reaches_fault_and_exclusive_of_wpFault : \
         Trusted.MirSemantics.WpFaultSoundnessClaim Anneal.MirWp.wpFaultProg := \
         And.intro True.intro True.intro"
            .to_string(),
    );
    expect_mir_wp_audit_policy_err(
        &missing_fault_req_const,
        "claim Trusted.MirSemantics.WpFaultSoundnessClaim body must reference \
         Trusted.MirSemantics.WellFormed",
    );

    // Missing Profile v2 `ExecSoundnessClaimV2` from `Trusted.MirSemantics`.
    let mut missing_v2_claim = MirWpFixtureSpec::valid();
    missing_v2_claim.exec_soundness_claim_v2 = None;
    missing_v2_claim.exec_soundness_proof_v2 = None;
    expect_mir_wp_audit_policy_err(
        &missing_v2_claim,
        "missing required claim Trusted.MirSemantics.ExecSoundnessClaimV2",
    );

    // Missing `wellFormed_and_spec_of_execV2`.
    let mut missing_v2_thm = MirWpFixtureSpec::valid();
    missing_v2_thm.exec_soundness_proof_v2 = None;
    expect_mir_wp_audit_policy_err(
        &missing_v2_thm,
        "missing required theorem Anneal.MirWp.wellFormed_and_spec_of_execV2",
    );

    // Weakened Profile v2 proof (`True` instead of
    // `ExecSoundnessClaimV2 execProgV2`).
    let mut weakened_v2_thm = MirWpFixtureSpec::valid();
    weakened_v2_thm.exec_soundness_proof_v2 =
        Some("theorem wellFormed_and_spec_of_execV2 : True := True.intro".to_string());
    expect_mir_wp_audit_policy_err(
        &weakened_v2_thm,
        "theorem Anneal.MirWp.wellFormed_and_spec_of_execV2 must prove \
         Trusted.MirSemantics.ExecSoundnessClaimV2 Anneal.MirWp.execProgV2 directly",
    );

    // Profile v2 claim bodies each missing one required semantic constant.
    for (body, dropped) in [
        ("And DivergesV2 BehaviorV2", "SatisfiesPostV2"),
        ("And SatisfiesPostV2 BehaviorV2", "DivergesV2"),
        ("And SatisfiesPostV2 DivergesV2", "BehaviorV2"),
    ] {
        let mut missing_v2_const = MirWpFixtureSpec::valid();
        missing_v2_const.exec_soundness_claim_v2 =
            Some(format!("def ExecSoundnessClaimV2 (_f : Nat) : Prop := {body}"));
        missing_v2_const.exec_soundness_proof_v2 = Some(
            "theorem wellFormed_and_spec_of_execV2 : \
             Trusted.MirSemantics.ExecSoundnessClaimV2 Anneal.MirWp.execProgV2 := \
             And.intro True.intro True.intro"
                .to_string(),
        );
        expect_mir_wp_audit_policy_err(
            &missing_v2_const,
            &format!(
                "claim Trusted.MirSemantics.ExecSoundnessClaimV2 body must reference \
                 Trusted.MirSemantics.{dropped}"
            ),
        );
    }

    // Missing Profile v2 `SafeContractSoundnessClaimV2`.
    let mut missing_sc_claim = MirWpFixtureSpec::valid();
    missing_sc_claim.safe_contract_soundness_claim_v2 = None;
    missing_sc_claim.safe_contract_soundness_proof_v2 = None;
    expect_mir_wp_audit_policy_err(
        &missing_sc_claim,
        "missing required claim Trusted.MirSemantics.SafeContractSoundnessClaimV2",
    );

    // Missing `safeContract_soundness_of_execV2`.
    let mut missing_sc_thm = MirWpFixtureSpec::valid();
    missing_sc_thm.safe_contract_soundness_proof_v2 = None;
    expect_mir_wp_audit_policy_err(
        &missing_sc_thm,
        "missing required theorem Anneal.MirWp.safeContract_soundness_of_execV2",
    );

    // `SafeContractSoundnessClaimV2` body missing one required constant.
    let mut missing_sc_const = MirWpFixtureSpec::valid();
    missing_sc_const.safe_contract_soundness_claim_v2 = Some(
        "def SafeContractSoundnessClaimV2 (_f : Nat) : Prop := \
         And EffectMaskV2 (And SafeContractV2 (And SafeContractV2.post \
         (And SatisfiesSafeContractV2 BodySatisfiesSafeContractV2)))"
            .to_string(),
    );
    missing_sc_const.safe_contract_soundness_proof_v2 = Some(
        "theorem safeContract_soundness_of_execV2 : \
         Trusted.MirSemantics.SafeContractSoundnessClaimV2 Anneal.MirWp.execProgV2 := \
         And.intro True.intro (And.intro True.intro (And.intro True.intro \
         (And.intro True.intro True.intro)))"
            .to_string(),
    );
    expect_mir_wp_audit_policy_err(
        &missing_sc_const,
        "claim Trusted.MirSemantics.SafeContractSoundnessClaimV2 body must reference \
         Trusted.MirSemantics.EffectMaskV2.noAbort",
    );
}
