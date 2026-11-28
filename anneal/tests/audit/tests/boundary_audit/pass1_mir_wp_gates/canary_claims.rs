// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `MirWp` claim/proof rules for canaries and contract canaries.

use super::*;

/// Verifies every rejection branch of `requireClaimProof` (exact-claim mode,
/// `argName? = none`) in `TrustedBoundary.lean` across the 26 canary claims
/// (missing claim, non-definition claim, wrong-module claim, non-`Prop` claim,
/// claim body missing required constant, missing canary theorem, non-theorem
/// proof, wrong-module proof, and weakened/wrong-type canary theorem).
#[test]
fn enforces_mir_wp_canary_claim_proof_rules() {
    claim_shape::rejects_malformed_canary_claims_and_proofs();
    pinned_constants::rejects_canary_claims_missing_pinned_constants();
    core_aliases::rejects_bad_mir_wp_core_aliases();
}

fn assert_drop_one_contract_req_consts(cases: &[(&str, &str)]) {
    for &(weakened_body, dropped) in cases {
        let mut weak_canary = MirWpFixtureSpec::valid();
        weak_canary.canary_claim_overrides.insert(
            "CanaryContractAnnealClaim".to_string(),
            Some(format!("def CanaryContractAnnealClaim : Prop := {weakened_body}")),
        );
        expect_mir_wp_audit_policy_err(
            &weak_canary,
            &format!(
                "claim Trusted.MirSemantics.CanaryContractAnnealClaim body must reference {dropped}"
            ),
        );
    }
}

/// Verifies missing/weakened `CanaryContractAnnealClaim` and
/// `canary_contract_anneal` rejection plus the first contract constants slice.
#[test]
fn enforces_mir_wp_contract_canary_claim_proof_rules() {
    let mut missing_contract_claim = MirWpFixtureSpec::valid();
    missing_contract_claim
        .canary_claim_overrides
        .insert("CanaryContractAnnealClaim".to_string(), None);
    missing_contract_claim
        .canary_proof_overrides
        .insert("canary_contract_anneal".to_string(), None);
    expect_mir_wp_audit_policy_err(
        &missing_contract_claim,
        "missing required claim Trusted.MirSemantics.CanaryContractAnnealClaim",
    );

    let mut weakened_contract_canary = MirWpFixtureSpec::valid();
    weakened_contract_canary.canary_proof_overrides.insert(
        "canary_contract_anneal".to_string(),
        Some("theorem canary_contract_anneal : True := True.intro".to_string()),
    );
    expect_mir_wp_audit_policy_err(
        &weakened_contract_canary,
        "theorem Anneal.MirWp.canary_contract_anneal must prove \
         Trusted.MirSemantics.CanaryContractAnnealClaim directly",
    );

    assert_drop_one_contract_req_consts(&[
        (
            "And EffectMask.partialAnyExit (And EffectMask.partialAnyExit \
             (And FnContract (And decodeScalar (And scalarAsInt \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.EffectMask.totalNormal",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.totalNormal \
             (And FnContract (And decodeScalar (And scalarAsInt \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.EffectMask.partialAnyExit",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And UnitTheorem (And decodeScalar (And scalarAsInt \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.FnContract",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And FnContract (And scalarAsInt (And scalarAsInt \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.decodeScalar",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And FnContract (And decodeScalar (And decodeScalar \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.scalarAsInt",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And FnContract (And decodeScalar (And scalarAsInt \
             (And ContractPreInhabited (And ContractPreInhabited \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.BodyContractSatisfied",
        ),
    ]);
}

/// Verifies the remaining required constants in `CanaryContractAnnealClaim`.
#[test]
fn enforces_mir_wp_contract_canary_req_consts() {
    assert_drop_one_contract_req_consts(&[
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And FnContract (And decodeScalar (And scalarAsInt \
             (And BodyContractSatisfied (And BodyContractSatisfied \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.ContractPreInhabited",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And FnContract (And decodeScalar (And scalarAsInt \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And bodyMatchesContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.ContractSignature",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And FnContract (And decodeScalar (And scalarAsInt \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And ContractSignature (And ContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.bodyMatchesContractSignature",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And FnContract (And decodeScalar (And scalarAsInt \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractSpecs (And ContractSpecs \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.ContractEntry",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And FnContract (And decodeScalar (And scalarAsInt \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractEntry \
             (And contractEntryRbLookup UnitTheorem)))))))))))",
            "Trusted.MirSemantics.ContractSpecs",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And FnContract (And decodeScalar (And scalarAsInt \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And ContractSpecs UnitTheorem)))))))))))",
            "Trusted.MirSemantics.contractEntryRbLookup",
        ),
        (
            "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
             (And FnContract (And decodeScalar (And scalarAsInt \
             (And BodyContractSatisfied (And ContractPreInhabited \
             (And ContractSignature (And bodyMatchesContractSignature \
             (And ContractEntry (And ContractSpecs \
             (And contractEntryRbLookup ContractEntry)))))))))))",
            "Trusted.MirSemantics.UnitTheorem",
        ),
    ]);
}

#[path = "canary_claims/claim_shape.rs"]
mod claim_shape;
#[path = "canary_claims/core_aliases.rs"]
mod core_aliases;
#[path = "canary_claims/pinned_constants.rs"]
mod pinned_constants;
