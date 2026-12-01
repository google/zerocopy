// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Canonical synthetic `Trusted.MirAst` / `Trusted.MirSemantics` /
//! `Anneal.MirWp` / `Anneal.MirWp.Canaries` fixture matching
//! `anneal/trusted/audit/TrustedBoundary.lean`'s `verifyMirWpCoreTheorems`.
//!
//! Centralizes the synthetic canary table and module renderer so negative
//! `boundary_audit` tests can mutate a single admission check in isolation
//! without duplicating 25+ canary declarations across test files.

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

use crate::{
    TestResult,
    audit_fixture::{DEFAULT_VETTED_HEADER, LeanAuditFixture, OleanCachePolicy},
};

/// One required canary pair enforced by `verifyMirWpCoreTheorems`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SyntheticCanary {
    /// Claim name under `Trusted.MirSemantics`.
    pub claim: &'static str,
    /// Proof theorem name under `Anneal.MirWp` (defined in
    /// `Anneal.MirWp.Canaries`).
    pub proof: &'static str,
    /// Minimal `Prop` body referencing every required constant for `claim`.
    pub body: &'static str,
    /// Minimal Lean proof term witnessing `body`.
    pub proof_term: &'static str,
}

/// Core WP and Profile v2 soundness claims `(claim_name, param, proof_name)`
/// enforced by `verifyMirWpCoreTheorems`.
pub const CORE_WP_CLAIMS: &[(&str, &str, &str)] = &[
    ("WpSoundnessClaim", "wpProg", "wellFormed_and_spec_of_wp"),
    ("WpFaultSoundnessClaim", "wpFaultProg", "reaches_fault_and_exclusive_of_wpFault"),
    ("ExecSoundnessClaimV2", "execProgV2", "wellFormed_and_spec_of_execV2"),
    ("SafeContractSoundnessClaimV2", "execProgV2", "safeContract_soundness_of_execV2"),
];

/// Required public aliases `(alias_under_Trusted, target_under_MirSemantics)`
/// enforced by `verifyMirWpCoreTheorems`.
pub const PUBLIC_MIR_ALIASES: &[(&str, &str)] = &[
    ("Crate", "Crate"),
    ("CrateTheorem", "CrateTheorem"),
    ("UnitTheorem", "UnitTheorem"),
    ("CrateV2", "CrateV2"),
    ("CrateTheoremV2", "CrateTheoremV2"),
    ("UnitTheoremV2", "UnitTheoremV2"),
];

/// Complete synthetic canary catalog matching `verifyMirWpCoreTheorems` in
/// `anneal/trusted/audit/TrustedBoundary.lean`.
pub const SYNTHETIC_CANARIES: &[SyntheticCanary] = &[
    SyntheticCanary {
        claim: "CanaryPositiveAddAnnealClaim",
        proof: "canary_positive_add_anneal",
        body: "PositiveCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryPositiveEmptyUnitFnClaim",
        proof: "canary_positive_empty_unit_fn",
        body: "PositiveCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryPositiveStmtsAndCfAnnealClaim",
        proof: "canary_positive_stmts_and_cf_anneal",
        body: "PositiveCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryPositiveUnopAnnealClaim",
        proof: "canary_positive_unop_anneal",
        body: "PositiveCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryPositiveAllBinopsAnnealClaim",
        proof: "canary_positive_all_binops_anneal",
        body: "PositiveCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryPositiveAllIntWidthsAnnealClaim",
        proof: "canary_positive_all_int_widths_anneal",
        body: "IntWidthBoundaryCanary",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryNegativeUbDivZeroAnnealClaim",
        proof: "canary_negative_ub_div_zero_anneal",
        body: "NegativeCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryNegativeUbSignedRemOverflowI8Claim",
        proof: "canary_negative_ub_signed_rem_overflow_i8",
        body: "NegativeCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryNegativeUnsupportedAnnealClaim",
        proof: "canary_negative_unsupported_anneal",
        body: "NegativeCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryNegativeUbAddUncheckedOverflowU32Claim",
        proof: "canary_negative_ub_add_unchecked_overflow_u32",
        body: "And NegativeCanaryClaim PositiveCanaryClaim",
        proof_term: "And.intro True.intro True.intro",
    },
    SyntheticCanary {
        claim: "CanaryNegativeUbShiftUncheckedAtBitwidthAnnealClaim",
        proof: "canary_negative_ub_shift_unchecked_at_bitwidth_anneal",
        body: "NegativeCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryNegativeUbStorageDeadReadAnnealClaim",
        proof: "canary_negative_ub_storage_dead_read_anneal",
        body: "NegativeCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryNegativeUbStorageDeadReturnPlaceAnnealClaim",
        proof: "canary_negative_ub_storage_dead_return_place_anneal",
        body: "NegativeCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryNegativeUbUnreachableAnnealClaim",
        proof: "canary_negative_ub_unreachable_anneal",
        body: "NegativeCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryNegativeUnsupportedUnsignedNegAnnealClaim",
        proof: "canary_negative_unsupported_unsigned_neg_anneal",
        body: "NegativeCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryPositiveEnumExplicitReprAnnealClaim",
        proof: "canary_positive_enum_explicit_repr_anneal",
        body: "PositiveCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryPositiveZstSingleEnumAnnealClaim",
        proof: "canary_positive_zst_single_enum_anneal",
        body: "PositiveCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryNegativeUbEnumInvalidTagAndUninitAnnealClaim",
        proof: "canary_negative_ub_enum_invalid_tag_and_uninit_anneal",
        body: "NegativeCanaryClaim",
        proof_term: "True.intro",
    },
    SyntheticCanary {
        claim: "CanaryCrateAndBodyVerifiedAnnealClaim",
        proof: "canary_crate_and_body_verified_anneal",
        body: "And CrateTheorem (And UnitTheorem BodyVerified)",
        proof_term: "And.intro True.intro (And.intro True.intro True.intro)",
    },
    SyntheticCanary {
        claim: "CanaryMemoryLifecycleAnnealClaim",
        proof: "canary_memory_lifecycle_anneal",
        body: "And PositiveCanaryClaim (And initState (And evalStep \
               (And forceAllocation readBytes)))",
        proof_term: "And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro (And.intro True.intro True.intro)))",
    },
    SyntheticCanary {
        claim: "CanaryPositiveCharAndCmpAnnealClaim",
        proof: "canary_positive_char_and_cmp_anneal",
        body: "And PositiveCanaryClaim (And mkBinOpProg \
               (And Trusted.MirAst.BinOp.cmp (And Trusted.MirAst.MirTy.char \
               (And charVal (And mkCmpDiscriminantProg progCharSwitch)))))",
        proof_term: "And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro (And.intro True.intro True.intro)))))",
    },
    SyntheticCanary {
        claim: "CanaryNegativeCharAndCmpAnnealClaim",
        proof: "canary_negative_char_and_cmp_anneal",
        body: "And NegativeCanaryClaim (And progInvalidCharConstUb \
               (And progInvalidCharSwitchCaseUb (And mkBinOpProg \
               (And Trusted.MirAst.BinOp.cmp mkUnOpProg))))",
        proof_term: "And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro True.intro))))",
    },
    SyntheticCanary {
        claim: "CanaryPositiveOverflowOpsAnnealClaim",
        proof: "canary_positive_overflow_ops_anneal",
        body: "And PositiveCanaryClaim (And mkBinOpProg (And overflowPairTy \
               (And Trusted.MirAst.BinOp.addWithOverflow \
               (And Trusted.MirAst.BinOp.subWithOverflow \
               Trusted.MirAst.BinOp.mulWithOverflow))))",
        proof_term: "And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro True.intro))))",
    },
    SyntheticCanary {
        claim: "CanaryPositiveIntToIntCastAnnealClaim",
        proof: "canary_positive_int_to_int_cast_anneal",
        body: "And PositiveCanaryClaim (And mkIntToIntCastProg \
               (And Trusted.MirAst.MirTy.char charVal))",
        proof_term: "And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro True.intro))",
    },
    SyntheticCanary {
        claim: "CanaryNegativeIntToIntCastAnnealClaim",
        proof: "canary_negative_int_to_int_cast_anneal",
        body: "And NegativeCanaryClaim (And mkIntToIntCastProg \
               (And Trusted.MirAst.MirTy.char progCastUninitSourceUb))",
        proof_term: "And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro True.intro))",
    },
    SyntheticCanary {
        claim: "CanaryContractAnnealClaim",
        proof: "canary_contract_anneal",
        body: "And EffectMask.totalNormal (And EffectMask.partialAnyExit \
               (And FnContract (And decodeScalar (And scalarAsInt \
               (And BodyContractSatisfied (And ContractPreInhabited \
               (And ContractSignature (And bodyMatchesContractSignature \
               (And ContractEntry (And ContractSpecs \
               (And contractEntryRbLookup UnitTheorem)))))))))))",
        proof_term: "And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro (And.intro True.intro \
                     (And.intro True.intro (And.intro True.intro \
                     True.intro)))))))))))",
    },
];

/// Configurable synthetic fixture containing minimal `Trusted.MirAst`,
/// `Trusted.MirSemantics`, `Anneal.Wp` (or a configured `Anneal.*` umbrella),
/// `Anneal.MirWp`, and decoupled `Anneal.MirWp.Canaries` modules that pass
/// `verifyMirWpCoreTheorems` out of the box. Individual negative tests can
/// override or omit any single claim, proof, or alias in isolation.
#[derive(Clone, Debug)]
pub struct MirWpFixtureSpec {
    pub mir_ast_extra: String,
    pub wp_soundness_claim: Option<String>,
    pub wp_fault_soundness_claim: Option<String>,
    pub exec_soundness_claim_v2: Option<String>,
    pub safe_contract_soundness_claim_v2: Option<String>,
    pub canary_claim_overrides: BTreeMap<String, Option<String>>,
    pub public_alias_overrides: BTreeMap<String, Option<String>>,
    /// Dotted Lean module name of the synthetic theory umbrella file under
    /// `theory/` (defaults to `"Anneal.Wp"` -> `theory/Anneal/Wp.lean`; e.g.,
    /// `"Anneal"` -> `theory/Anneal.lean` for synthetic legacy fixtures).
    pub theory_umbrella_module: String,
    pub anneal_extra: String,
    pub wp_soundness_proof: Option<String>,
    pub wp_fault_soundness_proof: Option<String>,
    pub exec_soundness_proof_v2: Option<String>,
    pub safe_contract_soundness_proof_v2: Option<String>,
    pub canary_proof_overrides: BTreeMap<String, Option<String>>,
    pub mir_wp_extra: String,
    pub include_canaries_module: bool,
    pub canaries_extra: String,
    /// When `true`, render Lean 4 `module` / `public import` /
    /// `@[expose] public section` headers matching
    /// `fixtures/audit-positive.lean`.
    pub module_syntax: bool,
}

fn is_valid_lean_ident_segment(segment: &str) -> bool {
    let mut chars = segment.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

impl MirWpFixtureSpec {
    /// Construct a valid baseline spec passing `verifyMirWpCoreTheorems`.
    pub fn valid() -> Self {
        Self {
            mir_ast_extra: String::new(),
            wp_soundness_claim: Some(
                "def WpSoundnessClaim (_f : Nat) : Prop := \
                 And SatisfiesPost (And Diverges Behavior)"
                    .to_string(),
            ),
            wp_fault_soundness_claim: Some(
                "def WpFaultSoundnessClaim (_f : Nat) : Prop := \
                 And ReachesResult (And Diverges WellFormed)"
                    .to_string(),
            ),
            exec_soundness_claim_v2: Some(
                "def ExecSoundnessClaimV2 (_f : Nat) : Prop := \
                 And SatisfiesPostV2 (And DivergesV2 BehaviorV2)"
                    .to_string(),
            ),
            safe_contract_soundness_claim_v2: Some(
                "def SafeContractSoundnessClaimV2 (_f : Nat) : Prop := \
                 And EffectMaskV2 (And EffectMaskV2.noAbort \
                 (And SafeContractV2 (And SafeContractV2.post \
                 (And SatisfiesSafeContractV2 BodySatisfiesSafeContractV2))))"
                    .to_string(),
            ),
            canary_claim_overrides: BTreeMap::new(),
            public_alias_overrides: BTreeMap::new(),
            theory_umbrella_module: "Anneal.Wp".to_string(),
            anneal_extra: String::new(),
            wp_soundness_proof: Some(
                "theorem wellFormed_and_spec_of_wp : \
                 Trusted.MirSemantics.WpSoundnessClaim Anneal.MirWp.wpProg := \
                 And.intro True.intro (And.intro True.intro True.intro)"
                    .to_string(),
            ),
            wp_fault_soundness_proof: Some(
                "theorem reaches_fault_and_exclusive_of_wpFault : \
                 Trusted.MirSemantics.WpFaultSoundnessClaim \
                 Anneal.MirWp.wpFaultProg := \
                 And.intro True.intro (And.intro True.intro True.intro)"
                    .to_string(),
            ),
            exec_soundness_proof_v2: Some(
                "theorem wellFormed_and_spec_of_execV2 : \
                 Trusted.MirSemantics.ExecSoundnessClaimV2 \
                 Anneal.MirWp.execProgV2 := \
                 And.intro True.intro (And.intro True.intro True.intro)"
                    .to_string(),
            ),
            safe_contract_soundness_proof_v2: Some(
                "theorem safeContract_soundness_of_execV2 : \
                 Trusted.MirSemantics.SafeContractSoundnessClaimV2 \
                 Anneal.MirWp.execProgV2 := \
                 And.intro True.intro (And.intro True.intro \
                 (And.intro True.intro (And.intro True.intro \
                 (And.intro True.intro True.intro))))"
                    .to_string(),
            ),
            canary_proof_overrides: BTreeMap::new(),
            mir_wp_extra: String::new(),
            include_canaries_module: true,
            canaries_extra: String::new(),
            module_syntax: false,
        }
    }

    /// Construct a valid baseline spec rendered with Lean 4 `module` /
    /// `public import` / `@[expose] public section` headers.
    pub fn valid_module_style() -> Self {
        let mut spec = Self::valid();
        spec.module_syntax = true;
        spec
    }
}

mod materialize;
mod render;
#[cfg(test)]
mod tests;
