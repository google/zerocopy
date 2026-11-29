// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Canary claims that drop or duplicate a pinned constant.

use super::*;

pub(super) fn rejects_canary_claims_missing_pinned_constants() {
    // Memory-lifecycle canary claim that drops `forceAllocation` (so the
    // `.indirect`-local path is no longer exercised).
    let mut weak_memory_canary = MirWpFixtureSpec::valid();
    weak_memory_canary.canary_claim_overrides.insert(
        "CanaryMemoryLifecycleAnnealClaim".to_string(),
        Some(
            "def CanaryMemoryLifecycleAnnealClaim : Prop := \
             And PositiveCanaryClaim (And initState (And evalStep (And readBytes readBytes)))"
                .to_string(),
        ),
    );
    expect_mir_wp_audit_policy_err(
        &weak_memory_canary,
        "claim Trusted.MirSemantics.CanaryMemoryLifecycleAnnealClaim body must reference \
         Trusted.MirSemantics.forceAllocation",
    );

    // Crate/unit/body-verified, `char`, `BinOp.cmp`, overflow-pair, and
    // `IntToInt` cast canary claims that each replace one pinned constant with
    // a duplicate of another (so the operation, fixture, contract symbol, or UB
    // path is no longer exercised while the synthetic proof still type-checks).
    // Each weakened body keeps every other required constant, so the
    // rejection names exactly the dropped one.
    for (claim, weakened_body, dropped) in [
        (
            "CanaryCrateAndBodyVerifiedAnnealClaim",
            "And UnitTheorem (And UnitTheorem BodyVerified)",
            "Trusted.MirSemantics.CrateTheorem",
        ),
        (
            "CanaryCrateAndBodyVerifiedAnnealClaim",
            "And CrateTheorem (And CrateTheorem BodyVerified)",
            "Trusted.MirSemantics.UnitTheorem",
        ),
        (
            "CanaryCrateAndBodyVerifiedAnnealClaim",
            "And CrateTheorem (And UnitTheorem CrateTheorem)",
            "Trusted.MirSemantics.BodyVerified",
        ),
        (
            "CanaryPositiveCharAndCmpAnnealClaim",
            "And PositiveCanaryClaim (And mkBinOpProg (And mkBinOpProg \
             (And Trusted.MirAst.MirTy.char (And charVal \
             (And mkCmpDiscriminantProg progCharSwitch)))))",
            "Trusted.MirAst.BinOp.cmp",
        ),
        (
            "CanaryNegativeCharAndCmpAnnealClaim",
            "And NegativeCanaryClaim (And progInvalidCharConstUb \
             (And progInvalidCharConstUb (And mkBinOpProg \
             (And Trusted.MirAst.BinOp.cmp mkUnOpProg))))",
            "Trusted.MirSemantics.progInvalidCharSwitchCaseUb",
        ),
        (
            "CanaryPositiveOverflowOpsAnnealClaim",
            "And PositiveCanaryClaim (And mkBinOpProg (And overflowPairTy \
             (And Trusted.MirAst.BinOp.addWithOverflow \
             (And Trusted.MirAst.BinOp.subWithOverflow \
             Trusted.MirAst.BinOp.subWithOverflow))))",
            "Trusted.MirAst.BinOp.mulWithOverflow",
        ),
        (
            "CanaryPositiveIntToIntCastAnnealClaim",
            "And PositiveCanaryClaim (And charVal (And Trusted.MirAst.MirTy.char charVal))",
            "Trusted.MirSemantics.mkIntToIntCastProg",
        ),
        (
            "CanaryNegativeIntToIntCastAnnealClaim",
            "And NegativeCanaryClaim (And mkIntToIntCastProg \
             (And Trusted.MirAst.MirTy.char mkIntToIntCastProg))",
            "Trusted.MirSemantics.progCastUninitSourceUb",
        ),
    ] {
        let mut weak_canary = MirWpFixtureSpec::valid();
        weak_canary.canary_claim_overrides.insert(
            claim.to_string(),
            Some(format!("def {claim} : Prop := {weakened_body}")),
        );
        expect_mir_wp_audit_policy_err(
            &weak_canary,
            &format!("claim Trusted.MirSemantics.{claim} body must reference {dropped}"),
        );
    }
}
