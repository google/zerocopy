// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! D11–D13 enum canary claim-weakening checks.

use super::*;

/// Verifies that dropping required fixtures or predicates from the D11–D13
/// enum canary claims fails closed in `CorrespondenceAudit`.
pub(super) fn weakened_d11_to_d13_fail_closed(
    harness: &mut CorrespondenceHarness,
    valid_claims_text: &str,
    valid_proofs: &ProofsSpec,
) {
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
        harness.publish(&ClaimsSpec::valid().with_replace(valid_def, weakened_def), valid_proofs);
        harness.assert_default_rejected(&format!(
            "claim Trusted.Correspondence.{claim} body must reference {dropped}"
        ));
    }
}
