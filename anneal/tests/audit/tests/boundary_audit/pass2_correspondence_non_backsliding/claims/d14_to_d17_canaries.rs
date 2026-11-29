// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! D14–D17 `char`/`cmp`, cast, overflow, and call canary claim checks.

use super::*;

/// Verifies that weakening any D14–D17 canary claim drops its required
/// constant check and fails closed in `CorrespondenceAudit`.
pub(super) fn weakened_d14_to_d17_fail_closed(
    harness: &mut CorrespondenceHarness,
    valid_proofs: &ProofsSpec,
) {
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
            valid_proofs,
        );
        harness.assert_default_rejected(&format!(
            "claim Trusted.Correspondence.{claim} body must reference {dropped}"
        ));
    }
}
