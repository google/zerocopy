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

fn slice_block<'a>(text: &'a str, start_tok: &str, end_tok: &str) -> &'a str {
    let start = text.find(start_tok).unwrap_or_else(|| panic!("missing {start_tok:?}"));
    let end = text[start..].find(end_tok).unwrap_or_else(|| panic!("missing {end_tok:?}")) + start;
    &text[start..end]
}

#[test]
fn d14_to_d17_all_pins_missing_and_wrong_proofs_fail_closed() {
    let mut harness = CorrespondenceHarness::new();
    let valid_claims = ClaimsSpec::valid();
    let claims_src = valid_claims.render();
    let valid_proofs = ProofsSpec::valid();
    let proofs_src = valid_proofs.render();

    // Every D14-D17 required constant pin not covered in `L1..=66` fails
    // closed when dropped from its canary claim body.
    let claims: [(&str, &str, &[&str]); 5] = [
        (
            "CanaryD14CharCmpAndSwitchOkClaim",
            "def CanaryD15IntToIntCastClaim",
            &[
                "Trusted.MirSemantics.mkBinOpProg",
                "Trusted.MirAst.MirTy.char",
                "Trusted.MirSemantics.mkCmpDiscriminantProg",
                "Trusted.MirSemantics.progCharSwitch",
                "Trusted.MirSemantics.WellFormed",
                "Trusted.MirSemantics.Behavior",
                "RefWellFormed",
                "RefBehavior",
                "encodeProg",
            ],
        ),
        (
            "CanaryD15IntToIntCastClaim",
            "def CanaryD16WithOverflowOkClaim",
            &[
                "Trusted.MirAst.MirTy.char",
                "Trusted.MirSemantics.WellFormed",
                "Trusted.MirSemantics.Behavior",
                "Trusted.MirSemantics.ReachesResult",
                "RefWellFormed",
                "RefBehavior",
                "RefReachesOutcome",
                "encodeProg",
            ],
        ),
        (
            "CanaryD16WithOverflowOkClaim",
            "def CanaryD17CallAndSysrootCallClaim",
            &[
                "Trusted.MirSemantics.mkBinOpProg",
                "Trusted.MirSemantics.overflowPairTy",
                "Trusted.MirAst.BinOp.subWithOverflow",
                "Trusted.MirSemantics.WellFormed",
                "Trusted.MirSemantics.Behavior",
                "RefWellFormed",
                "RefBehavior",
                "encodeProg",
            ],
        ),
        (
            "CanaryD17CallAndSysrootCallClaim",
            "def CanaryD17AssertPanicAbortClaim",
            &[
                "progSysrootUncheckedAddOkD17",
                "progSysrootUncheckedAddUbD17",
                "queryU16_19",
                "Trusted.MirSemantics.scalarNatVal",
                "Trusted.MirSemantics.WellFormed",
                "Trusted.MirSemantics.Behavior",
                "Trusted.MirSemantics.ReachesResult",
                "RefWellFormed",
                "RefBehavior",
                "RefReachesOutcome",
                "encodeProg",
            ],
        ),
        (
            "CanaryD17AssertPanicAbortClaim",
            "def RefStepSoundForAllowedStepClaim",
            &[
                "mkAssertProg",
                "Trusted.MirAst.PanicStrategy.unwind",
                "Trusted.MirAst.AssertKind.divByZero",
                "Trusted.MirAst.AssertKind.boundsCheck",
                "Trusted.MirAst.AssertKind.misalignedPtrDeref",
                "Trusted.MirAst.UnwindAction.continue_",
                "Trusted.MirAst.UnwindAction.cleanup",
                "Trusted.MirSemantics.TerminalOut.aborted",
                "Trusted.MirSemantics.WellFormed",
                "Trusted.MirSemantics.Behavior",
                "Trusted.MirSemantics.ReachesResult",
                "RefWellFormed",
                "RefBehavior",
                "RefReachesOutcome",
                "encodeProg",
            ],
        ),
    ];

    for (claim, next_def, pins) in claims {
        let block = slice_block(&claims_src, &format!("def {claim} : Prop :="), next_def);
        for &tok in pins {
            assert!(block.contains(tok), "missing {tok:?} in {claim}");
            let is_prop = tok.starts_with("Ref")
                || tok.ends_with("WellFormed")
                || tok.ends_with("Behavior")
                || tok.ends_with("ReachesResult");
            let sub = if is_prop { "True" } else { "decodeProg" };
            let dropped = if tok.starts_with("Trusted.") {
                tok.to_string()
            } else {
                format!("Trusted.Correspondence.{tok}")
            };
            let weakened = block.replace(tok, sub);
            harness.publish(&valid_claims.clone().with_replace(block, weakened), &valid_proofs);
            harness.assert_default_rejected(&format!(
                "claim Trusted.Correspondence.{claim} body must reference {dropped}"
            ));
        }
    }

    // Tautological body (`:= True`), missing claim, missing theorem, and
    // wrong proof type for D14-D17 fail closed.
    let mut check_raw = |c_src: &str, p_src: &str, expected: &str| {
        harness.compile_trusted(
            &crate::common::correspondence_dsl::CORR_DEPS,
            "Trusted.Correspondence",
            c_src,
        );
        harness.compile_corr_proof(
            &["Trusted.Correspondence"],
            "Anneal.MirCorrespondenceProof",
            p_src,
        );
        harness.assert_default_rejected(expected);
    };

    let d14_def = slice_block(&claims_src, "def CanaryD14", "def CanaryD15");
    let d14_prf = slice_block(&proofs_src, "theorem canary_D14", "theorem canary_D15");
    let d14_c =
        claims_src.replace(d14_def, "def CanaryD14CharCmpAndSwitchOkClaim : Prop := True\n");
    let d14_p = proofs_src.replace(
        d14_prf,
        "theorem canary_D14_char_cmp_and_switch_ok : CanaryD14CharCmpAndSwitchOkClaim := True.intro\n",
    );
    check_raw(
        &d14_c,
        &d14_p,
        "claim Trusted.Correspondence.CanaryD14CharCmpAndSwitchOkClaim body must reference Trusted.MirSemantics.mkBinOpProg",
    );

    let d16_def = slice_block(&claims_src, "def CanaryD16", "def CanaryD17Call");
    let d16_prf = slice_block(&proofs_src, "theorem canary_D16", "theorem canary_D17_call");
    check_raw(
        &claims_src.replace(d16_def, ""),
        &proofs_src.replace(d16_prf, ""),
        "missing required claim Trusted.Correspondence.CanaryD16WithOverflowOkClaim",
    );

    let d17c_prf = slice_block(&proofs_src, "theorem canary_D17_call", "theorem canary_D17_assert");
    check_raw(
        &claims_src,
        &proofs_src.replace(d17c_prf, ""),
        "missing required theorem Anneal.MirCorrespondenceProof.canary_D17_call_and_sysroot_call",
    );

    let d17p_prf = slice_block(&proofs_src, "theorem canary_D17_assert", "theorem refStep_sound");
    let d17p_bad = proofs_src
        .replace(d17p_prf, "theorem canary_D17_assert_panic_abort : True := True.intro\n");
    check_raw(
        &claims_src,
        &d17p_bad,
        "theorem Anneal.MirCorrespondenceProof.canary_D17_assert_panic_abort must prove Trusted.Correspondence.CanaryD17AssertPanicAbortClaim directly",
    );
}
