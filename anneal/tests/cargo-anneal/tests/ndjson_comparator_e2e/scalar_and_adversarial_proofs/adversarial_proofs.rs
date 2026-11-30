// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Adversarial scalar proof rejections (`wrong type`, axioms, `opaque`,
//! `partial`, `sorryAx`, and `Trusted.*` leakage).

use super::*;

pub(super) fn run_scalar_ndjson_comparator_rejects_adversarial_proofs() {
    let Some(lean) = require_or_skip_v435_lean("scalar_ndjson_comparator_rejects_adversarial_proofs")
    else {
        return;
    };
    reject_adversarial_proofs(&mut new_v435_checker(&lean), false);
}

/// Pinned admission also runs every target through the comparator, so the
/// `opaque` stub and `partial def` that in-process `.olean` replay accepts
/// are rejected on the default pinned path too.
pub(super) fn run_pinned_ndjson_comparator_rejects_adversarial_proofs() {
    let Some(lean) = require_or_skip_v435_lean("pinned_ndjson_comparator_rejects_adversarial_proofs")
    else {
        return;
    };
    let Some(mut checker) = new_pinned_v435_checker(&lean) else {
        return;
    };
    let tmp = TempDir::new().unwrap();
    let req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, SCALAR_PROOF, false);
    let report = checker.run_target(&req).expect("pinned scalar NDJSON comparator must pass");
    assert_eq!(report["auditMode"], json!("ndjson_comparator"));
    // Pinned runs require `con-ron` and run `nanoda_bin` only under
    // `--paranoid-quorum`.
    assert_eq!(report["kernelsPassed"], json!(["con-ron"]));
    reject_adversarial_proofs(&mut checker, true);
}

fn reject_adversarial_proofs(checker: &mut Checker, pinned: bool) {

    // 1. Wrong theorem statement (`theorem verify : True := True.intro`).
    {
        let tmp = TempDir::new().unwrap();
        let bad_proof = "prelude\nimport Expected\nnamespace Proof\ntheorem verify : True := True.intro\nend Proof\n";
        let req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, bad_proof, false);
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "wrong theorem statement must fail with policy code 1: {err}");
    }

    // 2. Unpermitted custom axiom in `Proof.lean`.
    {
        let tmp = TempDir::new().unwrap();
        let bad_proof = "prelude\nimport Expected\nnamespace Proof\naxiom cheat : Expected.claim\ntheorem verify : Expected.claim := cheat\nend Proof\n";
        let req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, bad_proof, false);
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "custom axiom must fail with policy code 1: {err}");
        assert!(err.message.contains("Proof.cheat"), "{err}");
    }

    // 3. Constructive `opaque` stub in `Proof.lean` (closed `.opaqueInfo` ban).
    {
        let tmp = TempDir::new().unwrap();
        let bad_proof = SCALAR_PROOF.replace(
            "public theorem verify : Expected.claim := by",
            "opaque stubNat : Nat := 0\ntheorem useStub : stubNat = stubNat := rfl\npublic theorem verify : Expected.claim := by\n  have _ := useStub",
        );
        let req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, &bad_proof, false);
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "opaque stub must fail with policy code 1: {err}");
        assert!(err.message.contains("opaque"), "{err}");
    }

    // 4. `partial def` in `Proof.lean` (exported as opaque/partial and rejected
    // by the closed `.opaqueInfo` / `partial` ban).
    {
        let tmp = TempDir::new().unwrap();
        let bad_proof = SCALAR_PROOF.replace(
            "public theorem verify : Expected.claim := by",
            "partial def loopNat (n : Nat) : Nat := loopNat (n + 1)\ntheorem usePartial : loopNat 0 = loopNat 0 := rfl\npublic theorem verify : Expected.claim := by\n  have _ := usePartial",
        );
        let req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, &bad_proof, false);
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "partial def must fail with policy code 1: {err}");
        assert!(
            err.message.contains("opaque") || err.message.contains("partial"),
            "{err}"
        );
    }

    // 5. `sorryAx` rejected by default, admitted only when
    // `allow_sorry_in_proof = true` (reporting `sorryDeclarations` and honest
    // `con-ron` skip).
    {
        let tmp = TempDir::new().unwrap();
        let sorry_proof = "prelude\nimport Expected\nnamespace Proof\ntheorem verify : Expected.claim := sorry\nend Proof\n";
        let req_strict = build_scalar_target_request(tmp.path(), SCALAR_SPEC, sorry_proof, false);
        let err = checker.run_target(&req_strict).unwrap_err();
        assert_eq!(err.code, 1, "sorry must be rejected when allow_sorry_in_proof=false: {err}");
        assert!(err.message.contains("sorryAx"), "{err}");

        let req_tainted = build_scalar_target_request(tmp.path(), SCALAR_SPEC, sorry_proof, true);
        let rep = checker
            .run_target(&req_tainted)
            .expect("sorry must pass when allow_sorry_in_proof=true");
        assert_eq!(rep["auditMode"], json!("ndjson_comparator"));
        assert_eq!(rep["sorryDeclarations"], json!(["Proof.verify"]));
        assert_eq!(rep["kernelsPassed"], json!(["nanoda_bin"]));
        assert_eq!(
            rep["kernelsSkipped"],
            json!([{"kernel": "con-ron", "reason": "sorryAx_present_under_allow_sorry_in_proof"}])
        );
    }

    // 6. A proof-module constant beneath `Trusted` fails closed even though
    // the umbrella `Trusted` module is a retained model module.
    {
        let tmp = TempDir::new().unwrap();
        let bad_proof = SCALAR_PROOF.replace(
            "public theorem verify : Expected.claim := by",
            "def _root_.Trusted.MirSemantics.evil : Nat := 0\ntheorem useEvil : Trusted.MirSemantics.evil = 0 := rfl\npublic theorem verify : Expected.claim := by\n  have _ := useEvil",
        );
        let req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, &bad_proof, false);
        assert!(req.modules.iter().any(|m| m.module == "Trusted" && m.role == TargetRole::Model));
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "Trusted.* in Proof must fail with policy code 1: {err}");
        // Pinned checkers replay with `TrustedBoundary.lean` before the
        // comparator runs, so replay reports the rejection first; unpinned
        // comparator-only runs must reject in `ndjson-comparator`.
        let comparator =
            err.phase == "ndjson-comparator" && err.message.contains("outside model modules");
        let replay =
            pinned && err.phase == "target-audit" && err.message.contains("in Trusted namespace");
        assert!(
            err.message.contains("Trusted.MirSemantics.evil") && (comparator || replay),
            "{err}"
        );
    }
}
