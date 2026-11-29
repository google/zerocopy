// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Positive `sorryAx` alternate control and Phase-1 stored-constant checks.

use super::*;

pub(in super::super) fn accepts_well_typed_alternate() {
    // 5. Positive control: a well-typed `sorryAx`-bearing `.source .proof`
    //    alternate overriding `.foundation` `flip.eq_1` passes fresh kernel
    //    typechecking in `checkAlternateProofs` and records `flip.eq_1` in
    //    `sorryDeclarations`.
    let mut f_sorry_ok = Fixture::new(PROOF);
    f_sorry_ok.request.allow_sorry_in_proof = true;
    let mut c_sorry_ok = f_sorry_ok.accepted_checker();
    let sorry_ok_prefix = c_sorry_ok.admitted().unwrap().prefix.clone();
    let proof_sorry_ok_olean = c_sorry_ok.stage().join("lib/Proof.olean");
    let sorry_ok_script = c_sorry_ok.stage().join("ForgeProofSorryAltWellTyped.lean");
    run_lean_script(
        &mut c_sorry_ok,
        "forge-proof-sorry-alt-well-typed",
        &sorry_ok_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               initSearchPath (System.FilePath.mk {:?})\n  \
               let env ← importModules #[{{ module := `Init.Core }}] {{}} \
                 (trustLevel := 0) (plugins := #[]) (loadExts := false) \
                 (level := .private)\n  \
               let some (.thmInfo flipTv) := env.checked.get.find? `flip.eq_1 \
                 | throw (IO.userError \"missing flip.eq_1\")\n  \
               let (data, _) ← readModuleData (System.FilePath.mk {:?})\n  \
               let sorryFlip := mkApp2 (.const `sorryAx [.zero]) \
                 flipTv.type (.const `Bool.false [])\n  \
               let forgedFlip : ConstantInfo := .thmInfo {{ flipTv with value := sorryFlip }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Proof {{ data with\n    \
                 constNames := data.constNames.push `flip.eq_1,\n    \
                 constants := data.constants.push forgedFlip }}\n",
            sorry_ok_prefix.to_string_lossy(),
            proof_sorry_ok_olean.to_string_lossy(),
            proof_sorry_ok_olean.to_string_lossy()
        ),
    );
    let ok_rep = c_sorry_ok
        .inspect(anneal_audit::InspectorRequest::TargetAudit {
            request: f_sorry_ok.request.clone(),
        })
        .unwrap();
    assert_eq!(ok_rep["replay"], true);
    assert_eq!(ok_rep["exactType"], true);
    assert!(
        ok_rep["sorryDeclarations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|n| n == "flip.eq_1"),
        "expected flip.eq_1 in sorryDeclarations: {ok_rep}"
    );
}

pub(in super::super) fn rejects_alternate_over_sorry_free_phase1_constant() {
    // 6. When a Phase-1 stored constant (`flip.eq_1` used by `Spec.specs`)
    //    is sorry-free, a well-typed `sorryAx`-bearing `.source .proof`
    //    alternate in `Proof.olean` enters `altSorryDecls` and must be rejected
    //    by `TrustedBoundary.lean`'s post-Phase-1 check.
    let mut f_sorry_phase1_alt = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_sorry_phase1_alt.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         def Spec.specs (p : BitVec 8) : Prop :=\n  \
           (fun (_ : flip Nat.add 0 1 = Nat.add 1 0) => BitVec.and p p = p)\n    \
             (@flip.eq_1 Nat Nat Nat Nat.add 1 0)\n",
    );
    f_sorry_phase1_alt.request.allow_sorry_in_proof = true;
    let mut c_sorry_phase1_alt = f_sorry_phase1_alt.accepted_checker();
    let p1_alt_prefix = c_sorry_phase1_alt.admitted().unwrap().prefix.clone();
    let proof_p1_alt_olean = c_sorry_phase1_alt.stage().join("lib/Proof.olean");
    let p1_alt_script = c_sorry_phase1_alt.stage().join("ForgeProofSorryPhase1Alt.lean");
    run_lean_script(
        &mut c_sorry_phase1_alt,
        "forge-proof-sorry-phase1-alt",
        &p1_alt_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               initSearchPath (System.FilePath.mk {:?})\n  \
               let env ← importModules #[{{ module := `Init.Core }}] {{}} \
                 (trustLevel := 0) (plugins := #[]) (loadExts := false) \
                 (level := .private)\n  \
               let some (.thmInfo flipTv) := env.checked.get.find? `flip.eq_1 \
                 | throw (IO.userError \"missing flip.eq_1\")\n  \
               let (data, _) ← readModuleData (System.FilePath.mk {:?})\n  \
               let sorryFlip := mkApp2 (.const `sorryAx [.zero]) \
                 flipTv.type (.const `Bool.false [])\n  \
               let forgedFlip : ConstantInfo := .thmInfo {{ flipTv with value := sorryFlip }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Proof {{ data with\n    \
                 constNames := data.constNames.push `flip.eq_1,\n    \
                 constants := data.constants.push forgedFlip }}\n",
            p1_alt_prefix.to_string_lossy(),
            proof_p1_alt_olean.to_string_lossy(),
            proof_p1_alt_olean.to_string_lossy()
        ),
    );
    reject_inspected(
        &mut c_sorry_phase1_alt,
        f_sorry_phase1_alt.request.clone(),
        "unapproved axiom sorryAx from Init.Prelude",
    );
}
