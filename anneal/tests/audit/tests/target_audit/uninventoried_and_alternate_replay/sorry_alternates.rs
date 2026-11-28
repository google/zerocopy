// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `sorryAx`-bearing `.source .proof` alternates under
//! `--allow-sorry-in-proof`.

use super::*;

pub(super) fn rejects_unapproved_axiom_dependency() {
    let mut f_sorry_alt_ax = Fixture::new(PROOF);
    f_sorry_alt_ax.request.allow_sorry_in_proof = true;
    let mut c_sorry_alt_ax = f_sorry_alt_ax.accepted_checker();
    let sorry_alt_prefix = c_sorry_alt_ax.admitted().unwrap().prefix.clone();
    let proof_sorry_ax_olean = c_sorry_alt_ax.stage().join("lib/Proof.olean");
    let sorry_ax_script = c_sorry_alt_ax.stage().join("ForgeProofSorryAltAxiom.lean");
    run_lean_script(
        &mut c_sorry_alt_ax,
        "forge-proof-sorry-alt-axiom",
        &sorry_ax_script,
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
               let badAx : ConstantInfo := .axiomInfo {{\n    \
                 name := `Proof.badAxiom, levelParams := [],\n    \
                 type := .const `True [], isUnsafe := false }}\n  \
               let sorryTerm := mkApp2 (.const `sorryAx [.zero]) \
                 (.const `True []) (.const `Bool.false [])\n  \
               let wrapped := Expr.letE `_s (.const `True []) sorryTerm\n    \
                 (Expr.letE `_a (.const `True []) (.const `Proof.badAxiom []) \
                   flipTv.value false) false\n  \
               let forgedFlip : ConstantInfo := .thmInfo {{ flipTv with value := wrapped }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Proof {{ data with\n    \
                 constNames := (data.constNames.push `Proof.badAxiom).push `flip.eq_1,\n    \
                 constants := (data.constants.push badAx).push forgedFlip }}\n",
            sorry_alt_prefix.to_string_lossy(),
            proof_sorry_ax_olean.to_string_lossy(),
            proof_sorry_ax_olean.to_string_lossy()
        ),
    );
    reject_inspected(
        &mut c_sorry_alt_ax,
        f_sorry_alt_ax.request.clone(),
        "unapproved axiom Proof.badAxiom from Proof",
    );
}

pub(super) fn rejects_tampered_helper_dependency() {
    let mut f_sorry_alt_bad = Fixture::new(PROOF);
    f_sorry_alt_bad.request.allow_sorry_in_proof = true;
    let mut c_sorry_alt_bad = f_sorry_alt_bad.accepted_checker();
    let sorry_bad_prefix = c_sorry_alt_bad.admitted().unwrap().prefix.clone();
    let proof_sorry_bad_olean = c_sorry_alt_bad.stage().join("lib/Proof.olean");
    let sorry_bad_script = c_sorry_alt_bad.stage().join("ForgeProofSorryAltBadHelper.lean");
    run_lean_script(
        &mut c_sorry_alt_bad,
        "forge-proof-sorry-alt-bad-helper",
        &sorry_bad_script,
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
               let badHelper : ConstantInfo := .thmInfo {{\n    \
                 name := `Proof.badHelper, levelParams := [],\n    \
                 type := .const `True [], value := .const `Bool.true [],\n    \
                 all := [`Proof.badHelper] }}\n  \
               let sorryTerm := mkApp2 (.const `sorryAx [.zero]) \
                 (.const `True []) (.const `Bool.false [])\n  \
               let wrapped := Expr.letE `_s (.const `True []) sorryTerm\n    \
                 (Expr.letE `_h (.const `True []) (.const `Proof.badHelper []) \
                   flipTv.value false) false\n  \
               let forgedFlip : ConstantInfo := .thmInfo {{ flipTv with value := wrapped }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Proof {{ data with\n    \
                 constNames := (data.constNames.push `Proof.badHelper).push `flip.eq_1,\n    \
                 constants := (data.constants.push badHelper).push forgedFlip }}\n",
            sorry_bad_prefix.to_string_lossy(),
            proof_sorry_bad_olean.to_string_lossy(),
            proof_sorry_bad_olean.to_string_lossy()
        ),
    );
    let replay_err = c_sorry_alt_bad
        .inspect(anneal_audit::InspectorRequest::TargetAudit {
            request: f_sorry_alt_bad.request.clone(),
        })
        .unwrap_err();
    assert_eq!(replay_err.code, 2, "{replay_err}");
    assert!(
        replay_err
            .message
            .contains("kernel replay rejected target dependency")
            && replay_err.message.contains("Proof.badHelper"),
        "expected kernel replay rejection on Proof.badHelper, got: {replay_err}"
    );
}

pub(super) fn rejects_ill_typed_alternate() {
    // 3. Under `--allow-sorry-in-proof`, an ill-typed `sorryAx`-bearing
    //    `.source .proof` alternate (`idx == 1` overriding `.foundation`
    //    `flip.eq_1`) MUST still undergo fresh kernel typechecking via
    //    `checkAlternateProofs` and fail closed.
    let mut f_sorry_ill = Fixture::new(PROOF);
    f_sorry_ill.request.allow_sorry_in_proof = true;
    let mut c_sorry_ill = f_sorry_ill.accepted_checker();
    let sorry_ill_prefix = c_sorry_ill.admitted().unwrap().prefix.clone();
    let proof_sorry_ill_olean = c_sorry_ill.stage().join("lib/Proof.olean");
    let sorry_ill_script = c_sorry_ill.stage().join("ForgeProofSorryAltIllTyped.lean");
    run_lean_script(
        &mut c_sorry_ill,
        "forge-proof-sorry-alt-ill-typed",
        &sorry_ill_script,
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
               let sorryTerm := mkApp2 (.const `sorryAx [.zero]) \
                 (.const `True []) (.const `Bool.false [])\n  \
               let illBody := Expr.letE `_s (.const `True []) sorryTerm \
                 (.const `Bool.true []) false\n  \
               let forgedFlip : ConstantInfo := .thmInfo {{ flipTv with value := illBody }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Proof {{ data with\n    \
                 constNames := data.constNames.push `flip.eq_1,\n    \
                 constants := data.constants.push forgedFlip }}\n",
            sorry_ill_prefix.to_string_lossy(),
            proof_sorry_ill_olean.to_string_lossy(),
            proof_sorry_ill_olean.to_string_lossy()
        ),
    );
    let ill_err = c_sorry_ill
        .inspect(anneal_audit::InspectorRequest::TargetAudit {
            request: f_sorry_ill.request.clone(),
        })
        .unwrap_err();
    assert_eq!(ill_err.code, 2, "{ill_err}");
    assert!(
        ill_err
            .message
            .contains("kernel operation failed (alternate pinned theorem proof check flip.eq_1)")
            && ill_err.message.contains("declaration type mismatch"),
        "expected checkAlternateProofs rejection on ill-typed sorryAx alternate flip.eq_1, got: {ill_err}"
    );
}

pub(super) fn rejects_ill_typed_first_proof_module_alternate() {
    // 4. Across two `.source .proof` modules (`ProofHelper` `idx == 0` and
    //    `Proof` `idx == 1`), when `Proof.verify` never references
    //    `ProofHelper.unused` and both exports carry `sorryAx`-bearing
    //    alternate bodies (`ProofHelper` ill-typed), `target-audit` enqueues
    //    `idx == 0` into `phase2Roots` and both into `sourceAlternateProofs`,
    //    rejecting fail-closed.
    let mut f_two_proof = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\nimport ProofHelper\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_two_proof.set(
        "ProofHelper",
        TargetRole::Proof,
        "prelude\nimport Expected\ntheorem ProofHelper.unused : True := sorry\n",
    );
    f_two_proof.request.allow_sorry_in_proof = true;
    let mut c_two_proof = f_two_proof.accepted_checker();
    let helper_olean = c_two_proof.stage().join("lib/ProofHelper.olean");
    let main_proof_olean = c_two_proof.stage().join("lib/Proof.olean");
    let two_proof_script = c_two_proof.stage().join("ForgeTwoProofSorryAltIllTyped.lean");
    run_lean_script(
        &mut c_two_proof,
        "forge-two-proof-sorry-alt-ill-typed",
        &two_proof_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let helperPath := System.FilePath.mk {:?}\n  \
               let (helperData, _) ← readModuleData helperPath\n  \
               let sorryTrue := mkApp2 (.const `sorryAx [.zero]) \
                 (.const `True []) (.const `Bool.false [])\n  \
               let illBody := Expr.letE `_s (.const `True []) sorryTrue \
                 (.const `Bool.true []) false\n  \
               let helperAlt : ConstantInfo := .thmInfo {{\n    \
                 name := `ProofHelper.unused, levelParams := [],\n    \
                 type := .const `True [], value := illBody,\n    \
                 all := [`ProofHelper.unused] }}\n  \
               saveModuleData helperPath `ProofHelper {{ helperData with\n    \
                 constants := helperData.constants.map fun ci =>\n      \
                   if ci.name == `ProofHelper.unused then helperAlt else ci }}\n  \
               let mainPath := System.FilePath.mk {:?}\n  \
               let (mainData, _) ← readModuleData mainPath\n  \
               let otherSorry := Expr.letE `_t (.const `True []) sorryTrue \
                 (.const `True.intro []) false\n  \
               let mainAlt : ConstantInfo := .thmInfo {{\n    \
                 name := `ProofHelper.unused, levelParams := [],\n    \
                 type := .const `True [], value := otherSorry,\n    \
                 all := [`ProofHelper.unused] }}\n  \
               saveModuleData mainPath `Proof {{ mainData with\n    \
                 constNames := mainData.constNames.push `ProofHelper.unused,\n    \
                 constants := mainData.constants.push mainAlt }}\n",
            helper_olean.to_string_lossy(),
            main_proof_olean.to_string_lossy()
        ),
    );
    let two_err = c_two_proof
        .inspect(anneal_audit::InspectorRequest::TargetAudit {
            request: f_two_proof.request.clone(),
        })
        .unwrap_err();
    assert_eq!(two_err.code, 2, "{two_err}");
    assert!(
        two_err
            .message
            .contains("kernel replay rejected target dependency")
            && two_err.message.contains("ProofHelper.unused"),
        "expected kernel replay rejection on idx == 0 ill-typed sorryAx alternate ProofHelper.unused, got: {two_err}"
    );
}

pub(super) fn accepts_well_typed_alternate() {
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

pub(super) fn rejects_alternate_over_sorry_free_phase1_constant() {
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
