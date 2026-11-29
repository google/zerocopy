// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ill-typed `sorryAx`-bearing `.source .proof` alternates.

use super::*;

pub(in super::super) fn rejects_ill_typed_alternate() {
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

pub(in super::super) fn rejects_ill_typed_first_proof_module_alternate() {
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
