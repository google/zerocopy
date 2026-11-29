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

#[path = "sorry_alternates/ill_typed_alternates.rs"]
mod ill_typed_alternates;
#[path = "sorry_alternates/well_typed_and_phase1.rs"]
mod well_typed_and_phase1;

pub(super) use self::{
    ill_typed_alternates::{
        rejects_ill_typed_alternate, rejects_ill_typed_first_proof_module_alternate,
    },
    well_typed_and_phase1::{
        accepts_well_typed_alternate, rejects_alternate_over_sorry_free_phase1_constant,
    },
};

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
