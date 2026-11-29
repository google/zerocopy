// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Source and library modules that re-declare or realize foundation
//! theorems via `subsumesInfo`, including identical later copies.

use std::collections::BTreeMap;

use anneal_audit::{ImportEdge, ModuleArtifacts};

use super::*;

#[path = "subsumes/duplicate_copies.rs"]
mod duplicate_copies;
#[path = "subsumes/realized.rs"]
mod realized;

pub(super) use self::{
    duplicate_copies::{
        rejects_library_copy_behind_later_expected,
        rejects_model_theorem_behind_later_expected_copy,
    },
    realized::realized_foundation_theorem_uses_defining_module_role,
};

pub(super) fn rejects_model_propext_hijack() {
    // 5. `Model` `.olean` re-declaring `propext` as a theorem overwrites
    //    `stored` via Lean `subsumesInfo`, exercising `targetAudit`'s
    //    `.foundation` reconciliation (`sameConstantShape stored ci`).
    let f_hijack = Fixture::new(PROOF);
    let mut c_model_hijack = f_hijack.accepted_checker();
    let hijack_model = c_model_hijack.stage().join("lib/Model.olean");
    let hijack_prefix = c_model_hijack.admitted().unwrap().prefix.clone();
    let hijack_script = c_model_hijack.stage().join("ForgeModelPropextHijack.lean");
    let hijack_src = format!(
        "import Lean\n\
         open Lean in\n\
         def main : IO Unit := do\n  \
           initSearchPath (System.FilePath.mk {:?})\n  \
           let env ← importModules #[{{ module := `Init.Core }}] {{}} \
             (trustLevel := 0) (plugins := #[]) (loadExts := false) \
             (level := .private)\n  \
           let some px := env.checked.get.find? `propext \
             | throw (IO.userError \"missing propext\")\n  \
           let p := System.FilePath.mk {:?}\n  \
           let (data, _) ← readModuleData p\n  \
           let body := Expr.const `True []\n  \
           let fakeThm : ConstantInfo := .thmInfo {{\n    \
             name := `propext, levelParams := px.levelParams,\n    \
             type := px.type, value := body, all := [`propext] }}\n  \
           let newNames := data.constNames.push `propext\n  \
           let newConsts := data.constants.push fakeThm\n  \
           saveModuleData p `Model \
             {{ data with constNames := newNames, constants := newConsts }}\n",
        hijack_prefix.to_string_lossy(),
        hijack_model.to_string_lossy()
    );
    run_lean_script(&mut c_model_hijack, "forge-model-propext-hijack", &hijack_script, &hijack_src);
    reject_inspected(
        &mut c_model_hijack,
        f_hijack.request.clone(),
        "stored target declaration differs propext",
    );
}

pub(super) fn rejects_library_override_of_foundation_theorem() {
    // 6. A `.library` `.olean` overriding a `.foundation` theorem (`Iff.refl`)
    //    via `subsumesInfo` with a proof body referencing a `.source` constant
    //    (`Proof.verify`) is rejected by `pendingSourceAlternates` checking
    //    both `stored` and `ci` even when `Proof.verify` never references
    //    `Iff.refl`.
    let f_lib_sub = Fixture::new(PROOF);
    let mut c_lib_sub = f_lib_sub.accepted_checker();
    let lib_sub_prefix = c_lib_sub.admitted().unwrap().prefix.clone();
    let proof_olean_path = c_lib_sub.admitted().unwrap().artifacts["Proof"]
        .olean_parts
        .first()
        .expect("Proof olean")
        .clone();
    let lib_sub_olean = c_lib_sub.stage().join("lib/ZZZZSubsumesLib.olean");
    let lib_sub_script = c_lib_sub.stage().join("ForgeLibSubsumesFoundation.lean");
    run_lean_script(
        &mut c_lib_sub,
        "forge-lib-subsumes-foundation",
        &lib_sub_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               initSearchPath (System.FilePath.mk {:?})\n  \
               let env ← importModules #[{{ module := `Init.Core }}] {{}} \
                 (trustLevel := 0) (plugins := #[]) (loadExts := false) \
                 (level := .private)\n  \
               let some (.thmInfo iffTv) := env.checked.get.find? `Iff.refl \
                 | throw (IO.userError \"missing Iff.refl\")\n  \
               let (proofData, _) ← readModuleData (System.FilePath.mk {:?})\n  \
               let some rootCi := proofData.constants.find? (·.name == `Proof.verify) \
                 | throw (IO.userError \"missing Proof.verify\")\n  \
               let wrapped := Expr.letE `_src rootCi.type \
                 (.const `Proof.verify []) iffTv.value false\n  \
               let forged : ConstantInfo := .thmInfo {{ iffTv with value := wrapped }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false,\n    \
                 imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`Iff.refl],\n    \
                 constants := #[forged],\n    \
                 extraConstNames := #[],\n    \
                 entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `ZZZZSubsumesLib md\n",
            lib_sub_prefix.to_string_lossy(),
            proof_olean_path.as_str(),
            lib_sub_olean.to_string_lossy()
        ),
    );
    let lib_sub_avail =
        BTreeMap::from([("olean", lib_sub_olean.to_string_lossy().into_owned())]);
    let lib_sub_arts =
        ModuleArtifacts::from_available(&lib_sub_avail, "fixture", String::new).unwrap();
    {
        let adm_mut = c_lib_sub.admitted_mut().unwrap();
        adm_mut.artifacts.insert("ZZZZSubsumesLib".into(), lib_sub_arts);
        adm_mut.library_modules.insert("ZZZZSubsumesLib".into());
        adm_mut.graph.insert(
            "ZZZZSubsumesLib".into(),
            vec![ImportEdge {
                module: "Init.Core".into(),
                import_all: false,
                is_exported: true,
                is_meta: false,
            }],
        );
    }
    reject_inspected(
        &mut c_lib_sub,
        f_lib_sub.request.clone(),
        "installed library Iff.refl references target source Proof.verify",
    );
}
