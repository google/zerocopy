// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Library and model `subsumesInfo` violations masked behind later
//! byte-identical `Expected` copies.

use std::collections::BTreeMap;

use anneal_audit::{ImportEdge, ModuleArtifacts};

use crate::{Fixture, PROOF, reject_inspected, run_lean_script};

pub(in super::super) fn rejects_library_copy_behind_later_expected() {
    // 7c. A `.library` `.olean` exporting the exact same `ConstantInfo` body
    //     for `flip.eq_1` as a later `.source` `.olean` (`Expected`) must still
    //     be rejected via `isLibraryStored` even though `storedOrigin` resolves
    //     to `.source .expected`.
    let f_lib_dup_sub = Fixture::new(PROOF);
    let mut c_lib_dup_sub = f_lib_dup_sub.accepted_checker();
    let lib_dup_prefix = c_lib_dup_sub.admitted().unwrap().prefix.clone();
    let lib_dup_spec = c_lib_dup_sub.stage().join("lib/Spec.olean");
    let lib_dup_exp = c_lib_dup_sub.stage().join("lib/Expected.olean");
    let lib_dup_mod = c_lib_dup_sub.stage().join("lib/ZZZZDupLib.olean");
    let lib_dup_script = c_lib_dup_sub.stage().join("ForgeLibAndExpectedDup.lean");
    run_lean_script(
        &mut c_lib_dup_sub,
        "forge-lib-and-expected-dup",
        &lib_dup_script,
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
               let (specData, _) ← readModuleData (System.FilePath.mk {:?})\n  \
               let some specCi := specData.constants.find? (·.name == `Spec.specs) \
                 | throw (IO.userError \"missing Spec.specs\")\n  \
               let wrapped := Expr.letE `_spec specCi.type \
                 (.const `Spec.specs []) flipTv.value false\n  \
               let forged : ConstantInfo := .thmInfo {{ flipTv with value := wrapped }}\n  \
               let pExp := System.FilePath.mk {:?}\n  \
               let (expData, _) ← readModuleData pExp\n  \
               saveModuleData pExp `Expected {{ expData with\n    \
                 constNames := expData.constNames.push `flip.eq_1,\n    \
                 constants := expData.constants.push forged }}\n  \
               let libMd : ModuleData := {{\n    \
                 isModule := false,\n    \
                 imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`flip.eq_1],\n    \
                 constants := #[forged],\n    \
                 extraConstNames := #[],\n    \
                 entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `ZZZZDupLib libMd\n",
            lib_dup_prefix.to_string_lossy(),
            lib_dup_spec.to_string_lossy(),
            lib_dup_exp.to_string_lossy(),
            lib_dup_mod.to_string_lossy()
        ),
    );
    let lib_dup_avail =
        BTreeMap::from([("olean", lib_dup_mod.to_string_lossy().into_owned())]);
    let lib_dup_arts =
        ModuleArtifacts::from_available(&lib_dup_avail, "fixture", String::new).unwrap();
    {
        let adm_mut = c_lib_dup_sub.admitted_mut().unwrap();
        adm_mut.artifacts.insert("ZZZZDupLib".into(), lib_dup_arts);
        adm_mut.library_modules.insert("ZZZZDupLib".into());
        adm_mut.graph.insert(
            "ZZZZDupLib".into(),
            vec![ImportEdge {
                module: "Init.Core".into(),
                import_all: false,
                is_exported: true,
                is_meta: false,
            }],
        );
    }
    reject_inspected(
        &mut c_lib_dup_sub,
        f_lib_dup_sub.request.clone(),
        "installed library flip.eq_1 references target source Spec.specs",
    );
}

pub(in super::super) fn rejects_model_theorem_behind_later_expected_copy() {
    // 7d. A first-exporter `.source` module (`Model`) declaring a theorem
    //     (`Model.badRealized`) referencing `Spec.specs` cannot hide behind a
    //     later `Expected` module exporting a byte-identical copy.
    let f_model_dup = Fixture::new(PROOF);
    let mut c_model_dup = f_model_dup.accepted_checker();
    let model_dup_spec = c_model_dup.stage().join("lib/Spec.olean");
    let model_dup_model = c_model_dup.stage().join("lib/Model.olean");
    let model_dup_exp = c_model_dup.stage().join("lib/Expected.olean");
    let model_dup_script = c_model_dup.stage().join("ForgeModelAndExpectedDup.lean");
    run_lean_script(
        &mut c_model_dup,
        "forge-model-and-expected-dup",
        &model_dup_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let (specData, _) ← readModuleData (System.FilePath.mk {:?})\n  \
               let some specCi := specData.constants.find? (·.name == `Spec.specs) \
                 | throw (IO.userError \"missing Spec.specs\")\n  \
               let badThm : ConstantInfo := .thmInfo {{\n    \
                 name := `Model.badRealized, levelParams := [],\n    \
                 type := .const `True [],\n    \
                 value := Expr.letE `_spec specCi.type (.const `Spec.specs []) \
                   (.const `True.intro []) false,\n    \
                 all := [`Model.badRealized] }}\n  \
               for (modName, pathStr) in [(`Model, {:?}), (`Expected, {:?})] do\n    \
                 let p := System.FilePath.mk pathStr\n    \
                 let (d, _) ← readModuleData p\n    \
                 saveModuleData p modName {{ d with\n      \
                   constNames := d.constNames.push `Model.badRealized,\n      \
                   constants := d.constants.push badThm }}\n",
            model_dup_spec.to_string_lossy(),
            model_dup_model.to_string_lossy(),
            model_dup_exp.to_string_lossy()
        ),
    );
    reject_inspected(
        &mut c_model_dup,
        f_model_dup.request.clone(),
        "target authority violation Model.badRealized references Spec.specs",
    );
}
