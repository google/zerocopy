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

pub(super) fn realized_foundation_theorem_uses_defining_module_role() {
    // 7. Realizing a `.foundation` theorem (`flip.eq_1`) inside a `.source`
    //    `.olean` via `subsumesInfo` derives `storedOrigin` from the actual
    //    defining module (`storedRoleMap`): `Expected` referencing
    //    `Spec.specs` (`TargetRole::Specification`, allowed for `Expected`)
    //    succeeds and kernel-checks both alternates, whereas `Model`
    //    referencing `Spec.specs` (`TargetRole::Model` cannot depend on
    //    `Specification`) fails closed with `"target authority violation"`.
    let forge_flip_sub = |checker: &mut anneal_audit::Checker,
                          label: &str,
                          target_mod: &str,
                          target_olean: &std::path::Path| {
        let prefix = checker.admitted().unwrap().prefix.clone();
        let spec_olean = checker.stage().join("lib/Spec.olean");
        let script = checker.stage().join(format!("{label}.lean"));
        run_lean_script(
            checker,
            label,
            &script,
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
                   let p := System.FilePath.mk {:?}\n  \
                   let (modData, _) ← readModuleData p\n  \
                   let wrapped := Expr.letE `_spec specCi.type \
                     (.const `Spec.specs []) flipTv.value false\n  \
                   let forged : ConstantInfo := .thmInfo {{ flipTv with value := wrapped }}\n  \
                   saveModuleData p `{target_mod} {{ modData with\n    \
                     constNames := modData.constNames.push `flip.eq_1,\n    \
                     constants := modData.constants.push forged }}\n",
                prefix.to_string_lossy(),
                spec_olean.to_string_lossy(),
                target_olean.to_string_lossy()
            ),
        );
    };
    let f_src_sub = Fixture::new(PROOF);
    let mut c_src_sub = f_src_sub.accepted_checker();
    let expected_olean = c_src_sub.stage().join("lib/Expected.olean");
    forge_flip_sub(
        &mut c_src_sub,
        "forge-expected-subsumes-foundation",
        "Expected",
        &expected_olean,
    );
    let src_sub_ok = c_src_sub
        .inspect(anneal_audit::InspectorRequest::TargetAudit {
            request: f_src_sub.request.clone(),
        })
        .unwrap();
    assert_eq!(src_sub_ok["replay"], true, "{src_sub_ok}");
    assert_eq!(src_sub_ok["exactType"], true, "{src_sub_ok}");
    assert!(
        src_sub_ok["checkedAlternateProofs"].as_u64().unwrap_or(0) >= 2,
        "expected alternate proof checks for realized flip.eq_1: {src_sub_ok}"
    );

    let f_model_sub = Fixture::new(PROOF);
    let mut c_model_sub = f_model_sub.accepted_checker();
    let model_olean_for_sub = c_model_sub.stage().join("lib/Model.olean");
    forge_flip_sub(
        &mut c_model_sub,
        "forge-model-subsumes-foundation",
        "Model",
        &model_olean_for_sub,
    );
    reject_inspected(
        &mut c_model_sub,
        f_model_sub.request.clone(),
        "target authority violation flip.eq_1 references Spec.specs",
    );
}

pub(super) fn rejects_library_copy_behind_later_expected() {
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

pub(super) fn rejects_model_theorem_behind_later_expected_copy() {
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
