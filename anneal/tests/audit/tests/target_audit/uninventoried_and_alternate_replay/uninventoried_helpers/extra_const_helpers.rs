// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Source `extraConstNames` kernel helper and reversed collision checks.

use std::collections::BTreeMap;

use anneal_audit::{ImportEdge, ModuleArtifacts};

use super::*;

pub(in super::super) fn rejects_source_extra_const_helper() {
    let f_extra = Fixture::new(PROOF);
    let mut c_extra = f_extra.accepted_checker();
    let cap_extra_olean = c_extra.stage().join("lib/Captured.olean");
    let exp_extra_olean = c_extra.stage().join("lib/Expected.olean");
    let forge_extra = c_extra.stage().join("ForgeSourceExtraConst.lean");
    run_lean_script(
        &mut c_extra,
        "forge-source-extra-const",
        &forge_extra,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let capPath := System.FilePath.mk {:?}\n  \
               let (capData, _) ← readModuleData capPath\n  \
               saveModuleData capPath `Captured {{ capData with\n    \
                 extraConstNames := capData.extraConstNames.push `Captured.irHelper }}\n  \
               let expPath := System.FilePath.mk {:?}\n  \
               let (expData, _) ← readModuleData expPath\n  \
               let helperThm : ConstantInfo := .thmInfo {{\n    \
                 name := `Captured.irHelper, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [`Captured.irHelper] }}\n  \
               saveModuleData expPath `Expected {{ expData with\n    \
                 constNames := expData.constNames.push `Captured.irHelper,\n    \
                 constants := expData.constants.push helperThm }}\n",
            cap_extra_olean.to_string_lossy(),
            exp_extra_olean.to_string_lossy(),
        ),
    );
    reject_inspected(
        &mut c_extra,
        f_extra.request.clone(),
        "uninventoried kernel compiler helper Captured.irHelper",
    );
}

pub(in super::super) fn rejects_reversed_extra_name_collisions() {
    // Reversed extra-name collisions: when an already-declared foundation,
    // source, or library name appears in a later `.source` module's
    // `extraConstNames` (absent from `modConsts`), `const2ModIdx` preserves the
    // earlier owner, so `auditTarget` must still reject the checked-env
    // collision regardless of `actualOrig`.
    for (owner_kind, helper_sym, err_sub) in [
        ("foundation", "True.intro", "uninventoried kernel compiler helper True.intro"),
        ("source", "Captured.srcHelper", "uninventoried kernel compiler helper Captured.srcHelper"),
        ("library", "LibSrc2.libHelper", "uninventoried kernel compiler helper LibSrc2.libHelper"),
    ] {
        let f_rev = Fixture::new(PROOF);
        let mut c_rev = f_rev.accepted_checker();
        let dep_rev = c_rev.admitted().unwrap().foundation_modules().into_iter().next().unwrap().to_owned();
        let lib2_rev_olean = c_rev.stage().join("lib/LibSrc2.olean");
        let cap_rev_olean = c_rev.stage().join("lib/Captured.olean");
        let exp_rev_olean = c_rev.stage().join("lib/Expected.olean");
        let forge_rev = c_rev.stage().join(format!("ForgeRevExtra_{owner_kind}.lean"));
        run_lean_script(
            &mut c_rev,
            &format!("forge-rev-extra-{owner_kind}"),
            &forge_rev,
            &format!(
                "import Lean\n\
                 open Lean in\n\
                 def main : IO Unit := do\n  \
                   let helperName := `{helper_sym}\n  \
                   let helperThm : ConstantInfo := .thmInfo {{\n    \
                     name := helperName, levelParams := [],\n    \
                     type := .const `True [], value := .const `True.intro [],\n    \
                     all := [helperName] }}\n  \
                   let capPath := System.FilePath.mk {:?}\n  \
                   let (capData, _) ← readModuleData capPath\n  \
                   let expPath := System.FilePath.mk {:?}\n  \
                   let (expData, _) ← readModuleData expPath\n  \
                   if {:?} == \"foundation\" then\n    \
                     saveModuleData expPath `Expected {{ expData with\n      \
                       extraConstNames := expData.extraConstNames.push helperName }}\n  \
                   else if {:?} == \"source\" then\n    \
                     saveModuleData capPath `Captured {{ capData with\n      \
                       constNames := capData.constNames.push helperName,\n      \
                       constants := capData.constants.push helperThm }}\n    \
                     saveModuleData expPath `Expected {{ expData with\n      \
                       extraConstNames := expData.extraConstNames.push helperName }}\n  \
                   else\n    \
                     saveModuleData (System.FilePath.mk {:?}) `LibSrc2 {{\n      \
                       isModule := false, imports := #[{{ module := `{dep_rev} }}],\n      \
                       constNames := #[helperName], constants := #[helperThm],\n      \
                       extraConstNames := #[], entries := #[] }}\n    \
                     saveModuleData capPath `Captured {{ capData with\n      \
                       imports := capData.imports.push {{ module := `LibSrc2 }},\n      \
                       extraConstNames := capData.extraConstNames.push helperName }}\n",
                cap_rev_olean.to_string_lossy(),
                exp_rev_olean.to_string_lossy(),
                owner_kind,
                owner_kind,
                lib2_rev_olean.to_string_lossy(),
            ),
        );
        if owner_kind == "library" {
            let lib2_arts = ModuleArtifacts::from_available(
                &BTreeMap::from([("olean", lib2_rev_olean.to_string_lossy().into_owned())]),
                "fixture",
                String::new,
            )
            .unwrap();
            let adm_rev = c_rev.admitted_mut().unwrap();
            adm_rev.artifacts.insert("LibSrc2".into(), lib2_arts);
            adm_rev.library_modules.insert("LibSrc2".into());
            adm_rev.graph.insert(
                "LibSrc2".into(),
                vec![ImportEdge {
                    module: dep_rev,
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                }],
            );
            adm_rev.graph.get_mut("Captured").unwrap().push(ImportEdge {
                module: "LibSrc2".into(),
                import_all: false,
                is_exported: true,
                is_meta: false,
            });
        }
        reject_inspected(&mut c_rev, f_rev.request.clone(), err_sub);
    }
}
