// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Uninventoried library dependencies and source `extraConstNames`
//! helpers, including reversed extra-name collisions.

use std::collections::BTreeMap;

use anneal_audit::{ImportEdge, ModuleArtifacts};

use super::*;

pub(super) fn rejects_source_uninventoried_library() {
    let f_src = Fixture::new(PROOF);
    let mut c_src = f_src.accepted_checker();
    let adm_src = c_src.admitted().unwrap();
    let dep_src = adm_src.foundation_modules().into_iter().next().unwrap().to_owned();
    let lib_src_olean = c_src.stage().join("lib/LibSrc.olean");
    let cap_src_olean = c_src.stage().join("lib/Captured.olean");
    let forge_src = c_src.stage().join("ForgeSourceUninventoriedLib.lean");
    run_lean_script(
        &mut c_src,
        "forge-source-uninventoried-lib",
        &forge_src,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let libMd : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `{dep_src} }}],\n    \
                 constNames := #[], constants := #[],\n    \
                 extraConstNames := #[`LibSrc.uninv], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `LibSrc libMd\n  \
               let capPath := System.FilePath.mk {:?}\n  \
               let (capData, _) ← readModuleData capPath\n  \
               let uninvThm : ConstantInfo := .thmInfo {{\n    \
                 name := `LibSrc.uninv, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [`LibSrc.uninv] }}\n  \
               saveModuleData capPath `Captured {{ capData with\n    \
                 imports := capData.imports.push {{ module := `LibSrc }},\n    \
                 constNames := capData.constNames.push `LibSrc.uninv,\n    \
                 constants := capData.constants.push uninvThm }}\n",
            lib_src_olean.to_string_lossy(),
            cap_src_olean.to_string_lossy(),
        ),
    );
    let lib_src_avail = BTreeMap::from([("olean", lib_src_olean.to_string_lossy().into_owned())]);
    let lib_src_arts = ModuleArtifacts::from_available(&lib_src_avail, "fixture", String::new).unwrap();
    let adm_src_mut = c_src.admitted_mut().unwrap();
    adm_src_mut.artifacts.insert("LibSrc".into(), lib_src_arts);
    adm_src_mut.library_modules.insert("LibSrc".into());
    let dep_edge = ImportEdge {
        module: dep_src,
        import_all: false,
        is_exported: true,
        is_meta: false,
    };
    adm_src_mut.graph.insert("LibSrc".into(), vec![dep_edge]);
    adm_src_mut.graph.get_mut("Captured").unwrap().push(ImportEdge {
        module: "LibSrc".into(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    });
    reject_inspected(
        &mut c_src,
        f_src.request.clone(),
        "uninventoried target library dependency LibSrc.uninv",
    );
}

pub(super) fn rejects_proof_uninventoried_libraries() {
    let f_prf = Fixture::new(PROOF);
    let mut c_prf = f_prf.accepted_checker();
    let adm_prf = c_prf.admitted().unwrap();
    let dep_prf = adm_prf.foundation_modules().into_iter().next().unwrap().to_owned();
    let lib1_olean = c_prf.stage().join("lib/LibPrf1.olean");
    let lib2_olean = c_prf.stage().join("lib/LibPrf2.olean");
    let prf_olean = c_prf.stage().join("lib/Proof.olean");
    let forge_prf = c_prf.stage().join("ForgeProofUninventoriedLib.lean");
    run_lean_script(
        &mut c_prf,
        "forge-proof-uninventoried-lib",
        &forge_prf,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let uninvThm : ConstantInfo := .thmInfo {{\n    \
                 name := `LibPrf1.uninv, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [`LibPrf1.uninv] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `LibPrf1 {{\n    \
                 isModule := false, imports := #[{{ module := `{dep_prf} }}],\n    \
                 constNames := #[], constants := #[],\n    \
                 extraConstNames := #[`LibPrf1.uninv], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `LibPrf2 {{\n    \
                 isModule := false,\n    \
                 imports := #[{{ module := `{dep_prf} }}, {{ module := `LibPrf1 }}],\n    \
                 constNames := #[`LibPrf1.uninv], constants := #[uninvThm],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let prfPath := System.FilePath.mk {:?}\n  \
               let (prfData, _) ← readModuleData prfPath\n  \
               saveModuleData prfPath `Proof {{ prfData with\n    \
                 constNames := prfData.constNames.push `LibPrf1.uninv,\n    \
                 constants := prfData.constants.push uninvThm }}\n",
            lib1_olean.to_string_lossy(),
            lib2_olean.to_string_lossy(),
            prf_olean.to_string_lossy(),
        ),
    );
    let lib1_arts = ModuleArtifacts::from_available(
        &BTreeMap::from([("olean", lib1_olean.to_string_lossy().into_owned())]),
        "fixture",
        String::new,
    )
    .unwrap();
    let lib2_arts = ModuleArtifacts::from_available(
        &BTreeMap::from([("olean", lib2_olean.to_string_lossy().into_owned())]),
        "fixture",
        String::new,
    )
    .unwrap();
    let adm_prf_mut = c_prf.admitted_mut().unwrap();
    adm_prf_mut.artifacts.insert("LibPrf1".into(), lib1_arts);
    adm_prf_mut.artifacts.insert("LibPrf2".into(), lib2_arts);
    adm_prf_mut.library_modules.insert("LibPrf1".into());
    adm_prf_mut.library_modules.insert("LibPrf2".into());
    let dep_prf_edge = ImportEdge {
        module: dep_prf,
        import_all: false,
        is_exported: true,
        is_meta: false,
    };
    adm_prf_mut.graph.insert("LibPrf1".into(), vec![dep_prf_edge.clone()]);
    adm_prf_mut.graph.insert(
        "LibPrf2".into(),
        vec![
            dep_prf_edge,
            ImportEdge {
                module: "LibPrf1".into(),
                import_all: false,
                is_exported: true,
                is_meta: false,
            },
        ],
    );
    reject_inspected(
        &mut c_prf,
        f_prf.request.clone(),
        "uninventoried target library dependency LibPrf1.uninv",
    );
}

pub(super) fn rejects_source_extra_const_helper() {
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

pub(super) fn rejects_reversed_extra_name_collisions() {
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
