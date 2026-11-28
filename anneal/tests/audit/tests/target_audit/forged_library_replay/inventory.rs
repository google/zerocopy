// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Forged key and duplicate-declaration inventories, and a mistyped
//! `unsafe_rec` companion.

use std::collections::BTreeMap;

use anneal_audit::{ImportEdge, ModuleArtifacts};

use super::*;

pub(super) fn rejects_mismatched_const_names_key() {
    // 1. Mismatched `constNames` key (`Captured.wrongKey` vs `Captured.aux`).
    let mut f_key = Fixture::new(PROOF);
    f_key.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\n\
         def Captured.aux : Nat := 1\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
    );
    let mut c_key = f_key.accepted_checker();
    let cap_olean = c_key.stage().join("lib/Captured.olean");
    let key_script = c_key.stage().join("ForgeKeyMismatch.lean");
    run_lean_script(
        &mut c_key,
        "forge-key-mismatch",
        &key_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let p := System.FilePath.mk {:?}\n  \
               let (data, _) ← readModuleData p\n  \
               let patched := data.constNames.map (fun n =>\n    \
                 if n == `Captured.aux then `Captured.wrongKey else n)\n  \
               saveModuleData p `Captured {{ data with constNames := patched }}\n",
            cap_olean.to_string_lossy()
        ),
    );
    reject_inspected(&mut c_key, f_key.request.clone(), "mismatched checked environment key");
}

pub(super) fn rejects_duplicate_library_declaration() {
    // 2. Intra-module duplicate declaration in a `.library` module must fail
    //    closed rather than collapsing silently via `NameSet.ofList`.
    let f_dup = Fixture::new(PROOF);
    let mut c_dup = f_dup.accepted_checker();
    let adm = c_dup.admitted().unwrap();
    let dep = adm.foundation_modules().into_iter().next().unwrap().to_owned();
    let dup_lib_olean = c_dup.stage().join("lib/DupLib.olean");
    let dup_script = c_dup.stage().join("ForgeDupLib.lean");
    run_lean_script(
        &mut c_dup,
        "forge-dup-lib",
        &dup_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let ci : ConstantInfo := .thmInfo {{\n    \
                 name := `DupLib.t\n    \
                 levelParams := []\n    \
                 type := .const `True []\n    \
                 value := .const `True.intro []\n    \
                 all := [`DupLib.t]\n  \
               }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false\n    \
                 imports := #[{{ module := `{dep} }}]\n    \
                 constNames := #[`DupLib.t, `DupLib.t]\n    \
                 constants := #[ci, ci]\n    \
                 extraConstNames := #[]\n    \
                 entries := #[]\n  \
               }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `DupLib md\n",
            dup_lib_olean.to_string_lossy()
        ),
    );
    let dup_avail = BTreeMap::from([("olean", dup_lib_olean.to_string_lossy().into_owned())]);
    let dup_arts = ModuleArtifacts::from_available(&dup_avail, "fixture", String::new).unwrap();
    let adm_mut = c_dup.admitted_mut().unwrap();
    adm_mut.artifacts.insert("DupLib".into(), dup_arts);
    adm_mut.library_modules.insert("DupLib".into());
    adm_mut.graph.insert(
        "DupLib".into(),
        vec![ImportEdge {
            module: dep,
            import_all: false,
            is_exported: true,
            is_meta: false,
        }],
    );
    reject_inspected(
        &mut c_dup,
        f_dup.request.clone(),
        "duplicate target library declaration DupLib.t",
    );
}

pub(super) fn rejects_mistyped_spec_unsafe_rec() {
    // 3. `TargetRole::Specification` `p._unsafe_rec` with mismatched type fails
    //    `pairedSpecUnsafeRecParent?` and is rejected as unreplayable partial.
    let f_rec = Fixture::new(PROOF);
    let mut c_rec = f_rec.accepted_checker();
    let spec_olean = c_rec.stage().join("lib/Spec.olean");
    let rec_script = c_rec.stage().join("ForgeBadUnsafeRec.lean");
    run_lean_script(
        &mut c_rec,
        "forge-bad-unsafe-rec",
        &rec_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let p := System.FilePath.mk {:?}\n  \
               let (data, _) ← readModuleData p\n  \
               let parentCi : ConstantInfo := .defnInfo {{\n    \
                 name := `Spec.foo\n    \
                 levelParams := []\n    \
                 type := .const `Nat []\n    \
                 value := .lit (.natVal 0)\n    \
                 hints := .abbrev\n    \
                 safety := .safe\n    \
                 all := [`Spec.foo]\n  \
               }}\n  \
               let badRecCi : ConstantInfo := .defnInfo {{\n    \
                 name := `Spec.foo._unsafe_rec\n    \
                 levelParams := []\n    \
                 type := .const `Bool []\n    \
                 value := .const `Bool.true []\n    \
                 hints := .abbrev\n    \
                 safety := .partial\n    \
                 all := [`Spec.foo._unsafe_rec]\n  \
               }}\n  \
               let newNames := data.constNames ++ #[`Spec.foo, `Spec.foo._unsafe_rec]\n  \
               let newConsts := data.constants ++ #[parentCi, badRecCi]\n  \
               saveModuleData p `Spec \
                 {{ data with constNames := newNames, constants := newConsts }}\n",
            spec_olean.to_string_lossy()
        ),
    );
    reject_inspected(
        &mut c_rec,
        f_rec.request.clone(),
        "unsafe/partial logical dependency Spec.foo._unsafe_rec",
    );
}

pub(super) fn rejects_duplicate_foundation_constant() {
    // 4. Duplicate constant inside a `.foundation` `.olean` is rejected by
    //    `verifyModuleHeaderInventory` in `targetAudit`'s `.foundation` arm.
    let f_found = Fixture::new(PROOF);
    let mut c_found = f_found.accepted_checker();
    let orig_core = c_found.admitted().unwrap().artifacts["Init.Core"].clone();
    let orig_core_path = orig_core
        .olean_parts
        .first()
        .expect("Init.Core olean");
    let forged_core = c_found.stage().join("lib/ForgedInitCore.olean");
    let found_script = c_found.stage().join("ForgeInitCore.lean");
    let found_src = format!(
        "import Lean\n\
         open Lean in\n\
         def main : IO Unit := do\n  \
           let (data, _) ← readModuleData (System.FilePath.mk {:?})\n  \
           let extra := data.constants[0]!\n  \
           let md : ModuleData := {{ data with\n    \
             isModule := false,\n    \
             constNames := data.constNames.push extra.name,\n    \
             constants := data.constants.push extra }}\n  \
           saveModuleData (System.FilePath.mk {:?}) `Init.Core md\n",
        orig_core_path.as_str(),
        forged_core.to_string_lossy()
    );
    run_lean_script(&mut c_found, "forge-foundation-dup", &found_script, &found_src);
    let forged_avail = BTreeMap::from([("olean", forged_core.to_string_lossy().into_owned())]);
    let forged_arts = ModuleArtifacts::from_available(&forged_avail, "fixture", String::new).unwrap();
    c_found.admitted_mut().unwrap().artifacts.insert("Init.Core".into(), forged_arts);
    reject_inspected(
        &mut c_found,
        f_found.request.clone(),
        "duplicate target declaration",
    );
}
