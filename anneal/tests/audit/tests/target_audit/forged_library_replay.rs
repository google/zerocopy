// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Forged library keys, duplicate libraries, `unsafe_rec` type mismatches,
//! and identical foundation copies during replay.

use super::*;

#[path = "forged_library_replay/inventory.rs"]
mod inventory;
#[path = "forged_library_replay/ir_helpers.rs"]
mod ir_helpers;
#[path = "forged_library_replay/subsumes.rs"]
mod subsumes;

/// Verifies `lean4#16677` defense-in-depth hardening in `TrustedBoundary.lean`:
/// - mismatched `constNames` vs `ConstantInfo.name` in `.olean` inventories;
/// - intra-module duplicate names in `.library` `.olean` inventories; and
/// - `TargetRole::Specification` `p._unsafe_rec` with mismatched type.
#[test]
fn target_audit_rejects_key_mismatch_dup_library_and_unsafe_rec_type_mismatch() {
    inventory::rejects_mismatched_const_names_key();
    inventory::rejects_duplicate_library_declaration();
    inventory::rejects_mistyped_spec_unsafe_rec();
    inventory::rejects_duplicate_foundation_constant();
    subsumes::rejects_model_propext_hijack();
    subsumes::rejects_library_override_of_foundation_theorem();
    subsumes::realized_foundation_theorem_uses_defining_module_role();
    subsumes::rejects_library_copy_behind_later_expected();
    subsumes::rejects_model_theorem_behind_later_expected_copy();
    ir_helpers::rejects_model_ir_helper_collision();
    ir_helpers::rejects_proof_ir_helper_collision();
}

/// Verifies `targetAudit` identical-copy role tracking:
/// 1. A `.foundation` module exporting a theorem (`Target.Alt`) referencing
///    `.library` (`ZZZZLibMod.secret`) cannot mask the violation behind a
///    byte-identical copy in a later `.source` module (`Expected`), either
///    directly or after an earlier `.foundation` declaration (`ZZZZF0`).
/// 2. Conversely, a valid `.library` theorem referencing another `.library`
///    declaration also exported identically in `Expected` continues to pass.
#[test]
fn target_audit_rejects_foundation_identical_copy_with_later_source() {
    use anneal_audit::{ImportEdge, InspectorRequest, ModuleArtifacts};

    // Case A & B: `.foundation` `ZZZZFBad` exports `Target.Alt` referencing
    // `.library` `ZZZZLibMod.secret` alongside an identical copy in `Expected`
    // (both direct first-export `use_f0 = false` and post-`ZZZZF0` realization
    // `use_f0 = true`).
    for use_f0 in [false, true] {
        let f = Fixture::new(PROOF);
        let mut c = f.accepted_checker();
        let dep_core = "Init.Core".to_string();
        let f0_olean = c.stage().join("lib/ZZZZF0.olean");
        let lib_olean = c.stage().join("lib/ZZZZLibMod.olean");
        let fbad_olean = c.stage().join("lib/ZZZZFBad.olean");
        let exp_olean = c.stage().join("lib/Expected.olean");
        let script = c.stage().join(if use_f0 {
            "ForgeFoundationLibCopyAfterF0.lean"
        } else {
            "ForgeFoundationLibCopy.lean"
        });
        run_lean_script(
            &mut c,
            if use_f0 {
                "forge-foundation-lib-copy-f0"
            } else {
                "forge-foundation-lib-copy"
            },
            &script,
            &format!(
                "import Lean\n\
                 open Lean in\n\
                 def main : IO Unit := do\n  \
                   let secretThm : ConstantInfo := .thmInfo {{\n    \
                     name := `ZZZZLibMod.secret, levelParams := [],\n    \
                     type := .const `True [], value := .const `True.intro [],\n    \
                     all := [`ZZZZLibMod.secret] }}\n  \
                   saveModuleData (System.FilePath.mk {:?}) `ZZZZLibMod {{\n    \
                     isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                     constNames := #[`ZZZZLibMod.secret], constants := #[secretThm],\n    \
                     extraConstNames := #[], entries := #[] }}\n  \
                   if {use_f0} then\n    \
                     let baseThm : ConstantInfo := .thmInfo {{\n      \
                       name := `Target.Alt, levelParams := [],\n      \
                       type := .const `True [], value := .const `True.intro [],\n      \
                       all := [`Target.Alt] }}\n    \
                     saveModuleData (System.FilePath.mk {:?}) `ZZZZF0 {{\n      \
                       isModule := false, imports := #[{{ module := `Init.Core }}],\n      \
                       constNames := #[`Target.Alt], constants := #[baseThm],\n      \
                       extraConstNames := #[], entries := #[] }}\n  \
                   let badVal := Expr.letE `_sec (.const `True [])\n    \
                     (.const `ZZZZLibMod.secret []) (.const `True.intro []) false\n  \
                   let badThm : ConstantInfo := .thmInfo {{\n    \
                     name := `Target.Alt, levelParams := [],\n    \
                     type := .const `True [], value := badVal,\n    \
                     all := [`Target.Alt] }}\n  \
                   let fbadImports := if {use_f0} then\n    \
                     #[{{ module := `Init.Core }}, {{ module := `ZZZZLibMod }}, {{ module := `ZZZZF0 }}]\n  \
                     else #[{{ module := `Init.Core }}, {{ module := `ZZZZLibMod }}]\n  \
                   saveModuleData (System.FilePath.mk {:?}) `ZZZZFBad {{\n    \
                     isModule := false, imports := fbadImports,\n    \
                     constNames := #[`Target.Alt], constants := #[badThm],\n    \
                     extraConstNames := #[], entries := #[] }}\n  \
                   let expPath := System.FilePath.mk {:?}\n  \
                   let (expData, _) ← readModuleData expPath\n  \
                   saveModuleData expPath `Expected {{ expData with\n    \
                     constNames := expData.constNames.push `Target.Alt,\n    \
                     constants := expData.constants.push badThm }}\n",
                lib_olean.to_string_lossy(),
                f0_olean.to_string_lossy(),
                fbad_olean.to_string_lossy(),
                exp_olean.to_string_lossy(),
            ),
        );
        let mk_edge = |m: &str| ImportEdge {
            module: m.to_string(),
            import_all: false,
            is_exported: true,
            is_meta: false,
        };
        let lib_arts = ModuleArtifacts::from_available(
            &BTreeMap::from([("olean", lib_olean.to_string_lossy().into_owned())]),
            "fixture",
            String::new,
        )
        .unwrap();
        let fbad_arts = ModuleArtifacts::from_available(
            &BTreeMap::from([("olean", fbad_olean.to_string_lossy().into_owned())]),
            "fixture",
            String::new,
        )
        .unwrap();
        let adm = c.admitted_mut().unwrap();
        adm.artifacts.insert("ZZZZLibMod".into(), lib_arts);
        adm.library_modules.insert("ZZZZLibMod".into());
        adm.graph.insert("ZZZZLibMod".into(), vec![mk_edge(&dep_core)]);
        let mut fbad_edges = vec![mk_edge(&dep_core), mk_edge("ZZZZLibMod")];
        if use_f0 {
            let f0_arts = ModuleArtifacts::from_available(
                &BTreeMap::from([("olean", f0_olean.to_string_lossy().into_owned())]),
                "fixture",
                String::new,
            )
            .unwrap();
            adm.artifacts.insert("ZZZZF0".into(), f0_arts);
            adm.foundation_graph
                .insert("ZZZZF0".into(), vec![mk_edge(&dep_core)]);
            adm.graph.insert("ZZZZF0".into(), vec![mk_edge(&dep_core)]);
            fbad_edges.push(mk_edge("ZZZZF0"));
        }
        adm.artifacts.insert("ZZZZFBad".into(), fbad_arts);
        adm.foundation_graph
            .insert("ZZZZFBad".into(), fbad_edges.clone());
        adm.graph.insert("ZZZZFBad".into(), fbad_edges);
        reject_inspected(
            &mut c,
            f.request.clone(),
            "target authority violation Target.Alt references ZZZZLibMod.secret",
        );
    }

    // Case C: Legitimate `.library` theorem referencing another `.library`
    // declaration (`ZZZZLibGood.helper`) with a byte-identical copy in
    // `Expected` must continue to be accepted (no `.foundation` confusion).
    let f_ok = Fixture::new(PROOF);
    let mut c_ok = f_ok.accepted_checker();
    let lib_ok_olean = c_ok.stage().join("lib/ZZZZLibGood.olean");
    let exp_ok_olean = c_ok.stage().join("lib/Expected.olean");
    let ok_script = c_ok.stage().join("ForgeLibOkCopy.lean");
    run_lean_script(
        &mut c_ok,
        "forge-lib-ok-copy",
        &ok_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let helperThm : ConstantInfo := .thmInfo {{\n    \
                 name := `ZZZZLibGood.helper, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [`ZZZZLibGood.helper] }}\n  \
               let sharedVal := Expr.letE `_hlp (.const `True [])\n    \
                 (.const `ZZZZLibGood.helper []) (.const `True.intro []) false\n  \
               let sharedThm : ConstantInfo := .thmInfo {{\n    \
                 name := `Target.LibShared, levelParams := [],\n    \
                 type := .const `True [], value := sharedVal,\n    \
                 all := [`Target.LibShared] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `ZZZZLibGood {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`ZZZZLibGood.helper, `Target.LibShared],\n    \
                 constants := #[helperThm, sharedThm],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let expPath := System.FilePath.mk {:?}\n  \
               let (expData, _) ← readModuleData expPath\n  \
               saveModuleData expPath `Expected {{ expData with\n    \
                 constNames := expData.constNames.push `Target.LibShared,\n    \
                 constants := expData.constants.push sharedThm }}\n",
            lib_ok_olean.to_string_lossy(),
            exp_ok_olean.to_string_lossy(),
        ),
    );
    let lib_ok_arts = ModuleArtifacts::from_available(
        &BTreeMap::from([("olean", lib_ok_olean.to_string_lossy().into_owned())]),
        "fixture",
        String::new,
    )
    .unwrap();
    let adm_ok = c_ok.admitted_mut().unwrap();
    adm_ok.artifacts.insert("ZZZZLibGood".into(), lib_ok_arts);
    adm_ok.library_modules.insert("ZZZZLibGood".into());
    adm_ok.graph.insert(
        "ZZZZLibGood".into(),
        vec![ImportEdge {
            module: "Init.Core".to_string(),
            import_all: false,
            is_exported: true,
            is_meta: false,
        }],
    );
    let ok_rep = c_ok
        .inspect(InspectorRequest::TargetAudit {
            request: f_ok.request.clone(),
        })
        .unwrap();
    assert_eq!(ok_rep["replay"], true, "{ok_rep}");
}
