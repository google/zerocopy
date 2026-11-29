// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sections 1 through 4: forged checked-environment keys, duplicate and
//! anonymous declarations, and `_unsafe_rec` headers.

use super::*;

/// Runs sections 1 through 4 and returns the checker.
pub(super) fn rejects_forged_keys_and_headers(
    mut checker: Checker,
    stage: &Path,
    forged_lib: &Path,
    core_edge: Vec<ImportEdge>,
    inspect_pass1_mod: &impl Fn(&mut Checker, &str, &Path, bool, Vec<ImportEdge>) -> Failure,
) -> Checker {
    // 1. Checked-env `constNames` key mismatch (`verifyCheckedEnvKeys`).
    let key_olean = forged_lib.join("Anneal/KeyMismatch.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-key-mismatch",
        &stage.join("forge_pass1_key.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let ci : ConstantInfo := .thmInfo {{\n    \
                 name := `Anneal.KeyMismatch.ok, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [`Anneal.KeyMismatch.ok] }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`Anneal.KeyMismatch.wrong], constants := #[ci],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.KeyMismatch md\n",
            key_olean.to_string_lossy()
        ),
    );
    let key_err =
        inspect_pass1_mod(&mut checker, "Anneal.KeyMismatch", &key_olean, false, core_edge.clone());
    assert_eq!((key_err.code, key_err.phase.as_str()), (1, "audit"), "{key_err}");
    assert!(
        key_err.message.contains("mismatched checked environment key"),
        "expected key-mismatch error: {key_err}"
    );

    // 2. Intra-module duplicate declaration (`verifyModuleHeaderInventory`).
    let dup_olean = forged_lib.join("Anneal/DupDecl.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-dup",
        &stage.join("forge_pass1_dup.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let ci : ConstantInfo := .thmInfo {{\n    \
                 name := `Anneal.DupDecl.t, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [`Anneal.DupDecl.t] }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`Anneal.DupDecl.t, `Anneal.DupDecl.t],\n    \
                 constants := #[ci, ci], extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.DupDecl md\n",
            dup_olean.to_string_lossy()
        ),
    );
    let dup_err =
        inspect_pass1_mod(&mut checker, "Anneal.DupDecl", &dup_olean, false, core_edge.clone());
    assert_eq!((dup_err.code, dup_err.phase.as_str()), (1, "audit"), "{dup_err}");
    assert!(dup_err.message.contains("duplicate declaration Anneal.DupDecl.t"), "{dup_err}");

    // 3. Anonymous declaration rejection (`verifyCheckedEnvKeys` at import).
    let anon_olean = forged_lib.join("Anneal/AnonDecl.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-anon",
        &stage.join("forge_pass1_anon.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let ci : ConstantInfo := .thmInfo {{\n    \
                 name := .anonymous, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [.anonymous] }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[.anonymous], constants := #[ci],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.AnonDecl md\n",
            anon_olean.to_string_lossy()
        ),
    );
    let anon_err =
        inspect_pass1_mod(&mut checker, "Anneal.AnonDecl", &anon_olean, false, core_edge.clone());
    assert_eq!((anon_err.code, anon_err.phase.as_str()), (1, "audit"), "{anon_err}");
    assert!(anon_err.message.contains("mismatched checked environment key"), "{anon_err}");

    // 4. Pass-1 `_unsafe_rec` type mismatch (`sameUnsafeRecHeader`).
    let bad_rec_olean = forged_lib.join("Trusted/BadRec.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-bad-rec",
        &stage.join("forge_pass1_bad_rec.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let parentCi : ConstantInfo := .defnInfo {{\n    \
                 name := `Trusted.BadRec.f, levelParams := [],\n    \
                 type := .const `Nat [], value := .lit (.natVal 0),\n    \
                 hints := .abbrev, safety := .safe, all := [`Trusted.BadRec.f] }}\n  \
               let badRecCi : ConstantInfo := .defnInfo {{\n    \
                 name := `Trusted.BadRec.f._unsafe_rec, levelParams := [],\n    \
                 type := .const `Bool [], value := .const `Bool.true [],\n    \
                 hints := .abbrev, safety := .partial,\n    \
                 all := [`Trusted.BadRec.f._unsafe_rec] }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`Trusted.BadRec.f, `Trusted.BadRec.f._unsafe_rec],\n    \
                 constants := #[parentCi, badRecCi],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Trusted.BadRec md\n",
            bad_rec_olean.to_string_lossy()
        ),
    );
    let rec_err =
        inspect_pass1_mod(&mut checker, "Trusted.BadRec", &bad_rec_olean, true, core_edge.clone());
    assert_eq!((rec_err.code, rec_err.phase.as_str()), (1, "audit"), "{rec_err}");
    assert!(
        rec_err.message.contains("unsafe/partial declaration Trusted.BadRec.f._unsafe_rec"),
        "{rec_err}"
    );
    checker
}
