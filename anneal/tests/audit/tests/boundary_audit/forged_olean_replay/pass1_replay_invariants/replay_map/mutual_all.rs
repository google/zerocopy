// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sections 5 and 5b (part 1): empty/duplicate `all` blocks and missing mutual
//! peers.

use std::path::Path;

use anneal_audit::{Checker, Failure, ImportEdge};

use crate::common::run_lean_script;

/// Runs empty/duplicate `all` and missing mutual peer replay checks.
pub(super) fn rejects_forged_mutual_all(
    mut checker: Checker,
    stage: &Path,
    forged_lib: &Path,
    core_edge: Vec<ImportEdge>,
    inspect_pass1_mod: &impl Fn(&mut Checker, &str, &Path, bool, Vec<ImportEdge>) -> Failure,
) -> Checker {
    // 5. `validateReplayMap`: forged empty mutual block `all := []`.
    let bad_all_olean = forged_lib.join("Anneal/BadAll.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-bad-all",
        &stage.join("forge_pass1_bad_all.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let ci : ConstantInfo := .thmInfo {{\n    \
                 name := `Anneal.BadAll.t, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [], all := [] }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`Anneal.BadAll.t], constants := #[ci],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.BadAll md\n",
            bad_all_olean.to_string_lossy()
        ),
    );
    let all_err = inspect_pass1_mod(
        &mut checker,
        "Anneal.BadAll",
        &bad_all_olean,
        false,
        core_edge.clone(),
    );
    assert_eq!((all_err.code, all_err.phase.as_str()), (1, "audit"), "{all_err}");
    assert!(all_err.message.contains("invalid mutual block `all` on Anneal.BadAll.t"), "{all_err}");

    // 5b. `validateReplayMap`: duplicate `all` entry (`hasNoDuplicateNames`),
    //     missing mutual inductive peer, and mismatched constructor `induct`.
    let dup_all_olean = forged_lib.join("Anneal/DupAll.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-dup-all",
        &stage.join("forge_pass1_dup_all.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let ci : ConstantInfo := .thmInfo {{\n    \
                 name := `Anneal.DupAll.t, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [`Anneal.DupAll.t, `Anneal.DupAll.t] }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`Anneal.DupAll.t], constants := #[ci],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.DupAll md\n",
            dup_all_olean.to_string_lossy()
        ),
    );
    let dup_all_err = inspect_pass1_mod(
        &mut checker,
        "Anneal.DupAll",
        &dup_all_olean,
        false,
        core_edge.clone(),
    );
    assert_eq!((dup_all_err.code, dup_all_err.phase.as_str()), (1, "audit"), "{dup_all_err}");
    assert!(
        dup_all_err.message.contains("invalid mutual block `all` on Anneal.DupAll.t"),
        "{dup_all_err}"
    );

    let miss_peer_olean = forged_lib.join("Anneal/MissPeer.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-miss-peer",
        &stage.join("forge_pass1_miss_peer.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let indCi : ConstantInfo := .inductInfo {{\n    \
                 name := `Anneal.MissPeer.Ind, levelParams := [],\n    \
                 type := .sort (.succ .zero), numParams := 0, numIndices := 0,\n    \
                 all := [`Anneal.MissPeer.Ind, `Anneal.MissPeer.Other],\n    \
                 ctors := [], numNested := 0, isRec := false,\n    \
                 isUnsafe := false, isReflexive := false }}\n  \
               let otherCi : ConstantInfo := .defnInfo {{\n    \
                 name := `Anneal.MissPeer.Other, levelParams := [],\n    \
                 type := .sort .zero, value := .const `True [],\n    \
                 hints := .abbrev, safety := .safe, all := [`Anneal.MissPeer.Other] }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`Anneal.MissPeer.Ind, `Anneal.MissPeer.Other],\n    \
                 constants := #[indCi, otherCi],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.MissPeer md\n",
            miss_peer_olean.to_string_lossy()
        ),
    );
    let peer_err = inspect_pass1_mod(
        &mut checker,
        "Anneal.MissPeer",
        &miss_peer_olean,
        false,
        core_edge.clone(),
    );
    assert_eq!((peer_err.code, peer_err.phase.as_str()), (1, "audit"), "{peer_err}");
    assert!(
        peer_err.message.contains("missing mutual inductive peer Anneal.MissPeer.Other"),
        "{peer_err}"
    );
    checker
}
