// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 5c: remaining `validateReplayMap` constructor and recursor error
//! branches.

use std::path::Path;

use anneal_audit::{Checker, Failure, ImportEdge};

use crate::common::run_lean_script;

/// Runs remaining `validateReplayMap` constructor and recursor replay checks.
pub(super) fn rejects_forged_replay_variants(
    mut checker: Checker,
    stage: &Path,
    forged_lib: &Path,
    core_edge: Vec<ImportEdge>,
    inspect_pass1_mod: &impl Fn(&mut Checker, &str, &Path, bool, Vec<ImportEdge>) -> Failure,
) -> Checker {
    // 5c. Remaining `validateReplayMap` ctor/recursor branches
    //     (`expected constructor`, `missing from`, `missing inductive`,
    //     `recursor ... all`, and `missing inductive ... for recursor`).
    let non_ctor_olean = forged_lib.join("Anneal/NonCtor.olean");
    let ctor_miss_from_olean = forged_lib.join("Anneal/CtorMissingFromInd.olean");
    let miss_ctor_ind_olean = forged_lib.join("Anneal/MissCtorInd.olean");
    let rec_all_diff_olean = forged_lib.join("Anneal/RecAllDiff.olean");
    let rec_miss_ind_olean = forged_lib.join("Anneal/RecMissInd.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-replay-variants",
        &stage.join("forge_pass1_replay_variants.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let imp := #[{{ module := `Init.Core : Import }}]\n  \
               let indNonCtor : ConstantInfo := .inductInfo {{\n    \
                 name := `Anneal.NonCtor.Ind, levelParams := [],\n    \
                 type := .sort (.succ .zero), numParams := 0, numIndices := 0,\n    \
                 all := [`Anneal.NonCtor.Ind], ctors := [`Anneal.NonCtor.NotACtor],\n    \
                 numNested := 0, isRec := false, isUnsafe := false,\n    \
                 isReflexive := false }}\n  \
               let notACtor : ConstantInfo := .thmInfo {{\n    \
                 name := `Anneal.NonCtor.NotACtor, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [`Anneal.NonCtor.NotACtor] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.NonCtor {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[`Anneal.NonCtor.Ind, `Anneal.NonCtor.NotACtor],\n    \
                 constants := #[indNonCtor, notACtor],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let indEmpty : ConstantInfo := .inductInfo {{\n    \
                 name := `Anneal.CtorMissingFromInd.Ind, levelParams := [],\n    \
                 type := .sort (.succ .zero), numParams := 0, numIndices := 0,\n    \
                 all := [`Anneal.CtorMissingFromInd.Ind], ctors := [],\n    \
                 numNested := 0, isRec := false, isUnsafe := false,\n    \
                 isReflexive := false }}\n  \
               let strayedCtor : ConstantInfo := .ctorInfo {{\n    \
                 name := `Anneal.CtorMissingFromInd.mk, levelParams := [],\n    \
                 type := .const `True [],\n    \
                 induct := `Anneal.CtorMissingFromInd.Ind, cidx := 0,\n    \
                 numParams := 0, numFields := 0, isUnsafe := false }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.CtorMissingFromInd {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[`Anneal.CtorMissingFromInd.Ind,\n      \
                   `Anneal.CtorMissingFromInd.mk],\n    \
                 constants := #[indEmpty, strayedCtor],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let orphanCtor : ConstantInfo := .ctorInfo {{\n    \
                 name := `Anneal.MissCtorInd.mk, levelParams := [],\n    \
                 type := .const `True [], induct := `True, cidx := 0,\n    \
                 numParams := 0, numFields := 0, isUnsafe := false }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.MissCtorInd {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[`Anneal.MissCtorInd.mk], constants := #[orphanCtor],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let indA : ConstantInfo := .inductInfo {{\n    \
                 name := `Anneal.RecAllDiff.IndA, levelParams := [],\n    \
                 type := .sort (.succ .zero), numParams := 0, numIndices := 0,\n    \
                 all := [`Anneal.RecAllDiff.IndA, `Anneal.RecAllDiff.IndB],\n    \
                 ctors := [], numNested := 0, isRec := false,\n    \
                 isUnsafe := false, isReflexive := false }}\n  \
               let indB : ConstantInfo := .inductInfo {{\n    \
                 name := `Anneal.RecAllDiff.IndB, levelParams := [],\n    \
                 type := .sort (.succ .zero), numParams := 0, numIndices := 0,\n    \
                 all := [`Anneal.RecAllDiff.IndA, `Anneal.RecAllDiff.IndB],\n    \
                 ctors := [], numNested := 0, isRec := false,\n    \
                 isUnsafe := false, isReflexive := false }}\n  \
               let badRec : ConstantInfo := .recInfo {{\n    \
                 name := `Anneal.RecAllDiff.rec, levelParams := [],\n    \
                 type := .const `True [], all := [`Anneal.RecAllDiff.IndA],\n    \
                 numParams := 0, numIndices := 0, numMotives := 0, numMinors := 0,\n    \
                 rules := [], k := false, isUnsafe := false }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.RecAllDiff {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[`Anneal.RecAllDiff.IndA, `Anneal.RecAllDiff.IndB,\n      \
                   `Anneal.RecAllDiff.rec],\n    \
                 constants := #[indA, indB, badRec],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let orphanRec : ConstantInfo := .recInfo {{\n    \
                 name := `Anneal.RecMissInd.rec, levelParams := [],\n    \
                 type := .const `True [], all := [`True],\n    \
                 numParams := 0, numIndices := 0, numMotives := 0, numMinors := 0,\n    \
                 rules := [], k := false, isUnsafe := false }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.RecMissInd {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[`Anneal.RecMissInd.rec], constants := #[orphanRec],\n    \
                 extraConstNames := #[], entries := #[] }}\n",
            non_ctor_olean.to_string_lossy(),
            ctor_miss_from_olean.to_string_lossy(),
            miss_ctor_ind_olean.to_string_lossy(),
            rec_all_diff_olean.to_string_lossy(),
            rec_miss_ind_olean.to_string_lossy()
        ),
    );
    for (mod_name, olean_path, expected_msg) in [
        (
            "Anneal.NonCtor",
            &non_ctor_olean,
            "expected constructor Anneal.NonCtor.NotACtor for Anneal.NonCtor.Ind",
        ),
        (
            "Anneal.CtorMissingFromInd",
            &ctor_miss_from_olean,
            "constructor Anneal.CtorMissingFromInd.mk missing from \
             Anneal.CtorMissingFromInd.Ind",
        ),
        (
            "Anneal.MissCtorInd",
            &miss_ctor_ind_olean,
            "missing inductive True for Anneal.MissCtorInd.mk",
        ),
        (
            "Anneal.RecAllDiff",
            &rec_all_diff_olean,
            "recursor Anneal.RecAllDiff.rec `all` differs from Anneal.RecAllDiff.IndA",
        ),
        (
            "Anneal.RecMissInd",
            &rec_miss_ind_olean,
            "missing inductive True for recursor Anneal.RecMissInd.rec",
        ),
    ] {
        let err = inspect_pass1_mod(&mut checker, mod_name, olean_path, false, core_edge.clone());
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{err}");
        assert!(err.message.contains(expected_msg), "expected `{expected_msg}`, got: {err}");
    }
    checker
}
