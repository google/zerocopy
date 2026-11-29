// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 5b (part 2): mismatched constructor `induct`, asymmetric `all`, and
//! missing constructor declarations.

use std::path::Path;

use anneal_audit::{Checker, Failure, ImportEdge};

use crate::common::run_lean_script;

/// Runs constructor mismatch and asymmetric mutual `all` replay checks.
pub(super) fn rejects_forged_ctors_and_asym(
    mut checker: Checker,
    stage: &Path,
    forged_lib: &Path,
    core_edge: Vec<ImportEdge>,
    inspect_pass1_mod: &impl Fn(&mut Checker, &str, &Path, bool, Vec<ImportEdge>) -> Failure,
) -> Checker {
    let bad_ctor_olean = forged_lib.join("Anneal/BadCtor.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-bad-ctor",
        &stage.join("forge_pass1_bad_ctor.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let indCi : ConstantInfo := .inductInfo {{\n    \
                 name := `Anneal.BadCtor.Ind, levelParams := [],\n    \
                 type := .sort (.succ .zero), numParams := 0, numIndices := 0,\n    \
                 all := [`Anneal.BadCtor.Ind], ctors := [`Anneal.BadCtor.Ind.mk],\n    \
                 numNested := 0, isRec := false, isUnsafe := false,\n    \
                 isReflexive := false }}\n  \
               let ctorCi : ConstantInfo := .ctorInfo {{\n    \
                 name := `Anneal.BadCtor.Ind.mk, levelParams := [],\n    \
                 type := .const `Anneal.BadCtor.Ind [],\n    \
                 induct := `Anneal.BadCtor.WrongInd, cidx := 0,\n    \
                 numParams := 0, numFields := 0, isUnsafe := false }}\n  \
               let wrongIndCi : ConstantInfo := .inductInfo {{\n    \
                 name := `Anneal.BadCtor.WrongInd, levelParams := [],\n    \
                 type := .sort (.succ .zero), numParams := 0, numIndices := 0,\n    \
                 all := [`Anneal.BadCtor.WrongInd], ctors := [`Anneal.BadCtor.Ind.mk],\n    \
                 numNested := 0, isRec := false, isUnsafe := false,\n    \
                 isReflexive := false }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`Anneal.BadCtor.Ind, `Anneal.BadCtor.Ind.mk,\n      \
                   `Anneal.BadCtor.WrongInd],\n    \
                 constants := #[indCi, ctorCi, wrongIndCi], extraConstNames := #[],\n    \
                 entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.BadCtor md\n",
            bad_ctor_olean.to_string_lossy()
        ),
    );
    let ctor_err =
        inspect_pass1_mod(&mut checker, "Anneal.BadCtor", &bad_ctor_olean, false, core_edge.clone());
    assert_eq!((ctor_err.code, ctor_err.phase.as_str()), (1, "audit"), "{ctor_err}");
    assert!(
        ctor_err
            .message
            .contains("constructor Anneal.BadCtor.Ind.mk points to Anneal.BadCtor.WrongInd"),
        "{ctor_err}"
    );

    let asym_all_olean = forged_lib.join("Anneal/AsymAll.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-asym-all",
        &stage.join("forge_pass1_asym_all.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let indA : ConstantInfo := .inductInfo {{\n    \
                 name := `Anneal.AsymAll.A, levelParams := [],\n    \
                 type := .sort (.succ .zero), numParams := 0, numIndices := 0,\n    \
                 all := [`Anneal.AsymAll.A, `Anneal.AsymAll.B], ctors := [],\n    \
                 numNested := 0, isRec := false, isUnsafe := false,\n    \
                 isReflexive := false }}\n  \
               let indB : ConstantInfo := .inductInfo {{\n    \
                 name := `Anneal.AsymAll.B, levelParams := [],\n    \
                 type := .sort (.succ .zero), numParams := 0, numIndices := 0,\n    \
                 all := [`Anneal.AsymAll.B], ctors := [],\n    \
                 numNested := 0, isRec := false, isUnsafe := false,\n    \
                 isReflexive := false }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`Anneal.AsymAll.A, `Anneal.AsymAll.B],\n    \
                 constants := #[indA, indB], extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.AsymAll md\n",
            asym_all_olean.to_string_lossy()
        ),
    );
    let asym_err = inspect_pass1_mod(
        &mut checker,
        "Anneal.AsymAll",
        &asym_all_olean,
        false,
        core_edge.clone(),
    );
    assert_eq!((asym_err.code, asym_err.phase.as_str()), (1, "audit"), "{asym_err}");
    assert!(
        asym_err.message.contains("asymmetric mutual `all` on Anneal.AsymAll.B"),
        "{asym_err}"
    );

    let miss_ctor_olean = forged_lib.join("Anneal/MissCtor.olean");
    run_lean_script(
        &mut checker,
        "forge-pass1-miss-ctor",
        &stage.join("forge_pass1_miss_ctor.lean"),
        &format!(
            "import Lean\nopen Lean in\n\
             def main : IO Unit := do\n  \
               let indCi : ConstantInfo := .inductInfo {{\n    \
                 name := `Anneal.MissCtor.Ind, levelParams := [],\n    \
                 type := .sort (.succ .zero), numParams := 0, numIndices := 0,\n    \
                 all := [`Anneal.MissCtor.Ind], ctors := [`True.intro],\n    \
                 numNested := 0, isRec := false, isUnsafe := false,\n    \
                 isReflexive := false }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`Anneal.MissCtor.Ind],\n    \
                 constants := #[indCi], extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.MissCtor md\n",
            miss_ctor_olean.to_string_lossy()
        ),
    );
    let miss_ctor_err = inspect_pass1_mod(
        &mut checker,
        "Anneal.MissCtor",
        &miss_ctor_olean,
        false,
        core_edge.clone(),
    );
    assert_eq!((miss_ctor_err.code, miss_ctor_err.phase.as_str()), (1, "audit"), "{miss_ctor_err}");
    assert!(
        miss_ctor_err
            .message
            .contains("missing constructor True.intro for Anneal.MissCtor.Ind"),
        "{miss_ctor_err}"
    );
    checker
}
