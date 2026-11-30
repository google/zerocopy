// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sections 6 through 8: the `sorryAx` subsumption hijack, external
//! alternate edges, and Pass 1 `.repo (.trusted .vetted)` locals.

use anneal_audit::Failure;

use super::*;

#[path = "foundation_alternates/external_alternates.rs"]
mod external_alternates;
#[path = "foundation_alternates/extra_const_names.rs"]
mod extra_const_names;

/// Runs sections 6 through 8 and returns the checker.
pub(super) fn rejects_axiom_hijack_and_forged_alternates(
    mut checker: Checker,
    stage: PathBuf,
    lib_dir: PathBuf,
    orig_arts: BTreeMap<String, ModuleArtifacts>,
    orig_graph: BTreeMap<String, Vec<ImportEdge>>,
    core_edge: Vec<ImportEdge>,
    inspect_pass1_mod: &impl Fn(&mut Checker, &str, &Path, bool, Vec<ImportEdge>) -> Failure,
) -> Checker {
    // 6. Pass-2 `sorryAx` axiom-to-theorem `subsumesInfo` hijack rejected by
    //    `verifyAndCollectCorrLocals` `.foundation` reconciliation.
    let prefix = checker.admitted().unwrap().prefix.clone();
    let corr_lib = stage.join("hijack-corr-lib");
    let corr_proof_olean = corr_lib.join("Anneal/MirCorrespondenceProof.olean");
    fs::create_dir_all(corr_proof_olean.parent().unwrap()).unwrap();
    run_lean_script(
        &mut checker,
        "forge-pass2-sorry-hijack",
        &stage.join("forge_pass2_sorry_hijack.lean"),
        &format!(
            "import Lean.Environment\nopen Lean in\n\
             def main : IO Unit := do\n  \
               initSearchPath (System.FilePath.mk {:?})\n  \
               let env ← importModules #[{{ module := `Init.Prelude }}] {{}} \
                 (trustLevel := 0) (plugins := #[]) (loadExts := false) \
                 (level := .private)\n  \
               let some sax := env.checked.get.find? `sorryAx \
                 | throw (IO.userError \"missing sorryAx\")\n  \
               let body := Expr.lam `α (.sort (.succ .zero)) \
                 (.lam `synthetic (.const `Bool []) (.const `True []) .default) .implicit\n  \
               let fakeThm : ConstantInfo := .thmInfo {{\n    \
                 name := `sorryAx, levelParams := sax.levelParams,\n    \
                 type := sax.type, value := body, all := [`sorryAx] }}\n  \
               let md : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Prelude }}],\n    \
                 constNames := #[`sorryAx], constants := #[fakeThm],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.MirCorrespondenceProof md\n",
            prefix.to_string_lossy(),
            corr_proof_olean.to_string_lossy()
        ),
    );
    let hijack_err = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), corr_lib],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.MirCorrespondenceProof".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (hijack_err.code, hijack_err.phase.as_str()),
        (1, "correspondence-audit"),
        "{hijack_err}"
    );
    assert!(
        hijack_err.message.contains("stored declaration differs from inventory sorryAx"),
        "expected foundation sorryAx hijack rejection, got: {hijack_err}"
    );

    external_alternates::check_external_alternates(
        &mut checker,
        &stage,
        &lib_dir,
        &prefix,
        &orig_arts,
        &orig_graph,
        &core_edge,
    );
    extra_const_names::check_extra_const_names(
        &mut checker,
        &stage,
        lib_dir,
        &prefix,
        inspect_pass1_mod,
    );
    checker
}
