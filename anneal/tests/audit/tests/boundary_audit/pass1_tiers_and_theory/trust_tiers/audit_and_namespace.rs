// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compiled `.olean` `"audit"` tier-isolation and `Trusted` / `opaque`
//! namespace hygiene checks.

use super::*;

/// Verifies compiled `.olean` `"audit"` tier isolation, forged-edge
/// rejections, and `Trusted` / `opaque` namespace hygiene.
pub(super) fn check_audit_tiers_and_namespace_hygiene() {
    // 2. `Trusted.lean` (`vetted`) importing only `Trusted.VettedSub`
    // (`vetted`), `Trusted.Cand` (`candidate:mir_semantics`) importing
    // `Trusted.VettedSub`, and `theory/Anneal.lean` importing `Trusted` and
    // `Trusted.Cand` directly passes cleanly.
    let mut f_ok = TempFixture::new(Some(&format!("{HEADER}import Trusted.VettedSub\n")));
    fs::create_dir_all(f_ok.root.join("trusted/lean/Trusted")).unwrap();
    fs::write(
        f_ok.root.join("trusted/lean/Trusted/VettedSub.lean"),
        b"-- anneal-trust-tier: vetted\nprelude\nimport Init.NotationExtra\nnamespace Trusted\ndef vettedProp : Prop := True\nend Trusted\n",
    )
    .unwrap();
    fs::write(
        f_ok.root.join("trusted/lean/Trusted/Cand.lean"),
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\nimport Trusted.VettedSub\nnamespace Trusted\ndef candProp : Prop := vettedProp\nend Trusted\n",
    )
    .unwrap();
    fs::create_dir_all(f_ok.root.join("theory")).unwrap();
    fs::write(
        f_ok.root.join("theory/Anneal.lean"),
        b"prelude\nimport Trusted\nimport Trusted.Cand\nnamespace Anneal\ntheorem uses_both : Trusted.candProp := True.intro\nend Anneal\n",
    )
    .unwrap();
    let mut checker_ok = f_ok.checker();
    checker_ok.set_require_mir_wp(false);
    let rep_ok = checker_ok.run().unwrap();
    assert_eq!(rep_ok.get("replay"), Some(&json!(true)));

    // 2b. Defense in depth in `"audit"`: bypassing `"preflight"` with a
    // compiled declaration-free `vetted` module whose `.olean` header imports
    // `Trusted.Cand` is rejected by `RepoOrigin.importViolation?`.
    let stage = checker_ok.stage().to_path_buf();
    let trusted_lib = stage.join("lib");
    compile_forged_module(
        &mut checker_ok,
        &stage.join("src/forged-tier"),
        &trusted_lib,
        &["Trusted.Cand"],
        "Trusted.VettedImportsCand",
        "prelude\nimport Init.Core\nimport Trusted.Cand\n",
    );
    let err_audit_imp = checker_ok
        .inspect(InspectorRequest::Audit {
            trusted: vec![
                "Trusted".to_string(),
                "Trusted.VettedSub".to_string(),
                "Trusted.Cand".to_string(),
                "Trusted.VettedImportsCand".to_string(),
            ],
            theory: vec!["Anneal".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                ("Trusted.VettedSub".to_string(), TrustTier::Vetted),
                ("Trusted.Cand".to_string(), TrustTier::Candidate(CandidateFeature::MirSemantics)),
                ("Trusted.VettedImportsCand".to_string(), TrustTier::Vetted),
            ]),
        })
        .unwrap_err();
    assert_eq!(err_audit_imp.code, 1, "unexpected code: {err_audit_imp}");
    assert_eq!(err_audit_imp.phase, "audit", "unexpected phase: {err_audit_imp}");
    assert!(
        err_audit_imp.message.contains(
            "vetted module Trusted.VettedImportsCand cannot import candidate:mir_semantics module Trusted.Cand"
        ),
        "unexpected audit import error: {err_audit_imp}"
    );

    // 2c. Defense in depth in `"audit"`: a forged `vetted` `.olean` whose
    // header imports only `Init.Core` (bypassing `RepoOrigin.importViolation?`)
    // while referencing `Trusted.candProp` is still rejected by
    // `RepoOrigin.edgeViolation?`.
    let forged_edge_mod = "Trusted.ForgedVettedEdge";
    let forged_edge_out = trusted_lib.join("Trusted/ForgedVettedEdge.olean");
    run_lean_script(
        &mut checker_ok,
        "gen-forged-vetted-edge",
        &stage.join("gen_forged_vetted_edge.lean"),
        &format!(
            "import Lean.Environment\n\
             open Lean\n\
             def main : IO Unit := do\n\
               let ci : ConstantInfo := .defnInfo {{\n\
                 name := `Trusted.ForgedVettedEdge.x\n\
                 levelParams := []\n\
                 type := .sort .zero\n\
                 value := .const `Trusted.candProp []\n\
                 hints := .abbrev\n\
                 safety := .safe\n\
                 all := [`Trusted.ForgedVettedEdge.x]\n\
               }}\n\
               let md : ModuleData := {{\n\
                 isModule := false\n\
                 imports := #[{{ module := `Init.Core }}]\n\
                 constNames := #[`Trusted.ForgedVettedEdge.x]\n\
                 constants := #[ci]\n\
                 extraConstNames := #[]\n\
                 entries := #[]\n\
               }}\n\
               saveModuleData (System.FilePath.mk {:?}) `Trusted.ForgedVettedEdge md\n",
            forged_edge_out.to_string_lossy()
        ),
    );
    let core_edge = vec![ImportEdge {
        module: "Init.Core".to_string(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    }];
    let forged_arts = ModuleArtifacts::from_available(
        &BTreeMap::from([("olean", forged_edge_out.to_string_lossy().into_owned())]),
        "test",
        String::new,
    )
    .unwrap();
    {
        let adm = checker_ok.admitted_mut().unwrap();
        adm.graph.remove("Trusted.VettedImportsCand");
        adm.artifacts.remove("Trusted.VettedImportsCand");
        adm.graph.insert(forged_edge_mod.to_string(), core_edge);
        adm.artifacts.insert(forged_edge_mod.to_string(), forged_arts);
    }
    let err_audit_edge = checker_ok
        .inspect(InspectorRequest::Audit {
            trusted: vec![
                "Trusted".to_string(),
                "Trusted.VettedSub".to_string(),
                "Trusted.Cand".to_string(),
                forged_edge_mod.to_string(),
            ],
            theory: vec!["Anneal".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                ("Trusted.VettedSub".to_string(), TrustTier::Vetted),
                ("Trusted.Cand".to_string(), TrustTier::Candidate(CandidateFeature::MirSemantics)),
                (forged_edge_mod.to_string(), TrustTier::Vetted),
            ]),
        })
        .unwrap_err();
    assert_eq!(err_audit_edge.code, 1, "unexpected code: {err_audit_edge}");
    assert_eq!(err_audit_edge.phase, "audit", "unexpected phase: {err_audit_edge}");
    assert!(
        err_audit_edge.message.contains(
            "vetted constant Trusted.ForgedVettedEdge.x references candidate:mir_semantics constant Trusted.candProp"
        ),
        "unexpected audit edge error: {err_audit_edge}"
    );

    // 3. `theory/Anneal.lean` attempting to declare a constant inside the
    // reserved `Trusted` namespace is rejected during `"audit"`.
    fs::write(
        f_ok.root.join("theory/Anneal.lean"),
        b"prelude\nimport Trusted\nnamespace Trusted\ndef Spoof : Nat := 0\nend Trusted\n",
    )
    .unwrap();
    let err_spoof = f_ok.check_expected(Some(1), Some("audit"), Some(true)).unwrap_err();
    assert!(
        err_spoof.message.contains(
            "non-Trusted module Anneal cannot declare constant Trusted.Spoof in Trusted namespace"
        ),
        "unexpected error: {err_spoof}"
    );

    // 4. `theory/Anneal.lean` attempting to declare an `opaque` constant is
    // rejected during `"audit"`.
    fs::write(
        f_ok.root.join("theory/Anneal.lean"),
        b"prelude\nimport Trusted\nnamespace Anneal\nopaque badOpaque : Nat := 0\nend Anneal\n",
    )
    .unwrap();
    let err_opaque = f_ok.check_expected(Some(1), Some("audit"), Some(true)).unwrap_err();
    assert!(
        err_opaque.message.contains(
            "opaque declaration Anneal.badOpaque in Anneal is not allowed outside Trusted"
        ),
        "unexpected error: {err_opaque}"
    );
}
