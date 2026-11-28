// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `Trusted.*` modules and constants that import or reference `theory/`.

use super::*;

/// Pass 1 `"audit"` independently rejects a compiled `Trusted` module whose
/// `.olean` header imports a `theory/` module, even when the module was
/// compiled without repository `"preflight"` and references none of the
/// imported constants (so only `RepoOrigin.importViolation?` applies).
#[test]
fn rejects_compiled_trusted_header_import_of_theory() {
    let fix = TempFixture::new(None);
    fs::create_dir_all(fix.root.join("theory")).unwrap();
    fs::write(
        fix.root.join("theory/Anneal.lean"),
        b"prelude\nimport Trusted\nnamespace Anneal\ndef helper : Nat := 0\nend Anneal\n",
    )
    .unwrap();
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();

    let stage = checker.stage().to_path_buf();
    compile_forged_module(
        &mut checker,
        &stage.join("src/forged"),
        &stage.join("lib"),
        &["Anneal"],
        "Trusted.Forged",
        "prelude\nimport Init.Core\nimport Anneal\nnamespace Trusted\ndef forged : Nat := 0\nend Trusted\n",
    );
    let err = checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string(), "Trusted.Forged".to_string()],
            theory: vec!["Anneal".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                ("Trusted.Forged".to_string(), TrustTier::Vetted),
            ]),
        })
        .unwrap_err();
    assert_eq!(err.code, 1, "unexpected code: {err}");
    assert_eq!(err.phase, "audit", "unexpected phase: {err}");
    assert!(
        err.message
            .contains("Trusted module Trusted.Forged cannot import non-Trusted module Anneal"),
        "unexpected error: {err}"
    );
}

/// Pass 1 `"audit"` and Pass 2 `"correspondence-audit"` both reject a
/// `Trusted` constant that references a `theory/` constant (the
/// `.repo (.trusted _), .repo .theory` arm of `RepoOrigin.edgeViolation?` and
/// `CorrOrigin.edgeViolation?`) with policy exit code `1`.
///
/// `Lean.saveModuleData` forges `Trusted.ForgedRef.olean`, whose header
/// imports only `Init.Core` (so `checkHeaderImports` admits it) while its
/// well-typed definition `Trusted.ForgedRef.x : Nat := Anneal.helper`
/// references the compiled `theory/` constant `Anneal.helper`. Only
/// `checkDeclarationEdges` can therefore reject it. Pass 1 audits the forged
/// module as `vetted` and Pass 2 as `candidate:mir_semantics`, covering both
/// tiers that the `.trusted _` pattern matches.
#[test]
fn rejects_forged_trusted_constant_referencing_theory() {
    let fix = TempFixture::new(None);
    fs::create_dir_all(fix.root.join("theory")).unwrap();
    fs::write(
        fix.root.join("theory/Anneal.lean"),
        b"prelude\nimport Trusted\nnamespace Anneal\ndef helper : Nat := 0\nend Anneal\n",
    )
    .unwrap();
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();

    // `Trusted.*` modules must share the search-path entry holding
    // `Trusted.olean`, so the forged module goes into the staged `lib/`.
    let stage = checker.stage().to_path_buf();
    let trusted_lib = stage.join("lib");
    let forged_module = "Trusted.ForgedRef";
    let forged_out = trusted_lib.join("Trusted/ForgedRef.olean");
    fs::create_dir_all(forged_out.parent().unwrap()).unwrap();
    run_lean_script(
        &mut checker,
        "gen-forged-ref",
        &stage.join("gen_forged_ref.lean"),
        &format!(
            "import Lean.Environment\n\
             open Lean\n\
             def main : IO Unit := do\n\
               let ci : ConstantInfo := .defnInfo {{\n\
                 name := `Trusted.ForgedRef.x\n\
                 levelParams := []\n\
                 type := .const `Nat []\n\
                 value := .const `Anneal.helper []\n\
                 hints := .abbrev\n\
                 safety := .safe\n\
                 all := [`Trusted.ForgedRef.x]\n\
               }}\n\
               let md : ModuleData := {{\n\
                 isModule := false\n\
                 imports := #[{{ module := `Init.Core }}]\n\
                 constNames := #[`Trusted.ForgedRef.x]\n\
                 constants := #[ci]\n\
                 extraConstNames := #[]\n\
                 entries := #[]\n\
               }}\n\
               saveModuleData (System.FilePath.mk {:?}) `Trusted.ForgedRef md\n",
            forged_out.to_string_lossy()
        ),
    );
    // Pass 1 loads modules from the admitted artifact map and compares their
    // headers with the admitted import graph.
    let core_edge = vec![ImportEdge {
        module: "Init.Core".to_string(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    }];
    let arts = ModuleArtifacts::from_available(
        &BTreeMap::from([("olean", forged_out.to_string_lossy().into_owned())]),
        "test",
        String::new,
    )
    .unwrap();
    {
        let adm = checker.admitted_mut().unwrap();
        adm.graph.insert(forged_module.to_string(), core_edge);
        adm.artifacts.insert(forged_module.to_string(), arts);
    }

    let expected = "Trusted constant Trusted.ForgedRef.x references Anneal.helper \
                    from non-Trusted module Anneal";
    let err_audit = checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string(), forged_module.to_string()],
            theory: vec!["Anneal".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                (forged_module.to_string(), TrustTier::Vetted),
            ]),
        })
        .unwrap_err();
    assert_eq!(err_audit.code, 1, "unexpected Pass 1 code: {err_audit}");
    assert_eq!(err_audit.phase, "audit", "unexpected Pass 1 phase: {err_audit}");
    assert!(err_audit.message.contains(expected), "unexpected Pass 1 error: {err_audit}");

    let err_corr = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![trusted_lib, stage.join("theory-lib")],
            trusted: vec!["Trusted".to_string(), forged_module.to_string()],
            corr_trusted: Vec::new(),
            theory: vec!["Anneal".to_string()],
            corr_theory: Vec::new(),
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                (forged_module.to_string(), TrustTier::Candidate(CandidateFeature::MirSemantics)),
            ]),
        })
        .unwrap_err();
    assert_eq!(err_corr.code, 1, "unexpected Pass 2 code: {err_corr}");
    assert_eq!(err_corr.phase, "correspondence-audit", "unexpected Pass 2 phase: {err_corr}");
    assert!(err_corr.message.contains(expected), "unexpected Pass 2 error: {err_corr}");
}
