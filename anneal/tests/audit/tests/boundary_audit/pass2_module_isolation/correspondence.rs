// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Correspondence modules that import `theory/`, and forged ill-typed
//! correspondence declarations caught during replay.

use super::*;

/// Pass 2 `"preflight"` keeps `trusted/correspondence/` isolated from Pass 1
/// `theory/` modules. Pass 1 compiles the real `Trusted.MirAst`,
/// `Trusted.MirSemantics`, and `Anneal.MirWp` first, so `Anneal.MirWp` is an
/// admitted compiled artifact when Pass 2 starts; a `Trusted.Correspondence`
/// source importing it is still rejected before any Pass 2 module compiles.
#[test]
fn rejects_trusted_correspondence_import_of_theory_in_pass2_preflight() {
    let checkout = repo_root();
    let fix = TempFixture::new(None);
    copy_cargo_workspace(&fix.root);
    copy_dir_all(&checkout.join("vendor/lean-miri"), &fix.root.join("vendor/lean-miri")).unwrap();
    let (_, theory_manifest) = anneal_audit::bundle::load_theory_bundle_manifest(&checkout)
        .expect("checkout theory bundle manifest");
    for rel in anneal_audit::bundle::TRUSTED_BUNDLE_SOURCES
        .iter()
        .copied()
        .chain(std::iter::once(anneal_audit::bundle::THEORY_BUNDLE_MANIFEST))
        .chain(theory_manifest.modules.iter().map(|entry| entry.path.as_str()))
        .chain(std::iter::once("theory/Anneal/MirWp/Canaries.lean"))
    {
        let dst = fix.root.join(rel);
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        fs::copy(checkout.join(rel), dst).unwrap();
    }
    fs::write(
        fix.root.join("theory/Anneal.lean"),
        b"prelude\nimport Init.NotationExtra\nimport Trusted\nimport Anneal.MirWp\n",
    )
    .unwrap();
    for rel in anneal_audit::bundle::PROVENANCE_SOURCES {
        if rel.ends_with(".lean") {
            let dst = fix.root.join(rel);
            fs::create_dir_all(dst.parent().unwrap()).unwrap();
            let contents = if *rel == "trusted/correspondence/Trusted/Correspondence.lean" {
                "-- anneal-trust-tier: candidate:mir_semantics\n\
                 prelude\nimport Init.NotationExtra\nimport Anneal.MirWp\n"
            } else if rel.starts_with("trusted/correspondence/") {
                "-- anneal-trust-tier: candidate:mir_semantics\n\
                 prelude\nimport Init.NotationExtra\n"
            } else {
                "prelude\nimport Trusted.Correspondence\n"
            };
            fs::write(dst, contents.as_bytes()).unwrap();
        }
    }

    let mut checker = fix.checker();
    // Synthetic fixture overrides `trusted/correspondence/` and
    // `correspondence/` with 3-line stubs, so embedded-bundle parity is
    // disabled while `"audit"` still checks `Trusted.*` / `Anneal.MirWp`.
    checker.set_require_mir_wp(false);
    let err = checker.run().unwrap_err();
    assert_eq!(err.code, 1, "unexpected code: {err}");
    assert_eq!(err.phase, "preflight", "unexpected phase: {err}");
    assert!(
        err.message.contains("foreign/missing import Anneal.MirWp in Trusted.Correspondence"),
        "unexpected error: {err}"
    );
}

/// Pass 2 `"correspondence-audit"` independently rejects a compiled
/// `Trusted.Correspondence` whose `.olean` header imports the `theory/` module
/// `Anneal.MirWp`, even when the module was compiled without repository
/// `"preflight"` and references none of the imported constants (so only
/// `CorrOrigin.importViolation?` applies).
#[test]
fn rejects_trusted_correspondence_import_of_theory_in_correspondence_audit() {
    let fix = TempFixture::new(None);
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();

    let stage = checker.stage().to_path_buf();
    let src = stage.join("src/forged-corr");
    let trusted_lib = stage.join("lib");
    let corr_lib = stage.join("forged-corr-lib");
    let vendor_lib = stage.join("forged-vendor-lib");
    compile_forged_module(
        &mut checker,
        &stage.join("src/forged-vendor"),
        &vendor_lib,
        &[],
        "Miri.Forged",
        "prelude\nimport Init.Core\nnamespace Miri.Forged\ndef ok : Nat := 0\nend Miri.Forged\n",
    );
    compile_forged_module(
        &mut checker,
        &src,
        &corr_lib,
        &[],
        "Anneal.MirWp",
        "prelude\nimport Init.Core\nnamespace Anneal.MirWp\ndef wpProg : Nat := 0\nend Anneal.MirWp\n",
    );
    compile_forged_module(
        &mut checker,
        &src,
        &trusted_lib,
        &["Anneal.MirWp"],
        "Trusted.Correspondence",
        "prelude\nimport Init.Core\nimport Anneal.MirWp\nnamespace Trusted.Correspondence\ndef CorrespondenceClaim : Prop := True\nend Trusted.Correspondence\n",
    );
    compile_forged_module(
        &mut checker,
        &src,
        &corr_lib,
        &["Trusted.Correspondence"],
        "Anneal.MirCorrespondenceProof",
        "prelude\nimport Init.Core\nimport Trusted.Correspondence\n",
    );
    let err = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![trusted_lib, vendor_lib, corr_lib],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: vec!["Trusted.Correspondence".to_string()],
            theory: vec!["Anneal.MirWp".to_string()],
            corr_theory: vec!["Anneal.MirCorrespondenceProof".to_string()],
            vendor_miri: vec!["Miri.Forged".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                (
                    "Trusted.Correspondence".to_string(),
                    TrustTier::parse("candidate:mir_semantics").unwrap(),
                ),
            ]),
        })
        .unwrap_err();
    assert_eq!(err.code, 1, "unexpected code: {err}");
    assert_eq!(err.phase, "correspondence-audit", "unexpected phase: {err}");
    assert!(
        err.message.contains(
            "Trusted module Trusted.Correspondence cannot import non-Trusted module Anneal.MirWp"
        ),
        "unexpected error: {err}"
    );
}

/// Pass 2 `"correspondence-audit"` kernel-replays correspondence declarations:
/// a forged `Anneal.MirCorrespondenceProof.olean` holding the ill-typed theorem
/// `Anneal.MirCorrespondenceProof.bogus : False := True.intro` is rejected
/// with operational exit code `2` and `"correspondence kernel replay failed"`.
///
/// `Lean.saveModuleData` writes the theorem without elaborating or
/// kernel-checking it, and the theorem passes every inventory, origin, and
/// edge check, so only the correspondence replay in `replayCorrAndVendor`
/// rejects it. If that replay were skipped, a later Pass 2 policy check would
/// reject this fixture with exit code `1` instead.
#[test]
fn rejects_forged_ill_typed_correspondence_declaration_during_replay() {
    let fix = TempFixture::new(None);
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();

    let stage = checker.stage().to_path_buf();
    let corr_lib = stage.join("forged-corr-lib");
    let forged_out = corr_lib.join("Anneal/MirCorrespondenceProof.olean");
    fs::create_dir_all(forged_out.parent().unwrap()).unwrap();
    run_lean_script(
        &mut checker,
        "gen-bogus-corr-proof",
        &stage.join("gen_bogus_corr_proof.lean"),
        &format!(
            "import Lean.Environment\n\
             open Lean\n\
             def main : IO Unit := do\n\
               let ci : ConstantInfo := .thmInfo {{\n\
                 name := `Anneal.MirCorrespondenceProof.bogus\n\
                 levelParams := []\n\
                 type := .const `False []\n\
                 value := .const `True.intro []\n\
                 all := [`Anneal.MirCorrespondenceProof.bogus]\n\
               }}\n\
               let md : ModuleData := {{\n\
                 isModule := false\n\
                 imports := #[{{ module := `Init.Core }}]\n\
                 constNames := #[`Anneal.MirCorrespondenceProof.bogus]\n\
                 constants := #[ci]\n\
                 extraConstNames := #[]\n\
                 entries := #[]\n\
               }}\n\
               saveModuleData (System.FilePath.mk {:?}) `Anneal.MirCorrespondenceProof md\n",
            forged_out.to_string_lossy()
        ),
    );

    let err = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![stage.join("lib"), corr_lib],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.MirCorrespondenceProof".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    // Kernel replay exceptions are operational errors (exit code `2`) so no
    // stringified `Kernel.Exception` can spoof `"policy:"`.
    assert_eq!(
        err.code, 2,
        "expected operational exit code 2 on correspondence replay failure: {err}"
    );
    assert_eq!(err.phase, "correspondence-audit", "unexpected phase: {err}");
    assert!(
        err.message.contains("correspondence kernel replay failed")
            && err.message.contains("Anneal.MirCorrespondenceProof.bogus")
            && err.message.contains("declaration type mismatch"),
        "expected correspondence kernel replay rejection, got: {err}"
    );
}
