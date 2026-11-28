// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass 2 rejection of Lean syntax extensions and scoped extensions.
//!
//! This module holds the scoped-extension test. `syntax_extensions` holds
//! the unscoped `Lean`/`Std` syntax test, and `run_correspondence_pipeline`
//! runs the production pipeline's preflight call sites end to end.

use super::*;

/// Verifies scoped-extension defense in `"correspondence-preflight"`: any
/// `open`, `open ... in`, `namespace`, relative nested `open`,
/// multi-component declaration (`expandNamespacedDeclaration`), or `mutual`
/// preamble targeting a namespace that registers scoped `ScopedEnvExtension`
/// entries (such as a synthetic vendor `scoped syntax`/`scoped macro_rules` or
/// `Lean`/`Init` scoped namespaces like `List` or `Lean.PostprocessTraces`) is
/// rejected with policy exit code `1` before compilation—including when an
/// unimported `theory/` module declares a decoy namespace with the same suffix
/// (1-step or chained 2-step shadowing in the union parser environment).
#[test]
fn rejects_scoped_syntax_and_extensions_in_preflight() {
    let fix = TempFixture::new(None);
    let decoy_path = fix.root.join("theory/Anneal/DecoyNs.lean");
    fs::create_dir_all(decoy_path.parent().unwrap()).unwrap();
    fs::write(fix.root.join("theory/Anneal.lean"), "prelude\nimport Init.Core\n").unwrap();
    fs::write(
        &decoy_path,
        "prelude\nimport Init.Core\n\
         namespace Anneal.Miri.ScopedSyntax\n\
         def decoy : Nat := 0\n\
         end Anneal.Miri.ScopedSyntax\n\
         namespace Anneal.Miri\n\
         def decoyMiri : Nat := 0\n\
         end Anneal.Miri\n\
         namespace Anneal.Lean.PostprocessTraces\n\
         def decoyTraces : Nat := 0\n\
         end Anneal.Lean.PostprocessTraces\n",
    )
    .unwrap();
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();
    checker.ensure_sysroot_foundation().unwrap();

    let trusted_lib = checker.stage().join("lib");
    let theory_lib = checker.stage().join("theory-lib");
    let vendor_src = checker.stage().join("src/scoped-miri");
    let vendor_lib = checker.stage().join("scoped-miri-lib");
    let miri_src = vendor_src.join("Miri/ScopedExt.lean");
    let miri_out = vendor_lib.join("Miri/ScopedExt.olean");
    fs::create_dir_all(miri_src.parent().unwrap()).unwrap();
    fs::create_dir_all(miri_out.parent().unwrap()).unwrap();
    fs::write(
        &miri_src,
        "import Lean.PostprocessTraces\n\
         namespace Miri.ScopedSyntax\n\
         scoped syntax \"sneaky_term\" : term\n\
         scoped macro_rules | `(sneaky_term) => `(0)\n\
         end Miri.ScopedSyntax\n\
         namespace Miri.ScopedOuter\n\
         def helper : Nat := 1\n\
         namespace ScopedInner\n\
         scoped syntax \"nested_term\" : term\n\
         scoped macro_rules | `(nested_term) => `(2)\n\
         end ScopedInner\n\
         end Miri.ScopedOuter\n",
    )
    .unwrap();
    checker
        .process(
            "compile-Miri.ScopedExt",
            &[
                "-j1".to_string(),
                "-M4096".to_string(),
                "-t0".to_string(),
                "-DElab.async=false".to_string(),
                "-Ddebug.skipKernelTC=false".to_string(),
                "-R".to_string(),
                vendor_src.to_string_lossy().into_owned(),
                "-o".to_string(),
                miri_out.to_string_lossy().into_owned(),
                miri_src.to_string_lossy().into_owned(),
            ],
        )
        .unwrap();

    let src_dir = checker.stage().join("src/scoped-tests");
    fs::create_dir_all(src_dir.join("Anneal")).unwrap();
    fs::create_dir_all(src_dir.join("Trusted")).unwrap();

    let trusted_base_src = checker.modules()["Trusted"].clone();
    let run_corr_pf = |chk: &mut Checker, module: &str, path: &Path| {
        chk.inspect(InspectorRequest::CorrespondencePreflight {
            search_path: vec![trusted_lib.clone(), theory_lib.clone(), vendor_lib.clone()],
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal".to_string(), "Anneal.DecoyNs".to_string()],
            vendor_miri: vec!["Miri.ScopedExt".to_string()],
            base_trusted_sources: vec![("Trusted".to_string(), trusted_base_src.clone())],
            sources: vec![(module.to_string(), path.to_path_buf())],
        })
    };

    let cases: &[(&str, &str, &str, &str)] = &[
        (
            "Anneal.ScopedOpen",
            "Anneal/ScopedOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             open Miri.ScopedSyntax\n\
             def f : Nat := sneaky_term\n",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            "Trusted.ScopedOpen",
            "Trusted/ScopedOpen.lean",
            "-- anneal-trust-tier: candidate:mir_semantics\n\
             prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             open Miri.ScopedSyntax\n\
             def f : Nat := sneaky_term\n",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            "Anneal.ScopedOpenIn",
            "Anneal/ScopedOpenIn.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             open Miri.ScopedSyntax in\n\
             def f : Nat := 0\n",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            "Anneal.ScopedNamespace",
            "Anneal/ScopedNamespace.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Miri.ScopedSyntax\n\
             def f : Nat := sneaky_term\n\
             end Miri.ScopedSyntax\n",
            "cannot enter namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            "Anneal.ScopedRelativeOpen",
            "Anneal/ScopedRelativeOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             open Miri.ScopedOuter\n\
             open ScopedInner\n\
             def f : Nat := nested_term\n",
            "cannot open namespace Miri.ScopedOuter.ScopedInner with scoped syntax or extensions",
        ),
        (
            "Anneal.ScopedNestedNsOpen",
            "Anneal/ScopedNestedNsOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Miri.ScopedOuter\n\
             open ScopedInner\n\
             def f : Nat := nested_term\n\
             end Miri.ScopedOuter\n",
            "cannot open namespace Miri.ScopedOuter.ScopedInner with scoped syntax or extensions",
        ),
        (
            "Anneal.ScopedDeclPrefix",
            "Anneal/ScopedDeclPrefix.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             def Miri.ScopedSyntax.sneaky : Nat := sneaky_term\n",
            "cannot declare in namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            "Anneal.ScopedMutualOpen",
            "Anneal/ScopedMutualOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             mutual\n\
             open Miri.ScopedSyntax\n\
             def f : Nat := sneaky_term\n\
             end\n",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            "Anneal.ScopedListOpen",
            "Anneal/ScopedListOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             open List\n\
             def f : Nat := 0\n",
            "cannot open namespace List with scoped syntax or extensions",
        ),
        (
            "Anneal.BadEndScope",
            "Anneal/BadEndScope.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Foo\n\
             end Bar\n",
            "mismatched `end Bar`",
        ),
        // Decoy-namespace shadowing regressions: `Anneal.DecoyNs` is loaded in
        // the union parser environment (without being imported here), declaring
        // unscoped `Anneal.Miri.ScopedSyntax`, `Anneal.Miri`, and
        // `Anneal.Lean.PostprocessTraces`. Preflight must check all candidate
        // resolutions and reject every real scoped target.
        (
            "Anneal.DecoyScopedOpen",
            "Anneal/DecoyScopedOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Anneal\n\
             open Miri.ScopedSyntax\n\
             def f : Nat := sneaky_term\n\
             end Anneal\n",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            "Anneal.DecoyScopedOpenIn",
            "Anneal/DecoyScopedOpenIn.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Anneal\n\
             open Miri.ScopedSyntax in\n\
             def f : Nat := 0\n\
             end Anneal\n",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            "Anneal.DecoyChainedOpen",
            "Anneal/DecoyChainedOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Anneal\n\
             open Miri\n\
             open ScopedSyntax\n\
             def f : Nat := sneaky_term\n\
             end Anneal\n",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            "Anneal.DecoySameCmdChainedOpen",
            "Anneal/DecoySameCmdChainedOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Anneal\n\
             open Miri ScopedSyntax\n\
             def f : Nat := sneaky_term\n\
             end Anneal\n",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            "Anneal.DecoyLeanPostprocessTraces",
            "Anneal/DecoyLeanPostprocessTraces.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Anneal\n\
             open Lean.PostprocessTraces\n\
             def f : Nat := 0\n\
             end Anneal\n",
            "cannot open namespace Lean.PostprocessTraces with scoped syntax or extensions",
        ),
        (
            "Anneal.ChainedExportScopedOpen",
            "Anneal/ChainedExportScopedOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Anneal\n\
             export Miri (ScopedOuter)\n\
             open ScopedOuter.ScopedInner\n\
             def f : Nat := 0\n\
             end Anneal\n",
            "cannot open namespace Miri.ScopedOuter.ScopedInner with scoped syntax or extensions",
        ),
        (
            "Anneal.ChainedExportInScopedOpen",
            "Anneal/ChainedExportInScopedOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Anneal\n\
             export Miri (ScopedOuter)\n\
             open ScopedOuter.ScopedInner in\n\
             def f : Nat := 0\n\
             end Anneal\n",
            "cannot open namespace Miri.ScopedOuter.ScopedInner with scoped syntax or extensions",
        ),
        (
            "Anneal.ChainedExportMutualScopedOpen",
            "Anneal/ChainedExportMutualScopedOpen.lean",
            "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
             namespace Anneal\n\
             mutual\n\
             export Miri (ScopedOuter)\n\
             open ScopedOuter.ScopedInner\n\
             end\n\
             end Anneal\n",
            "cannot open namespace Miri.ScopedOuter.ScopedInner with scoped syntax or extensions",
        ),
    ];

    for (module, rel, body, expected_msg) in cases {
        let path = src_dir.join(rel);
        fs::write(&path, body).unwrap();
        let err = run_corr_pf(&mut checker, module, &path).unwrap_err();
        assert_eq!(err.code, 1, "expected policy exit 1 for {module}: {err}");
        assert_eq!(err.phase, "correspondence-preflight");
        assert!(
            err.message.contains(expected_msg),
            "expected `{expected_msg}` for {module}, got: {err}"
        );
    }

    // Benign lexical scopes (`namespace`, `section`, `end`, and `open` of a
    // namespace without scoped extensions) pass `"correspondence-preflight"`.
    let benign = src_dir.join("Anneal/BenignScopes.lean");
    fs::write(
        &benign,
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Anneal.BenignScopes\n\
         section Helper\n\
         open Miri.ScopedOuter\n\
         def ok : Nat := helper\n\
         end Helper\n\
         end Anneal.BenignScopes\n",
    )
    .unwrap();
    run_corr_pf(&mut checker, "Anneal.BenignScopes", &benign)
        .expect("benign lexical scopes must pass correspondence-preflight");
}

#[path = "pass2_syntax_preflight/run_correspondence_pipeline.rs"]
mod run_correspondence_pipeline;
#[path = "pass2_syntax_preflight/syntax_extensions.rs"]
mod syntax_extensions;
