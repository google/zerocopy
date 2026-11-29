// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The production Pass 2 pipeline's preflight call sites, run end to
//! end through `Checker::run`.

use super::*;

/// End-to-end negative test of the production Pass 2 pipeline in
/// [`Checker::run_correspondence_with_closure`] (invoked by [`Checker::run`]):
/// verifies that the production `"correspondence-preflight"` call site rejects
/// compilable Pass 2 proof files using `'!'`-free unscoped `Lean` syntax
/// (`throwError "x"`) or opening a synthetic vendor scoped-syntax namespace
/// (`open Miri.ScopedSyntax`) with `code == 1`,
/// `phase == "correspondence-preflight"` BEFORE compiling any Pass 2 module
/// (`Trusted/Correspondence.olean` and `Anneal/MirCorrespondenceProof.olean`
/// are never produced). It also verifies that the Pass 2 foundation
/// `"preflight"` call site rejects `'!'`-identifiers (`m! "x"`), `Lean.*`
/// namespace opens, and the Pass 1 `theory/` `local semireducible` exception
/// with `phase == "preflight"`.
#[test]
fn rejects_pass2_syntax_and_scoped_extensions_in_run_correspondence_pipeline() {
    let fix = TempFixture::new(None);
    // Include an unimported Pass 1 `theory/` decoy module declaring unscoped
    // namespaces that shadow real scoped namespaces inside `namespace Anneal`.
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
    let vendor_dir = fix.root.join("synthetic-miri");
    let miri_rel = "Miri/ImportLean.lean";
    let miri_src_path = vendor_dir.join(miri_rel);
    fs::create_dir_all(miri_src_path.parent().unwrap()).unwrap();
    let miri_src = "import Lean.PostprocessTraces\n\
                    namespace Miri.ScopedSyntax\n\
                    scoped syntax \"sneaky_macro\" : term\n\
                    scoped macro_rules | `(sneaky_macro) => `(0)\n\
                    end Miri.ScopedSyntax\n\
                    namespace Miri.ImportLean\n\
                    abbrev Msg := Lean.MessageData\n\
                    abbrev ErrM := Lean.CoreM Nat\n\
                    def ok : Nat := 0\n\
                    end Miri.ImportLean\n";
    fs::write(&miri_src_path, miri_src).unwrap();
    let expected_sources =
        BTreeMap::from([(miri_rel.to_string(), sha256_bytes(miri_src.as_bytes()))]);

    // Compile `Miri.ImportLean` once in a probe checker to record its
    // deterministic `.olean` companion digests.
    let mut probe = fix.checker();
    probe.set_require_mir_wp(false);
    probe.run().unwrap();
    probe.ensure_sysroot_foundation().unwrap();
    let probe_out = probe.stage().join("probe-lib/Miri/ImportLean.olean");
    fs::create_dir_all(probe_out.parent().unwrap()).unwrap();
    probe
        .process(
            "probe-Miri.ImportLean",
            &[
                "-j1".to_string(),
                "-M4096".to_string(),
                "-t0".to_string(),
                "-DElab.async=false".to_string(),
                "-Ddebug.skipKernelTC=false".to_string(),
                "-R".to_string(),
                vendor_dir.to_string_lossy().into_owned(),
                "-o".to_string(),
                probe_out.to_string_lossy().into_owned(),
                miri_src_path.to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
    let probe_server = probe.stage().join("probe-lib/Miri/ImportLean.olean.server");
    let probe_private = probe.stage().join("probe-lib/Miri/ImportLean.olean.private");
    let miri_entry = MiriClosureEntry {
        module: "Miri.ImportLean".to_string(),
        path: miri_rel.to_string(),
        olean_sha256: sha256_file(&probe_out, "test").unwrap(),
        olean_server_sha256: probe_server
            .exists()
            .then(|| sha256_file(&probe_server, "test").unwrap()),
        olean_private_sha256: probe_private
            .exists()
            .then(|| sha256_file(&probe_private, "test").unwrap()),
    };

    let base_tiers = BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]);
    let corr_trusted_path = fix.root.join("trusted/correspondence/Trusted/Correspondence.lean");
    let corr_proof_path = fix.root.join("correspondence/Anneal/MirCorrespondenceProof.lean");

    let e2e_cases: &[(&str, &str, &str)] = &[
        (
            // Valid compilable `Miri.ImportLean.ErrM` (`Lean.CoreM Nat`) term
            // using `'!'`-free `throwError`: passes foundation preflight as an
            // identifier/app, so dropping `"correspondence-preflight"` would
            // compile both Pass 2 modules.
            "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
             import Trusted.Correspondence\n\
             namespace Anneal.MirCorrespondenceProof\n\
             def f : Miri.ImportLean.ErrM := throwError \"x\"\n\
             end Anneal.MirCorrespondenceProof\n",
            "correspondence-preflight",
            "unsupported syntax kind Lean.termThrowError__",
        ),
        (
            // `m! "x"` parses as an ordinary application of `'!'`-identifier
            // `m!` under foundation `"preflight"`, where `hasBangComponent`
            // rejects it before Pass 2 compilation begins; direct
            // `"correspondence-preflight"` `Lean.termM!_` rejection is covered
            // in `syntax_extensions.rs`.
            "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
             import Trusted.Correspondence\n\
             namespace Anneal.MirCorrespondenceProof\n\
             def f : Miri.ImportLean.Msg := m! \"x\"\n\
             end Anneal.MirCorrespondenceProof\n",
            "preflight",
            "disallowed reference m!",
        ),
        (
            // Valid compilable use of synthetic vendor scoped macro: passes
            // foundation preflight and would compile cleanly if
            // `"correspondence-preflight"` did not block scoped namespaces.
            "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
             import Trusted.Correspondence\n\
             open Miri.ScopedSyntax\n\
             namespace Anneal.MirCorrespondenceProof\n\
             def f : Nat := sneaky_macro\n\
             end Anneal.MirCorrespondenceProof\n",
            "correspondence-preflight",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            // Decoy-namespace shadowing attack (1-step): `Anneal.DecoyNs`
            // declares unscoped `Anneal.Miri.ScopedSyntax` in Pass 1 `theory/`
            // (not imported here). Under `namespace Anneal`, `lean` resolves
            // `open Miri.ScopedSyntax` to the real scoped namespace and would
            // expand `sneaky_macro`. Preflight must reject all candidates.
            "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
             import Trusted.Correspondence\n\
             namespace Anneal\n\
             open Miri.ScopedSyntax\n\
             def f : Nat := sneaky_macro\n\
             end Anneal\n",
            "correspondence-preflight",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            // Decoy-namespace shadowing attack (2-step chain): `Anneal.DecoyNs`
            // declares unscoped `Anneal.Miri` (not imported here). Opening
            // `Miri` then `ScopedSyntax` inside `namespace Anneal` must still
            // track real `Miri` and reject `Miri.ScopedSyntax`.
            "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
             import Trusted.Correspondence\n\
             namespace Anneal\n\
             open Miri\n\
             open ScopedSyntax\n\
             def f : Nat := sneaky_macro\n\
             end Anneal\n",
            "correspondence-preflight",
            "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
        ),
        (
            // Opening sysroot `Lean.PostprocessTraces` under `namespace Anneal`
            // (with decoy `Anneal.Lean.PostprocessTraces` in Pass 1 `theory/`)
            // is rejected during foundation `"preflight"` by the root `Lean.*`
            // namespace ban before Pass 2 compilation begins; direct
            // `"correspondence-preflight"` scoped-namespace precedence is
            // covered by `rejects_scoped_syntax_and_extensions_in_preflight`.
            "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
             import Trusted.Correspondence\n\
             namespace Anneal\n\
             open Lean.PostprocessTraces\n\
             def f : Nat := 0\n\
             end Anneal\n",
            "preflight",
            "cannot open forbidden namespace Lean.PostprocessTraces",
        ),
        (
            // Pass 2 sends foundation `"preflight"` without
            // `allow_local_semireducible`, so the Pass 1 `theory/` exception is
            // rejected there, before `"correspondence-preflight"` runs.
            "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
             import Trusted.Correspondence\n\
             attribute [local semireducible] _root_.Nat.bitwise in\n\
             def f : Nat := 0\n",
            "preflight",
            "only `open` and `variable` commands are permitted on the LHS of `in`",
        ),
    ];

    for (proof_src, expected_phase, expected_msg) in e2e_cases {
        // Run Pass 1 cleanly before placing Pass 2 directories in the checkout.
        let _ = fs::remove_dir_all(fix.root.join("trusted/correspondence"));
        let _ = fs::remove_dir_all(fix.root.join("correspondence"));
        let mut checker = fix.checker();
        checker.set_require_mir_wp(false);
        checker.run().unwrap();

        fs::create_dir_all(corr_trusted_path.parent().unwrap()).unwrap();
        fs::create_dir_all(corr_proof_path.parent().unwrap()).unwrap();
        fs::write(
            &corr_trusted_path,
            "-- anneal-trust-tier: candidate:mir_semantics\n\
             prelude\nimport Init.Core\nimport Miri.ImportLean\n\
             namespace Trusted.Correspondence\n\
             def ok : Nat := Miri.ImportLean.ok\n\
             end Trusted.Correspondence\n",
        )
        .unwrap();
        fs::write(&corr_proof_path, proof_src).unwrap();

        let err = checker
            .run_correspondence_with_closure(
                &base_tiers,
                &vendor_dir,
                "synthetic-commit",
                std::slice::from_ref(&miri_entry),
                &expected_sources,
            )
            .unwrap_err();
        assert_eq!(err.code, 1, "expected policy exit 1: {err}");
        assert_eq!(err.phase, *expected_phase, "unexpected phase for error: {err}");
        assert!(err.message.contains(expected_msg), "expected `{expected_msg}`, got: {err}");
        assert!(
            !checker.stage().join("lib/Trusted/Correspondence.olean").exists(),
            "Pass 2 Trusted.Correspondence must not compile before correspondence-preflight"
        );
        assert!(
            !checker.stage().join("theory-lib/Anneal/MirCorrespondenceProof.olean").exists(),
            "Pass 2 Anneal.MirCorrespondenceProof must not compile before correspondence-preflight"
        );
    }
}
