// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Theory bundle manifest admission and legacy `bundled_theory.json`
//! rejection.

use super::*;

/// `scan_lean_tree` admits `theory/bundle-manifest.json` without requiring a
/// monolithic `theory/Anneal.lean` umbrella (while still admitting synthetic
/// `theory/Anneal.lean` fixtures, rejecting any other non-Lean file in
/// `theory/` or `bundle-manifest.json` in `trusted/lean/`, and requiring
/// `Trusted.lean` in `trusted/lean/`), while `Checker::run` fails closed if
/// `theory/bundle-manifest.json` is deleted or legacy `src/bundled_theory.json`
/// is reintroduced.
#[test]
fn admits_only_theory_bundle_manifest_and_rejects_deleted_theory_bundle() {
    use anneal_audit::scan_lean_tree;

    let checkout = repo_root();
    let theory_mods = scan_lean_tree(&checkout.join("theory"), "Anneal").unwrap();
    assert!(!theory_mods.contains_key("Anneal"));
    assert!(theory_mods.contains_key("Anneal.Scalar"));
    assert!(theory_mods.contains_key("Anneal.Wp"));
    assert!(theory_mods.contains_key("Anneal.MirWp"));

    let tmp = tempfile::tempdir().unwrap();
    let theory_root = tmp.path().join("theory");
    fs::create_dir_all(theory_root.join("Anneal")).unwrap();
    fs::write(theory_root.join("Anneal/Scalar.lean"), b"prelude\n").unwrap();
    fs::write(theory_root.join("bundle-manifest.json"), b"{}\n").unwrap();
    let no_umbrella_mods = scan_lean_tree(&theory_root, "Anneal").unwrap();
    assert!(!no_umbrella_mods.contains_key("Anneal"));
    assert!(no_umbrella_mods.contains_key("Anneal.Scalar"));
    fs::write(theory_root.join("Anneal.lean"), b"prelude\n").unwrap();
    let with_umbrella_mods = scan_lean_tree(&theory_root, "Anneal").unwrap();
    assert!(with_umbrella_mods.contains_key("Anneal"));

    fs::write(theory_root.join("other.json"), b"{}\n").unwrap();
    let err = scan_lean_tree(&theory_root, "Anneal").unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert_eq!(err.phase, "snapshot", "{err}");
    assert!(err.message.contains("unexpected non-Lean file in source tree: other.json"), "{err}");

    let trusted_root = tmp.path().join("trusted_lean");
    fs::create_dir_all(&trusted_root).unwrap();
    fs::write(trusted_root.join("Trusted.lean"), HEADER).unwrap();
    fs::write(trusted_root.join("bundle-manifest.json"), b"{}\n").unwrap();
    let err = scan_lean_tree(&trusted_root, "Trusted").unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert_eq!(err.phase, "snapshot", "{err}");
    assert!(
        err.message.contains("unexpected non-Lean file in source tree: bundle-manifest.json"),
        "{err}"
    );

    let no_trusted_umbrella = tmp.path().join("trusted_lean_no_umbrella");
    fs::create_dir_all(no_trusted_umbrella.join("Trusted")).unwrap();
    fs::write(no_trusted_umbrella.join("Trusted/MirAst.lean"), HEADER).unwrap();
    let err = scan_lean_tree(&no_trusted_umbrella, "Trusted").unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert_eq!(err.phase, "snapshot", "{err}");
    assert!(err.message.contains("missing Trusted.lean umbrella"), "{err}");

    let fix = TempFixture::new(None);
    copy_cargo_workspace(&fix.root);
    copy_dir_all(&checkout.join("vendor/lean-miri"), &fix.root.join("vendor/lean-miri")).unwrap();
    for rel in anneal_audit::bundle::TRUSTED_BUNDLE_SOURCES
        .iter()
        .copied()
        .chain(anneal_audit::bundle::PROVENANCE_SOURCES.iter().copied())
    {
        let dst = fix.root.join(rel);
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        fs::copy(checkout.join(rel), dst).unwrap();
    }
    fs::create_dir_all(fix.root.join("theory")).unwrap();

    let mut checker = fix.checker();
    let err = checker.run().unwrap_err();
    assert_eq!(err.code, 1, "unexpected code: {err}");
    assert_eq!(err.phase, "bundle-manifest", "unexpected phase: {err}");
    assert!(
        err.message.contains("missing canonical bundle source: theory/bundle-manifest.json"),
        "unexpected error: {err}"
    );
    assert!(!checker.execution_began());

    fs::write(
        fix.root.join(anneal_audit::bundle::LEGACY_THEORY_BUNDLE_DESTINATION),
        b"{}\n",
    )
    .unwrap();
    let mut checker_legacy = Checker::new(&fix.root, None).unwrap();
    let err_legacy = checker_legacy.run().unwrap_err();
    assert_eq!(err_legacy.code, 1, "unexpected code: {err_legacy}");
    assert_eq!(err_legacy.phase, "bundle-manifest", "unexpected phase: {err_legacy}");
    assert!(
        err_legacy.message.contains("legacy checked-in bundled_theory.json must be absent"),
        "unexpected error: {err_legacy}"
    );
    assert!(!checker_legacy.execution_began());
}
