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

#[test]
fn scan_lean_tree_rejects_symlinks_artifacts_invalid_paths_and_unknown_prefixes() {
    use anneal_audit::scan_lean_tree;

    let tmp = tempfile::tempdir().unwrap();
    let outside = tmp.path().join("outside");
    fs::create_dir_all(&outside).unwrap();
    fs::write(outside.join("Foo.lean"), b"prelude\n").unwrap();
    fs::write(outside.join("bundle-manifest.json"), b"{}\n").unwrap();

    let sym_root = tmp.path().join("sym_theory");
    symlink(&outside, &sym_root).unwrap();
    let file_root = tmp.path().join("file_theory");
    fs::write(&file_root, b"").unwrap();
    for bad_root in [&sym_root, &file_root] {
        let err = scan_lean_tree(bad_root, "Anneal").unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{err}");
        assert!(err.message.contains("expected regular source directory"), "{err}");
    }

    let assert_snap_err = |root: &Path, prefix: &str, pat: &str| {
        let err = scan_lean_tree(root, prefix).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{err}");
        assert!(err.message.contains(pat), "expected {pat:?} in {err}");
    };

    let tree = tmp.path().join("tree");
    fs::create_dir_all(&tree).unwrap();
    symlink(&outside, tree.join("Anneal")).unwrap();
    assert_snap_err(&tree, "Anneal", "unexpected symlink in source tree");
    fs::remove_file(tree.join("Anneal")).unwrap();

    fs::create_dir_all(tree.join("Anneal")).unwrap();
    symlink(outside.join("Foo.lean"), tree.join("Anneal/Foo.lean")).unwrap();
    assert_snap_err(&tree, "Anneal", "unexpected symlink in source tree");
    fs::remove_file(tree.join("Anneal/Foo.lean")).unwrap();

    symlink(outside.join("bundle-manifest.json"), tree.join("bundle-manifest.json")).unwrap();
    assert_snap_err(&tree, "Anneal", "unexpected symlink in source tree");
    fs::remove_file(tree.join("bundle-manifest.json")).unwrap();

    for artifact in ["Anneal/Foo.olean", "Anneal/Foo.ilean"] {
        fs::write(tree.join(artifact), b"x").unwrap();
        assert_snap_err(&tree, "Anneal", "compiled artifact in source root");
        fs::remove_file(tree.join(artifact)).unwrap();
    }

    fs::write(tree.join("Anneal/notes.json"), b"{}").unwrap();
    assert_snap_err(&tree, "Anneal", "unexpected non-Lean file in source tree: Anneal/notes.json");
    fs::remove_file(tree.join("Anneal/notes.json")).unwrap();

    fs::create_dir_all(tree.join("Other")).unwrap();
    fs::write(tree.join("Other/Foo.lean"), b"prelude\n").unwrap();
    assert_snap_err(&tree, "Anneal", "unmappable Lean source: Other/Foo.lean");
    fs::remove_dir_all(tree.join("Other")).unwrap();

    fs::write(tree.join("Anneal/bad-name.lean"), b"prelude\n").unwrap();
    assert_snap_err(&tree, "Anneal", "unmappable Lean source: Anneal/bad-name.lean");
    fs::remove_file(tree.join("Anneal/bad-name.lean")).unwrap();

    let custom = tmp.path().join("custom");
    fs::create_dir_all(custom.join("Custom")).unwrap();
    fs::write(custom.join("bundle-manifest.json"), b"{}").unwrap();
    assert_snap_err(&custom, "Custom", "unexpected non-Lean file in source tree: bundle-manifest");
    fs::remove_file(custom.join("bundle-manifest.json")).unwrap();
    fs::write(custom.join("Custom/Foo.lean"), b"prelude\n").unwrap();
    assert_snap_err(&custom, "Custom", "missing Custom.lean umbrella");
}

#[test]
fn checker_rejects_malformed_tampered_and_symlinked_theory_bundle_manifests() {
    let checkout = repo_root();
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
    copy_dir_all(&checkout.join("theory"), &fix.root.join("theory")).unwrap();
    anneal_audit::verify_bundled_resources(&fix.root).unwrap();

    let assert_bundle_err = |pat: &str| {
        let mut checker = Checker::new(&fix.root, None).unwrap();
        let err = checker.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "bundle-manifest"), "{err}");
        assert!(err.message.contains(pat), "expected {pat:?} in {err}");
        assert!(!checker.execution_began());
    };

    let manifest_path = fix.root.join("theory/bundle-manifest.json");
    let orig_manifest = fs::read_to_string(&manifest_path).unwrap();
    let outside = tempfile::tempdir().unwrap();
    let outside_manifest = outside.path().join("bundle-manifest.json");
    fs::write(&outside_manifest, &orig_manifest).unwrap();

    fs::remove_file(&manifest_path).unwrap();
    symlink(&outside_manifest, &manifest_path).unwrap();
    assert_bundle_err("regular file");
    fs::remove_file(&manifest_path).unwrap();

    fs::create_dir(&manifest_path).unwrap();
    assert_bundle_err("regular file");
    fs::remove_dir(&manifest_path).unwrap();

    for (payload, pat) in [
        ("{bad".to_owned(), "malformed theory/bundle-manifest.json"),
        (
            orig_manifest.replace("\"schema_version\": 1", "\"schema_version\": 2"),
            "unsupported schema_version 2",
        ),
        (
            orig_manifest.replace("\"schema_version\": 1", "\"schema_version\": 1, \"extra\": 1"),
            "malformed theory/bundle-manifest.json",
        ),
        (
            orig_manifest.replacen(
                &sha256_bytes(&fs::read(fix.root.join("theory/Anneal/MirWp.lean")).unwrap()),
                &"0".repeat(64),
                1,
            ),
            "theory bundle manifest SHA-256 mismatch",
        ),
    ] {
        fs::write(&manifest_path, payload).unwrap();
        assert_bundle_err(pat);
    }

    let mir_wp = fix.root.join("theory/Anneal/MirWp.lean");
    let orig_mir_wp = fs::read(&mir_wp).unwrap();
    let mut mod_mir_wp = orig_mir_wp.clone();
    mod_mir_wp.extend_from_slice(b"\n-- drifted\n");
    fs::write(&mir_wp, &mod_mir_wp).unwrap();
    fs::write(
        &manifest_path,
        orig_manifest.replacen(&sha256_bytes(&orig_mir_wp), &sha256_bytes(&mod_mir_wp), 1),
    )
    .unwrap();
    assert_bundle_err("EMBEDDED_THEORY_BUNDLE_JSON differs");
    fs::write(&mir_wp, orig_mir_wp).unwrap();
    fs::write(&manifest_path, orig_manifest).unwrap();

    let legacy = fix.root.join(anneal_audit::bundle::LEGACY_THEORY_BUNDLE_DESTINATION);
    symlink(outside.path().join("missing.json"), &legacy).unwrap();
    assert_bundle_err("legacy checked-in bundled_theory.json must be absent");
    fs::remove_file(&legacy).unwrap();
    fs::create_dir(&legacy).unwrap();
    assert_bundle_err("legacy checked-in bundled_theory.json must be absent");
    fs::remove_dir(&legacy).unwrap();
}
