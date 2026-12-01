// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Legacy destination, transient staging directory, and core bundle source
//! checks.

use anneal_audit::{
    bundle::{
        LEGACY_BUNDLE_DESTINATION, LEGACY_THEORY_BUNDLE_DESTINATION, PACKAGED_BUNDLE_DESTINATION,
    },
    verify_bundled_resources,
};

use super::*;

/// Verifies legacy bundle absence, core bundle source regular-file checks,
/// transient `packaged/` rejection, and `theory/` file/directory checks.
pub(super) fn check_bundle_sources_and_legacy(
    checkout: &Path,
    tmp_dir: &Path,
    root: &Path,
    canonical: &str,
    canonical_theory: &str,
    expect_policy: &dyn Fn(&str),
) {
    // 1. Reintroduced legacy `src/bundled_resources.rs` or
    // `src/bundled_theory.json` -> policy error.
    let legacy_dest = root.join(LEGACY_BUNDLE_DESTINATION);
    fs::write(&legacy_dest, canonical.as_bytes()).unwrap();
    expect_policy("legacy checked-in bundled_resources.rs must be absent");
    fs::remove_file(&legacy_dest).unwrap();
    let legacy_theory_dest = root.join(LEGACY_THEORY_BUNDLE_DESTINATION);
    fs::write(&legacy_theory_dest, canonical_theory.as_bytes()).unwrap();
    expect_policy("legacy checked-in bundled_theory.json must be absent");
    fs::remove_file(&legacy_theory_dest).unwrap();
    verify_bundled_resources(root).unwrap();

    // 2. Missing or symlinked `trusted/cargo-anneal/build.rs` -> policy error.
    let build_rs = root.join("trusted/cargo-anneal/build.rs");
    let outside_build_rs = tmp_dir.join("outside-build.rs");
    fs::rename(&build_rs, &outside_build_rs).unwrap();
    expect_policy("missing canonical bundle source: trusted/cargo-anneal/build.rs");
    symlink(&outside_build_rs, &build_rs).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&build_rs).unwrap();
    fs::rename(&outside_build_rs, &build_rs).unwrap();
    verify_bundled_resources(root).unwrap();

    // 3. Missing or symlinked `src/trusted_bundle.rs` or `src/theory_bundle.rs`
    // -> policy error.
    let trusted_bundle_rs = root.join("trusted/cargo-anneal/src/trusted_bundle.rs");
    let outside_tb_rs = tmp_dir.join("outside-trusted_bundle.rs");
    fs::rename(&trusted_bundle_rs, &outside_tb_rs).unwrap();
    expect_policy("missing canonical bundle source: trusted/cargo-anneal/src/trusted_bundle.rs");
    symlink(&outside_tb_rs, &trusted_bundle_rs).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&trusted_bundle_rs).unwrap();
    fs::rename(&outside_tb_rs, &trusted_bundle_rs).unwrap();
    let theory_bundle_rs = root.join("trusted/cargo-anneal/src/theory_bundle.rs");
    let outside_thb_rs = tmp_dir.join("outside-theory_bundle.rs");
    fs::rename(&theory_bundle_rs, &outside_thb_rs).unwrap();
    expect_policy("missing canonical bundle source: trusted/cargo-anneal/src/theory_bundle.rs");
    symlink(&outside_thb_rs, &theory_bundle_rs).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&theory_bundle_rs).unwrap();
    fs::rename(&outside_thb_rs, &theory_bundle_rs).unwrap();
    verify_bundled_resources(root).unwrap();

    // 4. Checked-in transient `packaged/` staging dir -> policy error.
    let pkg_dest = root.join(PACKAGED_BUNDLE_DESTINATION);
    let pkg_dir = pkg_dest.parent().unwrap().to_path_buf();
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::write(&pkg_dest, canonical.as_bytes()).unwrap();
    expect_policy("transient packaged/ staging directory must not be checked in");
    fs::remove_dir_all(&pkg_dir).unwrap();
    let outside_pkg_dir = tmp_dir.join("outside-packaged");
    fs::create_dir_all(&outside_pkg_dir).unwrap();
    fs::write(outside_pkg_dir.join("bundled_resources.rs"), canonical.as_bytes()).unwrap();
    symlink(&outside_pkg_dir, &pkg_dir).unwrap();
    expect_policy("transient packaged/ staging directory must not be checked in");
    fs::remove_file(&pkg_dir).unwrap();
    verify_bundled_resources(root).unwrap();

    // 5. Symlinked theory source file -> policy rejection (code 1).
    let source = root.join("theory/Anneal/MirWp.lean");
    let outside_source = tmp_dir.join("outside-MirWp.lean");
    fs::rename(&source, &outside_source).unwrap();
    symlink(&outside_source, &source).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&source).unwrap();
    fs::rename(&outside_source, &source).unwrap();
    verify_bundled_resources(root).unwrap();

    // 6. Symlinked parent directory of a theory source file -> policy
    // rejection (code 1).
    let source_dir = root.join("theory/Anneal");
    let outside_source_dir = tmp_dir.join("outside-Anneal");
    fs::rename(&source_dir, &outside_source_dir).unwrap();
    symlink(&outside_source_dir, &source_dir).unwrap();
    expect_policy("bundle source parent must be a regular directory");
    fs::remove_file(&source_dir).unwrap();
    fs::rename(&outside_source_dir, &source_dir).unwrap();
    verify_bundled_resources(root).unwrap();

    // 7. Missing theory source file -> policy rejection (code 1).
    fs::remove_file(&source).unwrap();
    expect_policy("missing canonical bundle source: theory/Anneal/MirWp.lean");
    fs::copy(checkout.join("theory/Anneal/MirWp.lean"), &source).unwrap();
    verify_bundled_resources(root).unwrap();
}

// Verifies directory-in-place-of-file sources, regular-file or missing
// parent directories, legacy-directory / packaged-file anomalies, and
// 1-byte content drift in embedded Rust and theory bundle sources.
#[test]
fn rejects_directory_sources_file_parents_and_bundled_content_drift() {
    use anneal_audit::bundle::{
        THEORY_BUNDLE_MANIFEST, render_bundled_resources, render_bundled_theory,
    };

    let checkout = repo_root();
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    let manifest = super::copy_canonical_bundle_tree(&checkout, &root);
    assert_eq!(render_bundled_resources(&root).unwrap(), render_bundled_resources(&root).unwrap());
    assert_eq!(render_bundled_theory(&root).unwrap(), render_bundled_theory(&root).unwrap());
    verify_bundled_resources(&root).unwrap();

    let expect_policy = |needle: &str| {
        let err = verify_bundled_resources(&root).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "bundle-manifest"), "{err}");
        assert!(err.message.contains(needle), "expected {needle:?}: {err}");
    };

    // 1. Canonical bundle source replaced by a directory -> policy exit 1.
    for (idx, rel) in [
        "trusted/cargo-anneal/build.rs",
        "trusted/cargo-anneal/src/trusted_bundle.rs",
        "trusted/cargo-anneal/src/theory_bundle.rs",
        "theory/Anneal/MirWp.lean",
    ]
    .into_iter()
    .enumerate()
    {
        let target = root.join(rel);
        let saved = tmp.path().join(format!("saved-file-{idx}"));
        fs::rename(&target, &saved).unwrap();
        fs::create_dir(&target).unwrap();
        expect_policy("bundle source must be a regular file");
        fs::remove_dir(&target).unwrap();
        fs::rename(&saved, &target).unwrap();
        verify_bundled_resources(&root).unwrap();
    }

    // 2. Parent directories replaced by regular files or removed -> exit 1.
    for (idx, rel) in ["trusted/cargo-anneal", "trusted/cargo-anneal/src", "theory/Anneal"]
        .into_iter()
        .enumerate()
    {
        let dir_path = root.join(rel);
        let saved = tmp.path().join(format!("saved-dir-{idx}"));
        fs::rename(&dir_path, &saved).unwrap();
        expect_policy("bundle source parent must be a regular directory");
        fs::write(&dir_path, b"not-a-dir").unwrap();
        expect_policy("bundle source parent must be a regular directory");
        fs::remove_file(&dir_path).unwrap();
        fs::rename(&saved, &dir_path).unwrap();
        verify_bundled_resources(&root).unwrap();
    }

    // 3. Directories at legacy destinations and file at `packaged` -> exit 1.
    for (rel, needle) in [
        (LEGACY_BUNDLE_DESTINATION, "legacy checked-in bundled_resources.rs must be absent"),
        (LEGACY_THEORY_BUNDLE_DESTINATION, "legacy checked-in bundled_theory.json must be absent"),
    ] {
        let p = root.join(rel);
        fs::create_dir_all(&p).unwrap();
        expect_policy(needle);
        fs::remove_dir(&p).unwrap();
    }
    let packaged = root.join("trusted/cargo-anneal/packaged");
    fs::write(&packaged, b"not-allowed").unwrap();
    expect_policy("transient packaged/ staging directory must not be checked in");
    fs::remove_file(&packaged).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 4. 1-byte drift on `Trusted.lean` and `MirWp.lean` -> policy exit 1.
    let trusted_lean = root.join("trusted/lean/Trusted.lean");
    let mut trusted_bytes = fs::read(&trusted_lean).unwrap();
    let orig_trusted = trusted_bytes.clone();
    trusted_bytes.push(b'\n');
    fs::write(&trusted_lean, &trusted_bytes).unwrap();
    expect_policy("embedded cargo-anneal BUNDLE entry trusted/lean/Trusted.lean differs");
    fs::write(&trusted_lean, &orig_trusted).unwrap();

    let mir_wp = root.join("theory/Anneal/MirWp.lean");
    let manifest_p = root.join(THEORY_BUNDLE_MANIFEST);
    let orig_mir_wp = fs::read(&mir_wp).unwrap();
    let orig_manifest = fs::read(&manifest_p).unwrap();
    let mut drifted_wp = orig_mir_wp.clone();
    drifted_wp.push(b'\n');
    fs::write(&mir_wp, &drifted_wp).unwrap();
    let mut drifted_manifest = manifest;
    drifted_manifest
        .modules
        .iter_mut()
        .find(|m| m.path == "theory/Anneal/MirWp.lean")
        .unwrap()
        .sha256 = sha256_bytes(&drifted_wp);
    fs::write(&manifest_p, serde_json::to_vec(&drifted_manifest).unwrap()).unwrap();
    expect_policy("embedded cargo-anneal EMBEDDED_THEORY_BUNDLE_JSON differs");
    fs::write(&mir_wp, &orig_mir_wp).unwrap();
    fs::write(&manifest_p, &orig_manifest).unwrap();
    verify_bundled_resources(&root).unwrap();
}
