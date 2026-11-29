// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bundled resource parity, manifest validation, and regular-file checks.

use super::*;

/// `verify_bundled_resources` accepts the real repository checkout and rejects
/// reintroduced legacy `bundled_resources.rs` or `bundled_theory.json`, any
/// checked-in `packaged/` staging directory, missing/symlinked `build.rs`,
/// `trusted_bundle.rs`, or `theory_bundle.rs`, drifted or symlinked
/// `theory/bundle-manifest.json` / `theory/` files, missing or symlinked
/// `TRUSTED_BUNDLE_SOURCES`, `THEORY_BUNDLE_MANIFEST`, and `PROVENANCE_SOURCES`
/// files and parent directories, invalid, tampered, duplicate, unsorted, or
/// out-of-tree theory manifest entries, and untracked `.lean` files under
/// `correspondence/` or `trusted/correspondence/` with policy exit code `1`.
/// Each symlink fixture points at byte-identical content, so only the
/// regular-file checks can reject it.
#[test]
fn enforces_bundled_resources_parity_and_regular_files() {
    use anneal_audit::{
        bundle::{
            LEGACY_BUNDLE_DESTINATION, LEGACY_THEORY_BUNDLE_DESTINATION,
            PACKAGED_BUNDLE_DESTINATION, PROVENANCE_SOURCES, THEORY_BUNDLE_MANIFEST,
            TRUSTED_BUNDLE_SOURCES, TheoryBundleManifest, load_theory_bundle_manifest,
            render_bundled_resources, render_bundled_theory,
        },
        verify_bundled_resources,
    };

    let checkout = repo_root();
    verify_bundled_resources(&checkout).unwrap();

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    let (_, manifest) = load_theory_bundle_manifest(&checkout).unwrap();
    for rel in TRUSTED_BUNDLE_SOURCES
        .iter()
        .copied()
        .chain(PROVENANCE_SOURCES.iter().copied())
        .chain(std::iter::once(THEORY_BUNDLE_MANIFEST))
        .chain(manifest.modules.iter().map(|entry| entry.path.as_str()))
        .chain([
            "trusted/cargo-anneal/build.rs",
            "trusted/cargo-anneal/src/trusted_bundle.rs",
            "trusted/cargo-anneal/src/theory_bundle.rs",
        ])
    {
        let dst = root.join(rel);
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        fs::copy(checkout.join(rel), dst).unwrap();
    }
    let canonical = render_bundled_resources(&root).unwrap();
    let canonical_theory = render_bundled_theory(&root).unwrap();
    verify_bundled_resources(&root).unwrap();

    let expect_policy = |needle: &str| {
        let err = verify_bundled_resources(&root).unwrap_err();
        assert_eq!(err.code, 1, "{err}");
        assert_eq!(err.phase, "bundle-manifest", "{err}");
        assert!(err.message.contains(needle), "expected {needle:?}: {err}");
    };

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
    verify_bundled_resources(&root).unwrap();

    // 2. Missing or symlinked `trusted/cargo-anneal/build.rs` -> policy error.
    let build_rs = root.join("trusted/cargo-anneal/build.rs");
    let outside_build_rs = tmp.path().join("outside-build.rs");
    fs::rename(&build_rs, &outside_build_rs).unwrap();
    expect_policy("missing canonical bundle source: trusted/cargo-anneal/build.rs");
    symlink(&outside_build_rs, &build_rs).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&build_rs).unwrap();
    fs::rename(&outside_build_rs, &build_rs).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 3. Missing or symlinked `src/trusted_bundle.rs` or `src/theory_bundle.rs`
    // -> policy error.
    let trusted_bundle_rs = root.join("trusted/cargo-anneal/src/trusted_bundle.rs");
    let outside_tb_rs = tmp.path().join("outside-trusted_bundle.rs");
    fs::rename(&trusted_bundle_rs, &outside_tb_rs).unwrap();
    expect_policy("missing canonical bundle source: trusted/cargo-anneal/src/trusted_bundle.rs");
    symlink(&outside_tb_rs, &trusted_bundle_rs).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&trusted_bundle_rs).unwrap();
    fs::rename(&outside_tb_rs, &trusted_bundle_rs).unwrap();
    let theory_bundle_rs = root.join("trusted/cargo-anneal/src/theory_bundle.rs");
    let outside_thb_rs = tmp.path().join("outside-theory_bundle.rs");
    fs::rename(&theory_bundle_rs, &outside_thb_rs).unwrap();
    expect_policy("missing canonical bundle source: trusted/cargo-anneal/src/theory_bundle.rs");
    symlink(&outside_thb_rs, &theory_bundle_rs).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&theory_bundle_rs).unwrap();
    fs::rename(&outside_thb_rs, &theory_bundle_rs).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 4. Checked-in transient `packaged/` staging dir -> policy error.
    let pkg_dest = root.join(PACKAGED_BUNDLE_DESTINATION);
    let pkg_dir = pkg_dest.parent().unwrap().to_path_buf();
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::write(&pkg_dest, canonical.as_bytes()).unwrap();
    expect_policy("transient packaged/ staging directory must not be checked in");
    fs::remove_dir_all(&pkg_dir).unwrap();
    let outside_pkg_dir = tmp.path().join("outside-packaged");
    fs::create_dir_all(&outside_pkg_dir).unwrap();
    fs::write(outside_pkg_dir.join("bundled_resources.rs"), canonical.as_bytes()).unwrap();
    symlink(&outside_pkg_dir, &pkg_dir).unwrap();
    expect_policy("transient packaged/ staging directory must not be checked in");
    fs::remove_file(&pkg_dir).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 5. Symlinked theory source file -> policy rejection (code 1).
    let source = root.join("theory/Anneal/MirWp.lean");
    let outside_source = tmp.path().join("outside-MirWp.lean");
    fs::rename(&source, &outside_source).unwrap();
    symlink(&outside_source, &source).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&source).unwrap();
    fs::rename(&outside_source, &source).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 6. Symlinked parent directory of a theory source file -> policy
    // rejection (code 1).
    let source_dir = root.join("theory/Anneal");
    let outside_source_dir = tmp.path().join("outside-Anneal");
    fs::rename(&source_dir, &outside_source_dir).unwrap();
    symlink(&outside_source_dir, &source_dir).unwrap();
    expect_policy("bundle source parent must be a regular directory");
    fs::remove_file(&source_dir).unwrap();
    fs::rename(&outside_source_dir, &source_dir).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 7. Missing theory source file -> policy rejection (code 1).
    fs::remove_file(&source).unwrap();
    expect_policy("missing canonical bundle source: theory/Anneal/MirWp.lean");
    fs::copy(checkout.join("theory/Anneal/MirWp.lean"), &source).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 8. Symlinked `PROVENANCE_SOURCES` file -> policy rejection (code 1).
    let prov = root.join("trusted/correspondence/Trusted/Correspondence.lean");
    let outside_prov = tmp.path().join("outside-Correspondence.lean");
    fs::rename(&prov, &outside_prov).unwrap();
    symlink(&outside_prov, &prov).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&prov).unwrap();
    fs::rename(&outside_prov, &prov).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 9. Extra untracked `.lean` file in `correspondence/` -> policy rejection
    // (code 1) so Pass 2 certified files cannot silently drift out of the
    // provenance inventory.
    let extra_corr = root.join("correspondence/Anneal/ExtraProof.lean");
    fs::write(&extra_corr, b"prelude\n").unwrap();
    expect_policy("correspondence provenance inventory mismatch");
    fs::remove_file(&extra_corr).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 10. Extra untracked `.lean` file in `trusted/correspondence/` -> policy
    // rejection (code 1).
    let extra_trusted_corr = root.join("trusted/correspondence/Trusted/ExtraAdapter.lean");
    fs::write(&extra_trusted_corr, b"prelude\n").unwrap();
    expect_policy("correspondence provenance inventory mismatch");
    fs::remove_file(&extra_trusted_corr).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 11. Drifted theory source + manifest vs compiled-in
    // `EMBEDDED_THEORY_BUNDLE_JSON` -> policy rejection (code 1).
    let manifest_path = root.join(THEORY_BUNDLE_MANIFEST);
    let original_manifest_bytes = fs::read(&manifest_path).unwrap();
    let orig_mir_wp = fs::read(&source).unwrap();
    let drifted_mir_wp = format!("{}\n-- drifted\n", String::from_utf8_lossy(&orig_mir_wp));
    fs::write(&source, drifted_mir_wp.as_bytes()).unwrap();
    let mut drifted_manifest = manifest.clone();
    drifted_manifest
        .modules
        .iter_mut()
        .find(|m| m.path == "theory/Anneal/MirWp.lean")
        .unwrap()
        .sha256 = sha256_bytes(drifted_mir_wp.as_bytes());
    fs::write(
        &manifest_path,
        format!("{}\n", serde_json::to_string_pretty(&drifted_manifest).unwrap()),
    )
    .unwrap();
    expect_policy("embedded cargo-anneal EMBEDDED_THEORY_BUNDLE_JSON differs");
    fs::write(&source, &orig_mir_wp).unwrap();
    fs::write(&manifest_path, &original_manifest_bytes).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 12. Theory manifest fail-closed rejections: tampered hash, duplicate
    // entry, unsorted entry, out-of-tree / path-traversal / umbrella paths,
    // missing required `MirWp.lean`, unknown JSON field, wrong schema, symlink,
    // and missing manifest.
    let write_manifest = |m: &TheoryBundleManifest| {
        fs::write(&manifest_path, format!("{}\n", serde_json::to_string_pretty(m).unwrap()))
            .unwrap();
    };

    let mut bad_hash = manifest.clone();
    bad_hash.modules[0].sha256 = "0".repeat(64);
    write_manifest(&bad_hash);
    expect_policy("theory bundle manifest SHA-256 mismatch");

    let mut dup = manifest.clone();
    let first = dup.modules[0].clone();
    dup.modules.push(first);
    write_manifest(&dup);
    expect_policy("duplicate theory bundle path");

    let mut unsorted = manifest.clone();
    unsorted.modules.swap(0, 1);
    write_manifest(&unsorted);
    expect_policy("unsorted theory bundle entry");

    let mut out_of_tree = manifest.clone();
    out_of_tree.modules[0].path = "trusted/lean/Trusted.lean".to_owned();
    write_manifest(&out_of_tree);
    expect_policy("must reside under theory/Anneal/");

    let mut traversal = manifest.clone();
    traversal.modules[0].path = "theory/Anneal/../Trusted.lean".to_owned();
    write_manifest(&traversal);
    expect_policy("invalid relative theory bundle path");

    let mut umbrella = manifest.clone();
    umbrella.modules[0].path = "theory/Anneal.lean".to_owned();
    write_manifest(&umbrella);
    expect_policy("must name a module under theory/Anneal/");

    let mut missing_mir_wp = manifest.clone();
    missing_mir_wp.modules.retain(|entry| entry.path != "theory/Anneal/MirWp.lean");
    write_manifest(&missing_mir_wp);
    expect_policy("missing required theory module: theory/Anneal/MirWp.lean");

    let mut wrong_schema = manifest.clone();
    wrong_schema.schema_version = 2;
    write_manifest(&wrong_schema);
    expect_policy("unsupported schema_version 2");

    fs::write(&manifest_path, b"{\"schema_version\": 1, \"modules\": [], \"extra\": true}\n")
        .unwrap();
    expect_policy("malformed theory/bundle-manifest.json");

    fs::remove_file(&manifest_path).unwrap();
    expect_policy("missing canonical bundle source: theory/bundle-manifest.json");

    let outside_manifest = tmp.path().join("outside-manifest.json");
    fs::write(&outside_manifest, &original_manifest_bytes).unwrap();
    symlink(&outside_manifest, &manifest_path).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&manifest_path).unwrap();
    fs::write(&manifest_path, &original_manifest_bytes).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 13. Drifted canonical trusted source vs compiled-in `cargo_anneal`
    // bundle -> policy rejection (code 1). Pass 2 provenance sources are not
    // compiled into `cargo-anneal`, so editing them does not.
    let trusted_entry = root.join("trusted/lean/Trusted.lean");
    let orig_trusted_entry = fs::read(&trusted_entry).unwrap();
    let drifted_entry = format!("{}\n-- drifted\n", String::from_utf8_lossy(&orig_trusted_entry));
    fs::write(&trusted_entry, drifted_entry).unwrap();
    expect_policy("embedded cargo-anneal BUNDLE entry trusted/lean/Trusted.lean differs");
    fs::write(&trusted_entry, &orig_trusted_entry).unwrap();
    verify_bundled_resources(&root).unwrap();

    let orig_prov = fs::read(&prov).unwrap();
    fs::write(&prov, format!("{}\n-- drifted\n", String::from_utf8_lossy(&orig_prov))).unwrap();
    verify_bundled_resources(&root).unwrap();
    fs::write(&prov, &orig_prov).unwrap();
    verify_bundled_resources(&root).unwrap();

    // 14. Missing `PROVENANCE_SOURCES` file -> policy rejection (code 1).
    fs::remove_file(&prov).unwrap();
    expect_policy(
        "missing canonical bundle source: trusted/correspondence/Trusted/Correspondence.lean",
    );
}
