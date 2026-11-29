// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Correspondence provenance inventory and theory bundle manifest checks.

use anneal_audit::{
    bundle::{THEORY_BUNDLE_MANIFEST, TheoryBundleManifest},
    verify_bundled_resources,
};

use super::*;

/// Verifies correspondence provenance tracking, drifted embedded theory/
/// bundle sources, and fail-closed `theory/bundle-manifest.json` rejections.
pub(super) fn check_provenance_and_manifest(
    tmp_dir: &Path,
    root: &Path,
    manifest: &TheoryBundleManifest,
    expect_policy: &dyn Fn(&str),
) {
    // 8. Symlinked `PROVENANCE_SOURCES` file -> policy rejection (code 1).
    let prov = root.join("trusted/correspondence/Trusted/Correspondence.lean");
    let outside_prov = tmp_dir.join("outside-Correspondence.lean");
    fs::rename(&prov, &outside_prov).unwrap();
    symlink(&outside_prov, &prov).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&prov).unwrap();
    fs::rename(&outside_prov, &prov).unwrap();
    verify_bundled_resources(root).unwrap();

    // 9. Extra untracked `.lean` file in `correspondence/` -> policy rejection
    // (code 1) so Pass 2 certified files cannot silently drift out of the
    // provenance inventory.
    let extra_corr = root.join("correspondence/Anneal/ExtraProof.lean");
    fs::write(&extra_corr, b"prelude\n").unwrap();
    expect_policy("correspondence provenance inventory mismatch");
    fs::remove_file(&extra_corr).unwrap();
    verify_bundled_resources(root).unwrap();

    // 10. Extra untracked `.lean` file in `trusted/correspondence/` -> policy
    // rejection (code 1).
    let extra_trusted_corr = root.join("trusted/correspondence/Trusted/ExtraAdapter.lean");
    fs::write(&extra_trusted_corr, b"prelude\n").unwrap();
    expect_policy("correspondence provenance inventory mismatch");
    fs::remove_file(&extra_trusted_corr).unwrap();
    verify_bundled_resources(root).unwrap();

    // 11. Drifted theory source + manifest vs compiled-in
    // `EMBEDDED_THEORY_BUNDLE_JSON` -> policy rejection (code 1).
    let manifest_path = root.join(THEORY_BUNDLE_MANIFEST);
    let original_manifest_bytes = fs::read(&manifest_path).unwrap();
    let source = root.join("theory/Anneal/MirWp.lean");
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
    verify_bundled_resources(root).unwrap();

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

    let outside_manifest = tmp_dir.join("outside-manifest.json");
    fs::write(&outside_manifest, &original_manifest_bytes).unwrap();
    symlink(&outside_manifest, &manifest_path).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&manifest_path).unwrap();
    fs::write(&manifest_path, &original_manifest_bytes).unwrap();
    verify_bundled_resources(root).unwrap();

    // 13. Drifted canonical trusted source vs compiled-in `cargo_anneal`
    // bundle -> policy rejection (code 1). Pass 2 provenance sources are not
    // compiled into `cargo-anneal`, so editing them does not.
    let trusted_entry = root.join("trusted/lean/Trusted.lean");
    let orig_trusted_entry = fs::read(&trusted_entry).unwrap();
    let drifted_entry = format!("{}\n-- drifted\n", String::from_utf8_lossy(&orig_trusted_entry));
    fs::write(&trusted_entry, drifted_entry).unwrap();
    expect_policy("embedded cargo-anneal BUNDLE entry trusted/lean/Trusted.lean differs");
    fs::write(&trusted_entry, &orig_trusted_entry).unwrap();
    verify_bundled_resources(root).unwrap();

    let orig_prov = fs::read(&prov).unwrap();
    fs::write(&prov, format!("{}\n-- drifted\n", String::from_utf8_lossy(&orig_prov))).unwrap();
    verify_bundled_resources(root).unwrap();
    fs::write(&prov, &orig_prov).unwrap();
    verify_bundled_resources(root).unwrap();

    // 14. Missing `PROVENANCE_SOURCES` file -> policy rejection (code 1).
    fs::remove_file(&prov).unwrap();
    expect_policy(
        "missing canonical bundle source: trusted/correspondence/Trusted/Correspondence.lean",
    );
}
