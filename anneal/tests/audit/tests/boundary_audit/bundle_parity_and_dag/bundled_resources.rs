// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bundled resource parity, manifest validation, and regular-file checks.

use super::*;

#[path = "bundled_resources/provenance_and_manifest_checks.rs"]
mod provenance_and_manifest_checks;
#[path = "bundled_resources/source_and_dir_checks.rs"]
mod source_and_dir_checks;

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
            PROVENANCE_SOURCES, THEORY_BUNDLE_MANIFEST, TRUSTED_BUNDLE_SOURCES,
            load_theory_bundle_manifest, render_bundled_resources, render_bundled_theory,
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

    source_and_dir_checks::check_bundle_sources_and_legacy(
        &checkout,
        tmp.path(),
        &root,
        &canonical,
        &canonical_theory,
        &expect_policy,
    );
    provenance_and_manifest_checks::check_provenance_and_manifest(
        tmp.path(),
        &root,
        &manifest,
        &expect_policy,
    );
}

fn copy_canonical_bundle_tree(
    checkout: &Path,
    root: &Path,
) -> anneal_audit::bundle::TheoryBundleManifest {
    use anneal_audit::bundle::*;
    let (_, manifest) = load_theory_bundle_manifest(checkout).unwrap();
    let extras = [
        "trusted/cargo-anneal/build.rs",
        "trusted/cargo-anneal/src/trusted_bundle.rs",
        "trusted/cargo-anneal/src/theory_bundle.rs",
    ];
    for rel in TRUSTED_BUNDLE_SOURCES
        .iter()
        .chain(PROVENANCE_SOURCES.iter())
        .copied()
        .chain(std::iter::once(THEORY_BUNDLE_MANIFEST))
        .chain(manifest.modules.iter().map(|e| e.path.as_str()))
        .chain(extras)
    {
        let dst = root.join(rel);
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        fs::copy(checkout.join(rel), dst).unwrap();
    }
    manifest
}

#[test]
fn verify_bundled_resources_rejects_io_dangling_symlinks_and_provenance_tampers() {
    use anneal_audit::{bundle::*, verify_bundled_resources};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    copy_canonical_bundle_tree(&repo_root(), &root);
    verify_bundled_resources(&root).unwrap();

    // Traversal `..` in `validate_bundle_source` fails policy.
    let e_rel = validate_bundle_source(&root, "trusted/lean/../lean/Trusted.lean").unwrap_err();
    assert!(matches!(e_rel, BundleError::Policy(ref m) if m.contains("invalid relative")));

    // Symlinked parent dirs on cargo-anneal mirror and `trusted/lean` fail.
    for rel_dir in ["trusted/cargo-anneal/src", "trusted/lean"] {
        let dir_p = root.join(rel_dir);
        let outside = tmp.path().join("outside-dir");
        copy_dir_all(&dir_p, &outside).unwrap();
        fs::remove_dir_all(&dir_p).unwrap();
        symlink(&outside, &dir_p).unwrap();
        let e = verify_bundled_resources(&root).unwrap_err();
        assert_eq!((e.code, e.phase.as_str()), (1, "bundle-manifest"), "{rel_dir}: {e}");
        assert!(e.message.contains("must be a regular directory"), "{rel_dir}: {e}");
        fs::remove_file(&dir_p).unwrap();
        copy_dir_all(&outside, &dir_p).unwrap();
        fs::remove_dir_all(&outside).unwrap();
    }

    // Dangling symlinks at legacy/packaged paths still fail closed.
    for (p, needle) in [
        (root.join(LEGACY_BUNDLE_DESTINATION), "legacy checked-in bundled_resources.rs"),
        (root.join(LEGACY_THEORY_BUNDLE_DESTINATION), "legacy checked-in bundled_theory.json"),
        (root.join("trusted/cargo-anneal/packaged"), "transient packaged/ staging"),
    ] {
        symlink(tmp.path().join("dangling-target"), &p).unwrap();
        let e = verify_bundled_resources(&root).unwrap_err();
        assert_eq!((e.code, e.phase.as_str()), (1, "bundle-manifest"), "{needle}: {e}");
        assert!(e.message.contains(needle), "{needle}: {e}");
        fs::remove_file(&p).unwrap();
    }

    // Non-UTF-8 bundle sources surface `BundleError::Io` -> operational exit 2.
    for rel in ["trusted/lean/Trusted.lean", "theory/Anneal/MirWp.lean"] {
        let p = root.join(rel);
        let orig = fs::read(&p).unwrap();
        fs::write(&p, b"\xff\xfe\xfd").unwrap();
        if rel.starts_with("trusted/") {
            assert!(matches!(render_bundled_resources(&root), Err(BundleError::Io(_))));
        } else {
            assert!(matches!(render_bundled_theory(&root), Err(BundleError::Io(_))));
        }
        let e = verify_bundled_resources(&root).unwrap_err();
        assert_eq!((e.code, e.phase.as_str()), (2, "bundle-manifest"), "{rel}: {e}");
        fs::write(&p, orig).unwrap();
    }

    // Symlink inside `correspondence/` and tampered `UPSTREAM_PIN.json` fail.
    let link_corr = root.join("correspondence/Anneal/Link.lean");
    symlink(root.join("correspondence/Anneal/MirCorrespondenceProof.lean"), &link_corr).unwrap();
    let e_link = verify_bundled_resources(&root).unwrap_err();
    assert!(e_link.code == 1 && e_link.message.contains("symlink forbidden under"), "{e_link}");
    fs::remove_file(&link_corr).unwrap();

    let pin_p = root.join(UPSTREAM_PIN_PATH);
    let orig_pin = fs::read(&pin_p).unwrap();
    let mut pin_v: serde_json::Value = serde_json::from_slice(&orig_pin).unwrap();
    let orig_repo = pin_v["repository"].clone();
    pin_v["repository"] = json!("");
    fs::write(&pin_p, serde_json::to_vec(&pin_v).unwrap()).unwrap();
    let e_repo = verify_bundled_resources(&root).unwrap_err();
    assert!(e_repo.code == 1 && e_repo.message.contains("empty provenance metadata"), "{e_repo}");

    pin_v["repository"] = orig_repo;
    pin_v["patched_files"][0]["upstream_sha256"] = json!("not-hex");
    fs::write(&pin_p, serde_json::to_vec(&pin_v).unwrap()).unwrap();
    let e_sha = verify_bundled_resources(&root).unwrap_err();
    assert!(e_sha.code == 1 && e_sha.message.contains("invalid patched_files"), "{e_sha}");
}

#[test]
fn render_and_parse_bundled_theory_enforce_determinism_schema_and_digests() {
    use anneal_audit::bundle::*;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    let manifest = copy_canonical_bundle_tree(&repo_root(), &root);

    assert_eq!(render_bundled_resources(&root).unwrap(), render_bundled_resources(&root).unwrap());
    let th_json = render_bundled_theory(&root).unwrap();
    assert_eq!(th_json, render_bundled_theory(&root).unwrap());
    let parsed = parse_bundled_theory(&th_json).unwrap();
    let (m_sha, m_loaded) = load_theory_bundle_manifest(&root).unwrap();
    assert_eq!(
        (parsed.schema_version, parsed.manifest_sha256, parsed.modules.len()),
        (1, m_sha, m_loaded.modules.len())
    );

    // Additional `load_theory_bundle_manifest` rejections.
    let man_p = root.join(THEORY_BUNDLE_MANIFEST);
    let mk = |f: &dyn Fn(&mut anneal_audit::bundle::TheoryBundleManifest)| {
        let mut m = manifest.clone();
        f(&mut m);
        m
    };
    for (bad, needle) in [
        (mk(&|m| m.modules.clear()), "at least one theory module"),
        (mk(&|m| m.modules[0].path = "theory/Anneal/MirWp.txt".into()), "must end in .lean"),
        (
            mk(&|m| m.modules[0].path = "theory/Anneal/bad-mod.lean".into()),
            "must name a module under theory/Anneal/",
        ),
        (mk(&|m| m.modules[0].sha256 = "A".repeat(64)), "invalid lowercase SHA-256"),
    ] {
        fs::write(&man_p, serde_json::to_vec(&bad).unwrap()).unwrap();
        let Err(BundleError::Policy(msg)) = load_theory_bundle_manifest(&root) else {
            panic!("{needle}");
        };
        assert!(msg.contains(needle), "{needle}: {msg}");
    }

    // `parse_bundled_theory` schema, digest, ordering, and tamper rejections.
    assert!(parse_bundled_theory("{bad").is_err());
    let chk_th = |v: &serde_json::Value, nd: &str| {
        assert!(parse_bundled_theory(&v.to_string()).unwrap_err().to_string().contains(nd), "{nd}");
    };
    let mut v: serde_json::Value = serde_json::from_str(&th_json).unwrap();
    v["schema_version"] = json!(2);
    chk_th(&v, "schema_version");
    v["schema_version"] = json!(1);
    v["manifest_sha256"] = json!("G".repeat(64));
    chk_th(&v, "manifest_sha256");
    v["manifest_sha256"] = json!(parsed.modules[0].sha256);

    let mut v_unsort = v.clone();
    v_unsort["modules"].as_array_mut().unwrap().swap(0, 1);
    chk_th(&v_unsort, "unsorted");

    let mut v_hex = v.clone();
    v_hex["modules"][0]["sha256"] = json!("Z".repeat(64));
    chk_th(&v_hex, "lowercase SHA-256");

    v["modules"][0]["content"] = json!("-- tampered content\n");
    chk_th(&v, "SHA-256 mismatch");
}
