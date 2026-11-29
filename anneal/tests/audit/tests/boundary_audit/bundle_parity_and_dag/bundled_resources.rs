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
