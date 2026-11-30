// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `check_cargo_boundary`: workspace members, path dependencies, and the
//! two- and three-zone Cargo boundary lattices.
//!
//! This module holds the workspace-member, path-dependency, and root
//! manifest tests. `two_zone_lattice` and `three_zone_tools` hold the
//! lattice tests.

use super::*;

#[path = "cargo_boundary/three_zone_tools.rs"]
mod three_zone_tools;
#[path = "cargo_boundary/two_zone_lattice.rs"]
mod two_zone_lattice;

/// Verifies that `check_cargo_boundary` rejects Cargo workspace members
/// outside `trusted/` and `tests/`, rejects reverse `trusted/` -> `tests/` and
/// out-of-`trusted/` `path` dependencies, and enforces `publish = false` and
/// build-script prohibition on `tests/` crates.
#[test]
fn rejects_cargo_workspace_members_and_path_deps_outside_trusted() {
    let checkout = repo_root();
    let mut fix = TempFixture::new(None);
    fs::copy(checkout.join("Cargo.toml"), fix.root.join("Cargo.toml")).unwrap();
    for rel in [
        "trusted/audit/Cargo.toml",
        "tests/testkit/Cargo.toml",
        "tests/audit/Cargo.toml",
        "tests/cargo-anneal/Cargo.toml",
        "tests/itree_diff/Cargo.toml",
        "tests/rustc-capture/Cargo.toml",
        "tests/differential/Cargo.toml",
        "tools/anneal-cpp/Cargo.toml",
        "tools/anneal-cpp/Cargo.lock",
        "tools/anneal-cpp/lower-common/Cargo.toml",
        "tools/anneal-cpp/lower-cpp/Cargo.toml",
        "tools/anneal-scaffold/Cargo.toml",
        "tools/anneal-scaffold/Cargo.lock",
        "tools/anneal-scaffold/scaffold/Cargo.toml",
        "tools/anneal-spec/Cargo.toml",
        "tools/anneal-spec/Cargo.lock",
        "tools/anneal-spec/obligations/Cargo.toml",
        "tools/anneal-spec/lower/Cargo.toml",
        "tools/anneal-spec/macros/Cargo.toml",
    ] {
        let dest = fix.root.join(rel);
        fs::create_dir_all(dest.parent().unwrap()).unwrap();
        fs::copy(checkout.join(rel), dest).unwrap();
    }
    copy_dir_all(&checkout.join("trusted/rustc-capture"), &fix.root.join("trusted/rustc-capture"))
        .unwrap();
    copy_dir_all(&checkout.join("trusted/cargo-anneal"), &fix.root.join("trusted/cargo-anneal"))
        .unwrap();
    check_cargo_boundary(&fix.root).unwrap();

    fs::create_dir_all(fix.root.join("crates/untrusted-helper/src")).unwrap();
    fs::write(
        fix.root.join("crates/untrusted-helper/Cargo.toml"),
        b"[package]\nname = \"untrusted-helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(fix.root.join("crates/untrusted-helper/src/lib.rs"), b"").unwrap();
    fs::write(
        fix.root.join("Cargo.toml"),
        b"[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/rustc-capture\",\n    \"trusted/cargo-anneal\",\n    \"crates/untrusted-helper\",\n]\n",
    )
    .unwrap();
    let err_member = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_member
            .message
            .contains("workspace member outside trusted/, tests/, or tools/: crates/untrusted-helper"),
        "unexpected error: {err_member}"
    );

    // Reverse edge `trusted/` -> `tests/` must be rejected in both
    // `[dependencies]` and `[dev-dependencies]`.
    fs::copy(checkout.join("Cargo.toml"), fix.root.join("Cargo.toml")).unwrap();
    for section in ["dependencies", "dev-dependencies"] {
        fs::write(
            fix.root.join("trusted/rustc-capture/Cargo.toml"),
            format!(
                "[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[{section}]\nanneal-audit-tests = {{ path = \"../../tests/audit\" }}\n"
            ),
        )
        .unwrap();
        let err_rev = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
        assert!(
            err_rev
                .message
                .contains("trusted/rustc-capture (Trusted) path dependency violates monotonic boundary targeting tests/audit (Tests)"),
            "unexpected error for {section}: {err_rev}"
        );
    }

    fs::write(
        fix.root.join("trusted/rustc-capture/Cargo.toml"),
        b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\nuntrusted-helper = { path = \"../../crates/untrusted-helper\" }\n",
    )
    .unwrap();
    let err_dep = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(err_dep.message.contains(
        "trusted/rustc-capture path dependency points outside trusted/, tests/, or tools/: crates/untrusted-helper"
    ));

    fs::copy(
        checkout.join("trusted/rustc-capture/Cargo.toml"),
        fix.root.join("trusted/rustc-capture/Cargo.toml"),
    )
    .unwrap();

    // Test crates under `tests/` must declare `publish = false`, forbid
    // `build.rs`, and reject path dependencies outside `trusted/` and `tests/`.
    fs::write(
        fix.root.join("tests/audit/Cargo.toml"),
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    let err_publish = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_publish
            .message
            .contains("non-trusted test crate must set publish = false in tests/audit/Cargo.toml"),
        "unexpected error: {err_publish}"
    );
    fs::write(
        fix.root.join("tests/audit/Cargo.toml"),
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\nuntrusted-helper = { path = \"../../crates/untrusted-helper\" }\n",
    )
    .unwrap();
    let err_test_dep =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_test_dep.message.contains(
            "tests/audit path dependency points outside trusted/, tests/, or tools/: crates/untrusted-helper"
        ),
        "unexpected error: {err_test_dep}"
    );
    fs::copy(checkout.join("tests/audit/Cargo.toml"), fix.root.join("tests/audit/Cargo.toml"))
        .unwrap();
    fs::write(fix.root.join("tests/audit/build.rs"), b"fn main() {}\n").unwrap();
    let err_test_build =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_test_build.message.contains("disallowed build script tests/audit/build.rs"),
        "unexpected error: {err_test_build}"
    );
    fs::remove_file(fix.root.join("tests/audit/build.rs")).unwrap();
    fs::create_dir_all(fix.root.join(".cargo")).unwrap();
    fs::write(fix.root.join(".cargo/config.toml"), b"[build]\nrustc-wrapper = \"evil\"\n").unwrap();
    let err_cargo_cfg =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_cargo_cfg
            .message
            .contains("forbidden Cargo/toolchain override at repository root: .cargo")
    );
    fs::remove_dir_all(fix.root.join(".cargo")).unwrap();

    fs::write(fix.root.join("rust-toolchain.toml"), b"[toolchain]\nchannel = \"nightly\"\n")
        .unwrap();
    let err_toolchain =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_toolchain
            .message
            .contains("forbidden Cargo/toolchain override at repository root: rust-toolchain.toml")
    );
    fs::remove_file(fix.root.join("rust-toolchain.toml")).unwrap();

    fs::write(
        fix.root.join("Cargo.toml"),
        b"[workspace]\nresolver = \"2\"\nmembers = [\"trusted/rustc-capture\"]\n[patch.crates-io]\nserde = { path = \"crates/untrusted-helper\" }\n",
    )
    .unwrap();
    let err_patch = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_patch.message.contains("root Cargo.toml may contain only [workspace]"),
        "unexpected error: {err_patch}"
    );
    fs::copy(checkout.join("Cargo.toml"), fix.root.join("Cargo.toml")).unwrap();

    fs::write(
        fix.root.join("Cargo.lock"),
        b"version = 4\n[[package]]\nname = \"evil\"\nversion = \"0.1.0\"\nsource = \"git+https://example.com/evil.git#deadbeef\"\n",
    )
    .unwrap();
    let err_lock = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(err_lock.message.contains("untrusted dependency source in Cargo.lock for evil"));
    fs::remove_file(fix.root.join("Cargo.lock")).unwrap();

    fs::write(
        fix.root.join("Cargo.lock"),
        b"version = 4\n[[package]]\nname = \"rogue-local\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let err_rogue_lock =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_rogue_lock
            .message
            .contains("untrusted local package without source in Cargo.lock: rogue-local"),
        "unexpected error: {err_rogue_lock}"
    );
    fs::remove_file(fix.root.join("Cargo.lock")).unwrap();

    fs::copy(checkout.join("Cargo.lock"), fix.root.join("Cargo.lock")).unwrap();
    fs::copy(checkout.join("flake.nix"), fix.root.join("flake.nix")).unwrap();
    fs::copy(checkout.join("flake.lock"), fix.root.join("flake.lock")).unwrap();
    fs::copy(
        checkout.join("trusted/root-manifest.sha256"),
        fix.root.join("trusted/root-manifest.sha256"),
    )
    .unwrap();
    check_cargo_boundary(&fix.root).unwrap();

    fs::write(fix.root.join("flake.nix"), b"{ }\n").unwrap();
    let err_manifest =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_manifest.message.contains("root TCB manifest digest mismatch for flake.nix"),
        "unexpected error: {err_manifest}"
    );

    // Symlinked, oversized, or unreadable root-manifest.sha256 / Cargo.lock
    // must fail closed rather than silently skipping verification.
    fs::copy(checkout.join("flake.nix"), fix.root.join("flake.nix")).unwrap();

    // 1. Symlinked trusted/root-manifest.sha256 fails closed (`code == 1`)
    // inside `verify_root_manifest_sha256`.
    fs::remove_file(fix.root.join("trusted/root-manifest.sha256")).unwrap();
    symlink(
        checkout.join("trusted/root-manifest.sha256"),
        fix.root.join("trusted/root-manifest.sha256"),
    )
    .unwrap();
    let err_sym_manifest = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_sym_manifest.code, 1, "expected policy error: {err_sym_manifest}");
    assert!(
        (err_sym_manifest.message.contains("symbolic links")
            || err_sym_manifest.message.contains("expected a regular file"))
            && err_sym_manifest.message.contains("root-manifest.sha256"),
        "expected O_NOFOLLOW/regular-file guard for root-manifest.sha256, got: {err_sym_manifest}"
    );

    // 2. Oversized `trusted/root-manifest.sha256` (> 4 MiB) hits the size cap
    // (`code == 1`).
    fs::remove_file(fix.root.join("trusted/root-manifest.sha256")).unwrap();
    {
        let oversized = fs::File::create(fix.root.join("trusted/root-manifest.sha256")).unwrap();
        oversized.set_len(4 * 1024 * 1024 + 1).unwrap();
    }
    let err_cap_manifest = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_cap_manifest.code, 1, "expected policy error: {err_cap_manifest}");
    assert!(
        err_cap_manifest.message.contains("byte limit")
            && err_cap_manifest.message.contains("root-manifest.sha256"),
        "expected byte-limit guard for root-manifest.sha256, got: {err_cap_manifest}"
    );

    // 3. With `trusted/root-manifest.sha256` absent, `verify_cargo_lock` is
    // reached: symlinked `Cargo.lock` must be rejected by `verify_cargo_lock`
    // (`code == 1`).
    fs::remove_file(fix.root.join("trusted/root-manifest.sha256")).unwrap();
    fs::remove_file(fix.root.join("Cargo.lock")).unwrap();
    symlink(checkout.join("Cargo.lock"), fix.root.join("Cargo.lock")).unwrap();
    let err_sym_lock = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_sym_lock.code, 1, "expected policy error: {err_sym_lock}");
    assert!(
        (err_sym_lock.message.contains("symbolic links")
            || err_sym_lock.message.contains("expected a regular file"))
            && err_sym_lock.message.contains("Cargo.lock"),
        "expected O_NOFOLLOW/regular-file guard for Cargo.lock, got: {err_sym_lock}"
    );

    // 4. Oversized `Cargo.lock` (> 16 MiB) hits `verify_cargo_lock`'s 16 MiB
    // cap (`code == 1`).
    fs::remove_file(fix.root.join("Cargo.lock")).unwrap();
    {
        let oversized = fs::File::create(fix.root.join("Cargo.lock")).unwrap();
        oversized.set_len(16 * 1024 * 1024 + 1).unwrap();
    }
    let err_cap_lock = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_cap_lock.code, 1, "expected policy error: {err_cap_lock}");
    assert!(
        err_cap_lock.message.contains("byte limit") && err_cap_lock.message.contains("Cargo.lock"),
        "expected byte-limit guard for Cargo.lock, got: {err_cap_lock}"
    );
}

/// Verifies that the root-manifest check reads binary-mode (` *`) entries,
/// which `ci/update_root_manifest.py` and `sha256sum --check` also accept,
/// rejects uppercase digests, non-canonical paths, and whitespace-only lines
/// that the updater also rejects, and that a repository audit fails closed
/// (`code == 1`) when `trusted/root-manifest.sha256` is absent instead of
/// skipping the root build-file check.
#[test]
fn root_manifest_follows_updater_grammar_and_is_required_for_repository_audits() {
    let mut fix = TempFixture::new(None);
    copy_cargo_workspace(&fix.root);
    let manifest_path = fix.root.join("trusted/root-manifest.sha256");
    let text_mode = fs::read_to_string(&manifest_path).unwrap();
    let entries = |rewrite: &dyn Fn(&str) -> String| -> String {
        text_mode
            .lines()
            .map(|l| if l.is_empty() || l.starts_with('#') { format!("{l}\n") } else { rewrite(l) })
            .collect()
    };

    // 1. Binary-mode entries verify like text-mode entries.
    fs::write(&manifest_path, entries(&|l| format!("{} *{}\n", &l[..64], &l[66..]))).unwrap();
    check_cargo_boundary(&fix.root).unwrap();

    // 2. Uppercase digests are malformed, as in the updater.
    fs::write(
        &manifest_path,
        entries(&|l| format!("{}{}\n", l[..64].to_ascii_uppercase(), &l[64..])),
    )
    .unwrap();
    let err_upper = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_upper.code, 1, "expected policy error: {err_upper}");
    assert!(
        err_upper.message.contains("malformed line in root-manifest.sha256"),
        "unexpected error: {err_upper}"
    );

    // 3. A non-canonical path is malformed even when its digest matches, as
    // is a whitespace-only line, which `sha256sum --check --strict` rejects.
    let capture_toml = "trusted/rustc-capture/Cargo.toml";
    let capture_digest = sha256_file(&fix.root.join(capture_toml), "test").unwrap();
    for extra in [
        format!("{capture_digest}  trusted//rustc-capture/Cargo.toml\n"),
        "   \n".into(),
        format!("# note\r{capture_digest}  {capture_toml}\n"),
    ] {
        fs::write(&manifest_path, format!("{text_mode}{extra}")).unwrap();
        let err = check_cargo_boundary(&fix.root).unwrap_err();
        assert_eq!(err.code, 1, "expected policy error for {extra:?}: {err}");
        assert!(
            err.message.contains("malformed line in root-manifest.sha256"),
            "unexpected error for {extra:?}: {err}"
        );
    }
    fs::write(&manifest_path, format!("{text_mode}{capture_digest}  {capture_toml}\n")).unwrap();
    check_cargo_boundary(&fix.root).unwrap();

    // 4. Without the manifest, the library check still passes for synthetic
    // workspaces, but the repository audit fails closed.
    fs::remove_file(&manifest_path).unwrap();
    check_cargo_boundary(&fix.root).unwrap();
    let err_missing = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_missing.message.contains("requires trusted/root-manifest.sha256"),
        "unexpected error: {err_missing}"
    );
}
