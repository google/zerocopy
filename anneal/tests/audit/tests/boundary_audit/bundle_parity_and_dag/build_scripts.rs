// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cargo build-script boundary checks for `trusted/cargo-anneal` and
//! sibling crates.

use super::*;

/// `anneal-audit` rejects a checkout from which `trusted/cargo-anneal/build.rs`
/// was deleted, and `check_cargo_boundary` still rejects `package.build` in
/// `trusted/cargo-anneal` and `build.rs` in all other workspace members.
#[test]
fn rejects_deleted_build_generator_and_disallowed_build_scripts() {
    use anneal_audit::check_cargo_boundary;

    let checkout = repo_root();
    let fix = TempFixture::new(None);
    copy_cargo_workspace(&fix.root);
    copy_dir_all(&checkout.join("vendor/lean-miri"), &fix.root.join("vendor/lean-miri")).unwrap();

    // Deleting `trusted/cargo-anneal/build.rs` fails `Checker::run`.
    let build_rs_path = fix.root.join("trusted/cargo-anneal/build.rs");
    let outside_dir = tempfile::tempdir().unwrap();
    let outside_build_rs = outside_dir.path().join("build.rs");
    fs::copy(&build_rs_path, &outside_build_rs).unwrap();
    fs::remove_file(&build_rs_path).unwrap();
    let mut checker = fix.checker();
    let err = checker.run().unwrap_err();
    assert_eq!(err.code, 1, "unexpected code: {err}");
    assert_eq!(err.phase, "cargo-boundary", "unexpected phase: {err}");
    assert!(
        err.message.contains("missing required build script trusted/cargo-anneal/build.rs"),
        "unexpected error: {err}"
    );
    assert!(!checker.execution_began());

    // Symlinked or directory `trusted/cargo-anneal/build.rs` also fails with
    // policy code 1 in `check_cargo_boundary`.
    symlink(&outside_build_rs, &build_rs_path).unwrap();
    let err_symlink = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_symlink.code, 1, "{err_symlink}");
    assert!(
        err_symlink.message.contains("build script must be a regular file"),
        "{err_symlink}"
    );
    fs::remove_file(&build_rs_path).unwrap();

    fs::create_dir(&build_rs_path).unwrap();
    let err_dir = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_dir.code, 1, "{err_dir}");
    assert!(
        err_dir.message.contains("build script must be a regular file"),
        "{err_dir}"
    );
    fs::remove_dir(&build_rs_path).unwrap();

    // Restore `build.rs`, then confirm `package.build` in `cargo-anneal` and
    // `build.rs` in `trusted/audit` are still rejected.
    fs::copy(&outside_build_rs, &build_rs_path).unwrap();
    check_cargo_boundary(&fix.root).unwrap();

    let cargo_anneal_toml = fix.root.join("trusted/cargo-anneal/Cargo.toml");
    let orig_toml = fs::read_to_string(&cargo_anneal_toml).unwrap();
    fs::write(
        &cargo_anneal_toml,
        orig_toml.replace("edition = \"2024\"\n", "edition = \"2024\"\nbuild = \"build.rs\"\n"),
    )
    .unwrap();
    let err_pkg_build = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_pkg_build.code, 1);
    assert!(err_pkg_build.message.contains("disallowed package.build"), "{err_pkg_build}");
    fs::write(&cargo_anneal_toml, orig_toml).unwrap();

    fs::write(fix.root.join("trusted/audit/build.rs"), b"fn main() {}\n").unwrap();
    let err_audit_build = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_audit_build.code, 1);
    assert!(
        err_audit_build.message.contains("disallowed build script trusted/audit/build.rs"),
        "{err_audit_build}"
    );
    fs::remove_file(fix.root.join("trusted/audit/build.rs")).unwrap();
}
