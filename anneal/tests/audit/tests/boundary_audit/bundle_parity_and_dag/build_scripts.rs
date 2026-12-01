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

fn assert_cargo_boundary_err(fix: &TempFixture, pat: &str) {
    let mut checker = fix.checker();
    let err = checker.run().unwrap_err();
    assert_eq!(err.code, 1, "unexpected code: {err}");
    assert_eq!(err.phase, "cargo-boundary", "unexpected phase: {err}");
    assert!(err.message.contains(pat), "expected {pat:?} in {err}");
    assert!(!checker.execution_began());
}

#[test]
fn rejects_root_and_member_manifest_containment_and_layout_violations() {
    use anneal_audit::check_cargo_boundary;

    let checkout = repo_root();
    let fix = TempFixture::new(None);
    copy_cargo_workspace(&fix.root);
    copy_dir_all(&checkout.join("vendor/lean-miri"), &fix.root.join("vendor/lean-miri")).unwrap();

    let outside = tempfile::tempdir().unwrap();
    let outside_toml = outside.path().join("Cargo.toml");
    for rel in ["Cargo.toml", "trusted/rustc-capture/Cargo.toml", "trusted/audit/Cargo.toml"] {
        let path = fix.root.join(rel);
        fs::copy(&path, &outside_toml).unwrap();
        fs::remove_file(&path).unwrap();
        symlink(&outside_toml, &path).unwrap();
        assert_cargo_boundary_err(&fix, "expected a regular file");
        fs::remove_file(&path).unwrap();
        fs::copy(&outside_toml, &path).unwrap();
    }

    let audit_toml = fix.root.join("trusted/audit/Cargo.toml");
    let orig_audit = fs::read_to_string(&audit_toml).unwrap();
    fs::remove_file(&audit_toml).unwrap();
    let mut checker = fix.checker();
    let err_missing = checker.run().unwrap_err();
    assert_eq!((err_missing.code, err_missing.phase.as_str()), (2, "cargo-boundary"));
    assert!(err_missing.message.contains("cannot inspect"), "{err_missing}");
    assert!(!checker.execution_began());
    fs::write(&audit_toml, &orig_audit).unwrap();

    fs::remove_file(fix.root.join("trusted/root-manifest.sha256")).unwrap();
    let root_toml = fix.root.join("Cargo.toml");
    let orig_root = fs::read_to_string(&root_toml).unwrap();
    fs::write(&root_toml, orig_root.replace("resolver = \"2\"", "resolver = \"1\"")).unwrap();
    let err_res = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_res.code, 1);
    assert!(err_res.message.contains("resolver must be \"2\""), "{err_res}");

    fs::write(&root_toml, orig_root.replace("    \"trusted/rustc-capture\",\n", "")).unwrap();
    let err_cap = check_cargo_boundary(&fix.root).unwrap_err();
    assert!(err_cap.message.contains("trusted/rustc-capture missing"), "{err_cap}");

    for bad_member in ["../escape", "trusted/audit/", "trusted\\\\audit"] {
        let toml = format!(
            "[workspace]\nresolver = \"2\"\nmembers = [\"trusted/rustc-capture\", \"{bad_member}\"]\n"
        );
        fs::write(&root_toml, toml).unwrap();
        let err = check_cargo_boundary(&fix.root).unwrap_err();
        assert_eq!(err.code, 1);
        assert!(err.message.contains("unclean member path"), "{bad_member}: {err}");
    }
}

#[test]
fn rejects_disallowed_build_scripts_and_package_metadata_before_execution() {
    let checkout = repo_root();
    let fix = TempFixture::new(None);
    copy_cargo_workspace(&fix.root);
    copy_dir_all(&checkout.join("vendor/lean-miri"), &fix.root.join("vendor/lean-miri")).unwrap();

    let outside = tempfile::tempdir().unwrap();
    let outside_rs = outside.path().join("build.rs");
    fs::write(&outside_rs, b"fn main() {}\n").unwrap();

    let cap_build = fix.root.join("trusted/rustc-capture/build.rs");
    fs::write(&cap_build, b"fn main() {}\n").unwrap();
    assert_cargo_boundary_err(&fix, "disallowed build script trusted/rustc-capture/build.rs");
    fs::remove_file(&cap_build).unwrap();
    symlink(&outside_rs, &cap_build).unwrap();
    assert_cargo_boundary_err(&fix, "disallowed build script trusted/rustc-capture/build.rs");
    fs::remove_file(&cap_build).unwrap();

    let anneal_build = fix.root.join("trusted/cargo-anneal/build.rs");
    let orig_build = fs::read(&anneal_build).unwrap();
    fs::remove_file(&anneal_build).unwrap();
    symlink(&outside_rs, &anneal_build).unwrap();
    assert_cargo_boundary_err(&fix, "build script must be a regular file");
    fs::remove_file(&anneal_build).unwrap();
    fs::write(&anneal_build, orig_build).unwrap();

    let append_pkg_check = |rel: &str, extra: &str, pat: &str| {
        let p = fix.root.join(rel);
        let orig = fs::read_to_string(&p).unwrap();
        fs::write(
            &p,
            orig.replace("edition = \"2024\"\n", &format!("edition = \"2024\"\n{extra}")),
        )
        .unwrap();
        assert_cargo_boundary_err(&fix, pat);
        fs::write(&p, orig).unwrap();
    };
    append_pkg_check(
        "trusted/audit/Cargo.toml",
        "build = \"custom.rs\"\n",
        "disallowed package.build or package.workspace",
    );
    append_pkg_check(
        "trusted/rustc-capture/Cargo.toml",
        "build = false\n",
        "disallowed package.build or package.workspace",
    );
    append_pkg_check(
        "trusted/cargo-anneal/Cargo.toml",
        "build = \"other.rs\"\n",
        "disallowed package.build or package.workspace",
    );
    append_pkg_check(
        "trusted/audit/Cargo.toml",
        "workspace = \"..\"\n",
        "disallowed package.build or package.workspace",
    );

    let audit_toml = fix.root.join("trusted/audit/Cargo.toml");
    let orig_audit = fs::read_to_string(&audit_toml).unwrap();
    fs::write(&audit_toml, format!("{orig_audit}\n[workspace]\n")).unwrap();
    assert_cargo_boundary_err(&fix, "disallowed [workspace] section in member crate");
    fs::write(&audit_toml, orig_audit).unwrap();
}

#[test]
fn rejects_target_escapes_proc_macros_patch_replace_and_external_deps() {
    let checkout = repo_root();
    let fix = TempFixture::new(None);
    copy_cargo_workspace(&fix.root);
    copy_dir_all(&checkout.join("vendor/lean-miri"), &fix.root.join("vendor/lean-miri")).unwrap();

    let outside = tempfile::tempdir().unwrap();
    let ext_dep = outside.path().join("ext_dep");
    fs::create_dir_all(ext_dep.join("src")).unwrap();
    fs::write(ext_dep.join("Cargo.toml"), b"[package]\nname = \"e\"\nversion = \"0.1.0\"\n")
        .unwrap();
    let sym_dep = fix.root.join("trusted/ext_link");
    symlink(&ext_dep, &sym_dep).unwrap();

    let audit_toml = fix.root.join("trusted/audit/Cargo.toml");
    let orig_audit = fs::read_to_string(&audit_toml).unwrap();
    let cases = [
        ("\n[lib]\npath = \"../outside.rs\"\n", "target lib.path escapes member directory"),
        ("\n[lib]\npath = \"/tmp/outside.rs\"\n", "target lib.path escapes member directory"),
        ("\n[lib]\nproc-macro = true\n", "disallowed proc-macro target (lib.proc-macro)"),
        ("\n[lib]\ncrate-type = [\"proc-macro\"]\n", "disallowed proc-macro crate-type"),
        ("\n[patch.crates-io]\nfoo = { path = \"../x\" }\n", "disallowed [patch] section"),
        ("\n[REPLACE]\nfoo = \"0.1.0\"\n", "disallowed [REPLACE] section"),
        (
            "\n[target.'cfg(unix)'.dependencies]\nevil = { git = \"https://example.invalid/r.git\" }\n",
            "disallowed git or custom-registry dependency evil",
        ),
    ];
    for (suffix, pat) in cases {
        fs::write(&audit_toml, format!("{orig_audit}{suffix}")).unwrap();
        assert_cargo_boundary_err(&fix, pat);
    }
    fs::write(
        &audit_toml,
        orig_audit
            .replace("[dependencies]\n", "[dependencies]\nevil = { path = \"../ext_link\" }\n"),
    )
    .unwrap();
    assert_cargo_boundary_err(&fix, "path dependency escapes checkout");
    fs::write(&audit_toml, orig_audit).unwrap();
    fs::remove_file(&sym_dep).unwrap();
}
