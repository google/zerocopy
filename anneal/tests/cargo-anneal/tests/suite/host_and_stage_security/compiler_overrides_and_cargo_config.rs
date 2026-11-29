// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compiler-override and `.cargo/config.toml` policy, hostile environments,
//! and evidence replacement under `--overwrite-artifacts`.
//!
//! This module holds the source-root override, toolchain manifest, and
//! `--overwrite-artifacts` tests and the shared `write_cargo_config`
//! helper. `cargo_config` and `ancestor_and_cargo_home` hold the rest.

use super::*;

mod ancestor_and_cargo_home;
mod cargo_config;

#[test]
fn rejects_compiler_overrides_in_source_root() {
    let staged = new_workspace("anneal-overrides-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");

    let base_manifest = "[package]\nname = \"ov\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
                         [lib]\npath = \"lib.rs\"\n";

    for (name, create) in [
        ("cargo-config-toml", Box::new(|p: &Path| {
            fs::create_dir_all(p.join(".cargo")).unwrap();
            fs::write(p.join(".cargo/config.toml"), "[build]\nrustflags = []\n").unwrap();
        }) as Box<dyn Fn(&Path)>),
        ("cargo-config", Box::new(|p: &Path| {
            fs::create_dir_all(p.join(".cargo")).unwrap();
            fs::write(p.join(".cargo/config"), "[build]\nrustflags = []\n").unwrap();
        })),
        ("dot-cargo-file", Box::new(|p: &Path| {
            fs::write(p.join(".cargo"), "not a directory").unwrap();
        })),
        ("dot-cargo-symlink", Box::new(|p: &Path| {
            let target = p.join("outside-cargo-dir");
            fs::create_dir_all(&target).unwrap();
            symlink(&target, p.join(".cargo")).unwrap();
        })),
        ("cargo-config-cfg-target", Box::new(|p: &Path| {
            write_cargo_config(p, "[target.'cfg(all())']\nrustflags = [\"--cfg\", \"x\"]\n");
        })),
        ("cargo-config-target-linker", Box::new(|p: &Path| {
            write_cargo_config(p, "[target.x86_64-unknown-linux-gnu]\nlinker = \"/bin/false\"\n");
        })),
        ("cargo-config-env", Box::new(|p: &Path| {
            write_cargo_config(p, "[env]\nANNEAL_X = \"1\"\n");
        })),
        ("cargo-config-patch", Box::new(|p: &Path| {
            write_cargo_config(p, "[patch.crates-io]\nfoo = { path = \"foo\" }\n");
        })),
        ("cargo-config-net", Box::new(|p: &Path| {
            write_cargo_config(p, "[net]\noffline = true\n");
        })),
        ("cargo-config-top-level-key", Box::new(|p: &Path| {
            write_cargo_config(p, "build.rustc-wrapper = \"/bin/false\"\n");
        })),
        ("cargo-config-alias-then-build", Box::new(|p: &Path| {
            write_cargo_config(p, "[alias]\nb = \"build\"\n[build]\nrustflags = []\n");
        })),
        ("cargo-config-malformed", Box::new(|p: &Path| {
            write_cargo_config(p, "[alias\nb = \"build\"\n");
        })),
        ("cargo-config-symlink-to-benign", Box::new(|p: &Path| {
            fs::create_dir_all(p.join(".cargo")).unwrap();
            fs::write(p.join("benign.toml"), "[alias]\nb = \"build\"\n").unwrap();
            symlink(p.join("benign.toml"), p.join(".cargo/config.toml")).unwrap();
        })),
    ] {
        let pkg = work.join(format!("ov-{name}"));
        fs::create_dir_all(&pkg).unwrap();
        fs::write(pkg.join("Cargo.toml"), base_manifest).unwrap();
        fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
        create(&pkg);
        let manifest = pkg.join("Cargo.toml");
        let inv = with_host_cargo_env(
            &staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        );
        let res = run_verify_inv(&staged, &inv);
        expect_failed(&res, 1, "unsupported", Some("cargo"), "compiler overrides");
    }
}

/// Package-root `rust-toolchain` and `rust-toolchain.toml` files do not abort
/// `--manifest-path`, because `cargo metadata` runs from a fresh temporary
/// working directory with `RUSTUP_TOOLCHAIN` cleared and capture always uses
/// Anneal's pinned toolchain. Uses nonexistent custom toolchain targets so the
/// test fails if `rustup` ever honors the manifest's file.
#[test]
fn allows_rust_toolchain_manifests_in_cargo_shortcut() {
    let staged = new_workspace("anneal-rust-toolchain-ok-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    let base_manifest = "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
                         [lib]\npath = \"lib.rs\"\n";

    for (case, file, contents) in [
        (
            "rust-toolchain-toml",
            "rust-toolchain.toml",
            "[toolchain]\npath = \"/nonexistent/anneal-toolchain\"\n",
        ),
        ("rust-toolchain", "rust-toolchain", "anneal-nonexistent-toolchain\n"),
    ] {
        let pkg = work.join(format!("ok-{case}"));
        fs::create_dir_all(&pkg).unwrap();
        fs::write(pkg.join("Cargo.toml"), base_manifest).unwrap();
        fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
        fs::write(pkg.join(file), contents).unwrap();
        let manifest = pkg.join("Cargo.toml");
        let inv = with_host_cargo_env(
            &staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        );
        let res = run_verify_inv(&staged, &inv);
        expect_verified(&res, "crate_verified", true);
    }
}

/// A passing run's receipt and exported `lean-lib/` never survive a later
/// failing `--overwrite-artifacts` run into the same directory.
#[test]
fn overwrite_artifacts_replaces_passing_evidence_on_later_failure() {
    let staged = new_workspace("anneal-overwrite-evidence-").stage().unwrap();
    let work = staged.work_dir();
    let good_dir = corpus_path("scalar_specs/annotated_id");
    let bad_dir = corpus_path("scalar_specs/wrong_id_returns_zero");
    let rust = work.join("rust");
    let lean = work.join("lean");
    fs::create_dir_all(&rust).unwrap();
    fs::create_dir_all(&lean).unwrap();
    fs::write(rust.join("lib.rs"), fs::read(good_dir.join("lib.rs")).unwrap()).unwrap();
    for name in ["Spec.lean", "Proof.lean"] {
        fs::write(lean.join(name), fs::read(good_dir.join(name)).unwrap()).unwrap();
    }
    let req = subcrate_request_json(&rust, "lib.rs", "annotated_id", &lean);
    let req_path = write_json_file(&work.join("req.json"), &req);
    let art = work.join("evidence");
    let first = run_verify_strs(
        &staged,
        &[
            "--request",
            req_path.to_str().unwrap(),
            "--artifacts",
            art.to_str().unwrap(),
            "--export-lean-lib",
        ],
    );
    expect_verified(&first, "crate_verified", true);
    assert!(art.join("result.json").is_file());
    assert!(art.join("lean-lib").is_dir());

    fs::write(rust.join("lib.rs"), fs::read(bad_dir.join("lib.rs")).unwrap()).unwrap();
    let second = run_verify_strs(
        &staged,
        &[
            "--request",
            req_path.to_str().unwrap(),
            "--artifacts",
            art.to_str().unwrap(),
            "--overwrite-artifacts",
        ],
    );
    expect_failed(&second, 1, "proof_failed", Some("audit"), "Proof.lean");
    assert!(!art.join("result.json").exists());
    assert!(!art.join("lean-lib").exists());
    assert!(art.join("capture/capture.json").is_file());
}

fn write_cargo_config(pkg: &Path, contents: &str) {
    fs::create_dir_all(pkg.join(".cargo")).unwrap();
    fs::write(pkg.join(".cargo/config.toml"), contents).unwrap();
}
