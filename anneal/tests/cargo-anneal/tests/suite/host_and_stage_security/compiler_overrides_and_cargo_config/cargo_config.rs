// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Benign `.cargo/config.toml` files and verification under hostile
//! environments and Cargo configs.

use super::*;

/// Crates often ship a `.cargo/config.toml` holding only command aliases
/// (for example `[alias] nightly_docs = ...`). Such files cannot change the
/// compilation the shortcut reproduces, so verification proceeds.
#[test]
fn admits_benign_cargo_config_in_source_root() {
    let staged = new_workspace("anneal-benign-config-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    let pkg = work.join("benign");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(
        pkg.join("Cargo.toml"),
        "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         [lib]\npath = \"lib.rs\"\n",
    )
    .unwrap();
    fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
    write_cargo_config(
        &pkg,
        "# Command shortcuts only.\n[alias]\n\
         nightly_docs = \"doc --no-deps -Zunstable-options -Zrustdoc-scrape-examples\"\n\
         xtask = [\"run\", \"--package\", \"xtask\", \"--\"]\n\n\
         [term]\ncolor = \"auto\"\n\n[doc]\nbrowser = \"firefox\"\n",
    );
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

#[test]
fn verifies_under_hostile_environment_and_cargo_configs() {
    let staged = new_workspace("anneal-hostile-env-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    // Keep the subject package outside `work` (`cargo-anneal` cwd) so `work`
    // acts strictly as a hostile working directory rather than an ancestor of
    // the package's `workspace_root` (ancestor compiler overrides are tested
    // in `enforces_ancestor_and_cargo_home_compiler_override_policy`).
    let subject = staged.root_dir().join("subject");
    fs::create_dir_all(subject.join(".cargo")).unwrap();
    fs::write(
        subject.join("Cargo.toml"),
        "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         [lib]\npath = \"lib.rs\"\n",
    )
    .unwrap();
    fs::write(subject.join("lib.rs"), SCALAR_SOURCE).unwrap();

    // Plant hostile `.cargo/config.toml` in `work` (`cargo-anneal` cwd) and
    // corrupt shared libraries under `LD_LIBRARY_PATH`.
    fs::create_dir_all(work.join(".cargo")).unwrap();
    fs::write(
        work.join(".cargo/config.toml"),
        "[build]\nrustc-wrapper = \"/bin/false\"\nrustflags = [\"--cfg\", \"evil\"]\n",
    )
    .unwrap();
    let evil_lib = work.join("evil-lib");
    fs::create_dir_all(&evil_lib).unwrap();
    for lib in ["libleanshared.so", "librustc_driver.so"] {
        fs::write(evil_lib.join(lib), b"not an ELF shared library").unwrap();
    }

    let manifest = subject.join("Cargo.toml");
    let lean_dir = work.join("lean");
    let inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    )
    .env("XDG_CACHE_HOME", work)
    .env("RUSTC", "/nonexistent/rustc")
    .env("RUSTC_WRAPPER", "/nonexistent/wrapper")
    .env("RUSTC_WORKSPACE_WRAPPER", "/nonexistent/ws-wrapper")
    .env("RUSTFLAGS", "--cfg=hostile")
    .env("CARGO_ENCODED_RUSTFLAGS", "--cfg=hostile")
    .env("RUSTC_LOG", "debug")
    .env("LD_LIBRARY_PATH", &evil_lib)
    .env("LEAN_PATH", work)
    .env("CARGO_TARGET_DIR", "/nonexistent/target");

    let res = run_verify_inv(&staged, &inv);
    let ok = expect_verified(&res, "crate_verified", true);
    assert_eq!(ok.audit["exactType"], true);
    assert!(ok.taint_reasons.is_empty(), "{ok:?}");
}
