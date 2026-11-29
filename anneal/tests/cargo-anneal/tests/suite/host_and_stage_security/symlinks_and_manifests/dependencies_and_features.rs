// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cargo shortcut `[dependencies]`, `[dev-dependencies]`, `[features]`,
//! inactive optional dependency, and `benches/` checks.

use std::{ffi::OsStr, fs, path::Path};

use anneal_testkit::StagedWorkspace;

use crate::helpers::{
    SCALAR_SOURCE, expect_failed, expect_verified, run_verify_inv, verify_invocation,
    with_host_cargo_env,
};

pub(super) fn checks_dependencies_and_optional_features(
    staged: &StagedWorkspace,
    work: &Path,
    lean_dir: &Path,
) {
    // 4. Empty `[dependencies]` passes; non-empty `[dependencies]` rejects.
    let dep_case_pkg = work.join("pkg-dependencies");
    fs::create_dir_all(&dep_case_pkg).unwrap();
    fs::write(
        dep_case_pkg.join("Cargo.toml"),
        "[package]\nname = \"d\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         [lib]\npath = \"lib.rs\"\n[dependencies]\n",
    )
    .unwrap();
    fs::write(dep_case_pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
    let dep_manifest = dep_case_pkg.join("Cargo.toml");
    let empty_dep_inv = with_host_cargo_env(
        staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            dep_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    );
    let empty_dep_res = run_verify_inv(staged, &empty_dep_inv);
    expect_verified(&empty_dep_res, "crate_verified", true);

    let dep_target = work.join("dep-target");
    fs::create_dir_all(&dep_target).unwrap();
    fs::write(
        dep_target.join("Cargo.toml"),
        "[package]\nname = \"dep_target\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         [lib]\npath = \"lib.rs\"\n",
    )
    .unwrap();
    fs::write(dep_target.join("lib.rs"), "pub fn g() -> u64 { 0 }\n").unwrap();
    fs::write(
        &dep_manifest,
        format!(
            "[package]\nname = \"d\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
             [lib]\npath = \"lib.rs\"\n[dependencies]\ndep_target = {{ path = {:?} }}\n",
            dep_target.display().to_string()
        ),
    )
    .unwrap();
    let nonempty_dep_res = run_verify_inv(staged, &empty_dep_inv);
    expect_failed(
        &nonempty_dep_res,
        1,
        "unsupported",
        Some("cargo"),
        "Cargo shortcut requires a dependency-free crate",
    );

    // 4b. Cargo `[features]`, `[dev-dependencies]`, inactive optional
    // `[dependencies]`, and top-level `benches/` work out-of-the-box, whereas
    // activating an optional dependency fails closed.
    let feat_pkg = work.join("pkg-cargo-features");
    fs::create_dir_all(feat_pkg.join("src")).unwrap();
    fs::create_dir_all(feat_pkg.join("benches")).unwrap();
    fs::write(feat_pkg.join("src/lib.rs"), SCALAR_SOURCE).unwrap();
    fs::write(
        feat_pkg.join("benches/bench.rs"),
        "compile_error!(\"benches must not be staged in library shortcut\");\n",
    )
    .unwrap();
    let opt_dep_dir = work.join("opt-dep");
    fs::create_dir_all(opt_dep_dir.join("src")).unwrap();
    fs::write(
        opt_dep_dir.join("Cargo.toml"),
        "[package]\nname = \"opt_dep\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(opt_dep_dir.join("src/lib.rs"), "").unwrap();
    let dev_dep_dir = work.join("dev-dep");
    fs::create_dir_all(dev_dep_dir.join("src")).unwrap();
    fs::write(
        dev_dep_dir.join("Cargo.toml"),
        "[package]\nname = \"dev_dep\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(dev_dep_dir.join("src/lib.rs"), "").unwrap();
    let feat_manifest = feat_pkg.join("Cargo.toml");
    fs::write(
        &feat_manifest,
        format!(
            "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
             [dependencies]\nopt_dep = {{ path = {:?}, optional = true }}\n\n\
             [dev-dependencies]\ndev_dep = {{ path = {:?} }}\n\n\
             [features]\ndefault = [\"foo\"]\nfoo = []\nwith_opt = [\"dep:opt_dep\"]\n",
            opt_dep_dir.display().to_string(),
            dev_dep_dir.display().to_string(),
        ),
    )
    .unwrap();
    let feat_inv = with_host_cargo_env(
        staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            feat_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    );
    let feat_ok = run_verify_inv(staged, &feat_inv);
    let feat_ok_rec = expect_verified(&feat_ok, "crate_verified", true);
    let feat_sources: Vec<&str> = feat_ok_rec
        .sources
        .as_array()
        .expect("sources array")
        .iter()
        .map(|entry| entry["relative_path"].as_str().expect("source relative_path"))
        .collect();
    assert_eq!(feat_sources, vec!["src/lib.rs"], "{:?}", feat_ok_rec.sources);
    assert!(
        !feat_sources.iter().any(|path| path.contains("benches")),
        "{:?}",
        feat_ok_rec.sources
    );

    fs::write(
        &feat_manifest,
        format!(
            "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
             [dependencies]\nopt_dep = {{ path = {:?}, optional = true }}\n\n\
             [features]\ndefault = [\"with_opt\"]\nwith_opt = [\"dep:opt_dep\"]\n",
            opt_dep_dir.display().to_string(),
        ),
    )
    .unwrap();
    let active_opt_res = run_verify_inv(staged, &feat_inv);
    expect_failed(
        &active_opt_res,
        1,
        "unsupported",
        Some("cargo"),
        "activates dependency `opt_dep`",
    );
}
