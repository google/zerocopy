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
fn setup_dep_subject(work: &Path, name: &str) -> (std::path::PathBuf, std::path::PathBuf) {
    let dep = work.join(format!("{name}-dep"));
    let pkg = work.join(name);
    for d in [dep.join("src"), pkg.join("src")] {
        fs::create_dir_all(d).unwrap();
    }
    fs::write(
        dep.join("Cargo.toml"),
        "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[features]\ns = []\n",
    )
    .unwrap();
    fs::write(dep.join("src/lib.rs"), "").unwrap();
    fs::write(pkg.join("src/lib.rs"), SCALAR_SOURCE).unwrap();
    (dep, pkg)
}

#[test]
fn rejects_build_target_deps_feature_flags_and_dependency_activation() {
    let staged = crate::helpers::new_workspace("anneal-dep-rej-").stage().unwrap();
    let work = staged.work_dir();
    let lean = work.join("lean");
    let (_, pkg) = setup_dep_subject(work, "rej");
    let m = pkg.join("Cargo.toml");
    let run_rej = |extra: &[&str], pat: &str| {
        let mut a = vec![
            OsStr::new("--manifest-path"),
            m.as_os_str(),
            OsStr::new("--proof-dir"),
            lean.as_os_str(),
        ];
        a.extend(extra.iter().map(OsStr::new));
        let inv = with_host_cargo_env(&staged, verify_invocation(&a));
        expect_failed(&run_verify_inv(&staged, &inv), 1, "unsupported", Some("cargo"), pat);
    };
    let head = "[package]\nname = \"rej\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    for sec in [
        "[build-dependencies]",
        "[target.'cfg(unix)'.dependencies]",
        "[target.'cfg(windows)'.dependencies]",
    ] {
        fs::write(&m, format!("{head}{sec}\ndep = {{ path = \"../rej-dep\" }}\n")).unwrap();
        run_rej(&[], "Cargo shortcut requires a dependency-free crate");
    }
    let body = format!(
        "{head}[dependencies]\nopt_a = {{ package = \"dep\", path = \"../rej-dep\", optional = true }}\n\
         [build-dependencies]\nopt_b = {{ package = \"dep\", path = \"../rej-dep\", optional = true }}\n\
         [features]\ndefault = [\"ok_f\"]\nok_f = []\nwith_a = [\"dep:opt_a\"]\nact_b = [\"dep:opt_b\"]\n\
         slash = [\"opt_a/s\"]\nchain = [\"with_a\"]\n"
    );
    fs::write(&m, body).unwrap();
    for (flags, pat) in [
        (&["--features", "dep:opt_a"][..], "cannot activate dependency feature `dep:opt_a`"),
        (&["--features", "opt_a/s"][..], "cannot activate dependency feature `opt_a/s`"),
        (&["--features", "no_such"][..], "package `rej` does not have feature `no_such`"),
        (&["--features", "ok_f, no_such"][..], "package `rej` does not have feature `no_such`"),
        (&["--no-default-features", "--features", "with_a"][..], "activates dependency `opt_a`"),
        (&["--features", "act_b"][..], "activates dependency `opt_b`"),
        (&["--all-features"][..], "activates dependency `"),
        (&["--features", "slash"][..], "activates dependency `opt_a`"),
        (&["--features", "chain"][..], "activates dependency `opt_a`"),
    ] {
        run_rej(flags, pat);
    }
}

#[test]
fn admits_no_default_features_and_renamed_weak_optional_dependencies() {
    let staged = crate::helpers::new_workspace("anneal-dep-ok-").stage().unwrap();
    let work = staged.work_dir();
    crate::helpers::write_scalar_baseline(work);
    let lean = work.join("lean");
    let (_, pkg) = setup_dep_subject(work, "ok");
    let m = pkg.join("Cargo.toml");
    fs::write(
        &m,
        "[package]\nname = \"ok\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         [dependencies]\nopt_a = { package = \"dep\", path = \"../ok-dep\", optional = true }\n\
         [build-dependencies]\nopt_b = { package = \"dep\", path = \"../ok-dep\", optional = true }\n\
         [features]\ndefault = [\"with_a\"]\nwith_a = [\"dep:opt_a\"]\nweak = [\"opt_a?/s\", \"opt_b?/s\"]\n",
    )
    .unwrap();
    let inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            m.as_os_str(),
            OsStr::new("--proof-dir"),
            lean.as_os_str(),
            OsStr::new("--no-default-features"),
            OsStr::new("--features"),
            OsStr::new("weak"),
        ]),
    );
    let res = run_verify_inv(&staged, &inv);
    let ok = expect_verified(&res, "crate_verified", true);
    assert_eq!(ok.configuration["cfg"], serde_json::json!(["feature=\"weak\""]));
}
