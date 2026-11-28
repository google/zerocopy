// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rejection of symlinked sources and disallowed manifest targets.

use super::*;

#[test]
fn rejects_symlinked_sources_and_disallowed_manifest_targets() {
    let staged = new_workspace("anneal-symlinks-").stage().unwrap();
    let work = staged.work_dir();
    let mut base_req = write_scalar_baseline(work);
    let outside = work.join("outside");
    fs::create_dir_all(&outside).unwrap();
    fs::write(outside.join("lib.rs"), SCALAR_SOURCE).unwrap();
    fs::write(outside.join("Spec.lean"), SCALAR_SPEC).unwrap();
    fs::write(outside.join("Proof.lean"), SCALAR_PROOF).unwrap();
    let lean_dir = work.join("lean");

    // 1. Symlinked `src/lib.rs` fails in both Cargo shortcut and `--request`.
    let sym_pkg = work.join("sym-pkg");
    fs::create_dir_all(sym_pkg.join("src")).unwrap();
    fs::write(
        sym_pkg.join("Cargo.toml"),
        "[package]\nname = \"sym_pkg\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    symlink(outside.join("lib.rs"), sym_pkg.join("src/lib.rs")).unwrap();
    let sym_manifest = sym_pkg.join("Cargo.toml");
    let inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            sym_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    );
    let r = run_verify_inv(&staged, &inv);
    expect_failed(&r, 1, "unsupported", Some("request"), "unsupported or empty compilation request");

    let mut sym_rust_req = base_req.clone();
    sym_rust_req["compilation"]["source_root"] = json!(sym_pkg.join("src"));
    let sym_rust_path = write_json_file(&work.join("sym-rust.json"), &sym_rust_req);
    let r = run_verify_strs(&staged, &["--request", sym_rust_path.to_str().unwrap()]);
    expect_failed(&r, 1, "unsupported", Some("inputs"), "not a declared regular file");

    // 2. Symlinked `Spec.lean` in request mode, and symlinked `Proof.lean` in
    //    `--proof-dir` mode.
    let sym_lean = work.join("sym-lean");
    fs::create_dir_all(&sym_lean).unwrap();
    symlink(outside.join("Spec.lean"), sym_lean.join("Spec.lean")).unwrap();
    fs::write(sym_lean.join("Proof.lean"), SCALAR_PROOF).unwrap();
    let mut sym_lean_req = base_req.clone();
    sym_lean_req["proof"]["source_root"] = json!(sym_lean);
    let sym_lean_path = write_json_file(&work.join("sym-lean.json"), &sym_lean_req);
    let r = run_verify_strs(&staged, &["--request", sym_lean_path.to_str().unwrap()]);
    expect_failed(&r, 1, "unsupported", Some("inputs"), "not a declared regular file");

    let sym_proof_dir = work.join("sym-proof-dir");
    fs::create_dir_all(&sym_proof_dir).unwrap();
    fs::write(sym_proof_dir.join("Spec.lean"), SCALAR_SPEC).unwrap();
    symlink(outside.join("Proof.lean"), sym_proof_dir.join("Proof.lean")).unwrap();
    let ok_pkg = work.join("ok-pkg");
    fs::create_dir_all(ok_pkg.join("src")).unwrap();
    fs::write(
        ok_pkg.join("Cargo.toml"),
        "[package]\nname = \"ok_pkg\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(ok_pkg.join("src/lib.rs"), SCALAR_SOURCE).unwrap();
    let ok_manifest = ok_pkg.join("Cargo.toml");
    let inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            ok_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            sym_proof_dir.as_os_str(),
        ]),
    );
    let r = run_verify_inv(&staged, &inv);
    expect_failed(
        &r,
        1,
        "unsupported",
        Some("proof"),
        "specification and theorem must have their declared source roles",
    );

    // 3. Path traversal `..` in `source_files`.
    base_req["compilation"]["source_files"] = json!(["lib.rs", "../outside/lib.rs"]);
    let dotdot_path = write_json_file(&work.join("dotdot.json"), &base_req);
    let r = run_verify_strs(&staged, &["--request", dotdot_path.to_str().unwrap()]);
    expect_failed(&r, 1, "unsupported", Some("inputs"), "clean relative paths");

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
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            dep_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    );
    let empty_dep_res = run_verify_inv(&staged, &empty_dep_inv);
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
    let nonempty_dep_res = run_verify_inv(&staged, &empty_dep_inv);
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
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            feat_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    );
    let feat_ok = run_verify_inv(&staged, &feat_inv);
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
    let active_opt_res = run_verify_inv(&staged, &feat_inv);
    expect_failed(
        &active_opt_res,
        1,
        "unsupported",
        Some("cargo"),
        "activates dependency `opt_dep`",
    );

    // 5. Remaining disallowed Cargo shortcut targets/manifests.
    for (case, toml, extra_files, detail) in [
        (
            "virtual-workspace",
            "[workspace]\nmembers = []\n",
            &[][..],
            "choose a package Cargo.toml, not a virtual workspace",
        ),
        (
            "build-script",
            "[package]\nname = \"b\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
             build = \"build.rs\"\n[lib]\npath = \"lib.rs\"\n",
            &[("build.rs", "fn main() {}\n")][..],
            "build scripts and procedural macros need an explicit configured compilation",
        ),
        (
            "proc-macro",
            "[package]\nname = \"p\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
             [lib]\npath = \"lib.rs\"\nproc-macro = true\n",
            &[][..],
            "build scripts and procedural macros need an explicit configured compilation",
        ),
        (
            "example-only",
            "[package]\nname = \"e\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
             [[example]]\nname = \"ex\"\npath = \"lib.rs\"\n",
            &[][..],
            "Cargo shortcut requires a single library or binary target",
        ),
        (
            "lib-and-bin",
            "[package]\nname = \"m\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
             [lib]\npath = \"lib.rs\"\n[[bin]]\nname = \"b\"\npath = \"lib.rs\"\n",
            &[][..],
            "Cargo shortcut requires a single library or binary target",
        ),
        (
            "multi-bin",
            "[package]\nname = \"mb\"\nversion = \"0.0.0\"\nedition = \"2024\"\n",
            &[("src/main.rs", "fn main() {}\n"), ("src/bin/extra.rs", "fn main() {}\n")][..],
            "Cargo shortcut requires a single library or binary target",
        ),
    ] {
        let pkg = work.join(format!("pkg-{case}"));
        fs::create_dir_all(&pkg).unwrap();
        fs::write(pkg.join("Cargo.toml"), toml).unwrap();
        if extra_files.is_empty() {
            fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
        } else {
            for (rel, body) in extra_files {
                let p = pkg.join(rel);
                if let Some(parent) = p.parent() {
                    fs::create_dir_all(parent).unwrap();
                }
                fs::write(p, body).unwrap();
            }
            if case == "build-script" {
                fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
            }
        }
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
        expect_failed(&res, 1, "unsupported", Some("cargo"), detail);
    }
}
