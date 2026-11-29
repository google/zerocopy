// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rejection of symlinked sources and disallowed manifest targets.

use super::*;

#[path = "symlinks_and_manifests/dependencies_and_features.rs"]
mod dependencies_and_features;
#[path = "symlinks_and_manifests/disallowed_targets.rs"]
mod disallowed_targets;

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

    dependencies_and_features::checks_dependencies_and_optional_features(&staged, work, &lean_dir);
    disallowed_targets::rejects_disallowed_cargo_shortcut_targets(&staged, work, &lean_dir);
}
