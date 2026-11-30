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

#[test]
fn rejects_invalid_request_schemas_envs_idents_and_rust_paths() {
    let staged = new_workspace("anneal-req-inputs-").stage().unwrap();
    let work = staged.work_dir();
    let base_req = write_scalar_baseline(work);
    let outside = work.join("outside");
    fs::create_dir_all(&outside).unwrap();
    fs::write(outside.join("extra.rs"), "pub fn h() -> u64 { 1 }\n").unwrap();
    fs::write(work.join("rust/other.rs"), "pub fn o() -> u64 { 2 }\n").unwrap();
    fs::create_dir_all(work.join("rust/sub_dir")).unwrap();
    symlink(&outside, work.join("rust/sym_dir")).unwrap();
    fs::write(work.join("not_a_dir"), b"file").unwrap();

    let mut idx = 0usize;
    let mut chk = |k: &str, v: Value, code: i32, ph: &str, msg: &str| {
        idx += 1;
        let mut req = base_req.clone();
        if let Some((t, f)) = k.split_once('.') {
            req[t][f] = v;
        } else {
            req[k] = v;
        }
        let p = write_json_file(&work.join(format!("r{idx}.json")), &req);
        let st = if code == 2 { "tool_failed" } else { "unsupported" };
        let r = run_verify_strs(&staged, &["--request", p.to_str().unwrap()]);
        expect_failed(&r, code, st, Some(ph), msg);
    };
    let mut bad = |k, v, ph, msg| chk(k, v, 1, ph, msg);

    bad("schema_version", json!(2), "request", "unsupported or empty compilation request");
    bad("compilation.env", json!({"": "1"}), "request", "must not be empty");
    bad("compilation.env", json!({"A=B": "1"}), "request", "must not contain '='");
    bad("compilation.stdlib_crate", json!("core"), "request", "requires selected scope");
    bad("proof.specification", json!("Spec.bad-id"), "request", "invalid Lean declaration");
    bad("proof.theorem", json!("Proof.bad-id"), "request", "invalid Lean declaration");
    bad("proof.specification", json!("SpecOnly"), "request", "qualified Lean declaration");
    bad("proof.specification_module", json!("bad-mod"), "request", "invalid specification");
    bad("proof.theorem_module", json!("bad-mod"), "request", "invalid theorem module");
    bad("compilation.source_root", json!("missing-src"), "inputs", "not an existing directory");
    bad("compilation.source_root", json!("not_a_dir"), "inputs", "source_root is not a directory");
    bad("compilation.source_files", json!(["lib.rs", ""]), "inputs", "clean relative");
    bad("compilation.source_files", json!(["lib.rs", "/abs/lib.rs"]), "inputs", "clean");
    bad("compilation.source_files", json!(["lib.rs", "./lib.rs"]), "inputs", "clean");
    bad("compilation.source_files", json!(["lib.rs", "lib.rs"]), "inputs", "duplicate");
    bad("compilation.source_files", json!(["other.rs"]), "inputs", "not a declared source");
    bad("compilation.source_files", json!(["lib.rs", "sub_dir"]), "inputs", "regular file");
    bad("compilation.source_files", json!(["lib.rs", "sym_dir/extra.rs"]), "inputs", "regular");
    chk("compilation.source_files", json!(["lib.rs", "missing.rs"]), 2, "inputs", "");

    let mut stdlib_unst = base_req.clone();
    stdlib_unst["compilation"]["stdlib_crate"] = json!("core");
    stdlib_unst["scope"] = json!({ "kind": "selected_unit", "roots": ["f"], "instantiations": [] });
    let p = write_json_file(&work.join("stdlib-unst.json"), &stdlib_unst);
    let r = run_verify_strs(
        &staged,
        &["--request", p.to_str().unwrap(), "--allow-unstable-feature", "rustc_attrs"],
    );
    expect_failed(&r, 2, "tool_failed", Some("request"), "--allow-unstable-feature");

    let pkg = work.join("ok-pkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Cargo.toml"),
        "[package]\nname=\"ok\"\nversion=\"0.1.0\"\nedition=\"2024\"\n",
    )
    .unwrap();
    fs::write(pkg.join("src/lib.rs"), SCALAR_SOURCE).unwrap();
    let ok_manifest = pkg.join("Cargo.toml");
    let no_pd_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[OsStr::new("--manifest-path"), ok_manifest.as_os_str()]),
    );
    let no_pd_run = staged.exec(&no_pd_inv).unwrap();
    no_pd_run.process.expect_code(2).unwrap();
    let no_pd_err = String::from_utf8_lossy(&no_pd_run.process.stderr);
    assert!(no_pd_err.contains("--proof-dir"), "unexpected stderr: {no_pd_err}");

    let lean_dir = work.join("lean");
    let chk_c = |m: &Path, pd: &Path, code: i32, ph: &str, msg: &str| {
        let m_arg = [
            OsStr::new("--manifest-path"),
            m.as_os_str(),
            OsStr::new("--proof-dir"),
            pd.as_os_str(),
        ];
        let inv = with_host_cargo_env(&staged, verify_invocation(&m_arg));
        let st = if code == 2 { "tool_failed" } else { "unsupported" };
        expect_failed(&run_verify_inv(&staged, &inv), code, st, Some(ph), msg);
    };
    chk_c(&work.join("missing/Cargo.toml"), &lean_dir, 2, "cargo", "cannot inspect Cargo manifest");
    chk_c(&ok_manifest, &work.join("missing_lean"), 2, "proof", "cannot inspect proof directory");
}

#[test]
fn rejects_invalid_proof_roles_and_modules() {
    let staged = new_workspace("anneal-cargo-proof-").stage().unwrap();
    let work = staged.work_dir();
    let base_req = write_scalar_baseline(work);
    let outside = work.join("outside");
    fs::create_dir_all(&outside).unwrap();
    fs::write(outside.join("Spec.lean"), SCALAR_SPEC).unwrap();
    fs::write(outside.join("Extra.lean"), "def extra : Nat := 1\n").unwrap();
    symlink(&outside, work.join("lean/sym_sub")).unwrap();

    let pkg = work.join("ok-pkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Cargo.toml"),
        "[package]\nname=\"ok\"\nversion=\"0.1.0\"\nedition=\"2024\"\n",
    )
    .unwrap();
    fs::write(pkg.join("src/lib.rs"), SCALAR_SOURCE).unwrap();
    let sym_spec_dir = work.join("sym-spec-dir");
    fs::create_dir_all(&sym_spec_dir).unwrap();
    symlink(outside.join("Spec.lean"), sym_spec_dir.join("Spec.lean")).unwrap();
    fs::write(sym_spec_dir.join("Proof.lean"), SCALAR_PROOF).unwrap();
    let sym_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            pkg.join("Cargo.toml").as_os_str(),
            OsStr::new("--proof-dir"),
            sym_spec_dir.as_os_str(),
        ]),
    );
    expect_failed(
        &run_verify_inv(&staged, &sym_inv),
        1,
        "unsupported",
        Some("proof"),
        "declared source roles",
    );

    let s = |m: &str, p: &str, r: &str| json!({"module": m, "path": p, "role": r});
    let mut pidx = 0usize;
    let mut chk_p = |srcs: Value, ph: &str, msg: &str| {
        pidx += 1;
        let mut req = base_req.clone();
        req["proof"]["sources"] = srcs;
        let p = write_json_file(&work.join(format!("p{pidx}.json")), &req);
        let r = run_verify_strs(&staged, &["--request", p.to_str().unwrap()]);
        expect_failed(&r, 1, "unsupported", Some(ph), msg);
    };
    let spec = s("Spec", "Spec.lean", "specification");
    let proof = s("Proof", "Proof.lean", "proof");
    let bad_mod = "invalid, duplicate or reserved proof module";
    chk_p(json!([s("Bad-Mod", "Spec.lean", "specification"), proof]), "proof", bad_mod);
    chk_p(json!([s("Init.Helper", "Spec.lean", "specification"), proof]), "proof", bad_mod);
    chk_p(json!([spec, s("Spec", "Spec.lean", "proof")]), "proof", bad_mod);
    chk_p(json!([s("Spec", "Spec.lean", "proof"), proof]), "proof", "declared source roles");
    chk_p(json!([spec, s("Extra", "sym_sub/Extra.lean", "proof"), proof]), "inputs", "regular");
}
