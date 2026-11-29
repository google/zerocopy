// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Actionable hints in failure receipts.

#[path = "failure_hints/capture_and_tool_hints.rs"]
mod capture_and_tool_hints;

use super::*;

#[test]
fn failure_receipts_emit_actionable_hints_while_preserving_detail() {
    use std::fs;

    let project = tempfile::tempdir().unwrap();
    fs::create_dir_all(project.path().join("crate_proc_macro/src")).unwrap();
    fs::create_dir_all(project.path().join("crate_proc_macro/proof")).unwrap();
    fs::write(
        project.path().join("crate_proc_macro/Cargo.toml"),
        "[package]\nname = \"pm_demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nproc-macro = true\n",
    )
    .unwrap();
    fs::write(project.path().join("crate_proc_macro/src/lib.rs"), b"pub fn f() -> u64 { 0 }\n")
        .unwrap();

    // 1. Missing Cargo manifest names the path and sets a clear hint.
    let missing_manifest = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--manifest-path",
            "absent/Cargo.toml",
            "--proof-dir",
            "crate_proc_macro/proof",
        ])
        .args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"])
        .output()
        .unwrap();
    assert_result(&missing_manifest, 2, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&missing_manifest.stdout).unwrap();
    assert_eq!(receipt["phase"], "cargo");
    assert!(receipt["detail"].as_str().unwrap().contains("Cargo.toml"), "{receipt}");
    assert!(receipt["hint"].as_str().unwrap().contains("--manifest-path"), "{receipt}");

    // 2. Cargo shortcut refusal preserves detail and suggests `--request` /
    //    `skill --example`.
    let feat_out = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--manifest-path",
            "crate_proc_macro/Cargo.toml",
            "--proof-dir",
            "crate_proc_macro/proof",
            "--capture",
            "cap",
            "--sysroot",
            "sys",
            "--lean",
            "lean",
        ])
        .output()
        .unwrap();
    assert_result(&feat_out, 1, "", "");
    let feat_receipt: serde_json::Value = serde_json::from_slice(&feat_out.stdout).unwrap();
    assert_eq!(feat_receipt["phase"], "cargo");
    assert_eq!(
        feat_receipt["detail"],
        "build scripts and procedural macros need an explicit configured compilation"
    );
    assert!(feat_receipt["hint"].as_str().unwrap().contains("--request"), "{feat_receipt}");

    // 3. Missing `--proof-dir` names the path and suggests `cargo anneal init`.
    fs::create_dir_all(project.path().join("crate_ok/src")).unwrap();
    fs::create_dir_all(project.path().join("crate_ok/proof")).unwrap();
    fs::write(
        project.path().join("crate_ok/Cargo.toml"),
        "[package]\nname = \"ok_demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(project.path().join("crate_ok/src/lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    let dummy_sysroot = project.path().join("dummy-sysroot");
    fs::create_dir(&dummy_sysroot).unwrap();
    let dummy_capture = project.path().join("dummy-capture");
    let dummy_lean = project.path().join("dummy-lean");
    fs::write(&dummy_capture, b"stub\n").unwrap();
    fs::write(&dummy_lean, b"stub\n").unwrap();
    let missing_proof_dir = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--manifest-path",
            "crate_ok/Cargo.toml",
            "--proof-dir",
            "crate_ok/missing-proof",
            "--capture",
        ])
        .arg(&dummy_capture)
        .arg("--sysroot")
        .arg(&dummy_sysroot)
        .arg("--lean")
        .arg(&dummy_lean)
        .output()
        .unwrap();
    assert_result(&missing_proof_dir, 2, "", "");
    let proof_receipt: serde_json::Value =
        serde_json::from_slice(&missing_proof_dir.stdout).unwrap();
    assert_eq!(proof_receipt["phase"], "proof");
    assert!(
        proof_receipt["detail"].as_str().unwrap().contains("cannot inspect proof directory"),
        "{proof_receipt}"
    );
    assert!(
        proof_receipt["hint"].as_str().unwrap().contains("cargo anneal init"),
        "{proof_receipt}"
    );

    // 4. Missing capture tool emits setup/explicit-tool guidance.
    let missing_explicit = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--manifest-path",
            "crate_ok/Cargo.toml",
            "--proof-dir",
            "crate_ok/proof",
            "--capture",
            "absent-capture",
            "--sysroot",
        ])
        .arg(&dummy_sysroot)
        .arg("--lean")
        .arg(&dummy_lean)
        .output()
        .unwrap();
    assert_result(&missing_explicit, 2, "", "");
    let explicit_receipt: serde_json::Value =
        serde_json::from_slice(&missing_explicit.stdout).unwrap();
    assert_eq!(explicit_receipt["phase"], "capture-tool");
    assert!(
        explicit_receipt["hint"].as_str().unwrap().contains("`--capture`"),
        "{explicit_receipt}"
    );

    capture_and_tool_hints::check_capture_and_tool_failure_hints(project.path());
}
