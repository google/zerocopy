// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `rustc`-mode staging and proof modules, and request `--env` binding.

use super::*;

#[path = "rustc_mode_and_env/capture_manifest.rs"]
mod capture_manifest;
#[path = "rustc_mode_and_env/env_request.rs"]
mod env_request;

#[cfg(unix)]
#[test]
fn rustc_mode_stages_symlinks_strict_roles_and_rejects_fifos() {
    use std::{fs, os::unix::fs::symlink};

    let project = tempfile::tempdir().unwrap();
    let cas = project.path().join("cas");
    fs::create_dir(&cas).unwrap();
    fs::write(cas.join("a.rs"), b"pub mod sub;\n").unwrap();
    fs::write(cas.join("b.rs"), b"pub fn zero() -> u64 { 0 }\n").unwrap();
    fs::write(cas.join("spec.lean"), b"-- spec\n").unwrap();
    fs::write(cas.join("proof.lean"), b"-- proof\n").unwrap();

    let runfiles = project.path().join("runfiles/crate/src");
    fs::create_dir_all(&runfiles).unwrap();
    symlink(cas.join("a.rs"), runfiles.join("lib.rs")).unwrap();
    symlink(cas.join("b.rs"), runfiles.join("sub.rs")).unwrap();
    symlink(cas.join("spec.lean"), runfiles.join("Contract.lean")).unwrap();
    symlink(cas.join("proof.lean"), runfiles.join("Spec.Helper.lean")).unwrap();

    let evidence = project.path().join("evidence");
    // Host flags passed both BEFORE and AFTER `rustc` must work.
    let output = command(Route::Direct, project.path())
        .args(["verify", "--format", "json"])
        .arg("--capture")
        .arg(project.path().join("missing-capture"))
        .arg("--sysroot")
        .arg(project.path())
        .arg("rustc")
        .arg(runfiles.join("lib.rs"))
        .args(["--crate-name", "sample", "--source-file"])
        .arg(runfiles.join("sub.rs"))
        .arg("--spec-file")
        .arg(format!("Contract={}", runfiles.join("Contract.lean").display()))
        .arg("--proof-file")
        .arg(format!("Spec.Helper={}", runfiles.join("Spec.Helper.lean").display()))
        .args([
            "--spec-decl",
            "Contract:StarnixEbpf.Contract.specs",
            "--theorem",
            "Spec.Helper:Proof.custom",
            "--lean",
        ])
        .arg(project.path().join("missing-lean"))
        .arg("--artifacts")
        .arg(&evidence)
        .output()
        .unwrap();
    assert_result(&output, 2, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["schema_version"], 3, "{receipt}");
    assert_eq!(receipt["phase"], "capture-tool", "{receipt}");
    let req: serde_json::Value =
        serde_json::from_slice(&fs::read(evidence.join("request.json")).unwrap()).unwrap();
    assert_eq!(req["compilation"]["source_root"], "rust");
    assert_eq!(req["compilation"]["crate_root"], "lib.rs");
    assert_eq!(req["compilation"]["source_files"], serde_json::json!(["lib.rs", "sub.rs"]));
    assert_eq!(req["proof"]["source_root"], "authored");
    assert_eq!(req["proof"]["specification_module"], "Contract");
    assert_eq!(req["proof"]["specification"], "StarnixEbpf.Contract.specs");
    assert_eq!(req["proof"]["theorem_module"], "Spec.Helper");
    assert_eq!(req["proof"]["theorem"], "Proof.custom");
    assert_eq!(
        req["proof"]["sources"],
        serde_json::json!([
            {"module": "Contract", "path": "Contract.lean", "role": "specification"},
            {"module": "Spec.Helper", "path": "Spec/Helper.lean", "role": "proof"},
        ])
    );

    // FIFO symlink target must fail immediately without hanging.
    let fifo = project.path().join("pipe.rs");
    assert!(Command::new("mkfifo").arg(&fifo).status().unwrap().success());
    let fifo_link = runfiles.join("fifo.rs");
    symlink(&fifo, &fifo_link).unwrap();
    let fifo_out = command(Route::Direct, project.path())
        .args(["verify", "--format", "json"])
        .arg("--capture")
        .arg(project.path().join("missing-capture"))
        .arg("--sysroot")
        .arg(project.path())
        .arg("--lean")
        .arg(project.path().join("missing-lean"))
        .arg("rustc")
        .arg(&fifo_link)
        .args(["--crate-name", "sample", "--spec-file"])
        .arg(format!("Spec={}", runfiles.join("Contract.lean").display()))
        .arg("--proof-file")
        .arg(format!("Proof={}", runfiles.join("Spec.Helper.lean").display()))
        .output()
        .unwrap();
    assert_result(&fifo_out, 1, "", "");
    let fifo_receipt: serde_json::Value = serde_json::from_slice(&fifo_out.stdout).unwrap();
    assert_eq!(fifo_receipt["status"], "unsupported");
    assert_eq!(fifo_receipt["phase"], "inputs");
}

#[test]
fn rustc_mode_rejects_reserved_or_mismatched_proof_modules_before_capture() {
    use std::fs;

    let project = tempfile::tempdir().unwrap();
    let lib = project.path().join("lib.rs");
    let spec = project.path().join("Spec.lean");
    let proof = project.path().join("Proof.lean");
    fs::write(&lib, b"pub fn zero() -> u64 { 0 }\n").unwrap();
    fs::write(&spec, b"-- spec\n").unwrap();
    fs::write(&proof, b"-- proof\n").unwrap();

    // Reserved module name (`Trusted`) must be rejected before capture.
    let reserved_out = command(Route::Direct, project.path())
        .args(["verify", "--format", "json", "rustc"])
        .arg(&lib)
        .args(["--crate-name", "sample", "--spec-file"])
        .arg(format!("Trusted={}", spec.display()))
        .arg("--proof-file")
        .arg(format!("Proof={}", proof.display()))
        .args([
            "--spec-decl",
            "Trusted:Trusted.specs",
            "--capture",
            "missing-capture",
            "--sysroot",
            "missing-sysroot",
            "--lean",
            "missing-lean",
        ])
        .output()
        .unwrap();
    assert_result(&reserved_out, 1, "", "");
    let reserved_receipt: serde_json::Value = serde_json::from_slice(&reserved_out.stdout).unwrap();
    assert_eq!(reserved_receipt["status"], "unsupported");
    assert_eq!(reserved_receipt["phase"], "proof");

    // Unknown `--spec-decl` module or role mismatch must be rejected early
    // before capture runs.
    for extra in [
        &["--spec-decl", "Missing:Missing.specs"][..],
        &["--theorem", "Missing:Missing.verify"][..],
        &["--spec-decl", "Proof:Proof.specs"][..],
        &["--theorem", "Spec:Spec.verify"][..],
    ] {
        let out = command(Route::Direct, project.path())
            .args(["verify", "--format", "json", "rustc"])
            .arg(&lib)
            .args(["--crate-name", "sample", "--spec-file"])
            .arg(format!("Spec={}", spec.display()))
            .arg("--proof-file")
            .arg(format!("Proof={}", proof.display()))
            .args(extra)
            .args([
                "--capture",
                "missing-capture",
                "--sysroot",
                "missing-sysroot",
                "--lean",
                "missing-lean",
            ])
            .output()
            .unwrap();
        assert_result(&out, 1, "", "");
        let receipt: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(receipt["status"], "unsupported", "{extra:?}: {receipt}");
        assert_eq!(receipt["phase"], "proof", "{extra:?}: {receipt}");
    }
}
