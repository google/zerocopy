// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Flag validation, `stdlib_crate` conflict, and early-failure taint
//! checks for `--allow-unstable-feature`.

use super::*;

pub(super) fn allow_unstable_feature_flag_validates_names_and_conflicts() {
    let project = tempfile::tempdir().unwrap();
    std::fs::write(project.path().join("lib.rs"), b"pub fn id(x: u8) -> u8 { x }\n").unwrap();
    for bad in [
        &["verify", "--request", "r.json", "--allow-unstable-feature", "*"][..],
        &["verify", "--request", "r.json", "--allow-unstable-feature", "Doc_cfg"][..],
        &["verify", "--request", "r.json", "--allow-unstable-feature", "doc_cfg,"][..],
        &["verify", "--request", "r.json", "--allow-unstable-feature=doc-cfg"][..],
        &[
            "verify",
            "--allow-unstable-feature",
            "doc_cfg",
            "rustc",
            "lib.rs",
            "--crate-name",
            "core",
            "--stdlib-crate",
            "core",
            "--select",
            "id",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ][..],
    ] {
        let output = command(Route::Direct, project.path()).args(bad).output().unwrap();
        assert_result(&output, 2, "", "error:");
        assert!(output.stdout.is_empty(), "{bad:?}: {output:?}");
    }
}

pub(super) fn allow_unstable_feature_flag_marks_early_failure_receipt_tainted() {
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    std::fs::write(&request, b"not JSON\n").unwrap();
    let mut cmd = command(Route::Direct, project.path());
    cmd.args([
        "verify",
        "--format",
        "json",
        "--allow-unstable-feature",
        "doc_cfg",
        "--allow-sorry-in-proof",
        "--request",
    ])
    .arg(&request);
    #[cfg(not(feature = "setup"))]
    cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let output = cmd.output().unwrap();
    assert_result(&output, 1, "", "--allow-unstable-feature");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        receipt["taint_reasons"],
        serde_json::json!(["sorry_in_proof", "unmodeled_unstable_features"]),
        "{receipt}"
    );
    assert_eq!(receipt["status"], "unsupported", "{receipt}");
}

pub(super) fn allow_unstable_feature_conflicts_with_stdlib_crate_request() {
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    std::fs::write(
        &request,
        br#"{
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "lib.rs",
                "crate_name": "core",
                "source_files": ["lib.rs"],
                "stdlib_crate": "core"
            },
            "scope": {"kind": "selected_unit", "roots": ["id"]},
            "proof": {"source_root": ".", "sources": []}
        }"#,
    )
    .unwrap();
    std::fs::write(project.path().join("lib.rs"), b"pub fn id(x: u8) -> u8 { x }\n").unwrap();
    let mut cmd = command(Route::Direct, project.path());
    cmd.args(["verify", "--format", "json", "--allow-unstable-feature", "doc_cfg", "--request"])
        .arg(&request);
    #[cfg(not(feature = "setup"))]
    cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let output = cmd.output().unwrap();
    assert_result(&output, 2, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["status"], "tool_failed", "{receipt}");
    assert_eq!(receipt["phase"], "request", "{receipt}");
    assert!(receipt["detail"].as_str().unwrap().contains("stdlib_crate"), "{receipt}");
}
