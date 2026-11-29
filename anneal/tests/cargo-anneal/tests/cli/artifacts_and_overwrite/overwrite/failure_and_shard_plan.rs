// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Failure cleanup and shard-plan tests for `--overwrite-artifacts`.

use super::super::*;

/// An earlier run's success evidence (`result.json`, `lean-lib/`) never
/// survives a later failing `--overwrite-artifacts` run.
pub(super) fn overwrite_artifacts_drops_earlier_success_evidence_on_failure() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let destination = project.path().join("evidence");
    fs::create_dir_all(destination.join("lean-lib/Proof")).unwrap();
    fs::write(destination.join(".cargo-anneal-artifacts"), "cargo-anneal verification artifacts\n")
        .unwrap();
    fs::write(destination.join("result.json"), b"{\"status\":\"crate_verified\"}").unwrap();
    fs::write(destination.join("lean-lib/Proof/Proof.olean"), b"olean").unwrap();
    let mut child = command(Route::Direct, project.path());
    child
        .args(["verify", "--format", "json", "--request"])
        .arg(&request)
        .arg("--artifacts")
        .arg(&destination)
        .arg("--overwrite-artifacts");
    #[cfg(not(feature = "setup"))]
    child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let output = child.output().unwrap();
    assert_result(&output, 1, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["phase"], "request", "{receipt}");
    assert_eq!(receipt["artifacts"].as_str(), destination.to_str(), "{receipt}");
    assert!(!destination.join("result.json").exists());
    assert!(!destination.join("lean-lib").exists());
    assert!(destination.join(".cargo-anneal-artifacts").is_file());
}

/// A run that stages every early entry, including a `--verify-shard-plan`
/// snapshot (`expected-shard-plan.json`), leaves a retained directory that a
/// rerun with `--overwrite-artifacts` must still recognize and replace.
pub(super) fn overwrite_artifacts_replaces_retained_shard_plan_snapshot() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    for (name, contents) in [
        ("lib.rs", include_str!("../../../../../../trusted/cargo-anneal/assets/scalar/lib.rs")),
        (
            "request.json",
            include_str!("../../../../../../trusted/cargo-anneal/assets/scalar/request.json"),
        ),
        (
            "Spec.lean",
            include_str!("../../../../../../trusted/cargo-anneal/assets/scalar/Spec.lean"),
        ),
        (
            "Proof.lean",
            include_str!("../../../../../../trusted/cargo-anneal/assets/scalar/Proof.lean"),
        ),
    ] {
        fs::write(project.path().join(name), contents).unwrap();
    }
    let plan = project.path().join("anneal-shards.json");
    fs::write(
        &plan,
        serde_json::json!({
            "schema_version": 1,
            "sharded": false,
            "scope": "crate",
            "shard_min_bodies": 0,
            "shard_max_bodies": 0,
            "shard_max_ast_nodes": 0,
            "total_bodies": 0,
            "total_shards": 0,
            "id_tree_sha256": null,
            "shards": [],
        })
        .to_string(),
    )
    .unwrap();
    let destination = project.path().join("evidence");
    // Nonexistent tool paths stop the run at `capture-tool`, after the
    // request and shard plan are staged, without any compiler or Lean.
    let run = |overwrite: bool| {
        let mut child = command(Route::Direct, project.path());
        child
            .args(["verify", "--format", "json", "--request"])
            .arg(project.path().join("request.json"))
            .arg("--verify-shard-plan")
            .arg(&plan)
            .arg("--artifacts")
            .arg(&destination)
            .args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        if overwrite {
            child.arg("--overwrite-artifacts");
        }
        let output = child.output().unwrap();
        let receipt: serde_json::Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|e| panic!("{e}: {output:?}"));
        (output, receipt)
    };
    let (output, receipt) = run(false);
    assert_result(&output, 2, "", "");
    assert_eq!(receipt["phase"], "capture-tool", "{receipt}");
    assert_eq!(receipt["artifacts"].as_str(), destination.to_str(), "{receipt}");
    assert!(destination.join("expected-shard-plan.json").is_file());
    assert!(destination.join("request.json").is_file());
    fs::write(destination.join("expected-shard-plan.json"), b"earlier").unwrap();

    let (output, receipt) = run(true);
    assert_result(&output, 2, "", "");
    assert_eq!(receipt["phase"], "capture-tool", "{receipt}");
    assert_eq!(receipt["artifacts"].as_str(), destination.to_str(), "{receipt}");
    assert_eq!(
        fs::read(destination.join("expected-shard-plan.json")).unwrap(),
        fs::read(&plan).unwrap()
    );
}
