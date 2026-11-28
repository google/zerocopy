// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--overwrite-artifacts` replacement and input-protection rules.

use super::*;

#[test]
fn overwrite_artifacts_replaces_only_earlier_artifacts() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let destination = project.path().join("evidence");
    let run = |route: Route, overwrite: bool| {
        let mut child = command(route, project.path());
        child
            .args(["verify", "--format", "json"])
            .arg("--request")
            .arg(&request)
            .arg("--artifacts")
            .arg(&destination);
        if overwrite {
            child.arg("--overwrite-artifacts");
        }
        #[cfg(not(feature = "setup"))]
        child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let output = child.output().unwrap();
        let receipt: serde_json::Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|e| panic!("{e}: {output:?}"));
        (output, receipt)
    };
    // The rejected request needs no compiler or Lean process, yet retains
    // its (empty) evidence directory each time.
    for route in [Route::Direct, Route::Cargo] {
        let (output, receipt) = run(route, true);
        assert_result(&output, 1, "", "");
        assert_eq!(receipt["phase"], "request", "{receipt}");
        assert_eq!(receipt["artifacts"].as_str(), destination.to_str());
        assert!(destination.is_dir());
        // Without the flag, the existing destination is still refused.
        let (output, receipt) = run(route, false);
        assert_result(&output, 2, "", "");
        assert_eq!(receipt["phase"], "retention", "{receipt}");
        assert!(receipt["detail"].as_str().unwrap().contains("--overwrite-artifacts"), "{receipt}");
    }
    // An earlier artifact entry is replaced; no staging siblings remain.
    fs::write(destination.join("request.json"), b"earlier").unwrap();
    let (output, _) = run(Route::Direct, true);
    assert_result(&output, 1, "", "");
    assert!(!destination.join("request.json").exists());
    let names: Vec<_> = fs::read_dir(project.path())
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|n| n.contains("anneal-"))
        .collect();
    assert!(names.is_empty(), "{names:?}");
    // A foreign entry blocks replacement before staging.
    fs::write(destination.join("notes.txt"), b"caller notes").unwrap();
    let (output, receipt) = run(Route::Direct, true);
    assert_result(&output, 2, "", "");
    assert_eq!(receipt["phase"], "retention", "{receipt}");
    assert!(receipt["detail"].as_str().unwrap().contains("notes.txt"), "{receipt}");
    assert_eq!(fs::read(destination.join("notes.txt")).unwrap(), b"caller notes");
    #[cfg(unix)]
    {
        let link = project.path().join("evidence-link");
        let target = project.path().join("link-target");
        fs::create_dir(&target).unwrap();
        std::os::unix::fs::symlink(&target, &link).unwrap();
        let mut child = command(Route::Direct, project.path());
        child
            .args(["verify", "--format", "json"])
            .arg("--request")
            .arg(&request)
            .arg("--artifacts")
            .arg(&link)
            .arg("--overwrite-artifacts");
        #[cfg(not(feature = "setup"))]
        child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let output = child.output().unwrap();
        assert_result(&output, 2, "symlink", "");
        assert!(fs::symlink_metadata(&link).unwrap().is_symlink());
        assert_eq!(fs::read_dir(&target).unwrap().count(), 0);
    }
}

/// `--overwrite-artifacts` never deletes the caller's inputs: a destination
/// holding the `--request` file, or a source root that a readable request
/// declares, is refused before staging and left untouched.
#[test]
fn overwrite_artifacts_refuses_destinations_holding_inputs() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let destination = project.path().join("ev");
    fs::create_dir_all(destination.join("rust")).unwrap();
    fs::write(destination.join(".cargo-anneal-artifacts"), "cargo-anneal verification artifacts\n")
        .unwrap();
    let lib = include_str!("../../../../../trusted/cargo-anneal/assets/scalar/lib.rs");
    fs::write(destination.join("rust/lib.rs"), lib).unwrap();
    let inner_request = destination.join("request.json");
    fs::write(&inner_request, b"not JSON\n").unwrap();
    let outer_request = project.path().join("outer.json");
    fs::write(
        &outer_request,
        serde_json::json!({
            "schema_version": 1,
            "compilation": {
                "source_root": "ev/rust",
                "crate_root": "lib.rs",
                "crate_name": "scalar",
                "source_files": ["lib.rs"],
            },
            "scope": {"kind": "selected_unit", "roots": ["zero"]},
            "proof": {"source_root": ".", "sources": []},
        })
        .to_string(),
    )
    .unwrap();
    for request in [&inner_request, &outer_request] {
        let mut child = command(Route::Direct, project.path());
        child
            .args(["verify", "--format", "json", "--request"])
            .arg(request)
            .arg("--artifacts")
            .arg(&destination)
            .arg("--overwrite-artifacts")
            .args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let output = child.output().unwrap();
        assert_result(&output, 2, "", "");
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["phase"], "retention", "{receipt}");
        assert!(receipt["detail"].as_str().unwrap().contains("verification input"), "{receipt}");
        assert_eq!(fs::read(&inner_request).unwrap(), b"not JSON\n");
        assert_eq!(fs::read_to_string(destination.join("rust/lib.rs")).unwrap(), lib);
    }
}

/// An earlier run's success evidence (`result.json`, `lean-lib/`) never
/// survives a later failing `--overwrite-artifacts` run.
#[test]
fn overwrite_artifacts_drops_earlier_success_evidence_on_failure() {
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
#[test]
fn overwrite_artifacts_replaces_retained_shard_plan_snapshot() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    for (name, contents) in [
        ("lib.rs", include_str!("../../../../../trusted/cargo-anneal/assets/scalar/lib.rs")),
        (
            "request.json",
            include_str!("../../../../../trusted/cargo-anneal/assets/scalar/request.json"),
        ),
        ("Spec.lean", include_str!("../../../../../trusted/cargo-anneal/assets/scalar/Spec.lean")),
        (
            "Proof.lean",
            include_str!("../../../../../trusted/cargo-anneal/assets/scalar/Proof.lean"),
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
