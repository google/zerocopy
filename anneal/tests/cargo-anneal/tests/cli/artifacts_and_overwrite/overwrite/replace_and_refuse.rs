// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Replacement and input-protection rules for `--overwrite-artifacts`.

use super::super::*;

pub(super) fn overwrite_artifacts_replaces_only_earlier_artifacts() {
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
pub(super) fn overwrite_artifacts_refuses_destinations_holding_inputs() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let destination = project.path().join("ev");
    fs::create_dir_all(destination.join("rust")).unwrap();
    fs::write(destination.join(".cargo-anneal-artifacts"), "cargo-anneal verification artifacts\n")
        .unwrap();
    let lib = include_str!("../../../../../../trusted/cargo-anneal/assets/scalar/lib.rs");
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
