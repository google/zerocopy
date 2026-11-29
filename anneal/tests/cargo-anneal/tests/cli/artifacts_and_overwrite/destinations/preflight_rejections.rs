// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unclaimable `--artifacts` preflight and human-verdict rejection checks.

use std::{fs, path::PathBuf};

use tempfile::TempDir;

use super::*;

pub(super) fn check_unclaimable_preflight() -> (TempDir, PathBuf) {
    let project = tempfile::tempdir().unwrap();
    let directory = project.path().join("existing-directory");
    fs::create_dir(&directory).unwrap();
    fs::write(directory.join("keep"), b"caller evidence").unwrap();
    let file = project.path().join("existing-file");
    fs::write(&file, b"caller file").unwrap();
    // Relative destinations resolve against the working directory, which
    // `command` sets to `project`.
    let base_destinations = [
        (directory.clone(), "already exists"),
        (PathBuf::from("existing-directory"), "already exists"),
        (file.clone(), "already exists"),
        (project.path().join("missing-parent/out"), "artifact destination parent"),
        (file.join("out"), "artifact destination parent"),
        (project.path().join("missing-parent/."), "must end in a new directory name"),
    ];
    #[cfg(unix)]
    let unix_destinations = {
        let dangling = project.path().join("dangling-link");
        std::os::unix::fs::symlink(project.path().join("absent-target"), &dangling).unwrap();
        // With a trailing separator, `lstat` follows the link but `mkdir`
        // still refuses it.
        vec![(PathBuf::from("dangling-link/"), "already exists"), (dangling, "already exists")]
    };
    #[cfg(not(unix))]
    let unix_destinations: [(PathBuf, &str); 0] = [];
    let destinations: Vec<_> = base_destinations.into_iter().chain(unix_destinations).collect();
    // A missing request and a missing temp parent would each fail later
    // phases. The receipt must still name retention, showing the destination
    // was rejected before staging, request parsing, capture, or Lean.
    let missing_tmp = project.path().join("missing-temp");
    for route in [Route::Direct, Route::Cargo] {
        for (destination, detail) in &destinations {
            let mut child = command(route, project.path());
            child
                .env("TMPDIR", &missing_tmp)
                .arg("verify")
                .args(["--format", "json"])
                .arg("--request")
                .arg(project.path().join("missing-request"))
                .arg("--artifacts")
                .arg(destination);
            #[cfg(not(feature = "setup"))]
            child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
            let output = child.output().unwrap();
            assert_result(&output, 2, "", "");
            assert!(output.stderr.is_empty(), "{output:?}");
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["schema_version"], 3, "{receipt}");
            assert_eq!(receipt["status"], "tool_failed", "{receipt}");
            assert_eq!(receipt["phase"], "retention", "{receipt}");
            assert!(receipt["detail"].as_str().unwrap().contains(detail), "{receipt}");
            assert!(receipt.get("artifacts").is_none(), "{receipt}");
            assert!(!missing_tmp.exists());
        }
    }
    // Default human verdict card + `--receipt-out` also honor `--artifacts`
    // preflight rejection before staging.
    let receipt_file = project.path().join("preflight-receipt.json");
    let mut human_child = command(Route::Direct, project.path());
    human_child
        .env_remove("CARGO_TERM_COLOR")
        .env_remove("CLICOLOR_FORCE")
        .env_remove("FORCE_COLOR")
        .env("TMPDIR", &missing_tmp)
        .arg("verify")
        .arg("--request")
        .arg(project.path().join("missing-request"))
        .arg("--artifacts")
        .arg(&directory)
        .arg("--receipt-out")
        .arg(&receipt_file);
    #[cfg(not(feature = "setup"))]
    human_child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let human_out = human_child.output().unwrap();
    assert_result(
        &human_out,
        2,
        "[FAIL] VERIFICATION FAILED (tool_failed in phase `retention`, exit 2)",
        "",
    );
    let written_receipt: serde_json::Value =
        serde_json::from_slice(&fs::read(&receipt_file).unwrap()).unwrap();
    assert_eq!(written_receipt["status"], "tool_failed", "{written_receipt}");
    assert_eq!(written_receipt["phase"], "retention", "{written_receipt}");
    assert!(written_receipt.get("artifacts").is_none(), "{written_receipt}");
    assert!(!missing_tmp.exists());

    assert_eq!(fs::read(directory.join("keep")).unwrap(), b"caller evidence");
    assert_eq!(fs::read_dir(&directory).unwrap().count(), 1);
    assert_eq!(fs::read(&file).unwrap(), b"caller file");
    assert!(!project.path().join("missing-parent").exists());
    assert!(!project.path().join("absent-target").exists());
    (project, directory)
}
