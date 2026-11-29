// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Argument validation, reserved module checks, and missing-shards guards.

use std::path::Path;

use super::*;

/// Verifies `--shard-max-bodies 0`, reserved authored module rejection,
/// and fail-closed rejection when capture omits `capture_shards.json`.
pub(super) fn check_sharding_guards_and_missing_shards(
    project_dir: &Path,
    fake_capture: &Path,
    sysroot: &Path,
    fake_lean: &Path,
) {
    // 1. `--shard-max-bodies 0` fails argument parsing with exit code 2.
    let zero_max = command(Route::Direct, project_dir)
        .args([
            "verify",
            "--shard-max-bodies",
            "0",
            "--request",
            "request.json",
        ])
        .output()
        .unwrap();
    assert_result(&zero_max, 2, "", "value must be at least 1");

    // 2. Authored `Captured.*` and `Expected.*` submodules are reserved.
    for (flag, arg) in [
        ("--proof-file", "Captured.Shard_000=Bad.lean"),
        ("--proof-file", "Expected.Claim=Bad.lean"),
        ("--spec-file", "Captured.Spec=Bad.lean"),
    ] {
        let out = command(Route::Direct, project_dir)
            .args([
                "verify",
                "--format",
                "json",
                "--capture",
                fake_capture.to_str().unwrap(),
                "--sysroot",
                sysroot.to_str().unwrap(),
                "--lean",
                fake_lean.to_str().unwrap(),
                "rustc",
                "lib.rs",
                "--crate-name",
                "demo",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
                flag,
                arg,
            ])
            .output()
            .unwrap();
        assert_result(&out, 1, "", "");
        let receipt: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(receipt["status"], "unsupported", "{receipt}");
        assert_eq!(receipt["phase"], "proof", "{receipt}");
        assert!(
            receipt["detail"].as_str().unwrap_or("").contains("reserved proof module"),
            "{receipt}"
        );
    }

    // 3. Emitting > `--shard-min-bodies` bodies without shards fails closed.
    let missing_shards = command(Route::Direct, project_dir)
        .args([
            "verify",
            "--format",
            "json",
            "--shard-min-bodies",
            "1",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "rustc",
            "lib.rs",
            "--crate-name",
            "demo",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ])
        .output()
        .unwrap();
    assert_result(&missing_shards, 2, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&missing_shards.stdout).unwrap();
    assert_eq!(receipt["status"], "tool_failed", "{receipt}");
    assert_eq!(receipt["phase"], "capture", "{receipt}");
    assert!(
        receipt["detail"].as_str().unwrap_or("").contains("without capture_shards.json"),
        "{receipt}"
    );
}
