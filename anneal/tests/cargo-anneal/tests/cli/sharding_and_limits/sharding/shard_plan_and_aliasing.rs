// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `shard-plan` round-trip, drift rejection, and `--receipt-out` aliasing.

use std::{fs, path::Path};

use super::*;

/// Verifies `shard-plan --write`/`--check`, `--verify-shard-plan` drift
/// rejection, and fail-closed `--receipt-out` aliasing guards.
pub(super) fn check_shard_plan_and_receipt_aliasing(
    project_dir: &Path,
    fake_capture: &Path,
    sysroot: &Path,
    fake_lean: &Path,
) {
    // 4. `shard-plan --write` / `--check` and `--verify-shard-plan` checks.
    let req_path = project_dir.join("request.json");
    fs::write(
        &req_path,
        serde_json::to_vec(&serde_json::json!({
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "lib.rs",
                "crate_name": "demo",
                "source_files": ["lib.rs"]
            },
            "scope": { "kind": "crate" },
            "proof": {
                "source_root": ".",
                "sources": [
                    { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                    { "module": "Proof", "path": "Proof.lean", "role": "proof" }
                ]
            }
        }))
        .unwrap(),
    )
    .unwrap();
    let plan_path = project_dir.join("anneal-shards.json");
    let write_plan = command(Route::Direct, project_dir)
        .args([
            "shard-plan",
            "--request",
            req_path.to_str().unwrap(),
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--shard-min-bodies",
            "10",
            "--write",
            plan_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_result(&write_plan, 0, "\"sharded\": false", "wrote shard plan");

    let check_ok = command(Route::Cargo, project_dir)
        .args([
            "shard-plan",
            "--request",
            req_path.to_str().unwrap(),
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--shard-min-bodies",
            "10",
            "--check",
            plan_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_result(&check_ok, 0, "\"total_bodies\": 2", "");

    let check_drift = command(Route::Direct, project_dir)
        .args([
            "shard-plan",
            "--request",
            req_path.to_str().unwrap(),
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--shard-min-bodies",
            "5",
            "--check",
            plan_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_result(&check_drift, 1, "", "shard-plan mismatch");

    let verify_drift = command(Route::Direct, project_dir)
        .args([
            "verify",
            "--format",
            "json",
            "--request",
            req_path.to_str().unwrap(),
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "--shard-min-bodies",
            "5",
            "--verify-shard-plan",
            plan_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_result(&verify_drift, 2, "", "");
    let drift_receipt: serde_json::Value = serde_json::from_slice(&verify_drift.stdout).unwrap();
    assert!(
        drift_receipt["detail"].as_str().unwrap_or("").contains("shard-plan mismatch"),
        "{drift_receipt}"
    );

    // 5. `--receipt-out` aliasing `--verify-shard-plan` fails closed (exit 2)
    //    without modifying the shard plan on disk.
    let plan_before = fs::read(&plan_path).unwrap();
    let alias_out = command(Route::Direct, project_dir)
        .args([
            "verify",
            "--format",
            "json",
            "--request",
            req_path.to_str().unwrap(),
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "--verify-shard-plan",
            plan_path.to_str().unwrap(),
            "--receipt-out",
            plan_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_result(&alias_out, 2, "", "");
    let alias_receipt: serde_json::Value = serde_json::from_slice(&alias_out.stdout).unwrap();
    assert_eq!(alias_receipt["phase"], "receipt-out", "{alias_receipt}");
    assert!(
        alias_receipt["detail"].as_str().unwrap_or("").contains("aliases verification input"),
        "{alias_receipt}"
    );
    assert_eq!(fs::read(&plan_path).unwrap(), plan_before);
}
