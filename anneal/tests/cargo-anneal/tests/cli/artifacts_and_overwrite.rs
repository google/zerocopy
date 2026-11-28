// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--artifacts` destinations, early failure receipts, and
//! `--overwrite-artifacts`.
//!
//! This module holds the early failure receipt test. `destinations` holds
//! the `--artifacts` destination tests, and `overwrite` holds the
//! `--overwrite-artifacts` tests.

use super::*;

#[path = "artifacts_and_overwrite/destinations.rs"]
mod destinations;
#[path = "artifacts_and_overwrite/overwrite.rs"]
mod overwrite;

#[test]
fn early_verification_failures_have_versioned_receipts() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let existing = project.path().join("existing");
    fs::create_dir(&existing).unwrap();
    fs::write(existing.join("keep"), b"caller evidence").unwrap();
    for route in [Route::Direct, Route::Cargo] {
        for phase in ["staging", "retention"] {
            let mut child = command(route, project.path());
            child.args(["verify", "--format", "json"]).arg("--request").arg(&request);
            #[cfg(not(feature = "setup"))]
            child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
            if phase == "staging" {
                child.env("TMPDIR", project.path().join("missing-temp"));
            } else {
                child.arg("--artifacts").arg(&existing);
            }
            let output = child.output().unwrap();
            assert_result(&output, 2, "", "");
            assert!(output.stderr.is_empty(), "{output:?}");
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["schema_version"], 3, "{receipt}");
            assert_eq!(receipt["taint_reasons"], serde_json::json!([]));
            assert!(receipt.get("tainted").is_none(), "{receipt}");
            assert_eq!(receipt["status"], "tool_failed");
            assert_eq!(receipt["phase"], phase);
            assert_eq!(fs::read(existing.join("keep")).unwrap(), b"caller evidence");
            assert_eq!(fs::read_dir(&existing).unwrap().count(), 1);
        }
    }
}
