// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `--max-inspector-output-bytes` validation and end-to-end bound tests.

use super::*;

#[test]
fn max_inspector_output_bytes_validates_bounds_and_propagates_to_verify() {
    let project = tempfile::tempdir().unwrap();
    for route in [Route::Direct, Route::Cargo] {
        for subargs in [&["verify", "--help"][..], &["verify", "rustc", "--help"][..]] {
            let mut cmd = command(route, project.path());
            cmd.args(subargs);
            let output = cmd.output().unwrap();
            assert_eq!(output.status.code(), Some(0), "{route:?} {subargs:?}: {output:?}");
            let stdout = String::from_utf8_lossy(&output.stdout);
            assert!(stdout.contains("--max-inspector-output-bytes"), "{route:?} {subargs:?}");
        }

        for bad in ["0", "1073741825", "-1", "not-a-number"] {
            let flag = format!("--max-inspector-output-bytes={bad}");
            let mut cmd = command(route, project.path());
            cmd.args(["verify", "--request", "request.json", &flag]);
            let output = cmd.output().unwrap();
            assert_result(&output, 2, "", "");
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(stderr.contains("max-inspector-output-bytes"), "{route:?} bad={bad}: {stderr}");
        }
    }

    // End-to-end propagation through `verify`: configure a fake unpinned Lean
    // toolchain whose inspector run writes a 256-byte `result.json`. Under
    // `--max-inspector-output-bytes 64`, Door 1 rejects `result.json` with the
    // size-cap error and `audit` hint; raising `--max-inspector-output-bytes`
    // to `4096` admits the 256-byte file past Door 1 into protocol parsing.
    #[cfg(unix)]
    {
        let project = tempfile::tempdir().unwrap();
        let root = project.path();
        let (fake_lean, fake_capture, sysroot) = write_fake_unpinned_toolchain(root, ":");

        let run_verify_with_cap = |cap_bytes: &str| -> serde_json::Value {
            let mut cmd = command(Route::Direct, root);
            cmd.args([
                "verify",
                "--format",
                "json",
                "--no-cache",
                "--allow-unpinned-lean",
                "--allow-unsandboxed-elaboration",
                "--capture",
                fake_capture.to_str().unwrap(),
                "--sysroot",
                sysroot.to_str().unwrap(),
                "--lean",
                fake_lean.to_str().unwrap(),
                "--max-inspector-output-bytes",
                cap_bytes,
                "rustc",
                "lib.rs",
                "--crate-name",
                "demo",
                "--select",
                "id",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ]);
            let output = cmd.output().unwrap();
            assert_eq!(output.status.code(), Some(2), "cap={cap_bytes}: {output:?}");
            serde_json::from_slice(&output.stdout).unwrap()
        };

        let small_receipt = run_verify_with_cap("64");
        assert_eq!(small_receipt["status"], "tool_failed", "{small_receipt}");
        assert_eq!(small_receipt["phase"], "audit", "{small_receipt}");
        let small_detail = small_receipt["detail"].as_str().unwrap();
        assert!(small_detail.contains("exceeds size cap (256 > 64 bytes)"), "{small_receipt}");
        let small_hint = small_receipt["hint"].as_str().unwrap();
        assert!(small_hint.contains("--max-inspector-output-bytes"), "{small_receipt}");

        let raised_receipt = run_verify_with_cap("4096");
        assert_eq!(raised_receipt["status"], "tool_failed", "{raised_receipt}");
        assert_eq!(raised_receipt["phase"], "audit", "{raised_receipt}");
        let raised_detail = raised_receipt["detail"].as_str().unwrap();
        assert!(!raised_detail.contains("exceeds size cap"), "{raised_receipt}");
        assert!(
            raised_detail.contains("unexpected inspector protocol response"),
            "{raised_receipt}"
        );
        assert!(raised_receipt["hint"].is_null(), "{raised_receipt}");
    }
}
