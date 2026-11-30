// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The NDJSON comparator's bounds on exported-name depth and length.

use super::*;

#[cfg(unix)]
#[test]
fn verify_ndjson_comparator_rejects_over_depth_and_over_length_exported_names() {
    use std::{fs, os::unix::fs::PermissionsExt};
    use anneal_testkit::SyntheticNdjsonSysroot;
    use cargo_anneal::ndjson_comparator::{
        MAX_NAME_BYTES, MAX_NAME_DEPTH, PINNED_INIT_PRIMITIVES, PINNED_SYSTEM_PLATFORM_DECLS,
        STANDARD_PERMITTED_AXIOMS,
    };

    let project = tempfile::tempdir().unwrap();
    let root = project.path();
    fs::write(root.join("lib.rs"), b"pub fn id(x: u8) -> u8 { x }\n").unwrap();
    fs::write(root.join("Spec.lean"), b"prelude\n").unwrap();
    fs::write(root.join("Proof.lean"), b"prelude\n").unwrap();
    let sysroot = root.join("rust-sysroot");
    fs::create_dir_all(&sysroot).unwrap();

    let harness = SyntheticNdjsonSysroot::new(
        root,
        &PINNED_INIT_PRIMITIVES,
        &STANDARD_PERMITTED_AXIOMS,
        &PINNED_SYSTEM_PLATFORM_DECLS,
    )
    .unwrap();

    let fake_capture = root.join("fake-capture");
    let cap_script = concat!(
        "#!/bin/sh\nset -eu\nout_dir=''\n",
        "while [ \"$#\" -gt 0 ]; do [ \"$1\" = '--out-dir' ] && { shift; out_dir=\"$1\"; }; shift; done\n",
        "mkdir -p \"$out_dir\"\n",
        "printf '%s\\n' '{\"schema_version\":5,\"compiler\":{\"commit\":\"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"},\"configuration\":{\"crate_root\":\"lib.rs\",\"crate_name\":\"demo\",\"crate_type\":\"lib\",\"panic\":\"unwind\",\"overflow_checks\":false,\"target\":\"x86_64-unknown-linux-gnu\",\"edition\":\"2024\",\"cfg\":[],\"env\":{}},\"source_files\":[],\"census\":[],\"selected\":[],\"program\":{\"scope\":{\"kind\":\"selected_unit\",\"roots\":[\"id\"]},\"bodies\":[]}}' > \"$out_dir/capture.json\"\n",
        "printf 'prelude\\n' > \"$out_dir/Captured.lean\"\nprintf '{\"status\":\"captured\"}\\n'\n",
    );
    fs::write(&fake_capture, cap_script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    let run_verify = |depth: usize, seg: &str| -> std::process::Output {
        harness.set_name_chain(depth, seg).unwrap();
        let (cap, sys, ln) = (
            fake_capture.to_str().unwrap(),
            sysroot.to_str().unwrap(),
            harness.lean_bin().to_str().unwrap(),
        );
        command(Route::Direct, root)
            .args([
                "verify", "--format", "json", "--no-cache", "--allow-unpinned-lean",
                "--allow-unsandboxed-elaboration", "--capture", cap, "--sysroot", sys, "--lean", ln,
                "rustc", "lib.rs", "--crate-name", "demo", "--select", "id",
                "--spec-file", "Spec=Spec.lean", "--proof-file", "Proof=Proof.lean",
            ])
            .output()
            .unwrap()
    };

    let ok_out = run_verify(MAX_NAME_DEPTH, "a");
    assert_eq!(ok_out.status.code(), Some(0), "{ok_out:?}");
    let ok_receipt: serde_json::Value = serde_json::from_slice(&ok_out.stdout).unwrap();
    assert_eq!(ok_receipt["status"], "tainted_selected_unit_verified", "{ok_receipt}");
    assert_eq!(ok_receipt["audit"]["auditMode"], "ndjson_comparator", "{ok_receipt}");

    let depth_msg = format!("name exceeds maximum depth ({MAX_NAME_DEPTH} components)");
    let len_msg = format!("name exceeds maximum length ({MAX_NAME_BYTES} bytes)");
    for (label, depth, seg, expected_diag) in [
        ("over-depth", MAX_NAME_DEPTH + 1, "a".to_owned(), depth_msg.as_str()),
        ("over-length", 1, "c".repeat(MAX_NAME_BYTES + 1), len_msg.as_str()),
    ] {
        let out = run_verify(depth, &seg);
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let receipt: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(receipt["status"], "proof_failed", "{label}: {receipt}");
        assert_eq!(receipt["phase"], "audit", "{label}: {receipt}");
        assert!(receipt["detail"].as_str().unwrap().contains(expected_diag), "{label}: {receipt}");
        assert!(!harness.kernels_ran(), "{label}: kernels ran despite rejected name");
    }
}
