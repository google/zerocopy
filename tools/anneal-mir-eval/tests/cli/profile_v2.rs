// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! MIR profile v2 dispatch, strict v1 rejection, and `assert` UB versus
//! unsupported outcomes.

use super::*;

#[test]
fn cli_profile_v2_auto_dispatch_strict_v1_and_raw_ptr_probe() {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    let dir = TempDir(
        std::env::temp_dir().join(format!("anneal-mir-eval-probe-shape-{}", std::process::id())),
    );
    fs::create_dir_all(&dir.0).unwrap();
    let json_path = dir.0.join("probe_shape.json");
    fs::write(
        &json_path,
        r#"{
            "scope": { "kind": "selected_unit", "roots": ["demo::raw_ptr"] },
            "pointer_width_bits": 64,
            "mir_profile_version": 2,
            "bodies": [
                {
                    "arg_count": 1,
                    "is_unsafe": false,
                    "identity": "rust-path-v1::demo::raw_ptr",
                    "local_tys": [
                        { "kind": "unit" },
                        {
                            "kind": "raw_ptr",
                            "mutability": "shared",
                            "pointee": { "kind": "int", "width": "i32", "signed": false }
                        }
                    ],
                    "blocks": [{
                        "statements": [],
                        "terminator": { "kind": "ret" }
                    }]
                }
            ]
        }"#,
    )
    .unwrap();
    let p = json_path.to_str().unwrap();

    // `--strict-v1` explicitly rejects `mir_profile_version == 2` (`exit 3`).
    let strict_probe = Command::new(bin_path())
        .args(["probe", p, "--body", "demo::raw_ptr", "--cases", "8", "--strict-v1"])
        .output()
        .unwrap();
    assert_eq!(strict_probe.status.code(), Some(3));
    let strict_probe_err = String::from_utf8_lossy(&strict_probe.stderr);
    assert!(strict_probe_err.contains("strict Profile v1"), "{strict_probe_err}");

    // Auto-selection (and `--profile-v2`) probes Profile v2 `RawPtr` inputs
    // cleanly.
    for extra in [&[][..], &["--profile-v2"][..]] {
        let mut cmd = Command::new(bin_path());
        cmd.args(["probe", p, "--body", "demo::raw_ptr", "--cases", "8"]).args(extra);
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("unsupported_param_shape=false"),
            "expected unsupported_param_shape=false in stdout: {stdout}"
        );
    }
}

#[test]
fn cli_profile_v2_assert_ub_vs_unsupported_and_strict_v1_rejection() {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    let dir =
        TempDir(std::env::temp_dir().join(format!("anneal-mir-eval-term-{}", std::process::id())));
    fs::create_dir_all(&dir.0).unwrap();
    let json_path = dir.0.join("v2_assert.json");
    fs::write(
        &json_path,
        r#"{
            "scope": { "kind": "selected_unit", "roots": ["demo::bounds", "demo::null_chk"] },
            "pointer_width_bits": 64,
            "mir_profile_version": 2,
            "bodies": [
                {
                    "arg_count": 0,
                    "is_unsafe": false,
                    "identity": "rust-path-v1::demo::bounds",
                    "local_tys": [{ "kind": "unit" }],
                    "blocks": [{
                        "statements": [],
                        "terminator": {
                            "kind": "assert",
                            "cond": {
                                "kind": "constant",
                                "ty": { "kind": "bool" },
                                "lit": { "kind": "scalar", "bits": "0" }
                            },
                            "expected": true,
                            "msg": { "kind": "bounds_check" },
                            "target": 0,
                            "unwind": "terminate"
                        }
                    }]
                },
                {
                    "arg_count": 0,
                    "is_unsafe": false,
                    "identity": "rust-path-v1::demo::null_chk",
                    "local_tys": [{ "kind": "unit" }],
                    "blocks": [{
                        "statements": [],
                        "terminator": {
                            "kind": "assert",
                            "cond": {
                                "kind": "constant",
                                "ty": { "kind": "bool" },
                                "lit": { "kind": "scalar", "bits": "0" }
                            },
                            "expected": true,
                            "msg": { "kind": "null_ptr_deref" },
                            "target": 0,
                            "unwind": "continue"
                        }
                    }]
                }
            ]
        }"#,
    )
    .unwrap();
    let p = json_path.to_str().unwrap();

    // `--strict-v1` fails closed (`exit 3`).
    let strict_flag = Command::new(bin_path())
        .args(["eval", p, "--body", "demo::bounds", "--strict-v1"])
        .output()
        .unwrap();
    assert_eq!(
        strict_flag.status.code(),
        Some(3),
        "{}",
        String::from_utf8_lossy(&strict_flag.stderr)
    );

    // Profile v2 panicking `Assert(BoundsCheck)` fails closed with `exit 3`
    // (`Unsupported`).
    let bounds =
        Command::new(bin_path()).args(["eval", p, "--body", "demo::bounds"]).output().unwrap();
    assert_eq!(bounds.status.code(), Some(3), "{}", String::from_utf8_lossy(&bounds.stdout));

    // Profile v2 `Assert(NullPtrDeref)` faults `exit 2` (`Undefined`) with
    // `model_only_unreplayed` witness class.
    let null_chk =
        Command::new(bin_path()).args(["eval", p, "--body", "demo::null_chk"]).output().unwrap();
    assert_eq!(null_chk.status.code(), Some(2), "{}", String::from_utf8_lossy(&null_chk.stdout));
    let null_out = String::from_utf8_lossy(&null_chk.stdout);
    assert!(null_out.contains("model_only_unreplayed"), "{null_out}");

    let probe_null =
        Command::new(bin_path()).args(["probe", p, "--body", "demo::null_chk"]).output().unwrap();
    assert_eq!(probe_null.status.code(), Some(2));
    let probe_out = String::from_utf8_lossy(&probe_null.stdout);
    assert!(probe_out.contains("(replayable=0, model_only_unreplayed=1)"), "{probe_out}");
    assert!(probe_out.contains("class=model_only_unreplayed"), "{probe_out}");
}
