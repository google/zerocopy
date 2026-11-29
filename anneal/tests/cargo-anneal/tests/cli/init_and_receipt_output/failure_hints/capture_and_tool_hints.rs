// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Missing-tool and capture-envelope failure-receipt hint checks.

use super::super::*;

pub(super) fn check_capture_and_tool_failure_hints(project_path: &Path) {
    #[cfg(any(feature = "setup", unix))]
    use std::fs;
    #[cfg(not(any(feature = "setup", unix)))]
    let _ = project_path;

    #[cfg(feature = "setup")]
    {
        // Under `cargo test --workspace`, Cargo builds `anneal-rustc-capture`
        // beside `CARGO_BIN_EXE_cargo-anneal`; stage an isolated `cargo-anneal`
        // binary in an empty directory so sibling fallback cannot find it.
        let isolated_dir = project_path.join("isolated-bin");
        fs::create_dir(&isolated_dir).unwrap();
        let exe_name = Path::new(env!("CARGO_BIN_EXE_cargo-anneal-test-bin")).file_name().unwrap();
        let isolated_cli = isolated_dir.join(exe_name);
        if fs::hard_link(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"), &isolated_cli).is_err() {
            #[cfg(unix)]
            {
                let stage = Command::new("/bin/sh")
                    .arg("-ceu")
                    .arg("cp \"$1\" \"$2\"")
                    .arg("sh")
                    .arg(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"))
                    .arg(&isolated_cli)
                    .output()
                    .unwrap();
                assert_result(&stage, 0, "", "");
            }
            #[cfg(not(unix))]
            fs::copy(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"), &isolated_cli).unwrap();
        }
        let empty_cache = project_path.join("empty-cache");
        let missing_tools = Command::new(&isolated_cli)
            .current_dir(project_path)
            .env("XDG_CACHE_HOME", &empty_cache)
            .env("HOME", &empty_cache)
            .env_remove("ANNEAL_CAPTURE")
            .env_remove("ANNEAL_SYSROOT")
            .env_remove("ANNEAL_LEAN")
            .args([
                "verify",
                "--format",
                "json",
                "--manifest-path",
                "crate_ok/Cargo.toml",
                "--proof-dir",
                "crate_ok/proof",
            ])
            .output()
            .unwrap();
        assert_result(&missing_tools, 2, "", "");
        let tool_receipt: serde_json::Value =
            serde_json::from_slice(&missing_tools.stdout).unwrap();
        assert_eq!(tool_receipt["phase"], "capture-tool");
        assert!(tool_receipt["hint"].as_str().unwrap().contains("setup"), "{tool_receipt}");
    }

    // 5. Capture JSON envelope remains valid JSON in `detail` while `hint`
    //    explains Rust MIR bounds.
    #[cfg(unix)]
    {
        let fake_capture = project_path.join("fake-capture");
        let body = "#!/bin/sh\n\
            printf '%s\\n' '{\"status\":\"unsupported\",\"diagnostics\":[\"1 required obligations are unsupported\"],\"unsupported\":[{\"def_id\":3,\"path\":\"take_ref\",\"reason\":\"unsupported type: &\\u0027{erased} u64\"}]}'\n\
            exit 1\n";
        let stage = Command::new("/bin/sh")
            .arg("-ceu")
            .arg("printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"")
            .arg("sh")
            .arg(body)
            .arg(&fake_capture)
            .output()
            .unwrap();
        assert_result(&stage, 0, "", "");

        fs::write(project_path.join("crate_ok/proof/Spec.lean"), b"prelude\n").unwrap();
        fs::write(project_path.join("crate_ok/proof/Proof.lean"), b"prelude\n").unwrap();
        let sysroot = project_path.join("sysroot");
        fs::create_dir(&sysroot).unwrap();
        let fake_lean = project_path.join("fake-lean");
        fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();

        let cap_out = command(Route::Direct, project_path)
            .args([
                "verify",
                "--format",
                "json",
                "--manifest-path",
                "crate_ok/Cargo.toml",
                "--proof-dir",
                "crate_ok/proof",
                "--capture",
            ])
            .arg(&fake_capture)
            .arg("--sysroot")
            .arg(&sysroot)
            .arg("--lean")
            .arg(&fake_lean)
            .output()
            .unwrap();
        assert_result(&cap_out, 1, "", "");
        let cap_receipt: serde_json::Value = serde_json::from_slice(&cap_out.stdout).unwrap();
        assert_eq!(cap_receipt["phase"], "capture");
        let parsed_detail: serde_json::Value =
            serde_json::from_str(cap_receipt["detail"].as_str().unwrap()).unwrap();
        assert_eq!(parsed_detail["unsupported"][0]["path"], "take_ref");
        let hint = cap_receipt["hint"].as_str().unwrap();
        assert!(hint.contains("`take_ref`") && hint.contains("references"), "{cap_receipt}");
    }
}
