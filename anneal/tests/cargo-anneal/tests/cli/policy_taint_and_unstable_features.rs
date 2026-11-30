// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Host policy conflicts, taint reporting, explicit tool paths without
//! `setup`, and `--allow-unstable-feature`.

#[path = "policy_taint_and_unstable_features/fast_check.rs"]
mod fast_check;
#[path = "policy_taint_and_unstable_features/host_policy.rs"]
mod host_policy;
#[path = "policy_taint_and_unstable_features/taint.rs"]
mod taint;
#[path = "policy_taint_and_unstable_features/unstable_features.rs"]
mod unstable_features;

use super::*;

#[cfg(not(feature = "setup"))]
#[test]
fn verify_without_setup_feature_requires_explicit_tool_paths() {
    use std::fs;

    let project = tempfile::tempdir().unwrap();
    let rust = project.path().join("rust");
    fs::create_dir(&rust).unwrap();
    fs::write(rust.join("lib.rs"), b"pub fn zero() -> u64 { 0 }\n").unwrap();
    let request = project.path().join("request.json");
    fs::write(
        &request,
        serde_json::to_vec(&serde_json::json!({
            "schema_version": 1,
            "compilation": {
                "source_root": rust,
                "crate_root": "lib.rs",
                "crate_name": "fixture",
                "edition": "2024",
                "target": "x86_64-unknown-linux-gnu",
                "source_files": ["lib.rs"]
            },
            "scope": {"kind": "crate"},
            "proof": {"source_root": "unused", "sources": []}
        }))
        .unwrap(),
    )
    .unwrap();

    for route in [Route::Direct, Route::Cargo] {
        for extra in [&[][..], &["--capture", "cap", "--sysroot", "sys"], &["--lean", "lean"]] {
            let mut cmd = command(route, project.path());
            cmd.arg("verify").arg("--request").arg(&request).args(extra);
            let output = cmd.output().unwrap();
            assert_result(&output, 2, "", "error:");
            assert!(output.stdout.is_empty(), "{output:?}");
        }
    }
}

fn mk_minimal_request(d: &Path) -> std::path::PathBuf {
    let r = d.join("src");
    std::fs::create_dir(&r).unwrap();
    std::fs::write(r.join("lib.rs"), b"pub fn z() -> u64 { 0 }\n").unwrap();
    let req = d.join("req.json");
    std::fs::write(
        &req,
        serde_json::to_vec(&serde_json::json!({
            "schema_version": 1,
            "compilation": {
                "source_root": r, "crate_root": "lib.rs", "crate_name": "f",
                "edition": "2024", "target": "x86_64-unknown-linux-gnu", "source_files": ["lib.rs"]
            },
            "scope": {"kind": "crate"},
            "proof": {"source_root": "unused", "sources": []}
        }))
        .unwrap(),
    )
    .unwrap();
    req
}

#[cfg(not(feature = "setup"))]
#[test]
fn explicit_tool_path_matrix_without_setup_pinpoints_missing_flags() {
    let d = tempfile::tempdir().unwrap();
    let req = mk_minimal_request(d.path());
    let req_s = req.to_str().unwrap();
    let req_msg = "explicit --capture, --sysroot, and --lean tool paths are required when built without the `setup` feature";
    let sp_msg = "explicit --capture and --sysroot tool paths are required when built without the `setup` feature";
    let cases: &[(&[&str], &str)] = &[
        (&["verify", "--request", req_s], "missing --capture, --sysroot, --lean;"),
        (&["verify", "--request", req_s], req_msg),
        (&["verify", "--request", req_s, "--capture", "c", "--sysroot", "s"], "missing --lean;"),
        (&["verify", "--request", req_s, "--lean", "l"], "missing --capture, --sysroot;"),
        (
            &["verify", "--request", req_s, "--capture", "c"],
            "`--capture` and `--sysroot` are ABI-paired",
        ),
        (
            &["verify", "--request", req_s, "--sysroot", "s"],
            "`--capture` and `--sysroot` are ABI-paired",
        ),
        (
            &["verify", "--request", req_s, "--capture", "c", "--lean", "l"],
            "`--capture` and `--sysroot` are ABI-paired",
        ),
        (
            &["verify", "--request", req_s, "--sysroot", "s", "--lean", "l"],
            "`--capture` and `--sysroot` are ABI-paired",
        ),
        (
            &["verify", "--fast-check", "--request", req_s, "--capture", "c", "--sysroot", "s"],
            "missing --lean;",
        ),
        (&["shard-plan", "--request", req_s], "missing --capture, --sysroot;"),
        (&["shard-plan", "--request", req_s], sp_msg),
        (
            &["shard-plan", "--request", req_s, "--capture", "c"],
            "`--capture` and `--sysroot` are ABI-paired",
        ),
        (
            &["shard-plan", "--request", req_s, "--sysroot", "s"],
            "`--capture` and `--sysroot` are ABI-paired",
        ),
    ];
    for route in [Route::Direct, Route::Cargo] {
        for &(args, nd) in cases {
            let out = command(route, d.path()).args(args).output().unwrap();
            assert!(out.status.code() == Some(2) && out.stdout.is_empty(), "{args:?}: {out:?}");
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(err.contains(nd), "{route:?} {args:?} missing {nd:?}:\n{err}");
        }
    }
}

#[test]
fn tool_path_pairing_allow_unpinned_and_prestage_validation() {
    let d = tempfile::tempdir().unwrap();
    let req = mk_minimal_request(d.path());
    let req_s = req.to_str().unwrap();
    let cap_file = d.path().join("cap");
    let sys_file = d.path().join("sysf");
    let cap_dir = d.path().join("capd");
    let sys_dir = d.path().join("sysd");
    let lean_file = d.path().join("lean");
    std::fs::write(&cap_file, b"").unwrap();
    std::fs::write(&sys_file, b"").unwrap();
    std::fs::write(&lean_file, b"").unwrap();
    std::fs::create_dir(&cap_dir).unwrap();
    std::fs::create_dir(&sys_dir).unwrap();
    for route in [Route::Direct, Route::Cargo] {
        for (args, nd) in [
            (
                &["shard-plan", "--request", req_s, "--capture", "c"][..],
                "`--capture` and `--sysroot` are ABI-paired",
            ),
            (
                &["shard-plan", "--request", req_s, "--sysroot", "s"],
                "`--capture` and `--sysroot` are ABI-paired",
            ),
            (
                &[
                    "verify",
                    "--request",
                    req_s,
                    "--allow-unpinned-lean",
                    "--capture",
                    "c",
                    "--sysroot",
                    "s",
                ],
                "`--allow-unpinned-lean` requires an explicit `--lean <BIN>` path",
            ),
        ] {
            let out = command(route, d.path()).args(args).output().unwrap();
            assert!(out.status.code() == Some(2) && out.stdout.is_empty(), "{args:?}: {out:?}");
            assert!(String::from_utf8_lossy(&out.stderr).contains(nd), "{args:?}");
        }
        let (miss_c, miss_s) = (d.path().join("miss-cap"), d.path().join("miss-sys"));
        let miss_s_err = std::fs::metadata(&miss_s).unwrap_err().to_string();
        for (cap, sys, ph, needles) in [
            (
                miss_c.as_path(),
                sys_dir.as_path(),
                "capture-tool",
                &["cannot inspect", "miss-cap"][..],
            ),
            (
                cap_dir.as_path(),
                sys_dir.as_path(),
                "capture-tool",
                &["expected a regular file", "capd"],
            ),
            (cap_file.as_path(), miss_s.as_path(), "sysroot", &[miss_s_err.as_str()]),
            (
                cap_file.as_path(),
                sys_file.as_path(),
                "sysroot",
                &["sysroot path is not a directory", "sysf"],
            ),
        ] {
            let out = command(route, d.path())
                .args(["verify", "--format", "json", "--request", req_s, "--capture"])
                .arg(cap)
                .arg("--sysroot")
                .arg(sys)
                .arg("--lean")
                .arg(&lean_file)
                .output()
                .unwrap();
            assert_result(&out, 2, "", "");
            let rec: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert!(rec["status"] == "tool_failed" && rec["phase"] == ph, "{rec}");
            let det = rec["detail"].as_str().unwrap_or("");
            for nd in needles {
                assert!(det.contains(nd), "{rec}");
            }
        }
    }
}

#[cfg(feature = "setup")]
#[test]
fn setup_subcommand_fails_closed_on_missing_or_corrupt_local_archive() {
    let d = tempfile::tempdir().unwrap();
    let missing = d.path().join("missing-archive.tar.zst");
    let corrupt = d.path().join("corrupt-archive.tar.zst");
    std::fs::write(&corrupt, b"not a tar.zst archive").unwrap();
    for route in [Route::Direct, Route::Cargo] {
        for (archive, extra) in
            [(&missing, &[][..]), (&missing, &["--clear-old", "-q"]), (&corrupt, &[][..])]
        {
            let out = command(route, d.path())
                .env("XDG_CACHE_HOME", d.path())
                .env("HOME", d.path())
                .args(["setup", "--local-archive"])
                .arg(archive)
                .args(extra)
                .output()
                .unwrap();
            assert_result(&out, 1, "", "failed to install Anneal toolchain");
            assert!(out.stdout.is_empty(), "{route:?}: {out:?}");
        }
    }
}
