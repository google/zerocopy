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

fn run_sp(route: Route, dir: &Path, args: &str) -> std::process::Output {
    command(route, dir).args(args.split_whitespace()).output().unwrap()
}

fn chk_sp_err(route: Route, dir: &Path, args: &str, code: i32, err_k: &str) {
    let out = run_sp(route, dir, args);
    assert_result(&out, code, "", err_k);
    assert!(out.stdout.is_empty(), "{out:?}");
}

#[test]
fn shard_plan_cli_bounds_check_drift_and_write_guards() {
    use std::os::unix::fs::PermissionsExt as _;
    let d = tempfile::tempdir().unwrap();
    let dp = d.path();
    fs::write(dp.join("lib.rs"), b"pub fn f() {}\n").unwrap();
    fs::write(dp.join("Spec.lean"), b"").unwrap();
    fs::write(dp.join("Proof.lean"), b"").unwrap();
    fs::create_dir_all(dp.join("sys")).unwrap();
    fs::create_dir_all(dp.join("dir_target")).unwrap();
    let req = r#"{"schema_version":1,"compilation":{"source_root":".","crate_root":"lib.rs","crate_name":"demo","source_files":["lib.rs"]},"scope":{"kind":"crate"},"proof":{"source_root":".","sources":[{"module":"Spec","path":"Spec.lean","role":"specification"},{"module":"Proof","path":"Proof.lean","role":"proof"}]}}"#;
    fs::write(dp.join("r.json"), req).unwrap();
    #[cfg(not(feature = "setup"))]
    chk_sp_err(Route::Direct, dp, "shard-plan --request r.json", 2, "explicit --capture");
    for rt in [Route::Direct, Route::Cargo] {
        chk_sp_err(rt, dp, "shard-plan", 2, "specify one of");
    }
    let tool = if cfg!(feature = "setup") { "" } else { "--capture c --sysroot s" };
    for (extra, msg) in [
        ("--request r.json --write a --check b", "cannot be used with"),
        ("--request r.json --manifest-path Cargo.toml", "cannot be used with"),
        ("--request r.json --capture c", "ABI-paired"),
        (&format!("--request r.json {tool} --shard-max-bodies 0"), "at least 1"),
        (&format!("--request r.json {tool} --shard-max-ast-nodes 0"), "at least 1"),
    ] {
        chk_sp_err(Route::Direct, dp, &format!("shard-plan {extra}"), 2, msg);
    }
    let cap = dp.join("cap");
    let script = "#!/bin/sh\nset -eu\nout=''\nwhile [ \"$#\" -gt 0 ]; do\n  if [ \"$1\" = '--out-dir' ]; then shift; out=\"$1\"; fi\n  shift\ndone\nmkdir -p \"$out\"\ncat > \"$out/capture.json\" <<'J'\n{\"schema_version\":5,\"compiler\":{\"commit\":\"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"},\"configuration\":{\"crate_root\":\"lib.rs\",\"crate_name\":\"demo\",\"crate_type\":\"lib\",\"panic\":\"unwind\",\"overflow_checks\":false,\"target\":\"x86_64-unknown-linux-gnu\",\"edition\":\"2024\",\"cfg\":[],\"env\":{}},\"source_files\":[],\"census\":[],\"selected\":[],\"program\":{\"scope\":{\"kind\":\"crate\"},\"bodies\":[{},{}]}}\nJ\nprintf '{\"status\":\"captured\"}\\n'\n";
    fs::write(&cap, script).unwrap();
    fs::set_permissions(&cap, fs::Permissions::from_mode(0o755)).unwrap();
    let base = "shard-plan --request r.json --capture ./cap --sysroot sys --shard-min-bodies 10";
    chk_sp_err(Route::Direct, dp, &format!("{base} --check missing.json"), 2, "shard-plan failed");
    chk_sp_err(Route::Direct, dp, &format!("{base} --write dir_target"), 2, "not a regular file");
    fs::write(dp.join("bad.json"), b"not json").unwrap();
    chk_sp_err(Route::Direct, dp, &format!("{base} --check bad.json"), 1, "invalid shard plan");
    let ok_plan = r#"{"schema_version":1,"sharded":false,"scope":"crate","shard_min_bodies":10,"shard_max_bodies":20,"shard_max_ast_nodes":2500,"total_bodies":2,"total_shards":0,"id_tree_sha256":null,"shards":[]}"#;
    let one_shard = r#"[{"shard_idx":0,"capture_module":"C","proof_module":"P","num_bodies":2,"has_cycle":false,"oversized_scc":false,"callee_shards":[],"global_def_id_range":[0,2],"identities":[]}]"#;
    let shard_patch = format!(r#""shards":{one_shard}"#);
    for (old, new, want) in [
        (r#""schema_version":1"#, r#""schema_version":2"#, "schema_version 2"),
        (r#""sharded":false"#, r#""sharded":true"#, "sharded: expected true, got false"),
        (r#""scope":"crate""#, r#""scope":"unit""#, "scope: expected"),
        (r#""total_bodies":2"#, r#""total_bodies":9"#, "total_bodies: expected 9, got 2"),
        (r#""total_shards":0"#, r#""total_shards":3"#, "total_shards: expected 3, got 0"),
        (r#""id_tree_sha256":null"#, r#""id_tree_sha256":"x""#, "id_tree_sha256: expected"),
        (r#""shards":[]"#, shard_patch.as_str(), "missing shard 0"),
    ] {
        fs::write(dp.join("p.json"), ok_plan.replacen(old, new, 1)).unwrap();
        chk_sp_err(Route::Direct, dp, &format!("{base} --check p.json"), 1, want);
    }
}

#[test]
fn verify_shard_plan_validation_and_receipt_out_aliases() {
    let d = tempfile::tempdir().unwrap();
    let dp = d.path();
    let req_bytes = br#"{"schema_version":1,"compilation":{"source_root":".","crate_root":"lib.rs","crate_name":"demo","source_files":["lib.rs"]},"scope":{"kind":"crate"},"proof":{"source_root":".","sources":[]}}"#;
    let v2_bytes = br#"{"schema_version":2,"sharded":false,"scope":"crate","shard_min_bodies":1,"shard_max_bodies":1,"shard_max_ast_nodes":1,"total_bodies":0,"total_shards":0,"id_tree_sha256":null,"shards":[]}"#;
    fs::write(dp.join("lib.rs"), b"pub fn f() {}\n").unwrap();
    fs::write(dp.join("r.json"), req_bytes).unwrap();
    fs::write(dp.join("bad.json"), b"not json").unwrap();
    fs::write(dp.join("v2.json"), v2_bytes).unwrap();
    fs::create_dir_all(dp.join("ro_dir")).unwrap();
    let tools =
        if cfg!(feature = "setup") { "" } else { "--capture cap --sysroot sys --lean lean" };
    for (cargo, extra, code, phase, detail) in [
        (false, "--verify-shard-plan missing.json", 2, "shard-plan", ""),
        (false, "--verify-shard-plan bad.json", 1, "shard-plan", "invalid shard plan"),
        (false, "--verify-shard-plan v2.json", 1, "shard-plan", "schema_version 2"),
        (false, "--receipt-out r.json", 2, "receipt-out", "aliases verification"),
        (true, "--receipt-out r.json", 2, "receipt-out", "aliases verification"),
        (false, "--receipt-out ro_dir", 2, "receipt-out", "regular file"),
        (
            true,
            "--verify-shard-plan v2.json --receipt-out v2.json",
            2,
            "receipt-out",
            "aliases verification",
        ),
    ] {
        let rt = if cargo { Route::Cargo } else { Route::Direct };
        let out = run_sp(rt, dp, &format!("verify --format json --request r.json {tools} {extra}"));
        assert_result(&out, code, "", "");
        assert!(out.stderr.is_empty(), "{out:?}");
        let r: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let st = if code == 1 { "unsupported" } else { "tool_failed" };
        assert_eq!((r["status"].as_str(), r["phase"].as_str()), (Some(st), Some(phase)), "{r}");
        assert!(r["detail"].as_str().unwrap().contains(detail), "{r}");
    }
    assert_eq!(fs::read(dp.join("r.json")).unwrap(), req_bytes);
    assert_eq!(fs::read(dp.join("v2.json")).unwrap(), v2_bytes);
    assert!(dp.join("ro_dir").is_dir());
}
