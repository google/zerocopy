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
fn seed_guard_pkg() -> tempfile::TempDir {
    use std::{fs, os::unix::fs::PermissionsExt};
    let p = tempfile::tempdir().unwrap();
    let d = p.path();
    for f in ["Spec.lean", "Proof.lean", "Bad.lean"] {
        fs::write(d.join(f), "").unwrap();
    }
    fs::write(d.join("lib.rs"), "pub fn f() -> u64 { 0 }\n").unwrap();
    fs::write(d.join("lean"), "#!/bin/sh\nexit 0\n").unwrap();
    fs::create_dir(d.join("sysroot")).unwrap();
    fs::set_permissions(d.join("lean"), fs::Permissions::from_mode(0o755)).unwrap();
    let cap = "#!/bin/sh\nset -eu\ndir=$(dirname \"$0\")\nout=''\nwhile [ \"$#\" -gt 0 ]; do\n  if [ \"$1\" = '--out-dir' ]; then shift; out=\"$1\"; fi\n  shift\ndone\nmkdir -p \"$out\"\n: > \"$out/Captured.lean\"\ncat > \"$out/capture.json\" <<'J'\n{\"schema_version\":5,\"compiler\":{\"commit\":\"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"},\"configuration\":{\"crate_root\":\"lib.rs\",\"crate_name\":\"demo\",\"crate_type\":\"lib\",\"panic\":\"unwind\",\"overflow_checks\":false,\"target\":\"x86_64-unknown-linux-gnu\",\"edition\":\"2024\",\"cfg\":[],\"env\":{}},\"source_files\":[],\"census\":[],\"selected\":[],\"program\":{\"scope\":{\"kind\":\"crate\"},\"bodies\":[{},{}]}}\nJ\nif [ -e \"$dir/shard_dir\" ]; then mkdir -p \"$out/capture_shards.json\"; elif [ -e \"$dir/shards.json\" ]; then cp \"$dir/shards.json\" \"$out/capture_shards.json\"; fi\nif [ -e \"$dir/Shard_000.lean\" ]; then mkdir -p \"$out/Captured\" && cp \"$dir/Shard_000.lean\" \"$out/Captured/\"; fi\nprintf '{\"status\":\"captured\"}\\n'\n";
    fs::write(d.join("cap"), cap).unwrap();
    fs::set_permissions(d.join("cap"), fs::Permissions::from_mode(0o755)).unwrap();
    p
}

fn valid_shards(cap_sha: &str) -> serde_json::Value {
    let z = "0".repeat(64);
    serde_json::json!({
        "schema_version": 1, "scope": "crate", "total_bodies": 2, "total_sccs": 2,
        "cyclic_sccs": 0, "total_shards": 1, "is_lean_module": true, "id_tree_sha256": z,
        "shards": [{"shard_idx": 0, "capture_module": "Captured.Shard_000", "proof_module": "Proof.Shard_000", "capture_sha256": cap_sha, "num_bodies": 2, "ast_nodes": 10, "has_cycle": false, "oversized_scc": false, "scc_ids": [0, 1], "callee_shards": [], "global_def_id_range": [0, 1], "identities": ["demo::a", "demo::b"]}]
    })
}

const RUSTC: &str =
    "rustc lib.rs --crate-name demo --spec-file Spec=Spec.lean --proof-file Proof=Proof.lean";

fn cap_err(
    d: &Path,
    args: &[&str],
    sl: (Option<&[u8]>, Option<&[u8]>),
    exp: (i32, &str, &str),
    pat: &str,
) {
    use std::fs;
    for f in ["shards.json", "shard_dir", "Shard_000.lean"] {
        let _ = fs::remove_file(d.join(f));
    }
    if sl.0 == Some(b"DIR") {
        fs::write(d.join("shard_dir"), b"").unwrap();
    } else if let Some(b) = sl.0 {
        fs::write(d.join("shards.json"), b).unwrap();
    }
    if let Some(lb) = sl.1 {
        fs::write(d.join("Shard_000.lean"), lb).unwrap();
    }
    let base = "verify --format json --capture ./cap --sysroot sysroot --lean lean".split(' ');
    let o = command(Route::Direct, d).args(base).args(args).output().unwrap();
    let v: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
    assert!(
        o.status.code() == Some(exp.0)
            && v["status"] == exp.1
            && v["phase"] == exp.2
            && v["detail"].as_str().unwrap_or("").contains(pat),
        "{pat}: {v}"
    );
}

#[test]
fn guards_reserved_modules_and_shard_cli_bounds() {
    let p = seed_guard_pkg();
    let d = p.path();
    for rt in [Route::Direct, Route::Cargo] {
        for (a, pat) in [
            ("verify --shard-max-bodies 0 --request req.json", "value must be at least 1"),
            ("verify --shard-max-ast-nodes 0 --request req.json", "value must be at least 1"),
            ("verify --shard-max-bodies abc --request req.json", "invalid integer: abc"),
            ("shard-plan --shard-max-bodies 0 --request req.json", "value must be at least 1"),
            ("shard-plan --shard-max-ast-nodes 0 --request req.json", "value must be at least 1"),
            ("shard-plan --shard-max-ast-nodes abc --request req.json", "invalid integer: abc"),
        ] {
            let o = command(rt, d).args(a.split(' ')).output().unwrap();
            let err = String::from_utf8_lossy(&o.stderr);
            assert!(
                o.status.code() == Some(2) && o.stdout.is_empty() && err.contains(pat),
                "{o:?}"
            );
        }
    }
    let mods = "Captured Expected Trusted.X Anneal.X Init.X Std.X Lean.X Lake.X TrustedBoundary SpecPreflight";
    for (i, m) in mods.split(' ').enumerate() {
        let fl = if i % 2 == 0 { "--spec-file" } else { "--proof-file" };
        let mp = format!("{m}=Bad.lean");
        let a: Vec<&str> = RUSTC.split(' ').chain([fl, mp.as_str()]).collect();
        cap_err(d, &a, (None, None), (1, "unsupported", "proof"), "reserved proof module");
    }
    std::fs::write(d.join("req.json"), r#"{"schema_version":1,"compilation":{"source_root":".","crate_root":"lib.rs","crate_name":"demo","source_files":["lib.rs"]},"scope":{"kind":"crate"},"proof":{"source_root":".","sources":[{"module":"Trusted.Bad","path":"Bad.lean","role":"proof"}]}}"#).unwrap();
    let req = ["--shard-min-bodies", "10", "--request", "req.json"];
    cap_err(d, &req, (None, None), (1, "unsupported", "proof"), "reserved proof module");
}

#[test]
fn guards_rejects_malformed_capture_shards_json() {
    use serde_json::{Value, json};
    type Case = (fn(&mut Value), &'static str);
    let p = seed_guard_pkg();
    let d = p.path();
    let base: Vec<&str> = ["--shard-min-bodies", "1"].into_iter().chain(RUSTC.split(' ')).collect();
    cap_err(
        d,
        &base,
        (Some(b"{"), None),
        (2, "tool_failed", "capture"),
        "invalid capture_shards.json",
    );
    let cases: &[Case] = &[
        (|v| v["schema_version"] = 2.into(), "unsupported capture_shards.json schema_version"),
        (|v| v["scope"] = "selected:demo::f".into(), "disagrees with requested scope"),
        (|v| v["is_lean_module"] = false.into(), "module`-mode shards"),
        (|v| v["total_bodies"] = 1.into(), "total_bodies 1 disagrees"),
        (|v| v["total_shards"] = 2.into(), "total_shards 2 disagrees"),
        (|v| v["id_tree_sha256"] = "bad".into(), "invalid id_tree_sha256"),
        (|v| v["total_sccs"] = 3.into(), "invalid total_sccs 3"),
        (|v| v["cyclic_sccs"] = 3.into(), "cyclic_sccs 3 exceeds"),
        (|v| v["shards"][0]["shard_idx"] = 1.into(), "out of order"),
        (|v| v["shards"][0]["capture_module"] = "Proof.Shard_000".into(), "capture_module"),
        (|v| v["shards"][0]["proof_module"] = "Captured.Shard_000".into(), "proof_module"),
        (|v| v["shards"][0]["capture_sha256"] = "bad".into(), "invalid capture_sha256"),
        (|v| v["shards"][0]["num_bodies"] = 1.into(), "mismatches 2 identities"),
        (|v| v["shards"][0]["scc_ids"] = json!([0, 0]), "duplicates scc_id 0"),
        (|v| v["shards"][0]["scc_ids"] = json!([5]), "out-of-range scc_id 5"),
        (|v| v["shards"][0]["global_def_id_range"] = json!([0, 0]), "global_def_id_range"),
        (|v| v["shards"][0]["callee_shards"] = json!([0]), "imports non-earlier shard 0"),
    ];
    for &(edit, pat) in cases {
        let mut s = valid_shards(&"0".repeat(64));
        edit(&mut s);
        let b = serde_json::to_vec(&s).unwrap();
        cap_err(d, &base, (Some(&b), None), (2, "tool_failed", "capture"), pat);
    }
}

#[test]
fn guards_rejects_capture_shards_disk_and_digest_mismatches() {
    let p = seed_guard_pkg();
    let d = p.path();
    let empty_sha = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    let sb_zero = serde_json::to_vec(&valid_shards(&"0".repeat(64))).unwrap();
    let sb_real = serde_json::to_vec(&valid_shards(empty_sha)).unwrap();
    for (min, sb, lbytes, pat) in [
        ("1", Some(&b"DIR"[..]), None, "capture_shards.json must be a regular file"),
        ("2", Some(&sb_zero[..]), None, "emitted for 2 bodies (<= --shard-min-bodies=2)"),
        ("0", Some(&sb_zero[..]), None, "No such file or directory"),
        ("0", Some(&sb_zero[..]), Some(&b""[..]), "digest mismatch"),
        ("0", Some(&sb_real[..]), Some(&b""[..]), "Proof.IdTree digest"),
    ] {
        let a: Vec<&str> =
            ["--shard-min-bodies", min].into_iter().chain(RUSTC.split(' ')).collect();
        cap_err(d, &a, (sb, lbytes), (2, "tool_failed", "capture"), pat);
    }
}
