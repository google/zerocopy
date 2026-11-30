// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sharding guards for reserved modules, missing shards, and shard plans.

use super::*;

#[cfg(unix)]
#[path = "sharding/guards_and_capture.rs"]
mod guards_and_capture;
#[cfg(unix)]
#[path = "sharding/shard_plan_and_aliasing.rs"]
mod shard_plan_and_aliasing;

#[cfg(unix)]
#[test]
fn sharding_cli_guards_reserved_modules_missing_shards_and_shard_plan() {
    use std::fs;
    use std::os::unix::fs::PermissionsExt;

    let project = tempfile::tempdir().unwrap();
    fs::write(project.path().join("lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    fs::write(project.path().join("Spec.lean"), b"").unwrap();
    fs::write(project.path().join("Proof.lean"), b"").unwrap();
    fs::write(project.path().join("Bad.lean"), b"").unwrap();
    let sysroot = project.path().join("sysroot");
    fs::create_dir_all(&sysroot).unwrap();
    let fake_lean = project.path().join("lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();

    let fake_capture = project.path().join("fake-capture");
    let script = "#!/bin/sh\n\
        set -eu\n\
        out_dir=''\n\
        while [ \"$#\" -gt 0 ]; do\n\
          if [ \"$1\" = '--out-dir' ]; then shift; out_dir=\"$1\"; fi\n\
          shift\n\
        done\n\
        mkdir -p \"$out_dir\"\n\
        cat > \"$out_dir/capture.json\" <<'JSON'\n\
        {\n\
          \"schema_version\": 5,\n\
          \"compiler\": {\"commit\": \"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"},\n\
          \"configuration\": {\n\
            \"crate_root\": \"lib.rs\",\n\
            \"crate_name\": \"demo\",\n\
            \"crate_type\": \"lib\",\n\
            \"panic\": \"unwind\",\n\
            \"overflow_checks\": false,\n\
            \"target\": \"x86_64-unknown-linux-gnu\",\n\
            \"edition\": \"2024\",\n\
            \"cfg\": [],\n\
            \"env\": {}\n\
          },\n\
          \"source_files\": [],\n\
          \"census\": [],\n\
          \"selected\": [],\n\
          \"program\": {\"scope\": {\"kind\": \"crate\"}, \"bodies\": [{}, {}]}\n\
        }\n\
        JSON\n\
        printf '{\"status\":\"captured\"}\\n'\n";
    fs::write(&fake_capture, script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    guards_and_capture::check_sharding_guards_and_missing_shards(
        project.path(),
        &fake_capture,
        &sysroot,
        &fake_lean,
    );
    shard_plan_and_aliasing::check_shard_plan_and_receipt_aliasing(
        project.path(),
        &fake_capture,
        &sysroot,
        &fake_lean,
    );
}

#[test]
fn sharding_and_limit_cli_arg_bounds_and_conflicts_fail_with_exit_2() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let cases: &[(&[&str], &str)] = &[
        (&["verify", "--shard-max-ast-nodes", "0", "--request", "r"], "value must be at least 1"),
        (&["verify", "--shard-max-bodies", "abc", "--request", "r"], "invalid integer: abc"),
        (&["verify", "--shard-max-ast-nodes", "abc", "--request", "r"], "invalid integer: abc"),
        (&["verify", "--shard-min-bodies", "abc", "--request", "r"], "invalid digit"),
        (&["verify", "--lean-memory-mb", "0", "--request", "r"], "--lean-memory-mb"),
        (&["verify", "--child-timeout-secs", "0", "--request", "r"], "--child-timeout-secs"),
        (&["verify", "--child-timeout-secs", "86401", "--request", "r"], "--child-timeout-secs"),
        (&["verify", "--max-inspector-output-bytes", "0", "--request", "r"], "at least 1"),
        (&["shard-plan"], "specify one of"),
        (&["shard-plan", "--request", "r", "--manifest-path", "Cargo.toml"], "cannot be used with"),
        (&["shard-plan", "--request", "r", "--write", "a", "--check", "b"], "cannot be used with"),
        (&["shard-plan", "--request", "r", "--capture", "c"], "must be passed together"),
        (&["shard-plan", "--request", "r", "--sysroot", "s"], "must be passed together"),
        (&["shard-plan", "--request", "r", "--features", "f"], "cannot be used with"),
        (&["shard-plan", "--panic", "unwind"], "--manifest-path"),
    ];
    for (args, err) in cases {
        assert_result(&command(Route::Direct, d).args(*args).output().unwrap(), 2, "", err);
    }
    let co = command(Route::Cargo, d).arg("shard-plan").output().unwrap();
    assert_result(&co, 2, "", "specify one of");
}

#[cfg(unix)]
fn ps(p: &Path) -> &str {
    p.to_str().unwrap()
}

#[cfg(unix)]
fn setup_shard_plan_stub(
    d: &Path,
    shards_file: Option<&Path>,
) -> (std::path::PathBuf, std::path::PathBuf, std::path::PathBuf) {
    use std::{fs, os::unix::fs::PermissionsExt};
    let (sys, cap, req) = (d.join("sys"), d.join("cap"), d.join("req.json"));
    fs::create_dir_all(&sys).unwrap();
    fs::write(d.join("lib.rs"), b"pub fn f() {}\n").unwrap();
    fs::write(&req, r#"{"schema_version":1,"compilation":{"source_root":".","crate_root":"lib.rs","crate_name":"demo","source_files":["lib.rs"]},"scope":{"kind":"crate"},"proof":{"source_root":".","sources":[]}}"#).unwrap();
    let cp_shards = shards_file
        .map_or_else(String::new, |p| format!("cp {:?} \"$out/capture_shards.json\"\n", p));
    let script = format!(
        "#!/bin/sh\nset -eu\nout=''\nwhile [ $# -gt 0 ]; do\n\
         if [ \"$1\" = '--out-dir' ]; then shift; out=\"$1\"; fi\n shift\ndone\nmkdir -p \"$out\"\n\
         printf '%s\\n' '{{\"schema_version\":5,\"compiler\":{{\"commit\":\"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"}},\"configuration\":{{\"crate_root\":\"lib.rs\",\"crate_name\":\"demo\",\"crate_type\":\"lib\",\"panic\":\"unwind\",\"overflow_checks\":false,\"target\":\"x86_64-unknown-linux-gnu\",\"edition\":\"2024\",\"cfg\":[],\"env\":{{}}}},\"source_files\":[],\"census\":[],\"selected\":[],\"program\":{{\"scope\":{{\"kind\":\"crate\"}},\"bodies\":[{{}},{{}}]}}}}' > \"$out/capture.json\"\n\
         {cp_shards}printf '{{\"status\":\"captured\"}}\\n'\n"
    );
    fs::write(&cap, script).unwrap();
    fs::set_permissions(&cap, fs::Permissions::from_mode(0o755)).unwrap();
    (req, cap, sys)
}

#[cfg(unix)]
#[test]
fn shard_plan_compare_fields_and_write_targets_detect_drift() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let (req, cap, sys) = setup_shard_plan_stub(d, None);
    let run = |r: &Path, extra: &[&str]| {
        command(Route::Direct, d)
            .args(["shard-plan", "--request", ps(r), "--capture", ps(&cap), "--sysroot", ps(&sys)])
            .args(extra)
            .output()
            .unwrap()
    };
    let bad_req = d.join("bad_req.json");
    std::fs::write(&bad_req, std::fs::read_to_string(&req).unwrap().replace(":1,", ":2,")).unwrap();
    assert_result(&run(&bad_req, &[]), 1, "", "unsupported compilation request version");

    let exist_dir = d.join("existing_dir");
    std::fs::create_dir_all(&exist_dir).unwrap();
    let dir_out = run(&req, &["--shard-min-bodies", "10", "--write", ps(&exist_dir)]);
    assert_result(&dir_out, 2, "", "exists and is not a regular file");

    let base_plan: serde_json::Value = serde_json::from_str(
        r#"{"schema_version":1,"sharded":false,"scope":"crate","shard_min_bodies":10,"shard_max_bodies":20,"shard_max_ast_nodes":2500,"total_bodies":2,"total_shards":0,"id_tree_sha256":null,"shards":[]}"#,
    ).unwrap();
    let dummy_shard: serde_json::Value = serde_json::from_str(
        r#"{"shard_idx":0,"capture_module":"Captured.Shard_000","proof_module":"Proof.Shard_000","num_bodies":2,"has_cycle":false,"oversized_scc":false,"callee_shards":[],"global_def_id_range":[0,1],"identities":["a","b"]}"#,
    ).unwrap();
    let plan_p = d.join("plan.json");
    for (k, v, pat) in [
        ("schema_version", serde_json::json!(2), "unsupported shard-plan schema_version"),
        ("sharded", serde_json::json!(true), "sharded: expected true, got false"),
        ("scope", serde_json::json!("other"), "scope: expected"),
        ("total_bodies", serde_json::json!(99), "total_bodies: expected 99, got 2"),
        ("total_shards", serde_json::json!(1), "total_shards: expected 1, got 0"),
        ("id_tree_sha256", serde_json::json!("a".repeat(64)), "id_tree_sha256: expected"),
        ("shards", serde_json::json!([dummy_shard]), "missing shard 0"),
    ] {
        let mut p = base_plan.clone();
        p[k] = v;
        std::fs::write(&plan_p, serde_json::to_vec(&p).unwrap()).unwrap();
        assert_result(
            &run(&req, &["--shard-min-bodies", "10", "--check", ps(&plan_p)]),
            1,
            "",
            pat,
        );
    }
}

#[cfg(unix)]
#[test]
fn capture_shards_manifest_validation_rejects_malformed_inputs() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let sf = d.join("shards.json");
    let (req, cap, sys) = setup_shard_plan_stub(d, Some(&sf));
    let h = "a".repeat(64);
    let base: serde_json::Value = serde_json::from_str(&format!(
        r#"{{"schema_version":1,"scope":"crate","total_bodies":2,"total_sccs":2,"cyclic_sccs":0,"total_shards":2,"is_lean_module":true,"id_tree_sha256":"{h}","shards":[{{"shard_idx":0,"capture_module":"Captured.Shard_000","proof_module":"Proof.Shard_000","capture_sha256":"{h}","num_bodies":1,"ast_nodes":10,"has_cycle":false,"oversized_scc":false,"scc_ids":[0],"callee_shards":[],"global_def_id_range":[0,0],"identities":["a"]}},{{"shard_idx":1,"capture_module":"Captured.Shard_001","proof_module":"Proof.Shard_001","capture_sha256":"{h}","num_bodies":1,"ast_nodes":10,"has_cycle":false,"oversized_scc":false,"scc_ids":[1],"callee_shards":[0],"global_def_id_range":[1,1],"identities":["b"]}}]}}"#
    )).unwrap();
    let base_args = [
        "shard-plan",
        "--request",
        ps(&req),
        "--capture",
        ps(&cap),
        "--sysroot",
        ps(&sys),
        "--shard-min-bodies",
        "1",
    ];
    let run_case = |val: serde_json::Value, pat: &str| {
        std::fs::write(&sf, serde_json::to_vec(&val).unwrap()).unwrap();
        assert_result(&command(Route::Direct, d).args(base_args).output().unwrap(), 2, "", pat);
    };
    for (idx, key, val, pat) in [
        (None, "schema_version", serde_json::json!(2), "schema_version"),
        (None, "scope", serde_json::json!("wrong"), "disagrees with requested scope"),
        (None, "is_lean_module", serde_json::json!(false), "must emit Lean"),
        (None, "total_bodies", serde_json::json!(3), "disagrees with capture.json body count"),
        (None, "total_shards", serde_json::json!(3), "total_shards"),
        (None, "id_tree_sha256", serde_json::json!("bad"), "invalid id_tree_sha256"),
        (None, "total_sccs", serde_json::json!(3), "invalid total_sccs"),
        (None, "cyclic_sccs", serde_json::json!(3), "exceeds total_sccs"),
        (Some(0), "shard_idx", serde_json::json!(1), "out of order"),
        (Some(0), "capture_module", serde_json::json!("Captured.X"), "capture_module"),
        (Some(0), "proof_module", serde_json::json!("Proof.X"), "proof_module"),
        (Some(0), "capture_sha256", serde_json::json!("bad"), "invalid capture_sha256"),
        (Some(0), "num_bodies", serde_json::json!(0), "mismatches"),
        (Some(0), "scc_ids", serde_json::json!([]), "invalid scc_ids count"),
        (Some(0), "scc_ids", serde_json::json!([9]), "out-of-range scc_id"),
        (Some(1), "scc_ids", serde_json::json!([0]), "duplicates scc_id"),
        (Some(1), "global_def_id_range", serde_json::json!([0, 0]), "global_def_id_range"),
        (Some(0), "callee_shards", serde_json::json!([0]), "imports non-earlier shard"),
        (Some(1), "callee_shards", serde_json::json!([0, 0]), "unsorted/duplicate callee_shards"),
        (None, "cyclic_sccs", serde_json::json!(1), "cyclic shard capacities"),
    ] {
        let mut c = base.clone();
        match idx {
            None => c[key] = val,
            Some(i) => c["shards"][i][key] = val,
        }
        run_case(c, pat);
    }
    let mut bad_cov = base.clone();
    bad_cov["shards"][1]["num_bodies"] = 2.into();
    bad_cov["shards"][1]["identities"] = serde_json::json!(["b", "c"]);
    bad_cov["shards"][1]["global_def_id_range"] = serde_json::json!([1, 2]);
    run_case(bad_cov, "shards cover 3 bodies");
}
