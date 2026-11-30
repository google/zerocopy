// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Failure cleanup and shard-plan tests for `--overwrite-artifacts`.

use super::super::*;

/// An earlier run's success evidence (`result.json`, `lean-lib/`) never
/// survives a later failing `--overwrite-artifacts` run.
pub(super) fn overwrite_artifacts_drops_earlier_success_evidence_on_failure() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let destination = project.path().join("evidence");
    fs::create_dir_all(destination.join("lean-lib/Proof")).unwrap();
    fs::write(destination.join(".cargo-anneal-artifacts"), "cargo-anneal verification artifacts\n")
        .unwrap();
    fs::write(destination.join("result.json"), b"{\"status\":\"crate_verified\"}").unwrap();
    fs::write(destination.join("lean-lib/Proof/Proof.olean"), b"olean").unwrap();
    let mut child = command(Route::Direct, project.path());
    child
        .args(["verify", "--format", "json", "--request"])
        .arg(&request)
        .arg("--artifacts")
        .arg(&destination)
        .arg("--overwrite-artifacts");
    #[cfg(not(feature = "setup"))]
    child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let output = child.output().unwrap();
    assert_result(&output, 1, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["phase"], "request", "{receipt}");
    assert_eq!(receipt["artifacts"].as_str(), destination.to_str(), "{receipt}");
    assert!(!destination.join("result.json").exists());
    assert!(!destination.join("lean-lib").exists());
    assert!(destination.join(".cargo-anneal-artifacts").is_file());
}

/// A run that stages every early entry, including a `--verify-shard-plan`
/// snapshot (`expected-shard-plan.json`), leaves a retained directory that a
/// rerun with `--overwrite-artifacts` must still recognize and replace.
pub(super) fn overwrite_artifacts_replaces_retained_shard_plan_snapshot() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    for (name, contents) in [
        ("lib.rs", include_str!("../../../../../../trusted/cargo-anneal/assets/scalar/lib.rs")),
        (
            "request.json",
            include_str!("../../../../../../trusted/cargo-anneal/assets/scalar/request.json"),
        ),
        (
            "Spec.lean",
            include_str!("../../../../../../trusted/cargo-anneal/assets/scalar/Spec.lean"),
        ),
        (
            "Proof.lean",
            include_str!("../../../../../../trusted/cargo-anneal/assets/scalar/Proof.lean"),
        ),
    ] {
        fs::write(project.path().join(name), contents).unwrap();
    }
    let plan = project.path().join("anneal-shards.json");
    fs::write(
        &plan,
        serde_json::json!({
            "schema_version": 1,
            "sharded": false,
            "scope": "crate",
            "shard_min_bodies": 0,
            "shard_max_bodies": 0,
            "shard_max_ast_nodes": 0,
            "total_bodies": 0,
            "total_shards": 0,
            "id_tree_sha256": null,
            "shards": [],
        })
        .to_string(),
    )
    .unwrap();
    let destination = project.path().join("evidence");
    // Nonexistent tool paths stop the run at `capture-tool`, after the
    // request and shard plan are staged, without any compiler or Lean.
    let run = |overwrite: bool| {
        let mut child = command(Route::Direct, project.path());
        child
            .args(["verify", "--format", "json", "--request"])
            .arg(project.path().join("request.json"))
            .arg("--verify-shard-plan")
            .arg(&plan)
            .arg("--artifacts")
            .arg(&destination)
            .args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        if overwrite {
            child.arg("--overwrite-artifacts");
        }
        let output = child.output().unwrap();
        let receipt: serde_json::Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|e| panic!("{e}: {output:?}"));
        (output, receipt)
    };
    let (output, receipt) = run(false);
    assert_result(&output, 2, "", "");
    assert_eq!(receipt["phase"], "capture-tool", "{receipt}");
    assert_eq!(receipt["artifacts"].as_str(), destination.to_str(), "{receipt}");
    assert!(destination.join("expected-shard-plan.json").is_file());
    assert!(destination.join("request.json").is_file());
    fs::write(destination.join("expected-shard-plan.json"), b"earlier").unwrap();

    let (output, receipt) = run(true);
    assert_result(&output, 2, "", "");
    assert_eq!(receipt["phase"], "capture-tool", "{receipt}");
    assert_eq!(receipt["artifacts"].as_str(), destination.to_str(), "{receipt}");
    assert_eq!(
        fs::read(destination.join("expected-shard-plan.json")).unwrap(),
        fs::read(&plan).unwrap()
    );
}

use std::fs;

const MARKER: &str = ".cargo-anneal-artifacts";
const MTXT: &[u8] = b"cargo-anneal verification artifacts\n";

fn wr(p: &Path, b: &[u8]) {
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, b).unwrap();
}

fn jv(b: &[u8]) -> serde_json::Value {
    serde_json::from_slice(b).unwrap()
}

fn run_ov(route: Route, dir: &Path, args: &str) -> std::process::Output {
    let mut cmd = command(route, dir);
    cmd.args(args.split_whitespace());
    #[cfg(not(feature = "setup"))]
    cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    cmd.output().unwrap()
}

fn chk_ov(dir: &Path, extra: &str, dest: &str, phase: &str, detail: &str) {
    let cmd = format!("verify --format json --artifacts {dest} --overwrite-artifacts {extra}");
    let out = run_ov(Route::Direct, dir, &cmd);
    assert_result(&out, 2, "", "");
    let r = jv(&out.stdout);
    assert!(out.stderr.is_empty() && r["status"] == "tool_failed" && r["phase"] == phase);
    assert!(r.get("artifacts").is_none() && r["detail"].as_str().unwrap().contains(detail), "{r}");
}

#[test]
fn overwrite_artifacts_refuses_tampered_marker_and_entry_kinds() {
    let d = tempfile::tempdir().unwrap();
    let p = |s: &str| d.path().join(s);
    let lm = b"cargo-anneal verification artifacts\nx".as_slice();
    wr(&p("r.json"), b"not JSON\n");
    wr(&p("no_m/request.json"), b"keep");
    wr(&p("bad").join(MARKER), b"tampered\n");
    wr(&p("long").join(MARKER), lm);
    wr(&p("wk_f/lean-lib"), b"file");
    wr(&p("df"), b"plain");
    for m in ["wk_f", "wk_d", "parent_ev", "sym_e"] {
        wr(&p(m).join(MARKER), MTXT);
    }
    for dir in ["m_dir/.cargo-anneal-artifacts", "wk_d/result.json", "parent_ev/sub", "sym_m"] {
        fs::create_dir_all(p(dir)).unwrap();
    }
    for (dest, kp, detail, kb) in [
        ("no_m", "request.json", "lacks the .cargo-anneal-artifacts", Some(b"keep".as_slice())),
        ("bad", MARKER, "lacks the .cargo-anneal-artifacts", Some(b"tampered\n")),
        ("long", MARKER, "lacks the .cargo-anneal-artifacts", Some(lm)),
        ("m_dir", MARKER, "different file type", None),
        ("wk_f", "lean-lib", "different file type", Some(b"file")),
        ("wk_d", "result.json", "different file type", None),
        ("df", "", "it is not a directory", Some(b"plain")),
        ("parent_ev/.", MARKER, "must end in a directory name", Some(MTXT)),
    ] {
        chk_ov(d.path(), "--request r.json", dest, "retention", detail);
        let t = if kp.is_empty() { p(dest) } else { p(dest).join(kp) };
        assert!(kb.map_or_else(|| t.is_dir(), |w| fs::read(&t).unwrap() == w));
    }
    let (sub, pe_s) = (p("parent_ev/sub"), p("parent_ev").to_str().unwrap().to_owned());
    chk_ov(&sub, "--request ../../r.json", &pe_s, "retention", "it contains the working directory");
    assert_eq!(fs::read(p("parent_ev").join(MARKER)).unwrap(), MTXT);
    #[cfg(unix)]
    {
        wr(&p("real_m"), MTXT);
        std::os::unix::fs::symlink(p("real_m"), p("sym_m").join(MARKER)).unwrap();
        std::os::unix::fs::symlink(p("no_m"), p("sym_e/lean-lib")).unwrap();
        for (dir, e) in [("sym_m", MARKER), ("sym_e", "lean-lib")] {
            chk_ov(d.path(), "--request r.json", dir, "retention", "symlink");
            assert!(fs::symlink_metadata(p(dir).join(e)).unwrap().is_symlink());
        }
    }
}

#[test]
fn overwrite_artifacts_purges_all_owned_entries_and_matches_receipt_out() {
    let d = tempfile::tempdir().unwrap();
    let dp = d.path();
    wr(&dp.join("r.json"), b"not JSON\n");
    let dest = dp.join("ev");
    let ov = "verify --request r.json --artifacts ev --overwrite-artifacts";
    for (i, route) in [Route::Direct, Route::Cargo].into_iter().enumerate() {
        wr(&dest.join(MARKER), MTXT);
        for f in "audit-request.json,capture.stderr,capture.stdout,expected-shard-plan.json,request.json,result.json".split(',') {
            wr(&dest.join(f), b"stale");
        }
        for dir in "anneal,authored,capture,generated,lean-lib,rust".split(',') {
            wr(&dest.join(dir).join("stale.txt"), b"stale");
        }
        let out = run_ov(route, dp, &format!("{ov} --format json --receipt-out ro-{i}.json"));
        assert!(out.status.code() == Some(1) && out.stderr.is_empty(), "{out:?}");
        let r = jv(&out.stdout);
        assert_eq!(r, jv(&fs::read(dp.join(format!("ro-{i}.json"))).unwrap()));
        assert!(r["status"] == "unsupported" && r["phase"] == "request" && r["artifacts"] == "ev");
        assert_eq!(fs::read_dir(&dest).unwrap().count(), 1);
        assert_eq!(fs::read(dest.join(MARKER)).unwrap(), MTXT);
    }
    let out = run_ov(Route::Direct, dp, &format!("{ov} --receipt-out ro_h.json"));
    assert_result(&out, 1, "Artifacts  : ev", "");
    assert_result(&out, 1, "Receipt    : ro_h.json", "");
    let rv = jv(&fs::read(dp.join("ro_h.json")).unwrap());
    assert!(rv["phase"] == "request" && rv["artifacts"] == "ev");
}

#[test]
fn overwrite_artifacts_cli_guards_proof_shard_plan_and_cargo_errors() {
    let d = tempfile::tempdir().unwrap();
    let (dp, ev) = (d.path(), d.path().join("ev"));
    wr(&ev.join(MARKER), MTXT);
    wr(&ev.join("authored/Spec.lean"), b"theorem t : True := trivial\n");
    wr(&ev.join("expected-shard-plan.json"), b"{}");
    wr(&ev.join("result.json"), b"ok");
    wr(&dp.join("lib.rs"), b"pub fn f() {}\n");
    wr(&dp.join("bad.json"), b"not JSON\n");
    let spec = r#"[{"path":"Spec.lean","module":"Spec","role":"specification"}]"#;
    for (n, pr, s) in [("rp.json", "ev/authored", spec), ("rc.json", ".", "[]")] {
        let j = format!(
            r#"{{"schema_version":1,"compilation":{{"source_root":".","crate_root":"lib.rs","crate_name":"s","source_files":["lib.rs"]}},"scope":{{"kind":"selected_unit","roots":["f"]}},"proof":{{"source_root":"{pr}","sources":{s}}}}}"#
        );
        wr(&dp.join(n), j.as_bytes());
    }
    for rt in [Route::Direct, Route::Cargo] {
        let out = run_ov(rt, dp, "verify --request bad.json --overwrite-artifacts");
        assert_result(&out, 2, "", "`--overwrite-artifacts` requires `--artifacts <DIR>`");
    }
    let fc = "verify --fast-check rustc lib.rs --crate-name s --spec-file Spec=ev/authored/Spec.lean --proof-file Proof=ev/authored/Spec.lean --overwrite-artifacts";
    assert_result(&run_ov(Route::Direct, dp, fc), 2, "", "cannot be used");
    for (ex, ph, msg) in [
        ("--request rp.json", "retention", "verification input"),
        ("--request rc.json --verify-shard-plan ev/expected-shard-plan.json", "retention", "input"),
        ("--request bad.json --receipt-out ev/result.json", "receipt-out", "inside --artifacts"),
        ("--manifest-path missing/Cargo.toml --proof-dir .", "retention", "Cargo targets"),
    ] {
        chk_ov(dp, ex, "ev", ph, msg);
    }
    assert!(ev.join("authored/Spec.lean").is_file() && ev.join("result.json").is_file());
    assert!(ev.join("expected-shard-plan.json").is_file());
}
