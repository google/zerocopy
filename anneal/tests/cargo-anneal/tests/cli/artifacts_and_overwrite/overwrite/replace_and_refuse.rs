// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Replacement and input-protection rules for `--overwrite-artifacts`.

use super::super::*;

pub(super) fn overwrite_artifacts_replaces_only_earlier_artifacts() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let destination = project.path().join("evidence");
    let run = |route: Route, overwrite: bool| {
        let mut child = command(route, project.path());
        child
            .args(["verify", "--format", "json"])
            .arg("--request")
            .arg(&request)
            .arg("--artifacts")
            .arg(&destination);
        if overwrite {
            child.arg("--overwrite-artifacts");
        }
        #[cfg(not(feature = "setup"))]
        child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let output = child.output().unwrap();
        let receipt: serde_json::Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|e| panic!("{e}: {output:?}"));
        (output, receipt)
    };
    // The rejected request needs no compiler or Lean process, yet retains
    // its (empty) evidence directory each time.
    for route in [Route::Direct, Route::Cargo] {
        let (output, receipt) = run(route, true);
        assert_result(&output, 1, "", "");
        assert_eq!(receipt["phase"], "request", "{receipt}");
        assert_eq!(receipt["artifacts"].as_str(), destination.to_str());
        assert!(destination.is_dir());
        // Without the flag, the existing destination is still refused.
        let (output, receipt) = run(route, false);
        assert_result(&output, 2, "", "");
        assert_eq!(receipt["phase"], "retention", "{receipt}");
        assert!(receipt["detail"].as_str().unwrap().contains("--overwrite-artifacts"), "{receipt}");
    }
    // An earlier artifact entry is replaced; no staging siblings remain.
    fs::write(destination.join("request.json"), b"earlier").unwrap();
    let (output, _) = run(Route::Direct, true);
    assert_result(&output, 1, "", "");
    assert!(!destination.join("request.json").exists());
    let names: Vec<_> = fs::read_dir(project.path())
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|n| n.contains("anneal-"))
        .collect();
    assert!(names.is_empty(), "{names:?}");
    // A foreign entry blocks replacement before staging.
    fs::write(destination.join("notes.txt"), b"caller notes").unwrap();
    let (output, receipt) = run(Route::Direct, true);
    assert_result(&output, 2, "", "");
    assert_eq!(receipt["phase"], "retention", "{receipt}");
    assert!(receipt["detail"].as_str().unwrap().contains("notes.txt"), "{receipt}");
    assert_eq!(fs::read(destination.join("notes.txt")).unwrap(), b"caller notes");
    #[cfg(unix)]
    {
        let link = project.path().join("evidence-link");
        let target = project.path().join("link-target");
        fs::create_dir(&target).unwrap();
        std::os::unix::fs::symlink(&target, &link).unwrap();
        let mut child = command(Route::Direct, project.path());
        child
            .args(["verify", "--format", "json"])
            .arg("--request")
            .arg(&request)
            .arg("--artifacts")
            .arg(&link)
            .arg("--overwrite-artifacts");
        #[cfg(not(feature = "setup"))]
        child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let output = child.output().unwrap();
        assert_result(&output, 2, "symlink", "");
        assert!(fs::symlink_metadata(&link).unwrap().is_symlink());
        assert_eq!(fs::read_dir(&target).unwrap().count(), 0);
    }
}

/// `--overwrite-artifacts` never deletes the caller's inputs: a destination
/// holding the `--request` file, or a source root that a readable request
/// declares, is refused before staging and left untouched.
pub(super) fn overwrite_artifacts_refuses_destinations_holding_inputs() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let destination = project.path().join("ev");
    fs::create_dir_all(destination.join("rust")).unwrap();
    fs::write(destination.join(".cargo-anneal-artifacts"), "cargo-anneal verification artifacts\n")
        .unwrap();
    let lib = include_str!("../../../../../../trusted/cargo-anneal/assets/scalar/lib.rs");
    fs::write(destination.join("rust/lib.rs"), lib).unwrap();
    let inner_request = destination.join("request.json");
    fs::write(&inner_request, b"not JSON\n").unwrap();
    let outer_request = project.path().join("outer.json");
    fs::write(
        &outer_request,
        serde_json::json!({
            "schema_version": 1,
            "compilation": {
                "source_root": "ev/rust",
                "crate_root": "lib.rs",
                "crate_name": "scalar",
                "source_files": ["lib.rs"],
            },
            "scope": {"kind": "selected_unit", "roots": ["zero"]},
            "proof": {"source_root": ".", "sources": []},
        })
        .to_string(),
    )
    .unwrap();
    for request in [&inner_request, &outer_request] {
        let mut child = command(Route::Direct, project.path());
        child
            .args(["verify", "--format", "json", "--request"])
            .arg(request)
            .arg("--artifacts")
            .arg(&destination)
            .arg("--overwrite-artifacts")
            .args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let output = child.output().unwrap();
        assert_result(&output, 2, "", "");
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["phase"], "retention", "{receipt}");
        assert!(receipt["detail"].as_str().unwrap().contains("verification input"), "{receipt}");
        assert_eq!(fs::read(&inner_request).unwrap(), b"not JSON\n");
        assert_eq!(fs::read_to_string(destination.join("rust/lib.rs")).unwrap(), lib);
    }
}

use std::fs;

const M_TXT: &[u8] = b"cargo-anneal verification artifacts\n";

fn wr(p: &Path, b: &[u8]) {
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, b).unwrap();
}

fn chk_refuse(route: Route, dir: &Path, args: &str, phase: &str, detail: &str) {
    let mut cmd = command(route, dir);
    cmd.args(args.split_whitespace());
    #[cfg(not(feature = "setup"))]
    cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let out = cmd.output().unwrap();
    assert_result(&out, 2, "", "");
    assert!(out.stderr.is_empty(), "{out:?}");
    let r: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(r["phase"], phase, "{r}");
    assert!(r["status"] == "tool_failed" && r.get("artifacts").is_none());
    assert!(r["detail"].as_str().unwrap().contains(detail), "{r}");
}

#[test]
fn overwrite_artifacts_protects_proof_shard_plan_sources_and_ancestors() {
    let d = tempfile::tempdir().unwrap();
    let (dp, ev) = (d.path(), d.path().join("ev"));
    wr(&ev.join(".cargo-anneal-artifacts"), M_TXT);
    wr(&ev.join("result.json"), b"ok");
    wr(&ev.join("authored/Spec.lean"), b"theorem t : True := trivial\n");
    wr(&ev.join("rust/extra.rs"), b"pub fn g() {}\n");
    wr(&ev.join("rust/sub/inner.json"), b"not JSON\n");
    wr(&ev.join("expected-shard-plan.json"), b"{}");
    fs::create_dir_all(ev.join("anneal")).unwrap();
    wr(&dp.join("req/Cargo.toml"), b"[package]\nname=\"s\"\nversion=\"0.1.0\"\nedition=\"2024\"\n");
    wr(&dp.join("req/src/lib.rs"), b"pub fn f() {}\n");
    let mk = |n: &str, cr: &str, cfs: &str, pr: &str, ps: &str| {
        let j = format!(
            r#"{{"schema_version":1,"compilation":{{"source_root":"{cr}","crate_root":"{cf}","crate_name":"s","source_files":{cfs}}},"scope":{{"kind":"selected_unit","roots":["f"]}},"proof":{{"source_root":"{pr}","sources":{ps}}}}}"#,
            cf = if cr == ".." { "req/src/lib.rs" } else { "src/lib.rs" }
        );
        wr(&dp.join("req").join(n), j.as_bytes());
    };
    let sp_ev = r#"[{"path":"ev/authored/Spec.lean","module":"Spec","role":"specification"}]"#;
    mk("rp.json", ".", r#"["src/lib.rs"]"#, "../ev/authored", "[]");
    mk("rps.json", ".", r#"["src/lib.rs"]"#, "..", sp_ev);
    mk("rcs.json", "..", r#"["req/src/lib.rs","ev/rust/extra.rs"]"#, ".", "[]");
    mk("rc.json", ".", r#"["src/lib.rs"]"#, ".", "[]");
    for (rt, extra) in [
        (Route::Direct, "--request req/rp.json"),
        (Route::Cargo, "--request req/rp.json"),
        (Route::Direct, "--request req/rps.json"),
        (Route::Direct, "--request req/rcs.json"),
        (Route::Direct, "--request req/rc.json --verify-shard-plan ev/expected-shard-plan.json"),
        (Route::Direct, "--manifest-path req/Cargo.toml --proof-dir ev/authored"),
        (Route::Direct, "--request ev/rust/sub/inner.json"),
    ] {
        let cmd = format!("verify --format json --artifacts ev --overwrite-artifacts {extra}");
        chk_refuse(rt, dp, &cmd, "retention", "verification input");
    }
    let olean_cmd = "verify --format json --artifacts ../ev --overwrite-artifacts --request rc.json --olean-cache-dir ../ev/anneal";
    chk_refuse(Route::Direct, &dp.join("req"), olean_cmd, "retention", "verification input");
    for rel in
        "result.json,authored/Spec.lean,rust/extra.rs,rust/sub/inner.json,expected-shard-plan.json"
            .split(',')
    {
        assert!(ev.join(rel).is_file(), "missing {rel}");
    }
}

#[test]
fn overwrite_artifacts_rejects_receipt_out_alias_and_parent_overlap() {
    let d = tempfile::tempdir().unwrap();
    let (dp, ev, plain) = (d.path(), d.path().join("ev"), d.path().join("plain"));
    wr(&ev.join(".cargo-anneal-artifacts"), M_TXT);
    wr(&ev.join("result.json"), b"ok");
    wr(&plain, b"keep");
    wr(&dp.join("bad.json"), b"not JSON\n");
    for (rt, art, ro) in [
        (Route::Direct, "plain", "plain"),
        (Route::Direct, "ev", "ev/result.json"),
        (Route::Cargo, "ev", "ev/result.json"),
        (Route::Direct, "plain/sub", "plain"),
    ] {
        let cmd = format!(
            "verify --format json --request bad.json --artifacts {art} --overwrite-artifacts --receipt-out {ro}"
        );
        chk_refuse(rt, dp, &cmd, "receipt-out", "must not alias or reside inside --artifacts");
    }
    assert_eq!(fs::read(&plain).unwrap(), b"keep");
    assert_eq!(fs::read(ev.join("result.json")).unwrap(), b"ok");
}

#[test]
fn overwrite_artifacts_refuses_file_dest_corrupt_markers_and_nested_foreign_dir() {
    let d = tempfile::tempdir().unwrap();
    let dp = d.path();
    wr(&dp.join("bad.json"), b"not JSON\n");
    wr(&dp.join("plain_f"), b"caller");
    wr(&dp.join("empty_m/.cargo-anneal-artifacts"), b"");
    let part = b"cargo-anneal verification artifacts".as_slice();
    wr(&dp.join("partial_m/.cargo-anneal-artifacts"), part);
    wr(&dp.join("nested/.cargo-anneal-artifacts"), M_TXT);
    wr(&dp.join("nested/foreign_dir/keep"), b"stay");
    for (rt, dest, detail) in [
        (Route::Direct, "plain_f", "it is not a directory"),
        (Route::Cargo, "plain_f", "it is not a directory"),
        (Route::Direct, "empty_m", "lacks the .cargo-anneal-artifacts"),
        (Route::Direct, "partial_m", "lacks the .cargo-anneal-artifacts"),
        (Route::Direct, "nested", "foreign_dir"),
        (Route::Cargo, "nested", "foreign_dir"),
    ] {
        let cmd = format!(
            "verify --format json --request bad.json --artifacts {dest} --overwrite-artifacts"
        );
        chk_refuse(rt, dp, &cmd, "retention", detail);
    }
    assert_eq!(fs::read(dp.join("plain_f")).unwrap(), b"caller");
    assert_eq!(fs::read(dp.join("empty_m/.cargo-anneal-artifacts")).unwrap(), b"");
    assert_eq!(fs::read(dp.join("partial_m/.cargo-anneal-artifacts")).unwrap(), part);
    assert_eq!(fs::read(dp.join("nested/foreign_dir/keep")).unwrap(), b"stay");
}
