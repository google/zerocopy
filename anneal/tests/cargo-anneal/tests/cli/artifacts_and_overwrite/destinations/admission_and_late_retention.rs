// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Preflight admission controls and late `retain_stage` permission failure.

use std::{
    fs,
    path::{Path, PathBuf},
};

use super::*;

pub(super) fn check_admission_and_late_retention(project: &tempfile::TempDir, directory: &Path) {
    // New paths inside an existing directory, including a relative single
    // component, pass preflight and still retain rejected-request evidence.
    // This control needs no compiler or Lean process.
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    for (spelling, created) in [
        (directory.join("fresh-evidence"), directory.join("fresh-evidence")),
        (PathBuf::from("relative-evidence"), project.path().join("relative-evidence")),
    ] {
        let mut child = command(Route::Direct, project.path());
        child
            .arg("verify")
            .args(["--format", "json"])
            .arg("--request")
            .arg(&request)
            .arg("--artifacts")
            .arg(&spelling);
        #[cfg(not(feature = "setup"))]
        child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let output = child.output().unwrap();
        assert_result(&output, 1, "", "");
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "unsupported", "{receipt}");
        assert_eq!(receipt["phase"], "request", "{receipt}");
        assert_eq!(receipt["artifacts"].as_str(), spelling.to_str());
        assert!(created.is_dir());
    }

    // Late retention failure: an unwritable parent passes preflight (which does
    // not check parent write permission), runs staging and request parsing, and
    // fails in `retain_stage` (`phase: "retention"`, exit 2).
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;

        let readonly_parent = project.path().join("readonly-parent");
        fs::create_dir(&readonly_parent).unwrap();
        fs::set_permissions(&readonly_parent, fs::Permissions::from_mode(0o555)).unwrap();
        let probe = readonly_parent.join("probe-perm");
        match fs::create_dir(&probe) {
            Ok(()) => {
                let _ = fs::remove_dir(&probe);
            }
            Err(probe_err) => {
                let late_dest = readonly_parent.join("late-retention-fail");
                // Missing `TMPDIR` must fail in `staging` rather than
                // `retention`, proving preflight admitted `late_dest`.
                let missing_late_tmp = project.path().join("missing-late-temp");
                let mut preflight_ok_cmd = command(Route::Direct, project.path());
                preflight_ok_cmd
                    .env("TMPDIR", &missing_late_tmp)
                    .arg("verify")
                    .args(["--format", "json"])
                    .arg("--request")
                    .arg(&request)
                    .arg("--artifacts")
                    .arg(&late_dest);
                #[cfg(not(feature = "setup"))]
                preflight_ok_cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
                let preflight_ok_out = preflight_ok_cmd.output().unwrap();
                assert_result(&preflight_ok_out, 2, "", "");
                let preflight_ok_rec: serde_json::Value =
                    serde_json::from_slice(&preflight_ok_out.stdout).unwrap();
                assert_eq!(preflight_ok_rec["phase"], "staging", "{preflight_ok_rec}");

                let mut late_cmd = command(Route::Direct, project.path());
                late_cmd
                    .arg("verify")
                    .args(["--format", "json"])
                    .arg("--request")
                    .arg(&request)
                    .arg("--artifacts")
                    .arg(&late_dest);
                #[cfg(not(feature = "setup"))]
                late_cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
                let late_out = late_cmd.output().unwrap();
                assert_result(&late_out, 2, "", "");
                let late_rec: serde_json::Value = serde_json::from_slice(&late_out.stdout).unwrap();
                assert_eq!(late_rec["schema_version"], 3, "{late_rec}");
                assert_eq!(late_rec["status"], "tool_failed", "{late_rec}");
                assert_eq!(late_rec["phase"], "retention", "{late_rec}");
                let late_detail = late_rec["detail"].as_str().unwrap();
                assert!(!late_detail.starts_with("artifact destination"), "{late_rec}");
                assert!(late_detail.contains(&probe_err.to_string()), "{late_rec}");
                assert!(late_rec.get("artifacts").is_none(), "{late_rec}");
                assert!(!late_dest.exists());
            }
        }
        let _ = fs::set_permissions(&readonly_parent, fs::Permissions::from_mode(0o700));
    }
}

fn run_v(route: Route, dir: &Path, args: &[&str]) -> std::process::Output {
    let mut c = command(route, dir);
    c.arg("verify").args(args);
    #[cfg(not(feature = "setup"))]
    c.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    c.output().unwrap()
}

fn chk_j(r: Route, d: &Path, a: &[&str], rc: i32, phase: &str, msg: &str) {
    let out = run_v(r, d, a);
    assert_result(&out, rc, "", "");
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["phase"], phase, "{v}");
    assert!(v["detail"].as_str().unwrap().contains(msg), "{v}");
}

#[test]
fn fast_check_conflicts_and_empty_or_bare_overwrite_flags_reject() {
    let p = tempfile::tempdir().unwrap();
    let req = p.path().join("r.json");
    fs::write(&req, b"bad\n").unwrap();
    let rs = req.to_str().unwrap();
    for (flag, val, msg) in [
        ("--receipt-out", Some("rc.json"), "--receipt-out"),
        ("--artifacts", Some("art"), "--artifacts"),
        ("--export-lean-lib", None, "--export-lean-lib"),
        ("--overwrite-artifacts", None, "--overwrite-artifacts"),
        ("--paranoid-quorum", None, "--paranoid-quorum"),
        ("--format", Some("json"), "--format json"),
    ] {
        let mut a = vec!["--request", rs, "--fast-check", flag];
        a.extend(val);
        let out = run_v(Route::Direct, p.path(), &a);
        assert_result(&out, 2, "", "--fast-check");
        assert_result(&out, 2, "", msg);
        assert!(out.stdout.is_empty(), "{a:?}: {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stderr.contains("requires"), "{stderr}");
    }
    assert!(!p.path().join("rc.json").exists() && !p.path().join("art").exists());
    for a in
        [&["--request", rs, "--artifacts", ""][..], &["--request", rs, "--overwrite-artifacts"]]
    {
        assert_result(&run_v(Route::Cargo, p.path(), a), 2, "", "--artifacts");
    }
}

#[test]
fn receipt_out_aliasing_and_protected_targets_fail_before_artifacts() {
    let p = tempfile::tempdir().unwrap();
    let (req, art, ex) = (p.path().join("r.json"), p.path().join("art"), p.path().join("ex"));
    fs::write(&req, b"bad\n").unwrap();
    fs::write(p.path().join("Cargo.toml"), "[package]\n").unwrap();
    fs::write(p.path().join("lib.rs"), "pub fn f() {}\n").unwrap();
    fs::create_dir(&ex).unwrap();
    let (rs, as_, es) = (req.to_str().unwrap(), art.to_str().unwrap(), ex.to_str().unwrap());
    for (ad, ro, msg) in [
        (as_, "sub/.", "invalid receipt destination"),
        (as_, "Cargo.toml", "Cargo.toml"),
        (as_, "lib.rs", ".rs"),
        (es, "ex/rec.json", "must not alias or reside inside --artifacts"),
    ] {
        let a = ["--format=json", "--request", rs, "--artifacts", ad, "--receipt-out", ro];
        chk_j(Route::Direct, p.path(), &a, 2, "receipt-out", msg);
    }
    assert!(!art.exists() && !ex.join("rec.json").exists());
    #[cfg(unix)]
    {
        let (real, link) = (p.path().join("real.json"), p.path().join("link.json"));
        fs::write(&real, b"keep").unwrap();
        std::os::unix::fs::symlink(&real, &link).unwrap();
        let ls = link.to_str().unwrap();
        let a = ["--format=json", "--request", rs, "--artifacts", as_, "--receipt-out", ls];
        chk_j(Route::Direct, p.path(), &a, 2, "receipt-out", "symlink");
        assert_eq!(fs::read(&real).unwrap(), b"keep");
    }
}

#[test]
fn overwrite_artifacts_refuses_foreign_cwd_bad_marker_and_admits_empty_dir() {
    let p = tempfile::tempdir().unwrap();
    let j = |n: &str| p.path().join(n);
    let req = j("r.json");
    fs::write(&req, b"bad\n").unwrap();
    let (rs, mtxt) = (req.to_str().unwrap(), "cargo-anneal verification artifacts\n");
    let (unm, for_, wt, bm, ed, reg) = (j("unm"), j("for"), j("wt"), j("bm"), j("ed"), j("reg"));
    for d in [&unm, &for_, &wt, &bm, &ed] {
        fs::create_dir(d).unwrap();
    }
    fs::write(&reg, b"file").unwrap();
    fs::write(unm.join("request.json"), b"{}").unwrap();
    fs::write(for_.join(".cargo-anneal-artifacts"), mtxt).unwrap();
    fs::write(for_.join("stray.txt"), b"x").unwrap();
    fs::write(wt.join(".cargo-anneal-artifacts"), mtxt).unwrap();
    fs::create_dir(wt.join("result.json")).unwrap();
    fs::write(bm.join(".cargo-anneal-artifacts"), b"wrong\n").unwrap();
    let mut cases = vec![
        (unm.to_str().unwrap().to_owned(), "lacks the .cargo-anneal-artifacts marker"),
        (for_.to_str().unwrap().to_owned(), "stray.txt"),
        (wt.to_str().unwrap().to_owned(), "different file type"),
        (bm.to_str().unwrap().to_owned(), "lacks the .cargo-anneal-artifacts marker"),
        (reg.to_str().unwrap().to_owned(), "not a directory"),
        (".".to_owned(), "must end in a directory name"),
        (p.path().to_str().unwrap().to_owned(), "contains the working directory"),
    ];
    #[cfg(unix)]
    let _sym = {
        let s = j("sym_d");
        std::os::unix::fs::symlink(&ed, &s).unwrap();
        cases.push((s.to_str().unwrap().to_owned(), "it is a symlink"));
        s
    };
    for (dest, msg) in cases {
        let a = ["--format=json", "--overwrite-artifacts", "--request", rs, "--artifacts", &dest];
        chk_j(Route::Direct, p.path(), &a, 2, "retention", msg);
    }
    let eds = ed.to_str().unwrap();
    let a = ["--format=json", "--overwrite-artifacts", "--request", rs, "--artifacts", eds];
    assert_result(&run_v(Route::Direct, p.path(), &a), 1, "", "");
    assert!(ed.join(".cargo-anneal-artifacts").is_file() && !ed.join("result.json").exists());
}

#[test]
fn overwrite_invalidates_prior_success_checks_manifest_and_sets_mode() {
    let p = tempfile::tempdir().unwrap();
    let (req, prev) = (p.path().join("r.json"), p.path().join("prev"));
    fs::write(&req, b"bad\n").unwrap();
    fs::create_dir(&prev).unwrap();
    let mtxt = "cargo-anneal verification artifacts\n";
    fs::write(prev.join(".cargo-anneal-artifacts"), mtxt).unwrap();
    fs::write(prev.join("result.json"), b"{}").unwrap();
    fs::create_dir(prev.join("lean-lib")).unwrap();
    let (rs, ps) = (req.to_str().unwrap(), prev.to_str().unwrap());
    let mp = "--manifest-path=no/Cargo.toml";
    let bm_a = ["--format=json", "--overwrite-artifacts", mp, "--proof-dir=np", "--artifacts", ps];
    chk_j(Route::Cargo, p.path(), &bm_a, 2, "retention", "cannot list the Cargo targets");
    assert!(prev.join("result.json").is_file() && prev.join("lean-lib").is_dir());
    let a = ["--format=json", "--overwrite-artifacts", "--request", rs, "--artifacts", ps];
    assert_result(&run_v(Route::Direct, p.path(), &a), 1, "", "");
    assert!(!prev.join("result.json").exists() && !prev.join("lean-lib").exists());
    assert_eq!(fs::read_to_string(prev.join(".cargo-anneal-artifacts")).unwrap(), mtxt);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let fresh = p.path().join("fresh");
        let fa = ["--format=json", "--request", rs, "--artifacts", fresh.to_str().unwrap()];
        assert_result(&run_v(Route::Direct, p.path(), &fa), 1, "", "");
        assert_eq!(fs::metadata(&fresh).unwrap().permissions().mode() & 0o777, 0o700);
    }
}
