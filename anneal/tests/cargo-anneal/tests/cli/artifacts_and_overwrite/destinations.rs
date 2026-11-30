// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rejection of non-UTF-8 and unclaimable `--artifacts` destinations
//! before staging.

use super::*;

#[path = "destinations/admission_and_late_retention.rs"]
mod admission_and_late_retention;
#[path = "destinations/preflight_rejections.rs"]
mod preflight_rejections;

#[cfg(unix)]
#[test]
fn rejects_non_utf8_artifact_paths_before_staging_or_retention() {
    use std::{ffi::OsString, fs, os::unix::ffi::OsStringExt};

    let project = tempfile::tempdir().expect("create artifact-path fixture");
    let request = project.path().join("request.json");
    let request_bytes = b"not JSON\n";
    fs::write(&request, request_bytes).unwrap();
    for route in [Route::Direct, Route::Cargo] {
        let absent = project.path().join(OsString::from_vec(
            format!("{route:?}-new-").into_bytes().into_iter().chain([0xff]).collect(),
        ));
        let existing = project.path().join(OsString::from_vec(
            format!("{route:?}-existing-").into_bytes().into_iter().chain([0xff]).collect(),
        ));
        fs::create_dir(&existing).unwrap();
        fs::write(existing.join("keep"), b"caller evidence").unwrap();
        for destination in [&absent, &existing] {
            let mut cmd = command(route, project.path());
            cmd.args(["verify", "--format", "json"])
                .arg("--request")
                .arg(&request)
                .arg("--artifacts")
                .arg(destination);
            #[cfg(not(feature = "setup"))]
            cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
            let output = cmd.output().unwrap();
            assert_result(&output, 2, "", "");
            assert!(output.stderr.is_empty(), "{output:?}");
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout)
                .expect("invalid artifact path returns a JSON receipt");
            assert_eq!(receipt["schema_version"], 3);
            assert_eq!(receipt["taint_reasons"], serde_json::json!([]));
            assert!(receipt.get("tainted").is_none(), "{receipt}");
            assert_eq!(receipt["status"], "tool_failed");
            assert_eq!(receipt["phase"], "retention");
            assert_eq!(receipt["detail"], "artifact destination path must be UTF-8");
            assert!(receipt.get("artifacts").is_none(), "{receipt}");
            assert!(!absent.exists());
            assert_eq!(fs::read(existing.join("keep")).unwrap(), b"caller evidence");
            assert_eq!(fs::read_dir(&existing).unwrap().count(), 1);
            assert_eq!(fs::read(&request).unwrap(), request_bytes);
        }
        // A missing temp parent would fail stage creation. The encoding check
        // must run first, without reading a request or creating either path.
        let missing_tmp = project.path().join(format!("{route:?}-missing-temp"));
        let mut cmd = command(route, project.path());
        cmd.env("TMPDIR", &missing_tmp)
            .args(["verify", "--format", "json"])
            .arg("--request")
            .arg(project.path().join("missing-request"))
            .arg("--artifacts")
            .arg(&absent);
        #[cfg(not(feature = "setup"))]
        cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let output = cmd.output().unwrap();
        assert_result(&output, 2, "", "");
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["schema_version"], 3);
        assert_eq!(receipt["taint_reasons"], serde_json::json!([]));
        assert_eq!(receipt["phase"], "retention");
        assert_eq!(receipt["detail"], "artifact destination path must be UTF-8");
        assert!(!missing_tmp.exists());
        assert!(!absent.exists());

        // UTF-8 paths retain the normal rejected-request evidence and receipt.
        // This control needs no compiler or Lean process.
        let ordinary = project.path().join(format!("{route:?}-ordinary-evidence"));
        let mut cmd = command(route, project.path());
        cmd.args(["verify", "--format", "json"])
            .arg("--request")
            .arg(&request)
            .arg("--artifacts")
            .arg(&ordinary);
        #[cfg(not(feature = "setup"))]
        cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let output = cmd.output().unwrap();
        assert_result(&output, 1, "", "");
        assert!(output.stderr.is_empty(), "{output:?}");
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["schema_version"], 3);
        assert_eq!(receipt["taint_reasons"], serde_json::json!([]));
        assert_eq!(receipt["status"], "unsupported");
        assert_eq!(receipt["phase"], "request");
        assert_eq!(receipt["artifacts"].as_str(), ordinary.to_str());
        assert!(ordinary.is_dir());
        assert_eq!(fs::read(&request).unwrap(), request_bytes);
    }
}

#[test]
fn unclaimable_artifact_destinations_fail_before_staging_or_request_reading() {
    let (project, directory) = preflight_rejections::check_unclaimable_preflight();
    admission_and_late_retention::check_admission_and_late_retention(&project, &directory);
}
#[cfg(unix)]
fn run_os(d: &Path, rt: Route, extra: &[&std::ffi::OsStr], ec: Option<&str>) -> Output {
    let mut c = command(rt, d);
    match ec {
        Some(v) => {
            c.env("ANNEAL_OLEAN_CACHE_DIR", v);
        }
        None => {
            c.env_remove("ANNEAL_OLEAN_CACHE_DIR");
        }
    }
    c.args(["verify", "--request", "req.json"]).args(extra);
    #[cfg(not(feature = "setup"))]
    c.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    c.output().unwrap()
}

#[cfg(unix)]
fn ck_d(d: &Path, rt: Route, args: &[&str], ec: Option<&str>, exp: (i32, &str, &str), pat: &str) {
    let s = std::ffi::OsStr::new;
    let mut os = vec![s("--format"), s("json")];
    os.extend(args.iter().copied().map(s));
    let o = run_os(d, rt, &os, ec);
    assert!(o.stderr.is_empty(), "{o:?}");
    let v: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
    let ok = o.status.code() == Some(exp.0) && v["status"] == exp.1 && v["phase"] == exp.2;
    assert!(ok && v["schema_version"] == 3 && v["taint_reasons"] == serde_json::json!([]), "{v}");
    assert!(v["detail"].as_str().unwrap_or("").contains(pat), "{pat}: {v}");
}

#[cfg(unix)]
#[test]
fn rejects_non_utf8_artifacts_human_and_pre_stage_precedence() {
    use std::{
        ffi::{OsStr, OsString},
        fs,
        os::unix::ffi::OsStringExt,
    };
    let (p, s) = (tempfile::tempdir().unwrap(), OsStr::new);
    let d = p.path();
    fs::write(d.join("req.json"), b"{").unwrap();
    let bad = OsString::from_vec(b"bad-\xff".to_vec());
    for rt in [Route::Direct, Route::Cargo] {
        let ho = run_os(d, rt, &[s("--artifacts"), &bad], None);
        let hs = String::from_utf8_lossy(&ho.stdout);
        assert!(ho.status.code() == Some(2) && ho.stderr.is_empty(), "{ho:?}");
        assert!(hs.contains("[FAIL]") && hs.contains("artifact destination path must be UTF-8"));
        let prec = [
            s("--format"),
            s("json"),
            s("--artifacts"),
            &bad,
            s("--receipt-out"),
            s("sub/"),
            s("--olean-cache-dir"),
            s("/.."),
        ];
        let po = run_os(d, rt, &prec, None);
        let pv: serde_json::Value = serde_json::from_slice(&po.stdout).unwrap();
        assert!(po.status.code() == Some(2) && po.stderr.is_empty(), "{po:?}");
        assert!(pv["status"] == "tool_failed" && pv["phase"] == "retention", "{pv}");
        let rec = ["--artifacts", "fresh", "--receipt-out", "sub/", "--olean-cache-dir", "/.."];
        ck_d(d, rt, &rec, None, (2, "tool_failed", "receipt-out"), "invalid receipt");
        assert!(!d.join("fresh").exists() && !d.join(&bad).exists());
    }
}

#[cfg(unix)]
#[test]
fn rejects_invalid_receipt_out_destinations_pre_stage() {
    use std::{
        ffi::{OsStr, OsString},
        fs,
        os::unix::ffi::OsStringExt,
    };
    let (p, dr, s) = (tempfile::tempdir().unwrap(), Route::Direct, OsStr::new);
    let d = p.path();
    fs::write(d.join("req.json"), b"{").unwrap();
    fs::write(d.join("reg"), b"f").unwrap();
    fs::create_dir(d.join("dir")).unwrap();
    std::os::unix::fs::symlink(d.join("reg"), d.join("sym")).unwrap();
    let bad = OsString::from_vec(b"rec-\xff".to_vec());
    let bo = run_os(d, dr, &[s("--format"), s("json"), s("--receipt-out"), &bad], None);
    let bv: serde_json::Value = serde_json::from_slice(&bo.stdout).unwrap();
    let bm = bv["detail"].as_str().unwrap_or("");
    assert!(bo.status.code() == Some(2) && bv["phase"] == "receipt-out" && bm.contains("UTF-8"));
    for (ro, art, pat) in [
        (".", None, "invalid receipt destination path"),
        ("..", None, "invalid receipt destination path"),
        ("dir/", None, "invalid receipt destination path"),
        ("dir/.", None, "invalid receipt destination path"),
        ("dir/..", None, "invalid receipt destination path"),
        ("missing/r.json", None, "cannot canonicalize receipt parent directory"),
        ("reg/r.json", None, "receipt parent path is not a directory"),
        ("sym", None, "receipt destination must not be a symlink"),
        ("dir", None, "receipt destination must be a regular file"),
        ("dir/r.json", Some("dir"), "must not alias or reside inside --artifacts"),
        ("fresh_ro", Some("fresh_ro"), "must not alias or reside inside --artifacts"),
        ("fresh_p", Some("fresh_p/sub"), "must not alias or reside inside --artifacts"),
    ] {
        let rf = format!("--receipt-out={ro}");
        let a: Vec<&str> = match art {
            Some(ap) => vec![&rf, "--artifacts", ap],
            None => vec![&rf],
        };
        for rt in [Route::Direct, Route::Cargo] {
            ck_d(d, rt, &a, None, (2, "tool_failed", "receipt-out"), pat);
        }
    }
    for f in ["dir/r.json", "fresh_ro", "fresh_p"] {
        assert!(!d.join(f).exists());
    }
}

#[cfg(unix)]
#[test]
fn rejects_invalid_olean_cache_and_prebuilt_dir_roots() {
    use std::fs;
    let (p, ext, dr) = (tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap(), Route::Direct);
    let (d, ed) = (p.path(), ext.path());
    fs::write(d.join("req.json"), b"{").unwrap();
    let in_wd = d.join("cache").to_str().unwrap().to_owned();
    let par = d.parent().unwrap().to_str().unwrap();
    let oc = (2, "tool_failed", "olean-cache");
    let rq = (1, "unsupported", "request");
    ck_d(d, dr, &["--olean-cache-dir", "/.."], None, oc, "cannot normalize shared .olean cache");
    ck_d(d, dr, &["--olean-cache-dir", &in_wd], None, oc, "must not be inside or contain");
    ck_d(d, dr, &["--olean-cache-dir", par], None, oc, "must not be inside or contain");
    ck_d(d, Route::Cargo, &[], Some(&in_wd), oc, "must not be inside or contain");
    ck_d(d, dr, &["--no-cache"], Some("/.."), rq, "");
    ck_d(d, dr, &[], Some("/.."), oc, "cannot normalize shared .olean cache");
    ck_d(d, dr, &[], Some(""), rq, "");
    for sub in ["real", "empty", "badm/manifest.json", "okpb"] {
        fs::create_dir_all(ed.join(sub)).unwrap();
    }
    std::os::unix::fs::symlink(ed.join("real"), ed.join("sym")).unwrap();
    fs::write(ed.join("file"), b"x").unwrap();
    fs::write(ed.join("okpb/manifest.json"), b"{}").unwrap();
    let ep = |n: &str| ed.join(n).to_str().unwrap().to_owned();
    for (pb, exp, pat) in [
        ("/..".to_owned(), oc, "cannot normalize --prebuilt-dir"),
        (in_wd, oc, "must not be inside or contain"),
        (ep("sym"), oc, "must not be a symlink"),
        (ep("file"), oc, "is not a directory"),
        (ep("absent"), oc, "does not exist"),
        (ep("empty"), oc, "does not exist"),
        (ep("badm"), oc, "is not a regular file"),
        (ep("okpb"), rq, ""),
    ] {
        ck_d(d, dr, &["--prebuilt-dir", &pb], None, exp, pat);
    }
}
