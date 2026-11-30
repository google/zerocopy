// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unclaimable `--artifacts` preflight and human-verdict rejection checks.

use std::{fs, path::PathBuf};

use tempfile::TempDir;

use super::*;

pub(super) fn check_unclaimable_preflight() -> (TempDir, PathBuf) {
    let project = tempfile::tempdir().unwrap();
    let directory = project.path().join("existing-directory");
    fs::create_dir(&directory).unwrap();
    fs::write(directory.join("keep"), b"caller evidence").unwrap();
    let file = project.path().join("existing-file");
    fs::write(&file, b"caller file").unwrap();
    // Relative destinations resolve against the working directory, which
    // `command` sets to `project`.
    let base_destinations = [
        (directory.clone(), "already exists"),
        (PathBuf::from("existing-directory"), "already exists"),
        (file.clone(), "already exists"),
        (project.path().join("missing-parent/out"), "artifact destination parent"),
        (file.join("out"), "artifact destination parent"),
        (project.path().join("missing-parent/."), "must end in a new directory name"),
    ];
    #[cfg(unix)]
    let unix_destinations = {
        let dangling = project.path().join("dangling-link");
        std::os::unix::fs::symlink(project.path().join("absent-target"), &dangling).unwrap();
        // With a trailing separator, `lstat` follows the link but `mkdir`
        // still refuses it.
        vec![(PathBuf::from("dangling-link/"), "already exists"), (dangling, "already exists")]
    };
    #[cfg(not(unix))]
    let unix_destinations: [(PathBuf, &str); 0] = [];
    let destinations: Vec<_> = base_destinations.into_iter().chain(unix_destinations).collect();
    // A missing request and a missing temp parent would each fail later
    // phases. The receipt must still name retention, showing the destination
    // was rejected before staging, request parsing, capture, or Lean.
    let missing_tmp = project.path().join("missing-temp");
    for route in [Route::Direct, Route::Cargo] {
        for (destination, detail) in &destinations {
            let mut child = command(route, project.path());
            child
                .env("TMPDIR", &missing_tmp)
                .arg("verify")
                .args(["--format", "json"])
                .arg("--request")
                .arg(project.path().join("missing-request"))
                .arg("--artifacts")
                .arg(destination);
            #[cfg(not(feature = "setup"))]
            child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
            let output = child.output().unwrap();
            assert_result(&output, 2, "", "");
            assert!(output.stderr.is_empty(), "{output:?}");
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["schema_version"], 3, "{receipt}");
            assert_eq!(receipt["status"], "tool_failed", "{receipt}");
            assert_eq!(receipt["phase"], "retention", "{receipt}");
            assert!(receipt["detail"].as_str().unwrap().contains(detail), "{receipt}");
            assert!(receipt.get("artifacts").is_none(), "{receipt}");
            assert!(!missing_tmp.exists());
        }
    }
    // Default human verdict card + `--receipt-out` also honor `--artifacts`
    // preflight rejection before staging.
    let receipt_file = project.path().join("preflight-receipt.json");
    let mut human_child = command(Route::Direct, project.path());
    human_child
        .env_remove("CARGO_TERM_COLOR")
        .env_remove("CLICOLOR_FORCE")
        .env_remove("FORCE_COLOR")
        .env("TMPDIR", &missing_tmp)
        .arg("verify")
        .arg("--request")
        .arg(project.path().join("missing-request"))
        .arg("--artifacts")
        .arg(&directory)
        .arg("--receipt-out")
        .arg(&receipt_file);
    #[cfg(not(feature = "setup"))]
    human_child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let human_out = human_child.output().unwrap();
    assert_result(
        &human_out,
        2,
        "[FAIL] VERIFICATION FAILED (tool_failed in phase `retention`, exit 2)",
        "",
    );
    let written_receipt: serde_json::Value =
        serde_json::from_slice(&fs::read(&receipt_file).unwrap()).unwrap();
    assert_eq!(written_receipt["status"], "tool_failed", "{written_receipt}");
    assert_eq!(written_receipt["phase"], "retention", "{written_receipt}");
    assert!(written_receipt.get("artifacts").is_none(), "{written_receipt}");
    assert!(!missing_tmp.exists());

    assert_eq!(fs::read(directory.join("keep")).unwrap(), b"caller evidence");
    assert_eq!(fs::read_dir(&directory).unwrap().count(), 1);
    assert_eq!(fs::read(&file).unwrap(), b"caller file");
    assert!(!project.path().join("missing-parent").exists());
    assert!(!project.path().join("absent-target").exists());
    (project, directory)
}

fn run_pre(
    route: Route,
    dir: &std::path::Path,
    art: impl AsRef<std::ffi::OsStr>,
    extra: &[&str],
) -> std::process::Output {
    let mut c = command(route, dir);
    for k in ["CARGO_TERM_COLOR", "CLICOLOR_FORCE", "FORCE_COLOR"] {
        c.env_remove(k);
    }
    c.env("TMPDIR", dir.join("missing-tmp"))
        .args(["verify", "--request"])
        .arg(dir.join("missing-request"))
        .arg("--artifacts")
        .arg(art)
        .args(extra);
    #[cfg(not(feature = "setup"))]
    c.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    c.output().unwrap()
}

fn chk_fail(out: &std::process::Output, rc: i32, phase: &str, pat: &str) -> serde_json::Value {
    assert_eq!(out.status.code(), Some(rc), "{out:?}");
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(v["schema_version"] == 3 && v["status"] == "tool_failed" && v["phase"] == phase);
    assert!(v["detail"].as_str().unwrap().contains(pat), "{pat} not in {v}");
    assert!(v.get("artifacts").is_none(), "{v}");
    v
}

#[test]
fn preflight_edge_paths_normalization_and_unix_symlinks() {
    let p = tempfile::tempdir().unwrap();
    let d = p.path();
    let (ed, ef, tmp) = (d.join("ed"), d.join("ef"), d.join("missing-tmp"));
    fs::create_dir(&ed).unwrap();
    fs::write(ed.join("keep"), b"ev").unwrap();
    fs::write(&ef, b"fl").unwrap();
    let eo = run_pre(Route::Direct, d, "", &["--format", "json"]);
    assert_eq!((eo.status.code(), eo.stdout.is_empty()), (Some(2), true));
    assert!(String::from_utf8_lossy(&eo.stderr).contains("a value is required for '--artifacts"));
    for (art, pat, hint) in [
        ("/", "already exists", Some("--overwrite-artifacts")),
        ("ed", "already exists", Some("--overwrite-artifacts")),
        ("ed///", "already exists", None),
        ("ed/..", "already exists", None),
        (".", "already exists", None),
        ("mp/..", "must end in a new directory name", None),
        ("mp///out", "artifact destination parent mp:", None),
    ] {
        for route in [Route::Direct, Route::Cargo] {
            let out = run_pre(route, d, art, &["--format", "auto"]);
            assert!(out.stderr.is_empty(), "{out:?}");
            let v = chk_fail(&out, 2, "retention", pat);
            if let Some(h) = hint {
                assert!(v["hint"].as_str().unwrap().contains(h), "{v}");
            }
            assert!(!tmp.exists() && !d.join("mp").exists());
        }
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let (sd, sf, dn) = (d.join("sd"), d.join("sf"), d.join("dn"));
        symlink(&ed, &sd).unwrap();
        symlink(&ef, &sf).unwrap();
        symlink(d.join("no-such"), &dn).unwrap();
        let (sfo, dno) = (sf.join("out"), dn.join("out"));
        let (j, jo) = (["--format", "json"], ["--format", "json", "--overwrite-artifacts"]);
        for (art, ex, pat) in [
            (sd.as_path(), &j[..], "already exists"),
            (std::path::Path::new("sd///"), &j[..], "already exists"),
            (sd.as_path(), &jo[..], "is a symlink"),
            (sf.as_path(), &j[..], "already exists"),
            (sfo.as_path(), &j[..], "is not a directory"),
            (dno.as_path(), &j[..], "artifact destination parent"),
        ] {
            chk_fail(&run_pre(Route::Direct, d, art, ex), 2, "retention", pat);
        }
    }
    assert!(fs::read(ed.join("keep")).unwrap() == b"ev" && fs::read(&ef).unwrap() == b"fl");
}

#[test]
fn preflight_receipt_out_precedence_and_overwrite_guard() {
    let p = tempfile::tempdir().unwrap();
    let d = p.path();
    let (sub, ro) = (d.join("sub"), d.join("rcpt.json"));
    let ed = sub.join("ed");
    fs::create_dir_all(&ed).unwrap();
    fs::write(ed.join("keep"), b"ev").unwrap();
    let (ros, eds) = (ro.to_str().unwrap(), ed.to_str().unwrap());
    let (nd, al) = (d.join("no-dir/r.json"), ed.join("r.json"));
    for (art, rpath, pat) in [
        ("ed", nd.to_str().unwrap(), "cannot canonicalize receipt parent"),
        ("mp/out", eds, "must be a regular file"),
        ("ed", al.to_str().unwrap(), "must not alias or reside inside"),
    ] {
        let a = ["--format", "json", "--receipt-out", rpath];
        chk_fail(&run_pre(Route::Direct, &sub, art, &a), 2, "receipt-out", pat);
    }
    #[cfg(unix)]
    {
        use std::{ffi::OsString, os::unix::ffi::OsStringExt};
        fs::write(&ro, b"{\"stale\":true}").unwrap();
        let bad = OsString::from_vec(b"bad-\xff".to_vec());
        let a = ["--format", "json", "--receipt-out", ros];
        chk_fail(&run_pre(Route::Direct, &sub, &bad, &a), 2, "retention", "must be UTF-8");
        assert_eq!(fs::read(&ro).unwrap(), b"{\"stale\":true}");
    }
    let oa = ["--format", "json", "--overwrite-artifacts", "--receipt-out", ros];
    for (art, pat) in [
        ("ed", "which cargo-anneal does not produce"),
        ("ed/..", "must end in a directory name"),
        (".", "must end in a directory name"),
    ] {
        fs::write(&ro, b"{\"stale\":true}").unwrap();
        let v = chk_fail(&run_pre(Route::Direct, &sub, art, &oa), 2, "retention", pat);
        let disk = fs::read(&ro).unwrap();
        assert_eq!(serde_json::from_slice::<serde_json::Value>(&disk).unwrap(), v);
    }
    assert!(!sub.join("missing-tmp").exists() && fs::read(ed.join("keep")).unwrap() == b"ev");
}

#[test]
fn preflight_preserves_taints_and_bypasses_request_and_shards() {
    let p = tempfile::tempdir().unwrap();
    let d = p.path();
    let (ed, sp) = (d.join("ed"), d.join("missing-shards.json"));
    fs::create_dir(&ed).unwrap();
    fs::write(ed.join("keep"), b"ev").unwrap();
    let s = format!(
        "--verify-shard-plan missing-shards.json --shard-max-bodies 1 --allow-unpinned-lean --allow-unsandboxed-elaboration --allow-unstable-feature asm_const --receipt-out tainted.json{}",
        if cfg!(feature = "setup") { " --lean lean" } else { "" }
    );
    let tf: Vec<_> = s.split(' ').collect();
    let jo = run_pre(Route::Direct, d, "mp/out", &[&tf[..], &["--format", "json"]].concat());
    let v = chk_fail(&jo, 2, "retention", "artifact destination parent");
    let ts = "unmodeled_unstable_features,unpinned_lean,unsandboxed_elaboration";
    assert_eq!(v["taint_reasons"], serde_json::json!(ts.split(',').collect::<Vec<_>>()));
    assert_eq!(String::from_utf8_lossy(&jo.stderr).matches("TAINTED").count(), 3);
    let ho = run_pre(Route::Cargo, d, "ed", &tf);
    let hs = String::from_utf8_lossy(&ho.stdout);
    assert!(ho.status.code() == Some(2) && hs.contains("[FAIL] VERIFICATION FAILED (tool_failed in phase `retention`, exit 2)  [TAINTED RUN:") && hs.contains("! TAINT    : unmodeled_unstable_features") && hs.contains("  Hint       :") && hs.contains("  Receipt    :") && !hs.contains("  Artifacts  :"), "{hs}");
    let qo = run_pre(Route::Direct, d, "ed", &[&tf[..], &["--quiet"]].concat());
    let qs = String::from_utf8_lossy(&qo.stdout);
    assert!(qo.status.code() == Some(2) && qs.contains("[TAINTED RUN:") && !qs.contains("  Hint"));
    assert!(!d.join("missing-tmp").exists() && !sp.exists());
    assert_eq!(fs::read(ed.join("keep")).unwrap(), b"ev");
}
