// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--artifacts` destinations, early failure receipts, and
//! `--overwrite-artifacts`.
//!
//! This module holds the early failure receipt test. `destinations` holds
//! the `--artifacts` destination tests, and `overwrite` holds the
//! `--overwrite-artifacts` tests.

use super::*;

#[path = "artifacts_and_overwrite/destinations.rs"]
mod destinations;
#[path = "artifacts_and_overwrite/overwrite.rs"]
mod overwrite;

#[test]
fn early_verification_failures_have_versioned_receipts() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let existing = project.path().join("existing");
    fs::create_dir(&existing).unwrap();
    fs::write(existing.join("keep"), b"caller evidence").unwrap();
    for route in [Route::Direct, Route::Cargo] {
        for phase in ["staging", "retention"] {
            let mut child = command(route, project.path());
            child.args(["verify", "--format", "json"]).arg("--request").arg(&request);
            #[cfg(not(feature = "setup"))]
            child.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
            if phase == "staging" {
                child.env("TMPDIR", project.path().join("missing-temp"));
            } else {
                child.arg("--artifacts").arg(&existing);
            }
            let output = child.output().unwrap();
            assert_result(&output, 2, "", "");
            assert!(output.stderr.is_empty(), "{output:?}");
            let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["schema_version"], 3, "{receipt}");
            assert_eq!(receipt["taint_reasons"], serde_json::json!([]));
            assert!(receipt.get("tainted").is_none(), "{receipt}");
            assert_eq!(receipt["status"], "tool_failed");
            assert_eq!(receipt["phase"], phase);
            assert_eq!(fs::read(existing.join("keep")).unwrap(), b"caller evidence");
            assert_eq!(fs::read_dir(&existing).unwrap().count(), 1);
        }
    }
}
fn run_v(d: &Path, rt: Route, extra: &str, tmp: Option<&Path>) -> Output {
    let mut c = command(rt, d);
    if let Some(t) = tmp {
        c.env("TMPDIR", t);
    }
    c.arg("verify").args(extra.split(' '));
    #[cfg(not(feature = "setup"))]
    c.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    c.output().unwrap()
}

fn parse_err(o: &Output, code: i32, st: &str, ph: &str, pat: &str) -> serde_json::Value {
    assert!(o.status.code() == Some(code) && o.stderr.is_empty(), "{o:?}");
    let v: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
    let ok = v["schema_version"] == 3 && v["status"] == st && v["phase"] == ph;
    assert!(ok && v.get("tainted").is_none() && v["taint_reasons"] == serde_json::json!([]), "{v}");
    assert!(v["detail"].as_str().unwrap_or("").contains(pat), "{pat}: {v}");
    v
}

#[test]
fn early_request_read_parse_and_retention_distinction() {
    use std::fs;
    let p = tempfile::tempdir().unwrap();
    let d = p.path();
    fs::create_dir(d.join("req_dir")).unwrap();
    fs::write(d.join("bad.json"), b"not JSON\n").unwrap();
    for rt in [Route::Direct, Route::Cargo] {
        let am = format!("art-miss-{rt:?}");
        let om =
            run_v(d, rt, &format!("--format json --request absent.json --artifacts {am}"), None);
        let vm = parse_err(&om, 2, "tool_failed", "request", "No such file");
        assert!(vm["artifacts"] == am && d.join(&am).is_dir());

        let od = run_v(d, rt, "--format json --request req_dir", None);
        let vd = parse_err(&od, 2, "tool_failed", "request", "expected a regular file");
        assert!(vd["artifacts"].is_null(), "{vd}");

        let (ab, rb) = (format!("art-bad-{rt:?}"), format!("rec-bad-{rt:?}.json"));
        let args = format!("--format json --request bad.json --artifacts {ab} --receipt-out {rb}");
        let ob = run_v(d, rt, &args, None);
        let vb = parse_err(&ob, 1, "unsupported", "request", "expected");
        assert!(vb["artifacts"] == ab && d.join(&ab).is_dir());
        let rr: serde_json::Value =
            serde_json::from_slice(&fs::read(d.join(&rb)).unwrap()).unwrap();
        assert_eq!(rr, vb);
        assert_eq!(fs::read(d.join("bad.json")).unwrap(), b"not JSON\n");
    }
}

#[test]
fn early_receipt_out_human_taint_and_escalation() {
    use std::fs;
    let (p, dr) = (tempfile::tempdir().unwrap(), Route::Direct);
    let d = p.path();
    fs::write(d.join("bad.json"), b"{").unwrap();
    fs::create_dir(d.join("existing")).unwrap();
    let mt = d.join("missing-tmp");
    for (ph, ex, rn, pat) in [
        (
            "staging",
            "--format human --request bad.json --receipt-out r_stg.json",
            "r_stg.json",
            "No such file",
        ),
        (
            "retention",
            "--format human --request bad.json --artifacts existing --receipt-out r_ret.json",
            "r_ret.json",
            "already exists",
        ),
    ] {
        let o = run_v(d, dr, ex, if ph == "staging" { Some(&mt) } else { None });
        let s = String::from_utf8_lossy(&o.stdout);
        assert!(o.status.code() == Some(2) && o.stderr.is_empty(), "{o:?}");
        assert!(
            s.contains(&format!("VERIFICATION FAILED (tool_failed in phase `{ph}`, exit 2)")),
            "{s}"
        );
        assert!(
            s.contains("  Detail     :")
                && s.contains(&format!("  Receipt    : {rn}"))
                && s.contains(pat),
            "{s}"
        );
        let rec: serde_json::Value =
            serde_json::from_slice(&fs::read(d.join(rn)).unwrap()).unwrap();
        assert!(
            rec["schema_version"] == 3
                && rec["status"] == "tool_failed"
                && rec["phase"] == ph
                && rec.get("artifacts").is_none(),
            "{rec}"
        );
    }
    let ot = run_v(
        d,
        dr,
        "--format human -q --allow-unsandboxed-elaboration --request bad.json --receipt-out r_t.json",
        Some(&mt),
    );
    let (st, se) = (String::from_utf8_lossy(&ot.stdout), String::from_utf8_lossy(&ot.stderr));
    assert!(ot.status.code() == Some(2) && se.contains("allow-unsandboxed-elaboration"), "{ot:?}");
    assert!(
        st.contains("[FAIL]")
            && st
                .contains("! TAINT    : unsandboxed_elaboration (--allow-unsandboxed-elaboration)"),
        "{st}"
    );
    assert!(!st.contains("Detail     :") && !st.contains("Receipt    :"), "{st}");
    let tr: serde_json::Value =
        serde_json::from_slice(&fs::read(d.join("r_t.json")).unwrap()).unwrap();
    assert_eq!(tr["taint_reasons"], serde_json::json!(["unsandboxed_elaboration"]));
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let ro_dir = d.join("ro_dir");
        fs::create_dir(&ro_dir).unwrap();
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555)).unwrap();
        if fs::File::create(ro_dir.join("probe")).is_err() {
            let oe1 = run_v(
                d,
                dr,
                "--format json --request bad.json --receipt-out ro_dir/e1.json",
                Some(&mt),
            );
            parse_err(&oe1, 2, "tool_failed", "receipt-out", "cannot create temporary receipt");
            let oe2 = run_v(
                d,
                dr,
                "--format json --request bad.json --artifacts fresh_esc --receipt-out ro_dir/e2.json",
                None,
            );
            let ve2 =
                parse_err(&oe2, 2, "tool_failed", "receipt-out", "cannot create temporary receipt");
            assert!(ve2.get("artifacts").is_none() && !d.join("fresh_esc").exists());
        }
        let _ = fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o700));
    }
}

#[test]
fn early_fast_check_pre_stage_conflicts_and_human_override() {
    use std::fs;
    let (p, dr) = (tempfile::tempdir().unwrap(), Route::Direct);
    let d = p.path();
    fs::write(d.join("bad.json"), b"{").unwrap();
    let mt = d.join("missing-tmp");
    for (flag, extra) in [
        ("--receipt-out", "--receipt-out fc_r.json"),
        ("--artifacts", "--artifacts fc_art"),
        ("--export-lean-lib", "--export-lean-lib"),
        ("--overwrite-artifacts", "--overwrite-artifacts"),
        ("--paranoid-quorum", "--paranoid-quorum"),
        ("--format", "--format json"),
    ] {
        let o = run_v(d, dr, &format!("--fast-check --request bad.json {extra}"), Some(&mt));
        let e = String::from_utf8_lossy(&o.stderr);
        assert!(o.status.code() == Some(2) && o.stdout.is_empty(), "{o:?}");
        assert!(e.contains("cannot be used with") && e.contains(flag), "{e}");
    }
    let ok = run_v(d, dr, "--fast-check --format auto --request bad.json", Some(&mt));
    let (os, oe) = (String::from_utf8_lossy(&ok.stdout), String::from_utf8_lossy(&ok.stderr));
    assert!(
        ok.status.code() == Some(2) && oe.contains("--fast-check") && oe.contains("TAINTED"),
        "{ok:?}"
    );
    assert!(
        os.contains("VERIFICATION FAILED (tool_failed in phase `staging`, exit 2)")
            && os.contains("! TAINT    : fast_check_dev_mode (--fast-check)"),
        "{os}"
    );
    assert!(!mt.exists() && !d.join("fc_r.json").exists() && !d.join("fc_art").exists());
}
