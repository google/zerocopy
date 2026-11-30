// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Taint reporting for the `--allow-*` policy flags.

use super::*;

#[test]
fn unpinned_policy_taint_emits_stderr_banner_and_v3_failure_receipt() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let missing_tmp = project.path().join("missing-tmp");

    let mut cmd = command(Route::Direct, project.path());
    cmd.env("TMPDIR", &missing_tmp)
        .args(["verify", "--format", "json", "--request"])
        .arg(&request)
        .args([
            "--allow-unpinned-lean",
            "--lean",
            "custom-lean",
            "--capture",
            "cap",
            "--sysroot",
            "sys",
        ]);
    let output = cmd.output().unwrap();
    assert_result(&output, 2, "", "TAINTED");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["schema_version"], 3, "{receipt}");
    assert_eq!(receipt["taint_reasons"], serde_json::json!(["unpinned_lean"]), "{receipt}");
    assert!(receipt.get("tainted").is_none(), "{receipt}");
    assert!(receipt.get("unpinned_lean").is_none(), "{receipt}");
    assert_eq!(receipt["phase"], "staging");
}

#[test]
fn unsandboxed_elaboration_flag_marks_early_failure_receipt_tainted() {
    use std::fs;

    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let mut cmd = command(Route::Direct, project.path());
    cmd.args(["verify", "--format", "json", "--allow-unsandboxed-elaboration", "--request"])
        .arg(&request);
    #[cfg(not(feature = "setup"))]
    cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let output = cmd.output().unwrap();
    assert_result(&output, 1, "", "TAINTED");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["schema_version"], 3, "{receipt}");
    assert_eq!(
        receipt["taint_reasons"],
        serde_json::json!(["unsandboxed_elaboration"]),
        "{receipt}"
    );
    assert_eq!(receipt["status"], "unsupported", "{receipt}");
    assert_eq!(receipt["phase"], "request", "{receipt}");
    assert!(
        receipt.get("elaboration_sandbox").is_none(),
        "pre-sandbox failure must omit elaboration_sandbox: {receipt}"
    );
}

#[test]
fn taint_monoid_combines_all_three_allow_flags_in_canonical_order() {
    use std::fs;

    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let mut cmd = command(Route::Direct, project.path());
    // Pass relaxation flags in reverse lexicographical order to confirm the
    // receipt projects a canonical sorted `BTreeSet<VerificationTaint>`.
    cmd.args([
        "verify",
        "--format",
        "json",
        "--allow-unsandboxed-elaboration",
        "--allow-unpinned-lean",
        "--allow-sorry-in-proof",
        "--lean",
        "fake-lean",
        "--request",
    ])
    .arg(&request);
    #[cfg(not(feature = "setup"))]
    cmd.args(["--capture", "cap", "--sysroot", "sys"]);
    let output = cmd.output().unwrap();
    assert_result(&output, 1, "", "TAINTED");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("--allow-sorry-in-proof"), "{stderr}");
    assert!(stderr.contains("--allow-unpinned-lean"), "{stderr}");
    assert!(stderr.contains("--allow-unsandboxed-elaboration"), "{stderr}");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["schema_version"], 3, "{receipt}");
    assert_eq!(
        receipt["taint_reasons"],
        serde_json::json!(["sorry_in_proof", "unpinned_lean", "unsandboxed_elaboration"]),
        "{receipt}"
    );
    assert_eq!(receipt["status"], "unsupported", "{receipt}");
    assert_eq!(receipt["phase"], "request", "{receipt}");
    assert!(
        receipt.get("elaboration_sandbox").is_none(),
        "pre-sandbox failure must omit elaboration_sandbox: {receipt}"
    );
}

use std::{
    ffi::{OsStr, OsString},
    path::{Path, PathBuf},
};

struct Ctx {
    dir: tempfile::TempDir,
    request: PathBuf,
}

impl Ctx {
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let request = dir.path().join("request.json");
        std::fs::write(&request, b"not JSON\n").unwrap();
        Self { dir, request }
    }

    fn run<I, S>(
        &self,
        rt: Route,
        args: I,
        envs: &[(&str, &str)],
        lean: bool,
    ) -> std::process::Output
    where
        I: IntoIterator<Item = S>,
        S: AsRef<OsStr>,
    {
        let argv: Vec<OsString> = args.into_iter().map(|a| a.as_ref().to_os_string()).collect();
        let mut cmd = command(rt, self.dir.path());
        for &(k, v) in envs {
            cmd.env(k, v);
        }
        cmd.args(&argv);
        #[cfg(not(feature = "setup"))]
        {
            cmd.args(["--capture", "cap", "--sysroot", "sys"]);
            if lean && !argv.iter().any(|a| a == "--lean") {
                cmd.args(["--lean", "lean"]);
            }
        }
        #[cfg(feature = "setup")]
        let _ = lean;
        cmd.output().unwrap()
    }

    fn req<I, S>(&self, pre: &[&str], flags: I, envs: &[(&str, &str)]) -> std::process::Output
    where
        I: IntoIterator<Item = S>,
        S: AsRef<OsStr>,
    {
        let mut argv: Vec<OsString> = pre.iter().map(Into::into).collect();
        argv.push("verify".into());
        argv.extend(flags.into_iter().map(|a| a.as_ref().to_os_string()));
        argv.push("--request".into());
        argv.push(self.request.as_os_str().to_os_string());
        self.run(Route::Direct, argv, envs, true)
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }
}

fn v3(bytes: &[u8], st: &str, ph: &str, exp: &[&str]) {
    let v: serde_json::Value = serde_json::from_slice(bytes).unwrap();
    assert_eq!(v["schema_version"], 3, "{v}");
    assert_eq!((v["status"].as_str(), v["phase"].as_str()), (Some(st), Some(ph)), "{v}");
    assert_eq!(v["taint_reasons"], serde_json::json!(exp), "{v}");
    assert!(v.get("elaboration_sandbox").is_none(), "{v}");
}

#[test]
fn non_sorry_allow_flags_pairwise_and_rustc_global_forwarding() {
    let c = Ctx::new();
    let chk = |rt, fl: &[&str], exp: &[&str], mids: &[&str], abs: &[&str]| {
        let mut argv: Vec<OsString> = vec!["verify".into(), "--format".into(), "json".into()];
        argv.extend(fl.iter().map(Into::into));
        argv.push("--request".into());
        argv.push(c.request.as_os_str().to_os_string());
        let out = c.run(rt, argv, &[], true);
        let err = String::from_utf8_lossy(&out.stderr);
        for mid in mids {
            let banner = format!("WARNING: {mid}; verification result is TAINTED");
            assert_result(&out, 1, "", &banner);
            assert_eq!(err.matches(&banner).count(), 1, "{err}");
        }
        assert!(abs.iter().all(|k| !err.contains(k)), "{err}");
        v3(&out.stdout, "unsupported", "request", exp);
    };
    let (e, u, uf) =
        ("--allow-unsandboxed-elaboration", "--allow-unpinned-lean", "--allow-unstable-feature");
    let m1 = "allowing unstable rustc features whose semantics Anneal does not model (--allow-unstable-feature)";
    let m2 = "running without OS elaborator containment (--allow-unsandboxed-elaboration)";
    let m3 = "running with unpinned Lean (--allow-unpinned-lean)";
    chk(Route::Cargo, &[uf, "doc_cfg"], &["unmodeled_unstable_features"], &[m1], &[u, e]);
    chk(
        Route::Direct,
        &[e, uf, "doc_cfg"],
        &["unmodeled_unstable_features", "unsandboxed_elaboration"],
        &[m1, m2],
        &[u],
    );
    chk(
        Route::Direct,
        &[e, u, "--lean", "c"],
        &["unpinned_lean", "unsandboxed_elaboration"],
        &[m2, m3],
        &[uf],
    );
    chk(
        Route::Direct,
        &[uf, "doc_cfg", uf, "doc_cfg", u, "--lean", "c"],
        &["unmodeled_unstable_features", "unpinned_lean"],
        &[m1, m3],
        &[e],
    );

    let lib = c.path("lib.rs");
    std::fs::write(&lib, b"pub fn z() -> u8 { 0 }\n").unwrap();
    let mut rs: Vec<OsString> = vec!["verify".into(), "rustc".into(), lib.into()];
    rs.extend(
        [
            "--crate-name",
            "c",
            "--spec-file",
            "S=m.lean",
            "--proof-file",
            "P=m.lean",
            e,
            uf,
            "doc_cfg",
            u,
            "--lean",
            "c",
            "--format",
            "json",
        ]
        .iter()
        .map(Into::into),
    );
    let rc = c.run(Route::Cargo, rs, &[], true);
    assert_result(&rc, 2, "", e);
    let e3 = &["unmodeled_unstable_features", "unpinned_lean", "unsandboxed_elaboration"][..];
    v3(&rc.stdout, "tool_failed", "proof", e3);

    let nl = c.run(
        Route::Cargo,
        [
            OsStr::new("verify"),
            OsStr::new(u),
            OsStr::new(uf),
            OsStr::new("doc_cfg"),
            OsStr::new("--request"),
            c.request.as_os_str(),
        ],
        &[],
        false,
    );
    assert_result(&nl, 2, "", u);
    assert_result(&nl, 2, "", "--lean");
    assert!(nl.stdout.is_empty(), "{nl:?}");
}

#[test]
fn untainted_baseline_and_human_format_with_receipt_out_report_taint() {
    let c = Ctx::new();
    let j = c.req(&[], ["--format", "json"], &[]);
    let h = c.req(&[], [] as [&str; 0], &[]);
    assert_eq!(j.status.code(), Some(1), "{j:?}");
    v3(&j.stdout, "unsupported", "request", &[]);
    assert_result(&h, 1, "VERIFICATION FAILED (unsupported in phase `request`, exit 1)", "");
    for b in [&j.stderr, &h.stderr, &h.stdout] {
        let t = String::from_utf8_lossy(b);
        assert!(!t.contains("TAINTED") && !t.contains("! TAINT") && !t.contains("WARNING:"), "{t}");
    }
    let ro = c.path("ro.json");
    let th = c.run(
        Route::Cargo,
        [
            OsStr::new("verify"),
            OsStr::new("--allow-unsandboxed-elaboration"),
            OsStr::new("--allow-unpinned-lean"),
            OsStr::new("--lean"),
            OsStr::new("c"),
            OsStr::new("--allow-unstable-feature"),
            OsStr::new("doc_cfg"),
            OsStr::new("--receipt-out"),
            ro.as_os_str(),
            OsStr::new("--request"),
            c.request.as_os_str(),
        ],
        &[],
        true,
    );
    let r1 = ("unmodeled_unstable_features", "--allow-unstable-feature");
    let r2 = ("unpinned_lean", "--allow-unpinned-lean");
    let r3 = ("unsandboxed_elaboration", "--allow-unsandboxed-elaboration");
    let exp = [r1.0, r2.0, r3.0];
    assert_result(&th, 1, &format!("[TAINTED RUN: {}]", exp.join(", ")), "TAINTED");
    let tho = String::from_utf8_lossy(&th.stdout);
    for (a, f) in [r1, r2, r3] {
        assert!(tho.contains(&format!("  ! TAINT    : {a} ({f})")), "{tho}");
    }
    assert!(tho.contains(&format!("  Receipt    : {}", ro.display())), "{tho}");
    v3(&std::fs::read(&ro).unwrap(), "unsupported", "request", &exp);
}

#[test]
fn quiet_color_and_preflight_failures_preserve_taint_signals() {
    let c = Ctx::new();
    let (ro, e) = (c.path("q.json"), "--allow-unsandboxed-elaboration");
    let b = "WARNING: running without OS elaborator containment (--allow-unsandboxed-elaboration); verification result is TAINTED";
    let force_color = [("CARGO_TERM_COLOR", "always"), ("FORCE_COLOR", "1")];
    let q = c.req(
        &["-q", "--color", "never"],
        [OsStr::new(e), OsStr::new("--receipt-out"), ro.as_os_str()],
        &force_color,
    );
    let row = "  ! TAINT    : unsandboxed_elaboration (--allow-unsandboxed-elaboration)";
    assert_result(&q, 1, row, &format!("{b}\n"));
    let qo = String::from_utf8_lossy(&q.stdout);
    let qe = String::from_utf8_lossy(&q.stderr);
    assert!(qo.contains("[TAINTED RUN: unsandboxed_elaboration]"), "{qo}");
    assert!(!qo.contains("Receipt    :") && !qo.contains("Detail     :"), "{qo}");
    assert!(!qo.contains("\x1b[") && !qe.contains("\x1b["), "stdout:\n{qo}\nstderr:\n{qe}");
    v3(&std::fs::read(&ro).unwrap(), "unsupported", "request", &["unsandboxed_elaboration"]);

    // Verify the forced-color env emits ANSI escapes without `--color never`.
    let env_col = c.req(&["-q"], [e], &force_color);
    assert_result(&env_col, 1, row, &format!("\x1b[1;33m{b}\x1b[0m\n"));
    assert!(String::from_utf8_lossy(&env_col.stdout).contains("\x1b["), "{env_col:?}");

    let col = c.req(&["--color", "always"], ["--format", "json", e], &[]);
    assert_result(&col, 1, "", &format!("\x1b[1;33m{b}\x1b[0m\n"));
    v3(&col.stdout, "unsupported", "request", &["unsandboxed_elaboration"]);

    let pf = |flag: &str, val: &Path, ph: &str, rn: Option<&str>| {
        let mut fl: Vec<OsString> =
            vec!["--format".into(), "json".into(), e.into(), flag.into(), val.into()];
        let rp = rn.map(|n| c.path(n));
        if let Some(ref p) = rp {
            fl.push("--receipt-out".into());
            fl.push(p.into());
        }
        let out = c.req(&[], fl, &[]);
        assert_result(&out, 2, "", "TAINTED");
        v3(&out.stdout, "tool_failed", ph, &["unsandboxed_elaboration"]);
        if let Some(p) = rp {
            v3(&std::fs::read(&p).unwrap(), "tool_failed", ph, &["unsandboxed_elaboration"]);
        }
    };
    pf("--prebuilt-dir", &c.path("no"), "olean-cache", Some("pb.json"));
    pf("--olean-cache-dir", &c.request, "olean-cache", Some("oc.json"));
    pf("--artifacts", &c.request, "retention", Some("ar.json"));
    pf("--receipt-out", &c.request, "receipt-out", None);
    assert_eq!(std::fs::read(&c.request).unwrap(), b"not JSON\n");
}
