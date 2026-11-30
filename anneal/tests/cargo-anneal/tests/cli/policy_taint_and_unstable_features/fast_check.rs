// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fast-check mode refuses receipt and artifact outputs.

use super::*;

#[test]
fn fast_check_refuses_receipt_outputs_and_never_emits_receipt_v3() {
    use std::fs;

    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let lib_rs = project.path().join("lib.rs");
    let spec_lean = project.path().join("Spec.lean");
    let proof_lean = project.path().join("Proof.lean");
    fs::write(&lib_rs, b"pub fn id(x: u32) -> u32 { x }\n").unwrap();
    fs::write(&spec_lean, b"-- spec\n").unwrap();
    fs::write(&proof_lean, b"-- proof\n").unwrap();

    // Pre-populate an existing artifact directory so an `--overwrite-artifacts`
    // bypass would delete `result.json` or `lean-lib/Captured.olean`.
    let existing_art = project.path().join("existing-art");
    fs::create_dir_all(existing_art.join("lean-lib")).unwrap();
    fs::write(existing_art.join(".cargo-anneal-artifacts"), b"").unwrap();
    fs::write(existing_art.join("result.json"), b"{\"status\":\"crate_verified\"}\n").unwrap();
    fs::write(existing_art.join("lean-lib/Captured.olean"), b"olean").unwrap();

    let conflict_cases: &[(&[&str], &str)] = &[
        (&["--receipt-out", "receipt.json"], "--receipt-out"),
        (&["--artifacts", "art"], "--artifacts"),
        (&["--artifacts", "art", "--export-lean-lib"], "--artifacts"),
        (&["--export-lean-lib"], "--export-lean-lib"),
        (&["--overwrite-artifacts"], "--overwrite-artifacts"),
        (&["--artifacts", "existing-art", "--overwrite-artifacts"], "--artifacts"),
        (
            &["--artifacts", "existing-art", "--overwrite-artifacts", "--export-lean-lib"],
            "--artifacts",
        ),
        (&["--paranoid-quorum"], "--paranoid-quorum"),
        (&["--format", "json"], "--format json"),
    ];

    for &(conflicting, expected_flag) in conflict_cases {
        // (a) Single-level `--request` invocation: must reject specifically on
        //     `--fast-check` (never vacuously on `requires --artifacts`).
        let mut cmd = command(Route::Direct, project.path());
        cmd.args(["verify", "--fast-check", "--request"]).arg(&request).args(conflicting);
        #[cfg(not(feature = "setup"))]
        cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let output = cmd.output().unwrap();
        assert_result(&output, 2, "", "--fast-check");
        assert_result(&output, 2, "", expected_flag);
        assert!(output.stdout.is_empty(), "{conflicting:?}: {output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!stderr.contains("requires `--artifacts"), "{stderr}");

        // (b) Split across `verify --fast-check rustc ... <conflicting>`.
        let spec_arg = format!("Spec={}", spec_lean.display());
        let proof_arg = format!("Proof={}", proof_lean.display());
        let mut split_before = command(Route::Direct, project.path());
        split_before
            .args(["verify", "--fast-check", "rustc"])
            .arg(&lib_rs)
            .args([
                "--crate-name",
                "c",
                "--edition",
                "2024",
                "--spec-file",
                &spec_arg,
                "--proof-file",
                &proof_arg,
                "--spec-decl",
                "Spec.specs",
                "--theorem",
                "Proof.verify",
            ])
            .args(conflicting);
        #[cfg(not(feature = "setup"))]
        split_before.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let out_before = split_before.output().unwrap();
        assert_result(&out_before, 2, "", "--fast-check");
        assert_result(&out_before, 2, "", expected_flag);
        assert!(out_before.stdout.is_empty(), "split_before {conflicting:?}: {out_before:?}");

        // (c) Split across `verify <conflicting> rustc ... --fast-check`.
        let mut split_after = command(Route::Direct, project.path());
        split_after.arg("verify").args(conflicting).arg("rustc").arg(&lib_rs).args([
            "--crate-name",
            "c",
            "--edition",
            "2024",
            "--spec-file",
            &spec_arg,
            "--proof-file",
            &proof_arg,
            "--spec-decl",
            "Spec.specs",
            "--theorem",
            "Proof.verify",
            "--fast-check",
        ]);
        #[cfg(not(feature = "setup"))]
        split_after.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        let out_after = split_after.output().unwrap();
        assert_result(&out_after, 2, "", "--fast-check");
        assert_result(&out_after, 2, "", expected_flag);
        assert!(out_after.stdout.is_empty(), "split_after {conflicting:?}: {out_after:?}");
    }

    assert!(!project.path().join("receipt.json").exists());
    assert!(!project.path().join("art").exists());
    assert!(existing_art.join("result.json").is_file());
    assert!(existing_art.join("lean-lib/Captured.olean").is_file());

    // Even when `--format auto` runs over a non-TTY pipe, `--fast-check`
    // emits human output with explicit tainting rather than Receipt v3 JSON.
    let mut cmd = command(Route::Direct, project.path());
    cmd.args(["verify", "--fast-check", "--format", "auto", "--request"]).arg(&request);
    #[cfg(not(feature = "setup"))]
    cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let output = cmd.output().unwrap();
    assert_result(&output, 1, "fast_check_dev_mode", "UNVERIFIED_DEV_ONLY");
    assert_result(&output, 1, "[FAIL]", "TAINTED");
    assert!(
        serde_json::from_slice::<serde_json::Value>(&output.stdout).is_err(),
        "fast-check must never emit JSON receipt: {}",
        String::from_utf8_lossy(&output.stdout)
    );
}

struct Fc {
    dir: tempfile::TempDir,
    req: std::path::PathBuf,
}
impl Fc {
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let req = dir.path().join("request.json");
        std::fs::write(&req, b"not JSON\n").unwrap();
        Self { dir, req }
    }
    fn run<I, S>(&self, rt: Route, args: I, envs: &[(&str, &str)]) -> std::process::Output
    where
        I: IntoIterator<Item = S>,
        S: AsRef<std::ffi::OsStr>,
    {
        let argv: Vec<std::ffi::OsString> =
            args.into_iter().map(|a| a.as_ref().to_os_string()).collect();
        let mut cmd = command(rt, self.dir.path());
        cmd.args(&argv);
        #[cfg(not(feature = "setup"))]
        {
            cmd.args(["--capture", "cap", "--sysroot", "sys"]);
            if !argv.iter().any(|a| a == std::ffi::OsStr::new("--lean")) {
                cmd.args(["--lean", "lean"]);
            }
        }
        for k in ["CARGO_TERM_COLOR", "NO_COLOR", "TERM", "CLICOLOR_FORCE", "FORCE_COLOR"] {
            cmd.env_remove(k);
        }
        for &(k, v) in envs {
            cmd.env(k, v);
        }
        cmd.output().unwrap()
    }
    fn c<I, S>(&self, args: I) -> std::process::Output
    where
        I: IntoIterator<Item = S>,
        S: AsRef<std::ffi::OsStr>,
    {
        self.run(Route::Cargo, args, &[])
    }
    fn d<I, S>(&self, pre: &[&str], ex: I, envs: &[(&str, &str)]) -> std::process::Output
    where
        I: IntoIterator<Item = S>,
        S: AsRef<std::ffi::OsStr>,
    {
        let mut args: Vec<std::ffi::OsString> = pre.iter().map(Into::into).collect();
        args.extend(["verify", "--fast-check"].into_iter().map(Into::into));
        args.extend(ex.into_iter().map(|a| a.as_ref().to_os_string()));
        args.push("--request".into());
        args.push(self.req.clone().into_os_string());
        self.run(Route::Direct, args, envs)
    }
    fn p(&self, n: &str) -> std::path::PathBuf {
        self.dir.path().join(n)
    }
}

const FC_BAN: &str = "WARNING: running in --fast-check unverified dev-only mode ([6/6] kernel replay and audit skipped); result is UNVERIFIED_DEV_ONLY and TAINTED (no receipt emitted)";
const FC_ROW: &str = "  ! TAINT    : fast_check_dev_mode (--fast-check)";

#[test]
fn fast_check_cargo_route_and_manifest_conflicts_emit_exact_reasons() {
    use std::ffi::OsString;

    let c = Fc::new();
    let ro = c.p("ro.json").into_os_string();
    let art = c.p("art").into_os_string();
    let (m_c, m_u) = ("cannot be used with", "unverified dev-only mode and cannot be used with");
    let mp = ["--manifest-path", "Cargo.toml", "--proof-dir", "p"];
    let cases: &[(Vec<OsString>, &str, &str)] = &[
        (vec!["--receipt-out".into(), ro], "--receipt-out", m_c),
        (vec!["--artifacts".into(), art], "--artifacts", m_c),
        (vec!["--export-lean-lib".into()], "--export-lean-lib", m_c),
        (vec!["--overwrite-artifacts".into()], "--overwrite-artifacts", m_c),
        (vec!["--paranoid-quorum".into()], "--paranoid-quorum", m_c),
        (vec!["--format".into(), "json".into()], "--format json", m_u),
        (vec!["--format=json".into()], "--format json", m_u),
    ];
    for (args, flag, msg) in cases {
        let before: Vec<OsString> = ["verify", "--fast-check"]
            .into_iter()
            .chain(mp)
            .map(Into::into)
            .chain(args.iter().cloned())
            .collect();
        let after: Vec<OsString> = ["verify"]
            .into_iter()
            .chain(mp)
            .map(Into::into)
            .chain(args.iter().cloned())
            .chain(std::iter::once(OsString::from("--fast-check")))
            .collect();
        for cmd in [before, after] {
            let out = c.c(&cmd);
            let se = String::from_utf8_lossy(&out.stderr);
            assert_result(&out, 2, "", "--fast-check");
            assert!(
                out.stdout.is_empty() && se.contains(flag) && se.contains(msg),
                "{cmd:?}: {se}"
            );
        }
    }
    let out = c.c([
        OsString::from("verify"),
        "--fast-check".into(),
        "--format".into(),
        "json".into(),
        "--request".into(),
        c.req.clone().into_os_string(),
    ]);
    assert_result(&out, 2, "", &format!("{m_u} `--format json`"));
    assert!(!c.dir.path().join("ro.json").exists() && !c.dir.path().join("art").exists());
}

#[test]
fn fast_check_dev_banner_allows_canonical_taint_order_and_cargo_route() {
    use std::ffi::OsStr;

    let c = Fc::new();
    let req = c.req.as_os_str();
    let single =
        c.c([OsStr::new("verify"), OsStr::new("--fast-check"), OsStr::new("--request"), req]);
    assert_result(&single, 1, "[TAINTED RUN: fast_check_dev_mode]", FC_BAN);
    assert_result(&single, 1, FC_ROW, "");
    assert!(serde_json::from_slice::<serde_json::Value>(&single.stdout).is_err());

    let all = c.c([
        OsStr::new("verify"),
        OsStr::new("--fast-check"),
        OsStr::new("--format"),
        OsStr::new("auto"),
        OsStr::new("--allow-unsandboxed-elaboration"),
        OsStr::new("--allow-unpinned-lean"),
        OsStr::new("--lean"),
        OsStr::new("c"),
        OsStr::new("--allow-unstable-feature"),
        OsStr::new("doc_cfg"),
        OsStr::new("--request"),
        req,
    ]);
    let exp =
        "fast_check_dev_mode, unmodeled_unstable_features, unpinned_lean, unsandboxed_elaboration";
    assert_result(&all, 1, &format!("[TAINTED RUN: {exp}]"), FC_BAN);
    let (ao, ae) = (String::from_utf8_lossy(&all.stdout), String::from_utf8_lossy(&all.stderr));
    for (atom, flag) in [
        ("fast_check_dev_mode", "--fast-check"),
        ("unmodeled_unstable_features", "--allow-unstable-feature"),
        ("unpinned_lean", "--allow-unpinned-lean"),
        ("unsandboxed_elaboration", "--allow-unsandboxed-elaboration"),
    ] {
        assert!(ao.contains(&format!("  ! TAINT    : {atom} ({flag})")) && ae.contains(flag));
    }

    let lib = c.p("lib.rs");
    std::fs::write(&lib, b"pub fn z() -> u8 { 0 }\n").unwrap();
    let rc = c.c([
        OsStr::new("verify"),
        OsStr::new("rustc"),
        lib.as_os_str(),
        OsStr::new("--crate-name"),
        OsStr::new("c"),
        OsStr::new("--spec-file"),
        OsStr::new("S=m.lean"),
        OsStr::new("--proof-file"),
        OsStr::new("P=m.lean"),
        OsStr::new("--fast-check"),
        OsStr::new("--format"),
        OsStr::new("auto"),
    ]);
    assert_result(&rc, 2, FC_ROW, FC_BAN);
    assert_result(&rc, 2, "[TAINTED RUN: fast_check_dev_mode]", "");
    assert!(serde_json::from_slice::<serde_json::Value>(&rc.stdout).is_err());
}

#[test]
fn fast_check_color_env_quiet_and_preflight_preserve_dev_taint() {
    use std::ffi::OsStr;

    let c = Fc::new();
    for (envs, ansi) in [
        (&[("CARGO_TERM_COLOR", "ALWAYS"), ("NO_COLOR", "1")][..], true),
        (&[("CARGO_TERM_COLOR", "Never"), ("FORCE_COLOR", "1")][..], false),
        (&[("FORCE_COLOR", "1"), ("NO_COLOR", "1")][..], false),
        (&[("FORCE_COLOR", "1"), ("NO_COLOR", "")][..], true),
        (&[("FORCE_COLOR", "0")][..], false),
    ] {
        let out = c.d(&[], ["--format", "auto"], envs);
        assert_result(&out, 1, "fast_check_dev_mode (--fast-check)", FC_BAN);
        let (so, se) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert_eq!((se.contains("\x1b[1;33m"), so.contains("\x1b[1;31m")), (ansi, ansi));
    }
    let q = c.d(&["-q"], ["--format", "auto"], &[]);
    assert_result(&q, 1, "[TAINTED RUN: fast_check_dev_mode]", &format!("{FC_BAN}\n"));
    let qo = String::from_utf8_lossy(&q.stdout);
    assert!(qo.contains(FC_ROW) && !qo.contains("Detail     :"), "{qo}");

    let prebuilt_no = c.p("no");
    let pb = c.d(&[], [OsStr::new("--prebuilt-dir"), prebuilt_no.as_os_str()], &[]);
    assert_result(&pb, 2, "[TAINTED RUN: fast_check_dev_mode]", FC_BAN);
    assert_result(&pb, 2, FC_ROW, "");
}
