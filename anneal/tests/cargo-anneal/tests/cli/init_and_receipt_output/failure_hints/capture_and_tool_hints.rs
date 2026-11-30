// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Missing-tool and capture-envelope failure-receipt hint checks.

use super::super::*;

pub(super) fn check_capture_and_tool_failure_hints(project_path: &Path) {
    #[cfg(any(feature = "setup", unix))]
    use std::fs;
    #[cfg(not(any(feature = "setup", unix)))]
    let _ = project_path;

    #[cfg(feature = "setup")]
    {
        // Under `cargo test --workspace`, Cargo builds `anneal-rustc-capture`
        // beside `CARGO_BIN_EXE_cargo-anneal`; stage an isolated `cargo-anneal`
        // binary in an empty directory so sibling fallback cannot find it.
        let isolated_dir = project_path.join("isolated-bin");
        fs::create_dir(&isolated_dir).unwrap();
        let exe_name = Path::new(env!("CARGO_BIN_EXE_cargo-anneal-test-bin")).file_name().unwrap();
        let isolated_cli = isolated_dir.join(exe_name);
        if fs::hard_link(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"), &isolated_cli).is_err() {
            #[cfg(unix)]
            {
                let stage = Command::new("/bin/sh")
                    .arg("-ceu")
                    .arg("cp \"$1\" \"$2\"")
                    .arg("sh")
                    .arg(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"))
                    .arg(&isolated_cli)
                    .output()
                    .unwrap();
                assert_result(&stage, 0, "", "");
            }
            #[cfg(not(unix))]
            fs::copy(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"), &isolated_cli).unwrap();
        }
        let empty_cache = project_path.join("empty-cache");
        let missing_tools = Command::new(&isolated_cli)
            .current_dir(project_path)
            .env("XDG_CACHE_HOME", &empty_cache)
            .env("HOME", &empty_cache)
            .env_remove("ANNEAL_CAPTURE")
            .env_remove("ANNEAL_SYSROOT")
            .env_remove("ANNEAL_LEAN")
            .args([
                "verify",
                "--format",
                "json",
                "--manifest-path",
                "crate_ok/Cargo.toml",
                "--proof-dir",
                "crate_ok/proof",
            ])
            .output()
            .unwrap();
        assert_result(&missing_tools, 2, "", "");
        let tool_receipt: serde_json::Value =
            serde_json::from_slice(&missing_tools.stdout).unwrap();
        assert_eq!(tool_receipt["phase"], "capture-tool");
        assert!(tool_receipt["hint"].as_str().unwrap().contains("setup"), "{tool_receipt}");
    }

    // 5. Capture JSON envelope remains valid JSON in `detail` while `hint`
    //    explains Rust MIR bounds.
    #[cfg(unix)]
    {
        let fake_capture = project_path.join("fake-capture");
        let body = "#!/bin/sh\n\
            printf '%s\\n' '{\"status\":\"unsupported\",\"diagnostics\":[\"1 required obligations are unsupported\"],\"unsupported\":[{\"def_id\":3,\"path\":\"take_ref\",\"reason\":\"unsupported type: &\\u0027{erased} u64\"}]}'\n\
            exit 1\n";
        let stage = Command::new("/bin/sh")
            .arg("-ceu")
            .arg("printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"")
            .arg("sh")
            .arg(body)
            .arg(&fake_capture)
            .output()
            .unwrap();
        assert_result(&stage, 0, "", "");

        fs::write(project_path.join("crate_ok/proof/Spec.lean"), b"prelude\n").unwrap();
        fs::write(project_path.join("crate_ok/proof/Proof.lean"), b"prelude\n").unwrap();
        let sysroot = project_path.join("sysroot");
        fs::create_dir(&sysroot).unwrap();
        let fake_lean = project_path.join("fake-lean");
        fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();

        let cap_out = command(Route::Direct, project_path)
            .args([
                "verify",
                "--format",
                "json",
                "--manifest-path",
                "crate_ok/Cargo.toml",
                "--proof-dir",
                "crate_ok/proof",
                "--capture",
            ])
            .arg(&fake_capture)
            .arg("--sysroot")
            .arg(&sysroot)
            .arg("--lean")
            .arg(&fake_lean)
            .output()
            .unwrap();
        assert_result(&cap_out, 1, "", "");
        let cap_receipt: serde_json::Value = serde_json::from_slice(&cap_out.stdout).unwrap();
        assert_eq!(cap_receipt["phase"], "capture");
        let parsed_detail: serde_json::Value =
            serde_json::from_str(cap_receipt["detail"].as_str().unwrap()).unwrap();
        assert_eq!(parsed_detail["unsupported"][0]["path"], "take_ref");
        let hint = cap_receipt["hint"].as_str().unwrap();
        assert!(hint.contains("`take_ref`") && hint.contains("references"), "{cap_receipt}");
    }
}

fn init_ok(p: &Path) -> (std::path::PathBuf, std::path::PathBuf) {
    use std::fs;
    if !p.join("sys").exists() {
        for d in ["ok/src", "ok/proof", "sys"] {
            fs::create_dir_all(p.join(d)).unwrap();
        }
        for (rel, data) in [
            (
                "ok/Cargo.toml",
                "[package]\nname = \"ok\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
            ),
            ("ok/src/lib.rs", "pub fn f() -> u64 { 0 }\n"),
            ("ok/proof/Spec.lean", "prelude\n"),
            ("ok/proof/Proof.lean", "prelude\n"),
            ("fake-lean", "#!/bin/sh\nexit 0\n"),
        ] {
            fs::write(p.join(rel), data).unwrap();
        }
    }
    (p.join("sys"), p.join("fake-lean"))
}

fn run_ver(p: &Path, cap: &Path, args: &[&str], env_t: Option<&Path>) -> std::process::Output {
    let (sys, ln) = init_ok(p);
    let mut cmd = command(Route::Direct, p);
    cmd.arg("verify").args(args);
    for (k, v) in [("--capture", cap), ("--sysroot", &sys), ("--lean", &ln)] {
        cmd.arg(k).arg(v);
    }
    if let Some(t) = env_t {
        cmd.env("TMPDIR", t);
    }
    cmd.output().unwrap()
}

#[cfg(unix)]
fn run_sh(p: &Path, name: &str, body: &str, extra: &[&str]) -> std::process::Output {
    let cap = p.join(name);
    let script = format!("#!/bin/sh\n{body}\n");
    let stage = Command::new("/bin/sh")
        .arg("-ceu")
        .arg("rm -f \"$2\" && printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"")
        .arg("sh")
        .arg(&script)
        .arg(&cap)
        .output()
        .unwrap();
    assert_result(&stage, 0, "", "");
    let mut args = vec!["--manifest-path", "ok/Cargo.toml", "--proof-dir", "ok/proof"];
    args.extend_from_slice(extra);
    run_ver(p, &cap, &args, None)
}

#[test]
fn cargo_and_retention_hints_cover_workspace_features_tmpdir_and_existing_artifacts() {
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let p = tmp.path();
    for d in ["ws", "bt", "ex"] {
        fs::create_dir_all(p.join(d)).unwrap();
    }
    fs::write(p.join("ws/Cargo.toml"), "[workspace]\nmembers = []\n").unwrap();
    let bt = p.join("bt");
    fs::write(bt.join("rust-toolchain"), "nightly\n").unwrap();
    let ex = p.join("ex");
    let (exs, fj, pd, ok, c) =
        (ex.to_str().unwrap(), "--format=json", "--proof-dir", "ok/Cargo.toml", Path::new("c"));
    for (mp, extra, et, rc, k) in [
        ("ws/Cargo.toml", &[fj][..], None, 1, "concrete workspace member"),
        (ok, &[fj, "--features", "nope"], None, 1, "[features]"),
        (ok, &[fj], Some(bt.as_path()), 1, "rust-toolchain"),
        (ok, &[fj, "--artifacts", exs], None, 2, "--overwrite-artifacts"),
    ] {
        let mut a = vec!["--manifest-path", mp, pd, "ok/proof"];
        a.extend_from_slice(extra);
        let out = run_ver(p, c, &a, et);
        assert_result(&out, rc, "", "");
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert!(v["hint"].as_str().unwrap().contains(k), "{v}");
    }
    let ha = ["--manifest-path", ok, pd, "ok/proof", "--format=human", "--artifacts", exs];
    let rh = run_ver(p, c, &ha, None);
    assert_result(&rh, 2, "VERIFICATION FAILED (tool_failed in phase `retention`, exit 2)", "");
    assert_result(&rh, 2, "  Hint       :", "");
}

#[cfg(unix)]
#[test]
fn capture_hints_cover_schema_compiler_fail_multi_unsupported_and_diagnostics() {
    let tmp = tempfile::tempdir().unwrap();
    let p = tmp.path();
    let (fj, fh) = ("--format=json", "--format=human");
    let chk = |n, b: &str, ex: &[&str], rc, s| assert_result(&run_sh(p, n, b, ex), rc, s, "");
    let sch = "while [ $# -gt 0 ]; do [ \"$1\" = --out-dir ] && d=$2; shift; done; mkdir -p \"$d\"; printf '{\"schema_version\":4}\\n' > \"$d/capture.json\"";
    chk("c_sch.sh", sch, &[fj], 2, "capture receipt's schema or compiler commit");
    let cf = "printf '%s\\n' '{\"status\":\"compiler_failed\"}'; exit 1";
    chk("c_cf.sh", cf, &[fj], 2, "`rustc` failed to compile");
    chk("c_cf.sh", cf, &[fh], 2, "Rust compiler rejected crate during capture");

    let u: String = (2..=6).map(|i| format!(r#",{{"path":"f{i}","reason":"r{i}"}}"#)).collect();
    let f1 = r#"{"path":"f1","reason":"body mixes reference and raw-pointer locals"}"#;
    let mb = format!(
        "printf '%s\\n' '{{\"status\":\"unsupported\",\"unsupported\":[{f1}{u}]}}'; exit 1"
    );
    let mj = run_sh(p, "c_6.sh", &mb, &[fj]);
    assert_result(&mj, 1, "pointer aliasing rules", "");
    assert_result(&mj, 1, "(+4 more)", "");
    chk("c_6.sh", &mb, &[fh], 1, "... (+1 more; pass --verbose to show all)");
    let mv = run_sh(p, "c_6.sh", &mb, &[fh, "--verbose"]);
    assert_result(&mv, 1, "`f6`: r6", "");
    assert!(!String::from_utf8_lossy(&mv.stdout).contains("pass --verbose"));

    let dr = r#""unsupported":[{"path":"d","reason":"in drop glue: T"}]"#;
    let fb = r#""unsupported":[{"path":"u","reason":"weird"}]"#;
    for (n, f, k) in [
        ("c_dr.sh", dr, "drop glue of `Vec`"),
        ("c_fb.sh", fb, "Narrow verification scope"),
        ("c_dc.sh", r#""diagnostics":["unsupported core call x"]"#, "sysroot `core`"),
        ("c_dp.sh", r#""diagnostics":["plain msg"]"#, "Capture rejected compilation: plain msg"),
    ] {
        let s = format!("printf '%s\\n' '{{\"status\":\"unsupported\",{f}}}'; exit 1");
        assert_result(&run_sh(p, n, &s, &[fj]), 1, k, "");
    }
}

#[cfg(unix)]
#[test]
fn human_failure_card_sanitizes_control_chars_and_respects_quiet_and_proof_role() {
    let tmp = tempfile::tempdir().unwrap();
    let p = tmp.path();
    let uns = "--allow-unsandboxed-elaboration";
    let eb = "printf '%s\\n' '{\"status\":\"unsupported\",\"diagnostics\":[\"evil\\u001b[31m\\u0085\\u202e\\r\\nline\"]}'; exit 1";
    let eh = run_sh(p, "c_ev.sh", eb, &["--format=human", uns]);
    assert_result(&eh, 1, "[TAINTED RUN: unsandboxed_elaboration]", "WARNING:");
    let es = String::from_utf8_lossy(&eh.stdout);
    assert!(!['\x1b', '\u{0085}', '\u{202e}', '\r'].into_iter().any(|c| es.contains(c)), "{es}");
    assert_result(&eh, 1, "! TAINT    : unsandboxed_elaboration", "WARNING:");
    assert_result(&eh, 1, "\\u{001B}[31m\\u{0085}\\u{202E}\\r\\n", "WARNING:");
    let eq = run_sh(p, "c_ev.sh", eb, &["--format=human", "--quiet", uns]);
    let qs = String::from_utf8_lossy(&eq.stdout);
    assert_result(&eq, 1, "! TAINT    : unsandboxed_elaboration", "WARNING:");
    assert!(!qs.contains("Diagnostic :") && !qs.contains("Hint       :"), "{qs}");
    let (sf, pf) =
        ("--spec-file=Extra=ok/proof/Spec.lean", "--proof-file=Proof=ok/proof/Proof.lean");
    let ra = ["--format=json", "rustc", "ok/src/lib.rs", "--crate-name=ok", sf, pf];
    assert_result(&run_ver(p, "c".as_ref(), &ra, None), 1, "(`Spec.lean`)", "");
}
