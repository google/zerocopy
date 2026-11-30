// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Actionable hints in failure receipts.

#[path = "failure_hints/capture_and_tool_hints.rs"]
mod capture_and_tool_hints;

use super::*;

#[test]
fn failure_receipts_emit_actionable_hints_while_preserving_detail() {
    use std::fs;

    let project = tempfile::tempdir().unwrap();
    fs::create_dir_all(project.path().join("crate_proc_macro/src")).unwrap();
    fs::create_dir_all(project.path().join("crate_proc_macro/proof")).unwrap();
    fs::write(
        project.path().join("crate_proc_macro/Cargo.toml"),
        "[package]\nname = \"pm_demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nproc-macro = true\n",
    )
    .unwrap();
    fs::write(project.path().join("crate_proc_macro/src/lib.rs"), b"pub fn f() -> u64 { 0 }\n")
        .unwrap();

    // 1. Missing Cargo manifest names the path and sets a clear hint.
    let missing_manifest = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--manifest-path",
            "absent/Cargo.toml",
            "--proof-dir",
            "crate_proc_macro/proof",
        ])
        .args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"])
        .output()
        .unwrap();
    assert_result(&missing_manifest, 2, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&missing_manifest.stdout).unwrap();
    assert_eq!(receipt["phase"], "cargo");
    assert!(receipt["detail"].as_str().unwrap().contains("Cargo.toml"), "{receipt}");
    assert!(receipt["hint"].as_str().unwrap().contains("--manifest-path"), "{receipt}");

    // 2. Cargo shortcut refusal preserves detail and suggests `--request` /
    //    `skill --example`.
    let feat_out = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--manifest-path",
            "crate_proc_macro/Cargo.toml",
            "--proof-dir",
            "crate_proc_macro/proof",
            "--capture",
            "cap",
            "--sysroot",
            "sys",
            "--lean",
            "lean",
        ])
        .output()
        .unwrap();
    assert_result(&feat_out, 1, "", "");
    let feat_receipt: serde_json::Value = serde_json::from_slice(&feat_out.stdout).unwrap();
    assert_eq!(feat_receipt["phase"], "cargo");
    assert_eq!(
        feat_receipt["detail"],
        "build scripts and procedural macros need an explicit configured compilation"
    );
    assert!(feat_receipt["hint"].as_str().unwrap().contains("--request"), "{feat_receipt}");

    // 3. Missing `--proof-dir` names the path and suggests `cargo anneal init`.
    fs::create_dir_all(project.path().join("crate_ok/src")).unwrap();
    fs::create_dir_all(project.path().join("crate_ok/proof")).unwrap();
    fs::write(
        project.path().join("crate_ok/Cargo.toml"),
        "[package]\nname = \"ok_demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(project.path().join("crate_ok/src/lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    let dummy_sysroot = project.path().join("dummy-sysroot");
    fs::create_dir(&dummy_sysroot).unwrap();
    let dummy_capture = project.path().join("dummy-capture");
    let dummy_lean = project.path().join("dummy-lean");
    fs::write(&dummy_capture, b"stub\n").unwrap();
    fs::write(&dummy_lean, b"stub\n").unwrap();
    let missing_proof_dir = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--manifest-path",
            "crate_ok/Cargo.toml",
            "--proof-dir",
            "crate_ok/missing-proof",
            "--capture",
        ])
        .arg(&dummy_capture)
        .arg("--sysroot")
        .arg(&dummy_sysroot)
        .arg("--lean")
        .arg(&dummy_lean)
        .output()
        .unwrap();
    assert_result(&missing_proof_dir, 2, "", "");
    let proof_receipt: serde_json::Value =
        serde_json::from_slice(&missing_proof_dir.stdout).unwrap();
    assert_eq!(proof_receipt["phase"], "proof");
    assert!(
        proof_receipt["detail"].as_str().unwrap().contains("cannot inspect proof directory"),
        "{proof_receipt}"
    );
    assert!(
        proof_receipt["hint"].as_str().unwrap().contains("cargo anneal init"),
        "{proof_receipt}"
    );

    // 4. Missing capture tool emits setup/explicit-tool guidance.
    let missing_explicit = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--manifest-path",
            "crate_ok/Cargo.toml",
            "--proof-dir",
            "crate_ok/proof",
            "--capture",
            "absent-capture",
            "--sysroot",
        ])
        .arg(&dummy_sysroot)
        .arg("--lean")
        .arg(&dummy_lean)
        .output()
        .unwrap();
    assert_result(&missing_explicit, 2, "", "");
    let explicit_receipt: serde_json::Value =
        serde_json::from_slice(&missing_explicit.stdout).unwrap();
    assert_eq!(explicit_receipt["phase"], "capture-tool");
    assert!(
        explicit_receipt["hint"].as_str().unwrap().contains("`--capture`"),
        "{explicit_receipt}"
    );

    capture_and_tool_hints::check_capture_and_tool_failure_hints(project.path());
}
fn ck(d: &Path, rt: Route, ex: &str, exp: (i32, &str, &str), pat: &str) {
    let args = format!("verify --format json --capture ./cap --sysroot sys --lean lean {ex}");
    let o = command(rt, d).args(args.split(' ')).output().unwrap();
    let v: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
    let ok = o.status.code() == Some(exp.0) && v["status"] == exp.1 && v["phase"] == exp.2;
    let h = v["hint"].as_str().unwrap_or("");
    let m = if pat.is_empty() { v.get("hint").is_none() } else { h.contains(pat) };
    assert!(ok && m, "{pat}: {v}");
}

fn h_ck(d: &Path, rt: Route, ex: &str, code: i32, has: &[&str], ban: &[&str]) {
    let args = format!("verify --format human --capture ./cap --sysroot sys --lean lean {ex}");
    let o = command(rt, d).args(args.split(' ')).output().unwrap();
    let s = String::from_utf8_lossy(&o.stdout);
    let ok = o.status.code() == Some(code) && has.iter().all(|p| s.contains(p));
    assert!(ok && ban.iter().all(|p| !s.contains(p)), "{s}");
}

#[test]
fn hints_cargo_mode_proof_roles_retention_and_human_cards() {
    use std::fs;
    let (p, dr, cg) = (tempfile::tempdir().unwrap(), Route::Direct, Route::Cargo);
    let d = p.path();
    for s in ["ws", "c/src", "c/proof", "sys", "tc/tmp", "existing"] {
        fs::create_dir_all(d.join(s)).unwrap();
    }
    for f in ["c/src/lib.rs", "c/proof/Spec.lean", "c/proof/Proof.lean", "cap", "lean"] {
        fs::write(d.join(f), "pub fn f() -> u64 { 0 }\n").unwrap();
    }
    fs::write(d.join("ws/Cargo.toml"), "[workspace]\nmembers = []\n").unwrap();
    let wsa = "--manifest-path ws/Cargo.toml --proof-dir p";
    ck(d, dr, wsa, (1, "unsupported", "cargo"), "virtual workspace root");
    let pkg = "[package]\nname = \"c\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    fs::write(d.join("c/Cargo.toml"), pkg).unwrap();
    let mf = "--manifest-path c/Cargo.toml --proof-dir c/proof";
    let ft = format!("--features x {mf}");
    ck(d, cg, &ft, (1, "unsupported", "cargo"), "Check `[features]`");
    fs::write(d.join("tc/rust-toolchain.toml"), "[toolchain]\nchannel = \"nightly\"\n").unwrap();
    let tc = format!("verify --format json --capture ./cap --sysroot sys --lean lean {mf}");
    let ot = command(dr, d).env("TMPDIR", d.join("tc/tmp")).args(tc.split(' ')).output().unwrap();
    assert!(ot.status.code() == Some(1) && String::from_utf8_lossy(&ot.stdout).contains("$TMPDIR"));
    let rs = "rustc c/src/lib.rs --crate-name c --spec-file O=c/proof/Spec.lean --proof-file Proof=c/proof/Proof.lean";
    ck(d, dr, rs, (1, "unsupported", "proof"), "Expected both a specification module");
    let ret = format!("--artifacts existing {mf}");
    ck(d, dr, &ret, (2, "tool_failed", "retention"), "--overwrite-artifacts");
    fs::write(d.join("c/Cargo.toml"), format!("{pkg}[dependencies]\na = \"1\"\n")).unwrap();
    ck(d, dr, mf, (1, "unsupported", "cargo"), "--features");
    fs::write(d.join("c/Cargo.toml"), format!("{pkg}build = \"build.rs\"\n")).unwrap();
    fs::write(d.join("c/build.rs"), "fn main() {}\n").unwrap();
    h_ck(d, cg, mf, 1, &["[FAIL]", "  Hint       : ", "build scripts"], &[]);
    h_ck(d, cg, &format!("-q {mf}"), 1, &["[FAIL]"], &["Hint       :", "Detail     :"]);
    fs::write(d.join("bad.json"), b"{").unwrap();
    ck(d, dr, "--request bad.json", (1, "unsupported", "request"), "");
    h_ck(d, dr, "--request bad.json", 1, &["[FAIL]", "Detail     :"], &["Hint       :"]);
}

#[cfg(unix)]
#[test]
fn hints_capture_variants_and_unsupported_rules() {
    use std::fs;
    let (p, dr) = (tempfile::tempdir().unwrap(), Route::Direct);
    let d = p.path();
    for f in ["Spec.lean", "Proof.lean", "lib.rs", "lean"] {
        fs::write(d.join(f), "pub fn f() -> u64 { 0 }\n").unwrap();
    }
    fs::create_dir(d.join("sys")).unwrap();
    // Stage the executable capture script in a short-lived child process so
    // this test binary never holds an `O_WRONLY` fd while sibling test threads
    // `fork()` on Linux (which would otherwise race before `execve()` with
    // `ETXTBSY`).
    let cap_script = "#!/bin/sh\nset -eu\ndir=$(dirname \"$0\")\nout=''\n\
        while [ \"$#\" -gt 0 ]; do\n  if [ \"$1\" = '--out-dir' ]; then shift; out=\"$1\"; fi\n  shift\ndone\n\
        mkdir -p \"$out\"\nif [ -e \"$dir/cap.out\" ]; then cat \"$dir/cap.out\"; else cp \"$dir/cap.json\" \"$out/capture.json\"; fi\n\
        exit $(cat \"$dir/cap.rc\")\n";
    let stage = Command::new("/bin/sh")
        .arg("-ceu")
        .arg("printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"")
        .arg("sh")
        .arg(cap_script)
        .arg(d.join("cap"))
        .output()
        .unwrap();
    assert_result(&stage, 0, "", "");
    let r = "rustc lib.rs --crate-name c --spec-file Spec=Spec.lean --proof-file Proof=Proof.lean";
    let co = d.join("cap.out");
    let u = |k, b| fs::write(&co, format!(r#"{{"status":"unsupported","{k}":[{b}]}}"#)).unwrap();
    fs::write(&co, "{\"status\":\"compiler_failed\"}\n").unwrap();
    fs::write(d.join("cap.rc"), "1\n").unwrap();
    ck(d, dr, r, (2, "compiler_failed", "capture"), "stderr");
    h_ck(d, dr, r, 2, &["[FAIL]", "Rust compiler rejected crate", "Hint       : "], &[]);
    h_ck(d, dr, &format!("-q {r}"), 2, &["[FAIL]"], &["Hint       :", "Detail     :"]);
    fs::remove_file(&co).unwrap();
    fs::write(d.join("cap.rc"), "0\n").unwrap();
    fs::write(d.join("cap.json"), r#"{"schema_version":999,"compiler":{"commit":"b"}}"#).unwrap();
    ck(d, dr, r, (2, "tool_failed", "capture"), "schema 5");
    fs::write(d.join("cap.rc"), "1\n").unwrap();
    u("unsupported", r#"{"reason":"a"},{"reason":"b"},{"reason":"c"}"#.into());
    ck(d, dr, r, (1, "unsupported", "capture"), "(+1 more)");
    for (msg, hpat) in [
        ("body mixes reference and raw-pointer locals", "aliasing rules"),
        ("outside the Profile v2 type fragment", "nested references"),
        ("structs with a Drop impl are unsupported", "interior mutability"),
        ("cleanup unwinds on", "cleanup (drop) path"),
        ("unsupported core call", "<*mut T>::add"),
        ("CallSource::Use call terminators are unsupported", "bitwise copies"),
        ("external call to non-core def", "outside the sysroot"),
        ("calls to generic or monomorphized functions", "non-generic"),
        ("unsupported terminator: Call", "PartialEq::ne"),
        ("in drop glue: X", "ManuallyDrop"),
        ("terminator: Drop of X", "ManuallyDrop"),
        ("place projections are unsupported", "unprojected local"),
        ("enum payloads are unsupported", "fieldless local enums"),
        ("novel unsupported item", "Narrow verification scope"),
    ] {
        u("unsupported", format!(r#"{{"reason":"{msg}"}}"#));
        ck(d, dr, r, (1, "unsupported", "capture"), hpat);
    }
    u("diagnostics", r#""unsupported core call `x`""#.into());
    ck(d, dr, r, (1, "unsupported", "capture"), "<*mut T>::add");
    u("diagnostics", r#""custom""#.into());
    ck(d, dr, r, (1, "unsupported", "capture"), "MIR Profile");
}
