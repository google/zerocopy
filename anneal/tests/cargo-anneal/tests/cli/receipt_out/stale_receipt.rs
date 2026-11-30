// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Stale passing `--receipt-out` receipts are invalidated before capture
//! and when the receipt write fails.

use super::*;

#[cfg(unix)]
#[test]
fn receipt_out_invalidates_stale_passing_receipt_before_capture_and_on_write_failure() {
    use std::{fs, os::unix::fs::PermissionsExt as _};

    let project = tempfile::tempdir().unwrap();
    let src_dir = project.path().join("src");
    let proof_dir = project.path().join("proof");
    let out_dir = project.path().join("out");
    fs::create_dir_all(&src_dir).unwrap();
    fs::create_dir_all(&proof_dir).unwrap();
    fs::create_dir_all(&out_dir).unwrap();
    fs::write(src_dir.join("lib.rs"), b"pub fn zero() -> u64 { 0 }\n").unwrap();
    fs::write(proof_dir.join("Spec.lean"), b"prelude\n").unwrap();
    fs::write(proof_dir.join("Proof.lean"), b"prelude\n").unwrap();
    let req_path = project.path().join("request.json");
    fs::write(
        &req_path,
        r#"{
  "schema_version": 1,
  "compilation": {
    "source_root": "src",
    "crate_root": "lib.rs",
    "crate_name": "stale_demo",
    "edition": "2024",
    "target": "x86_64-unknown-linux-gnu",
    "source_files": ["lib.rs"]
  },
  "scope": { "kind": "crate" },
  "proof": {
    "source_root": "proof",
    "sources": [
      { "module": "Spec", "path": "Spec.lean", "role": "specification" },
      { "module": "Proof", "path": "Proof.lean", "role": "proof" }
    ]
  }
}"#,
    )
    .unwrap();
    let fake_sysroot = project.path().join("sysroot");
    fs::create_dir(&fake_sysroot).unwrap();
    let fake_lean = project.path().join("fake-lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();

    // 1. Pre-existing passing receipt is unlinked BEFORE capture runs; even if
    //    capture subsequently fails and the destination parent becomes
    //    unwritable (simulating ENOSPC/EACCES on failure-receipt write), no
    //    stale `crate_verified` receipt remains on disk.
    let stale_receipt = out_dir.join("receipt.json");
    let stale_pass = br#"{"schema_version":3,"status":"crate_verified"}"#;
    fs::write(&stale_receipt, stale_pass).unwrap();
    let seen_absent_marker = project.path().join("capture-saw-absent");
    let fake_cap = project.path().join("fake-cap");
    fs::write(
        &fake_cap,
        format!(
            "#!/bin/sh\n\
             if [ ! -e '{}' ]; then printf 'absent' > '{}'; fi\n\
             chmod 0555 '{}'\n\
             printf '{{\"status\":\"unsupported\",\"diagnostics\":[\"ref\"]}}\\n'\n\
             exit 1\n",
            stale_receipt.display(),
            seen_absent_marker.display(),
            out_dir.display(),
        ),
    )
    .unwrap();
    fs::set_permissions(&fake_cap, fs::Permissions::from_mode(0o755)).unwrap();

    let out = command(Route::Direct, project.path())
        .args(["verify", "--format", "json", "--capture"])
        .arg(&fake_cap)
        .arg("--sysroot")
        .arg(&fake_sysroot)
        .arg("--lean")
        .arg(&fake_lean)
        .arg("--request")
        .arg(&req_path)
        .arg("--receipt-out")
        .arg(&stale_receipt)
        .output()
        .unwrap();
    let _ = fs::set_permissions(&out_dir, fs::Permissions::from_mode(0o700));
    assert_eq!(
        fs::read_to_string(&seen_absent_marker).unwrap_or_default(),
        "absent",
        "stale receipt must be unlinked before capture begins"
    );
    // Non-root users get exit 2 (`receipt-out`) with `stale_receipt` absent;
    // root ignores `0555` and writes the new `unsupported` failure receipt.
    // Either way, the stale `crate_verified` payload is NEVER preserved.
    assert_ne!(out.status.code(), Some(0), "{out:?}");
    if stale_receipt.exists() {
        let written: serde_json::Value =
            serde_json::from_slice(&fs::read(&stale_receipt).unwrap()).unwrap();
        assert_ne!(written["status"], "crate_verified", "{written}");
        assert_eq!(written["status"], "unsupported", "{written}");
    } else {
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        let rec: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rec["status"], "tool_failed", "{rec}");
        assert_eq!(rec["phase"], "receipt-out", "{rec}");
    }

    // 2. If `--receipt-out` starts as a stale file inside an already-unwritable
    //    directory, invalidation fails closed BEFORE capture is invoked.
    let ro_dir = project.path().join("ro-stale-dir");
    fs::create_dir(&ro_dir).unwrap();
    let ro_stale = ro_dir.join("receipt.json");
    fs::write(&ro_stale, stale_pass).unwrap();
    fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555)).unwrap();
    let probe = ro_dir.join("probe");
    match fs::write(&probe, b"") {
        Ok(()) => {
            let _ = fs::remove_file(&probe);
        }
        Err(_) => {
            let cap_ran_marker = project.path().join("ro-cap-ran");
            let fake_cap2 = project.path().join("fake-cap-2");
            fs::write(
                &fake_cap2,
                format!("#!/bin/sh\nprintf 'ran' > '{}'\nexit 1\n", cap_ran_marker.display()),
            )
            .unwrap();
            fs::set_permissions(&fake_cap2, fs::Permissions::from_mode(0o755)).unwrap();
            let ro_out = command(Route::Direct, project.path())
                .args(["verify", "--format", "json", "--capture"])
                .arg(&fake_cap2)
                .arg("--sysroot")
                .arg(&fake_sysroot)
                .arg("--lean")
                .arg(&fake_lean)
                .arg("--request")
                .arg(&req_path)
                .arg("--receipt-out")
                .arg(&ro_stale)
                .output()
                .unwrap();
            assert_eq!(ro_out.status.code(), Some(2), "{ro_out:?}");
            let ro_rec: serde_json::Value = serde_json::from_slice(&ro_out.stdout).unwrap();
            assert_eq!(ro_rec["status"], "tool_failed", "{ro_rec}");
            assert_eq!(ro_rec["phase"], "receipt-out", "{ro_rec}");
            assert!(!cap_ran_marker.exists(), "capture must not run when stale unlink fails");
        }
    }
    let _ = fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o700));
}

fn seed_stale_env() -> tempfile::TempDir {
    use std::fs;
    let p = tempfile::tempdir().unwrap();
    let d = p.path();
    for dir in ["src", "proof", "out", "sys", "foreign", "dir_dest"] {
        fs::create_dir_all(d.join(dir)).unwrap();
    }
    for (f, b) in [
        ("src/lib.rs", b"pub fn z() -> u64 { 0 }\n" as &[u8]),
        ("proof/Spec.lean", b"prelude\n"),
        ("proof/Proof.lean", b"prelude\n"),
        ("Cargo.toml", b"[package]\nname=\"s\"\nversion=\"0.1.0\"\n"),
        ("bad.json", b"not JSON\n"),
        ("out/keep.txt", b"k"),
        ("foreign/note.txt", b"x"),
        ("dir_dest/keep", b"keep"),
        ("target.json", b"untouched\n"),
    ] {
        fs::write(d.join(f), b).unwrap();
    }
    fs::write(d.join("req.json"), r#"{"schema_version":1,"compilation":{"source_root":"src","crate_root":"lib.rs","crate_name":"s","edition":"2024","target":"x86_64-unknown-linux-gnu","source_files":["lib.rs"]},"scope":{"kind":"crate"},"proof":{"source_root":"proof","sources":[{"module":"Spec","path":"Spec.lean","role":"specification"},{"module":"Proof","path":"Proof.lean","role":"proof"}]}}"#).unwrap();
    p
}

fn chk_stale(d: &Path, rt: Route, args: &str, tmp: Option<&str>, code: i32, st: &str, ph: &str) {
    let rec = d.join("out/rec.json");
    std::fs::write(&rec, br#"{"schema_version":3,"status":"crate_verified"}"#).unwrap();
    let mut c = command(rt, d);
    if let Some(t) = tmp {
        c.env("TMPDIR", d.join(t));
    }
    c.args(["verify", "--format", "json", "--receipt-out"]).arg(&rec).args(args.split(' '));
    if !args.contains("--capture") {
        c.args(["--capture", "c", "--sysroot", "sys", "--lean", "l"]);
    }
    let o = c.output().unwrap();
    let raw = std::fs::read(&rec).unwrap();
    let (v, disk): (serde_json::Value, serde_json::Value) =
        (serde_json::from_slice(&o.stdout).unwrap(), serde_json::from_slice(&raw).unwrap());
    assert!(o.status.code() == Some(code) && raw.ends_with(b"\n") && disk == v, "{o:?}");
    assert!(v["schema_version"] == 3 && v["status"] == st && v["phase"] == ph, "{v}");
    #[cfg(unix)]
    assert_eq!(
        std::os::unix::fs::PermissionsExt::mode(
            &std::fs::symlink_metadata(&rec).unwrap().permissions()
        ) & 0o777,
        0o600
    );
    assert_eq!(std::fs::read_dir(d.join("out")).unwrap().count(), 2);
    assert_eq!(std::fs::read(d.join("out/keep.txt")).unwrap(), b"k");
}

#[test]
fn stale_receipt_replaced_across_early_phases_with_no_temp_leftovers() {
    let p = seed_stale_env();
    let (d, rd) = (p.path(), Route::Direct);
    let cap = "--request req.json --capture missing-cap --sysroot sys --lean missing-lean";
    for rt in [Route::Direct, Route::Cargo] {
        chk_stale(d, rt, "--request bad.json", None, 1, "unsupported", "request");
        chk_stale(d, rt, cap, None, 2, "tool_failed", "capture-tool");
    }
    chk_stale(d, rd, "--request req.json", Some("missing-tmp"), 2, "tool_failed", "staging");
    chk_stale(d, rd, "--request req.json --artifacts foreign", None, 2, "tool_failed", "retention");
}

#[test]
fn stale_receipt_refuses_bad_destinations_and_aliases_without_clobbering() {
    use std::fs;
    let p = seed_stale_env();
    let d = p.path();
    #[cfg(unix)]
    std::os::unix::fs::symlink(d.join("target.json"), d.join("sym.json")).unwrap();
    let base = "verify --format json --request bad.json --artifacts ev --capture c --sysroot sys --lean l --receipt-out";
    let eo = command(Route::Direct, d).args(base.split(' ')).arg("").output().unwrap();
    assert!(eo.status.code() == Some(2) && eo.stdout.is_empty() && !eo.stderr.is_empty());
    for (dest, pat) in [
        ("out/rec.json/", "invalid receipt destination path"),
        (".", "invalid receipt destination path"),
        ("missing_parent/rec.json", "cannot canonicalize receipt parent directory"),
        ("dir_dest", "must be a regular file"),
        ("bad.json", "aliases verification input"),
        ("src/lib.rs", "must not target a Rust/Lean source or toolchain manifest"),
        ("proof/Spec.lean", "must not target a Rust/Lean source or toolchain manifest"),
        ("Cargo.toml", "must not target a Rust/Lean source or toolchain manifest"),
        ("ev", "must not alias or reside inside --artifacts"),
        ("sys/nested.json", "must not reside inside toolchain or .olean cache directory"),
        #[cfg(unix)]
        ("sym.json", "must not be a symlink"),
    ] {
        let o = command(Route::Direct, d).args(base.split(' ')).arg(dest).output().unwrap();
        let v: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
        assert!(o.status.code() == Some(2) && v["status"] == "tool_failed");
        assert!(v["phase"] == "receipt-out" && v["detail"].as_str().unwrap().contains(pat), "{v}");
    }
    assert!(!d.join("ev").exists() && !d.join("sys/nested.json").exists());
    assert_eq!(fs::read(d.join("dir_dest/keep")).unwrap(), b"keep");
    assert_eq!(fs::read(d.join("target.json")).unwrap(), b"untouched\n");
    assert_eq!(fs::read(d.join("bad.json")).unwrap(), b"not JSON\n");
    assert_eq!(
        fs::read(d.join("Cargo.toml")).unwrap(),
        b"[package]\nname=\"s\"\nversion=\"0.1.0\"\n"
    );
}
