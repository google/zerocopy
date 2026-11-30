// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Host-boundary spoofing, symlink/manifest checks, and env isolation tests.
//!
//! This module holds the `--fast-check` and `--request` host-boundary tests.
//! `spoofed_artifacts`, `symlinks_and_manifests`, and
//! `compiler_overrides_and_cargo_config` hold the other tests.

use std::{
    ffi::OsStr,
    fs,
    os::unix::fs::symlink,
    path::Path,
};

use anneal_testkit::assertions::assert_verified_untainted;
use serde_json::{Value, json};

use crate::helpers::{
    SCALAR_PROOF, SCALAR_SOURCE, SCALAR_SPEC, corpus_path, expect_failed, expect_verified,
    new_workspace, run_verify_inv, run_verify_strs, sha256_hex, subcrate_request_json,
    verify_invocation, with_host_cargo_env, write_json_file, write_scalar_baseline,
};

mod compiler_overrides_and_cargo_config;
mod spoofed_artifacts;
mod symlinks_and_manifests;

#[test]
fn fast_check_passes_elaboration_and_skips_receipt_end_to_end() {
    let staged = new_workspace("anneal-fast-check-e2e-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    let manifest = work.join("Cargo.toml");
    fs::write(
        &manifest,
        "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         [lib]\npath = \"lib.rs\"\n",
    )
    .unwrap();
    fs::write(work.join("lib.rs"), SCALAR_SOURCE).unwrap();

    let tools = crate::helpers::workspace_tools();
    let cli = tools.cli.as_deref().expect("workspace cli binary");
    let capture = tools.capture.as_deref().expect("workspace capture binary");
    let inv = with_host_cargo_env(
        &staged,
        anneal_testkit::Invocation::new(cli, &["verify", "--fast-check", "--format", "auto"])
            .arg("--capture")
            .arg(capture)
            .arg("--lean")
            .arg(&tools.lean)
            .arg("--sysroot")
            .arg(&tools.sysroot)
            .arg("--manifest-path")
            .arg(&manifest)
            .arg("--proof-dir")
            .arg(&lean_dir),
    );
    let run = staged.exec(&inv).expect("execute cargo-anneal verify --fast-check");
    run.process.expect_code(3).unwrap();
    let stdout = String::from_utf8_lossy(&run.process.stdout);
    let stderr = String::from_utf8_lossy(&run.process.stderr);
    assert!(stdout.contains("[UNVERIFIED_DEV_ONLY]"), "{stdout}");
    assert!(stdout.contains("fast_check_dev_mode"), "{stdout}");
    assert!(stdout.contains("exited 3"), "{stdout}");
    assert!(stderr.contains("TAINTED"), "{stderr}");
    assert!(stderr.contains("UNVERIFIED_DEV_ONLY"), "{stderr}");
    assert!(serde_json::from_slice::<Value>(&run.process.stdout).is_err(), "{stdout}");

    // An elaboration-failing proof still fails closed with exit code `1` under
    // `--fast-check`.
    fs::write(
        lean_dir.join("Proof.lean"),
        "import Expected\ntheorem verify : Expected.claim := ()\n",
    )
    .unwrap();
    let bad_run =
        staged.exec(&inv).expect("execute cargo-anneal verify --fast-check on broken proof");
    bad_run.process.expect_code(1).unwrap();
    let bad_stdout = String::from_utf8_lossy(&bad_run.process.stdout);
    let bad_stderr = String::from_utf8_lossy(&bad_run.process.stderr);
    assert!(bad_stdout.contains("[FAIL]"), "{bad_stdout}");
    assert!(bad_stdout.contains("proof_failed"), "{bad_stdout}");
    assert!(bad_stdout.contains("fast_check_dev_mode"), "{bad_stdout}");
    assert!(bad_stderr.contains("TAINTED"), "{bad_stderr}");
    assert!(serde_json::from_slice::<Value>(&bad_run.process.stdout).is_err(), "{bad_stdout}");
}

#[test]
fn fast_check_enforces_conflicts_card_variants_and_capture_failure() {
    use anneal_testkit::Invocation;

    let staged = new_workspace("anneal-fast-check-variants-").stage().unwrap();
    let (work, tools) = (staged.work_dir(), crate::helpers::workspace_tools());
    let base_req = write_scalar_baseline(work);
    let req_p = write_json_file(&work.join("req.json"), &base_req);
    let req_s = req_p.to_str().unwrap();
    let cache_s = staged.root_dir().join("olean-cache").to_str().unwrap().to_owned();
    let (cli, cap) = (tools.cli.as_deref().unwrap(), tools.capture.as_deref().unwrap());
    let fast = |extra: &[&str]| {
        let mut inv = Invocation::new(cli, &["verify", "--fast-check"])
            .arg("--capture")
            .arg(cap)
            .arg("--lean")
            .arg(&tools.lean)
            .arg("--sysroot")
            .arg(&tools.sysroot);
        for a in extra {
            inv = inv.arg(a);
        }
        inv
    };

    // 1. Pre-execution rejection of `--fast-check` flag conflicts.
    let (ro, art) = (work.join("never-receipt.json"), work.join("never-artifacts"));
    for (extra, flag) in [
        (&["--format", "json"][..], "--format json"),
        (&["--receipt-out", ro.to_str().unwrap()][..], "--receipt-out"),
        (&["--artifacts", art.to_str().unwrap()][..], "--artifacts"),
        (&["--export-lean-lib"][..], "--export-lean-lib"),
        (&["--overwrite-artifacts"][..], "--overwrite-artifacts"),
        (&["--paranoid-quorum"][..], "--paranoid-quorum"),
    ] {
        let mut args = vec!["--request", req_s];
        args.extend_from_slice(extra);
        let run = staged.exec(&fast(&args)).unwrap();
        run.process.expect_code(2).unwrap();
        assert!(run.process.stdout.is_empty() && !ro.exists() && !art.exists());
        let err = String::from_utf8_lossy(&run.process.stderr);
        assert!(err.contains("--fast-check") && err.contains(flag), "{err}");
    }
    let lib_rs = work.join("rust/lib.rs");
    let mut split_args = vec!["rustc", lib_rs.to_str().unwrap()];
    split_args.extend("--crate-name scalar --edition 2024 --spec-file Spec=Spec.lean --proof-file Proof=Proof.lean --spec-decl Spec.specs --theorem Proof.verify --format json".split(' '));
    let split = staged.exec(&fast(&split_args)).unwrap();
    split.process.expect_code(2).unwrap();
    let s_err = String::from_utf8_lossy(&split.process.stderr);
    assert!(s_err.contains("--fast-check") && s_err.contains("--format json"), "{s_err}");

    // 2. Multi-taint unsandboxed `--fast-check` renders full card details,
    // emits `[1/6]` line-log progress under `CI=1`, and strips ambient
    // `LD_LIBRARY_PATH` before spawning unsandboxed `lean`.
    let poison_lib = work.join("poison-lib");
    fs::create_dir_all(&poison_lib).unwrap();
    fs::write(poison_lib.join("libleanshared.so"), b"not an ELF shared library").unwrap();
    let u_run = staged
        .exec(
            &fast(&[
                "--allow-unsandboxed-elaboration",
                "--olean-cache-dir",
                &cache_s,
                "--request",
                req_s,
            ])
            .env("CI", "1")
            .env("LD_LIBRARY_PATH", &poison_lib),
        )
        .unwrap();
    u_run.process.expect_code(3).unwrap();
    let u_out = String::from_utf8_lossy(&u_run.process.stdout);
    let u_err = String::from_utf8_lossy(&u_run.process.stderr);
    for needle in [
        "[UNVERIFIED_DEV_ONLY] PROOF ELABORATION PASSED (--fast-check; [6/6] kernel replay skipped -- NO RECEIPT)",
        "  ! TAINT    : fast_check_dev_mode (--fast-check) -- [6/6] kernel replay & target audit skipped",
        "  ! TAINT    : unsandboxed_elaboration (--allow-unsandboxed-elaboration)",
        "  Subject    : crate `scalar` (edition 2024, target x86_64-unknown-linux-gnu)",
        "  Elaborated : ",
        "target module(s) (kernel replay skipped)",
        "  Containment: NONE (UNSANDBOXED -- hostile Lean elaborator effects uncontained)",
        "  Timing     :",
        "ms preflight+elab,",
        "  Notice     : UNVERIFIED_DEV_ONLY -- exited 3; cannot emit Receipt v3; re-run without --fast-check before claiming verification.",
    ] {
        assert!(u_out.contains(needle), "missing `{needle}` in:\n{u_out}");
    }
    assert!(!u_out.contains("  Elaborated : 0 "), "{u_out}");
    assert!(
        u_err.contains("[1/6]")
            && u_err.contains("--fast-check")
            && u_err.contains("--allow-unsandboxed-elaboration"),
        "{u_err}"
    );

    // 3. `--quiet` retains badge and taint lines, omits card body, and
    // suppresses `CI=1` line-log progress.
    let q_run = staged
        .exec(&fast(&["--quiet", "--olean-cache-dir", &cache_s, "--request", req_s]).env("CI", "1"))
        .unwrap();
    q_run.process.expect_code(3).unwrap();
    let q_out = String::from_utf8_lossy(&q_run.process.stdout);
    let q_err = String::from_utf8_lossy(&q_run.process.stderr);
    assert!(q_out.contains("[UNVERIFIED_DEV_ONLY]") && q_out.contains("fast_check_dev_mode"));
    for o in
        ["  Subject    :", "  Elaborated :", "  Containment:", "  Timing     :", "  Notice     :"]
    {
        assert!(!q_out.contains(o), "{q_out}");
    }
    assert!(q_err.contains("TAINTED") && !q_err.contains("[1/6]"), "{q_err}");

    // 4. Rust capture error under `--fast-check` exits 2 with tainted card.
    let bad_rust = work.join("bad-rust");
    fs::create_dir_all(&bad_rust).unwrap();
    fs::write(bad_rust.join("lib.rs"), "pub fn broken( {").unwrap();
    let mut bad_req = base_req.clone();
    bad_req["compilation"]["source_root"] = json!(bad_rust);
    let bad_req_p = write_json_file(&work.join("bad-rust-req.json"), &bad_req);
    let cap_fail = staged.exec(&fast(&["--request", bad_req_p.to_str().unwrap()])).unwrap();
    cap_fail.process.expect_code(2).unwrap();
    let c_out = String::from_utf8_lossy(&cap_fail.process.stdout);
    for needle in
        ["[FAIL]", "compiler_failed", "phase `capture`", "[TAINTED RUN: fast_check_dev_mode]"]
    {
        assert!(c_out.contains(needle), "missing `{needle}`:\n{c_out}");
    }
}

#[test]
fn host_boundary_rejects_reserved_modules_bad_env_and_isolates_loader_env() {
    let staged = new_workspace("anneal-host-boundary-").stage().unwrap();
    let work = staged.work_dir();
    let base_req = write_scalar_baseline(work);
    let base_req_path = write_json_file(&work.join("base-req.json"), &base_req);
    let bad = |slug: &str, req: &Value, phase, needle| {
        let p = write_json_file(&work.join(format!("{slug}.json")), req);
        let r = run_verify_strs(&staged, &["--request", p.to_str().unwrap()]);
        expect_failed(&r, 1, "unsupported", Some(phase), needle);
    };

    // 1. Reject reserved modules, swapped roles, and spoofed inputs/env.
    for reserved in ["Captured", "Expected", "Trusted.Evil", "Lean.Evil", "SpecPreflight"] {
        let mut req = base_req.clone();
        req["proof"]["sources"][1]["module"] = json!(reserved);
        bad(reserved, &req, "proof", "reserved proof module");
    }
    let mut req = base_req.clone();
    req["proof"]["sources"][0]["role"] = json!("proof");
    bad("role-swap", &req, "proof", "declared source roles");
    req = base_req.clone();
    req["compilation"]["source_files"] = json!(["lib.rs", "lib.rs"]);
    bad("dup", &req, "inputs", "duplicate source input");
    req = base_req.clone();
    req["compilation"]["crate_root"] = json!("missing.rs");
    bad("missing-root", &req, "inputs", "crate_root is not a declared");
    for (k, needle) in [("A=B", "must not contain '='"), ("", "must not be empty")] {
        req = base_req.clone();
        req["compilation"]["env"] = json!({ k: "1" });
        bad(&format!("env-{}", k.len()), &req, "request", needle);
    }

    // 2. Capture env isolation: ambient `LD_DYNAMIC_WEAK` trips
    // `rustc-capture`'s loader-env guard if capture `env_clear` is dropped,
    // while sandboxed verification succeeds untainted under Linux containment.
    let inv = verify_invocation(&[OsStr::new("--request"), base_req_path.as_os_str()])
        .env("LD_DYNAMIC_WEAK", "1");
    let run = run_verify_inv(&staged, &inv);
    let ok = expect_verified(&run, "crate_verified", true);
    assert_verified_untainted(&run.output).unwrap();
    assert!(ok.elaboration_sandbox.as_deref().is_some_and(|s| s.starts_with("linux_")));
}
