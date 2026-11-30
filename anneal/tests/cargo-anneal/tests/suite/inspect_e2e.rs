// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end verification + `cargo anneal inspect` integration check.

use std::{fs, process::Command};

use crate::helpers::{
    expect_verified, new_workspace, run_verify_strs, workspace_tools, write_json_file,
    write_scalar_baseline,
};

#[test]
fn real_verify_receipt_and_artifacts_pass_strict_inspect() {
    let staged = new_workspace("anneal-inspect-e2e-").stage().unwrap();
    let request = write_scalar_baseline(staged.work_dir());
    write_json_file(&staged.work_dir().join("request.json"), &request);
    let artifacts_dir = staged.work_dir().join("retained_artifacts");

    let run = run_verify_strs(
        &staged,
        &["--request", "request.json", "--artifacts", "retained_artifacts"],
    );
    let _receipt = expect_verified(&run, "crate_verified", true);

    let receipt_file = staged.work_dir().join("receipt.json");
    fs::write(&receipt_file, &run.process.stdout).unwrap();

    let cli = workspace_tools().cli.as_deref().expect("cargo-anneal binary");
    // Bare default invocation must pass on a clean, untainted receipt.
    let bare = Command::new(cli)
        .args(["inspect", receipt_file.to_str().unwrap(), "--unknown-fields", "deny"])
        .output()
        .expect("run bare cargo anneal inspect on real receipt");
    assert!(
        bare.status.success(),
        "bare inspect failed: code={:?}\nstdout={}\nstderr={}",
        bare.status.code(),
        String::from_utf8_lossy(&bare.stdout),
        String::from_utf8_lossy(&bare.stderr)
    );
    for fmt in ["json", "human", "ledger", "markdown"] {
        let out = Command::new(cli)
            .args([
                "inspect",
                receipt_file.to_str().unwrap(),
                "--verify-artifacts",
                artifacts_dir.to_str().unwrap(),
                "--require-exact-artifacts",
                "--unknown-fields",
                "deny",
                "--check",
                "--require-untainted",
                "--require-crate-scope",
                "--format",
                fmt,
                "--color",
                "never",
            ])
            .output()
            .expect("run cargo anneal inspect on real receipt");
        assert!(
            out.status.success(),
            "inspect ({fmt}) failed: code={:?}\nstdout={}\nstderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

fn verify_with_cache(
    staged: &anneal_testkit::StagedWorkspace,
    req_rel: &str,
    art_rel: &str,
    extra: &[&str],
    expected_status: &str,
) -> (std::path::PathBuf, std::path::PathBuf) {
    let mut args = vec!["--request", req_rel, "--artifacts", art_rel];
    args.extend_from_slice(extra);
    let os_args: Vec<&std::ffi::OsStr> = args.iter().map(std::ffi::OsStr::new).collect();
    let mut inv = crate::helpers::verify_invocation(&os_args);
    if let Ok(cache) = anneal_testkit::SharedOleanCache::shared() {
        inv = inv.arg("--olean-cache-dir").arg(cache.olean_cache_dir());
    }
    let raw = staged.exec(&inv).unwrap();
    anneal_testkit::assertions::assert_outcome_exit(&raw.process, 0).unwrap();
    let v: serde_json::Value = serde_json::from_slice(&raw.process.stdout).unwrap();
    assert_eq!(v["status"], expected_status);
    assert_eq!(v["audit"]["replay"], true);
    let receipt_file = staged.work_dir().join(format!("{art_rel}.receipt.json"));
    fs::write(&receipt_file, &raw.process.stdout).unwrap();
    (receipt_file, staged.work_dir().join(art_rel))
}

fn run_inspect(receipt: &std::path::Path, extra: &[&str], code: i32) -> (String, String) {
    let cli = workspace_tools().cli.as_deref().expect("cargo-anneal binary");
    let out = Command::new(cli)
        .arg("inspect")
        .arg(receipt)
        .args(extra)
        .args(["--color", "never"])
        .output()
        .expect("run cargo anneal inspect");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert_eq!(out.status.code(), Some(code), "inspect {extra:?}\nout={stdout}\nerr={stderr}");
    (stdout, stderr)
}

fn assert_json_violation(stdout: &str, substr: &str) -> serde_json::Value {
    let v: serde_json::Value = serde_json::from_str(stdout).unwrap();
    let joined = v["policy_violations"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(serde_json::Value::as_str)
        .collect::<Vec<_>>()
        .join("\n");
    assert!(joined.contains(substr), "missing {substr:?} in:\n{joined}");
    v
}

#[test]
fn inspect_rejects_tampered_artifacts_result_json_and_unknown_fields() {
    let staged = new_workspace("anneal-inspect-neg-").stage().unwrap();
    let work = staged.work_dir();
    write_json_file(&work.join("request.json"), &write_scalar_baseline(work));
    let (receipt, art) = verify_with_cache(&staged, "request.json", "art", &[], "crate_verified");
    let art_s = art.to_str().unwrap();

    for (rel, needle) in [
        ("rust/lib.rs", "artifact `rust/lib.rs` SHA-256 mismatch"),
        ("capture/capture.json", "artifact `capture/capture.json` SHA-256 mismatch"),
        ("authored/Spec.lean", "retained specification manifest SHA-256 mismatch"),
    ] {
        let p = art.join(rel);
        let orig = fs::read(&p).unwrap();
        fs::write(&p, b"// tampered\n").unwrap();
        let flags = ["--verify-artifacts", art_s, "--passive", "--format", "json"];
        let v = assert_json_violation(&run_inspect(&receipt, &flags, 1).0, needle);
        assert_eq!(v["artifact_verification"]["exact_match"], false);
        fs::write(&p, orig).unwrap();
    }

    let result_path = art.join("result.json");
    let orig_result = fs::read(&result_path).unwrap();
    let art_flags = ["--verify-artifacts", art_s, "--format", "json"];
    let exact_flags =
        ["--verify-artifacts", art_s, "--require-exact-artifacts", "--format", "json"];
    fs::remove_file(&result_path).unwrap();
    let ok_v: serde_json::Value =
        serde_json::from_str(&run_inspect(&receipt, &art_flags, 0).0).unwrap();
    assert_eq!(ok_v["artifact_verification"]["exact_match"], true);
    assert_json_violation(
        &run_inspect(&receipt, &exact_flags, 1).0,
        "artifact `result.json` check failed",
    );
    fs::write(&result_path, b"{}\n").unwrap();
    run_inspect(&receipt, &art_flags, 0);
    assert_json_violation(
        &run_inspect(&receipt, &exact_flags, 1).0,
        "artifact `result.json` SHA-256 mismatch",
    );
    fs::write(&result_path, orig_result).unwrap();

    let raw_text = fs::read_to_string(&receipt).unwrap();
    let mut extra_val: serde_json::Value = serde_json::from_str(&raw_text).unwrap();
    extra_val.as_object_mut().unwrap().insert("extra_extension".into(), serde_json::json!(1));
    let extra_path = write_json_file(&work.join("extra.json"), &extra_val);
    for args in [
        &["--unknown-fields", "deny", "--format", "json"][..],
        &["--unknown-fields", "deny", "--passive"][..],
    ] {
        let (out, err) = run_inspect(&extra_path, args, 2);
        assert!(out.is_empty(), "deny failure must not emit stdout: {out}");
        assert!(err.contains("unrecognized field(s) rejected by --unknown-fields=deny"));
    }
    let (warn_out, warn_err) = run_inspect(&extra_path, &["--format", "json"], 1);
    assert!(
        warn_err.contains("WARNING: ignoring unrecognized field(s) in receipt: /extra_extension")
    );
    let wv = assert_json_violation(&warn_out, "unrecognized receipt field(s)");
    assert_eq!(wv["unrecognized_fields"], serde_json::json!(["/extra_extension"]));
    let (pass_out, pass_err) = run_inspect(&extra_path, &["--passive", "--format", "human"], 0);
    assert!(pass_err.contains("WARNING: ignoring unrecognized field(s)"));
    assert!(
        pass_out.contains("! UNVERIFIED EXTENSIONS (1 unrecognized v3 field(s)): /extra_extension")
    );

    let dup_path = work.join("dup.json");
    let trimmed = raw_text.trim_end();
    let dup = format!("{},\"status\":\"crate_verified\"}}\n", &trimmed[..trimmed.len() - 1]);
    fs::write(&dup_path, dup).unwrap();
    let (_, dup_err) = run_inspect(&dup_path, &["--unknown-fields", "deny"], 2);
    assert!(dup_err.contains("duplicate JSON object key"));
}

#[test]
fn inspect_enforces_untainted_crate_scope_and_containment_policies() {
    let staged = new_workspace("anneal-inspect-policy-").stage().unwrap();
    let work = staged.work_dir();
    let mut unit_req = write_scalar_baseline(work);
    unit_req["scope"] = serde_json::json!({ "kind": "selected_unit", "roots": ["zero"] });
    write_json_file(&work.join("unit_req.json"), &unit_req);
    let (unit_rec, unit_art) = verify_with_cache(
        &staged,
        "unit_req.json",
        "unit_art",
        &["--allow-unstable-feature", "inline_const"],
        "tainted_selected_unit_verified",
    );
    let (unsandboxed_rec, _) = verify_with_cache(
        &staged,
        "unit_req.json",
        "unsandboxed_art",
        &["--allow-unsandboxed-elaboration"],
        "tainted_selected_unit_verified",
    );

    let f = "--allowed-unstable-features";
    let scope_msg = "receipt scope is `selected_unit`, expected whole-crate scope `crate`";
    let cases: &[(&std::path::Path, &[&str], &str)] = &[
        (&unit_rec, &["--format", "json"], "receipt is tainted (unmodeled_unstable_features)"),
        (&unit_rec, &[f, "other_feat", "--format", "json"], "outside --allowed-unstable-features"),
        (&unit_rec, &[f, "inline_const", "--require-crate-scope", "--format", "json"], scope_msg),
        (
            &unsandboxed_rec,
            &["--require-containment", "--format", "json"],
            "unsandboxed elaboration",
        ),
        (
            &unsandboxed_rec,
            &[f, "inline_const", "--format", "json"],
            "tainted (unsandboxed_elaboration)",
        ),
    ];
    for (rec, args, needle) in cases {
        assert_json_violation(&run_inspect(rec, args, 1).0, needle);
    }
    let (unt_h, _) = run_inspect(&unit_rec, &["--require-untainted", "--format", "human"], 1);
    assert!(unt_h.contains("unmodeled_unstable_features"));
    let sh = [f, "inline_const", "--require-crate-scope", "--format", "human"];
    assert!(run_inspect(&unit_rec, &sh, 1).0.contains("expected whole-crate scope `crate`"));
    run_inspect(&unit_rec, &[f, "inline_const", "--format", "json"], 0);
    run_inspect(&unit_rec, &["--passive", "--format", "json"], 0);
    let ua = unit_art.to_str().unwrap();
    run_inspect(
        &unit_rec,
        &["--verify-artifacts", ua, "--require-exact-artifacts", f, "inline_const"],
        0,
    );
}
