// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `inspect --verify-artifacts` and the three-tier receipt diff.
//!
//! The test keeps its setup and artifact/digest checks here, and runs the
//! rest through helpers in `passive_taint_and_scope`,
//! `s3_gutns_and_source_tamper`, `three_tier_diff`,
//! `scope_sorry_and_spec_warnings`, `profile_v2`, and
//! `kernels_specs_and_features`, in the original order.

use super::*;

#[path = "artifacts_and_three_tier_diff/kernels_specs_and_features.rs"]
mod kernels_specs_and_features;
#[path = "artifacts_and_three_tier_diff/passive_taint_and_scope.rs"]
mod passive_taint_and_scope;
#[path = "artifacts_and_three_tier_diff/profile_v2.rs"]
mod profile_v2;
#[path = "artifacts_and_three_tier_diff/s3_gutns_and_source_tamper.rs"]
mod s3_gutns_and_source_tamper;
#[path = "artifacts_and_three_tier_diff/scope_sorry_and_spec_warnings.rs"]
mod scope_sorry_and_spec_warnings;
#[path = "artifacts_and_three_tier_diff/three_tier_diff.rs"]
mod three_tier_diff;

#[test]
fn verify_artifacts_and_three_tier_diff_enforced() {
    let tmp = tempfile::tempdir().unwrap();
    let art_dir = tmp.path().join("artifacts");
    let (clean, ..) = sample_receipt_bundle(&art_dir);
    let clean_path = tmp.path().join("clean.json");
    fs::write(&clean_path, serde_json::to_vec(&clean).unwrap()).unwrap();

    // Valid artifacts dir passes --verify-artifacts + exact artifacts check
    // only when result.json SHA-256 matches the inspected receipt bytes.
    fs::write(art_dir.join("result.json"), fs::read(&clean_path).unwrap()).unwrap();
    let ok = run_inspect(
        &[
            clean_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--require-exact-artifacts",
            "--check",
        ],
        None,
    );
    assert_eq!(ok.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&ok.stderr));

    // Mismatched result.json fails --require-exact-artifacts.
    fs::write(art_dir.join("result.json"), b"{}").unwrap();
    let bad_res = run_inspect(
        &[
            clean_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--require-exact-artifacts",
        ],
        None,
    );
    assert_eq!(bad_res.status.code(), Some(1));

    // Stdout-captured receipt (with `artifacts` + trailing newline) matches
    // pre-retention `result.json` (no `artifacts`), while a field tamper in
    // `result.json` still fails `--require-exact-artifacts`.
    let mut stage_result = clean.clone();
    stage_result.as_object_mut().unwrap().remove("artifacts");
    let mut stdout_receipt = clean.clone();
    stdout_receipt["artifacts"] = json!(art_dir.to_str().unwrap());
    let stdout_path = tmp.path().join("stdout_receipt.json");
    let mut stdout_bytes = serde_json::to_vec_pretty(&stdout_receipt).unwrap();
    stdout_bytes.push(b'\n');
    fs::write(&stdout_path, &stdout_bytes).unwrap();
    fs::write(art_dir.join("result.json"), serde_json::to_vec_pretty(&stage_result).unwrap())
        .unwrap();
    let stdout_ok = run_inspect(
        &[
            stdout_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--require-exact-artifacts",
            "--check",
        ],
        None,
    );
    assert_eq!(
        stdout_ok.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&stdout_ok.stdout),
        String::from_utf8_lossy(&stdout_ok.stderr)
    );
    let mut tampered_stage = stage_result;
    tampered_stage["timing_ms"]["total"] = json!(999);
    fs::write(art_dir.join("result.json"), serde_json::to_vec_pretty(&tampered_stage).unwrap())
        .unwrap();
    let stdout_tamper = run_inspect(
        &[
            stdout_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--require-exact-artifacts",
        ],
        None,
    );
    assert_eq!(stdout_tamper.status.code(), Some(1));
    fs::write(art_dir.join("result.json"), fs::read(&clean_path).unwrap()).unwrap();

    // Tampering or deleting any retained Lean artifact (spec, capture,
    // expected, model) or omitting `audit.sources` fails `--verify-artifacts`.
    for rel in [
        "authored/Spec.lean",
        "capture/Captured.lean",
        "generated/Expected.lean",
        "anneal/trusted/lean/Trusted/MirSemantics.lean",
    ] {
        let p = art_dir.join(rel);
        let orig = fs::read(&p).unwrap();
        fs::write(&p, b"-- tampered\n").unwrap();
        let out = run_inspect(
            &[
                clean_path.to_str().unwrap(),
                "--verify-artifacts",
                art_dir.to_str().unwrap(),
                "--require-exact-artifacts",
                "--format",
                "json",
            ],
            None,
        );
        assert_eq!(out.status.code(), Some(1), "tampered {rel} must fail");
        let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(parsed["artifact_verification"]["exact_match"], false);
        fs::remove_file(&p).unwrap();
        let del_out = run_inspect(
            &[
                clean_path.to_str().unwrap(),
                "--verify-artifacts",
                art_dir.to_str().unwrap(),
                "--require-exact-artifacts",
            ],
            None,
        );
        assert_eq!(del_out.status.code(), Some(1), "deleted {rel} must fail");
        fs::write(&p, orig).unwrap();
    }
    let mut no_audit_src = clean.clone();
    no_audit_src["audit"].as_object_mut().unwrap().remove("sources");
    let no_audit_src_path = tmp.path().join("no_audit_src.json");
    fs::write(&no_audit_src_path, serde_json::to_vec(&no_audit_src).unwrap()).unwrap();
    let no_src_out = run_inspect(
        &[no_audit_src_path.to_str().unwrap(), "--verify-artifacts", art_dir.to_str().unwrap()],
        None,
    );
    assert_eq!(no_src_out.status.code(), Some(1));

    let (sorry_tainted, sorry_path) = passive_taint_and_scope::checks_passive_taint_and_scope(&tmp);
    let (cap_bin_sha, s3_gutns) =
        s3_gutns_and_source_tamper::checks_s3_gutns_and_source_tamper(&tmp, &art_dir, &clean_path);

    three_tier_diff::checks_three_tier_diff(&tmp, art_dir, clean.clone(), clean_path.clone());
    scope_sorry_and_spec_warnings::checks_scope_sorry_and_spec_warnings(
        &tmp,
        clean.clone(),
        clean_path.clone(),
        sorry_tainted,
        sorry_path,
        cap_bin_sha,
        s3_gutns,
    );
    profile_v2::checks_profile_v2_receipts(&tmp, clean.clone(), clean_path.clone());
    kernels_specs_and_features::checks_kernels_specs_and_features(&tmp, clean, clean_path);
}
