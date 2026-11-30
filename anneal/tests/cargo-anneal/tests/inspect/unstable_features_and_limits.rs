// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The allowed-unstable-features gate and the receipt size limit.

#[path = "unstable_features_and_limits/large_receipts.rs"]
mod large_receipts;
#[path = "unstable_features_and_limits/max_receipt_bytes.rs"]
mod max_receipt_bytes;
#[path = "unstable_features_and_limits/sharded_parity.rs"]
mod sharded_parity;

use super::*;

#[test]
fn allowed_unstable_features_gate_admits_only_the_exact_feature_taint() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    let clean_path = tmp.path().join("clean.json");
    fs::write(&clean_path, serde_json::to_vec(&clean).unwrap()).unwrap();

    let mut tainted = clean.clone();
    tainted["status"] = json!("tainted_crate_verified");
    tainted["taint_reasons"] = json!(["unmodeled_unstable_features"]);
    tainted["unstable_features"] = json!({
        "allowed": ["doc_cfg", "specialization"],
        "observed": ["specialization"],
        "incomplete_observed": ["specialization"],
    });
    tainted["configuration"]["allowed_unstable_features"] = json!(["doc_cfg", "specialization"]);
    tainted["configuration"]["observed_unstable_features"] = json!(["specialization"]);
    tainted["configuration"]["incomplete_observed_unstable_features"] = json!(["specialization"]);
    tainted["assumptions"].as_array_mut().unwrap().push(json!(
        "unmodeled unstable rustc features allowed by operator (see unstable_features); \
         non-interference with captured MIR semantics is unverified"
    ));
    let path = tmp.path().join("tainted.json");
    fs::write(&path, serde_json::to_vec(&tainted).unwrap()).unwrap();
    let p = path.to_str().unwrap();

    let code = |args: &[&str]| run_inspect(args, None).status.code();
    // Bare validation rejects every tainted receipt.
    assert_eq!(code(&[p]), Some(1));
    // The exact feature set (or a superset) admits it, alongside other gates.
    assert_eq!(
        code(&[
            p,
            "--allowed-unstable-features",
            "doc_cfg,specialization",
            "--require-containment"
        ]),
        Some(0)
    );
    assert_eq!(
        code(&[
            p,
            "--allowed-unstable-features",
            "allocator_api",
            "--allowed-unstable-features",
            "doc_cfg,specialization",
        ]),
        Some(0)
    );
    // Drift outside the locked set, or any incomplete feature under
    // `--forbid-incomplete-unstable-features`, fails.
    assert_eq!(code(&[p, "--allowed-unstable-features", "specialization"]), Some(1));
    assert_eq!(
        code(&[
            p,
            "--allowed-unstable-features",
            "doc_cfg,specialization",
            "--forbid-incomplete-unstable-features",
        ]),
        Some(1)
    );
    // Clean receipts pass the gate unchanged.
    assert_eq!(
        code(&[clean_path.to_str().unwrap(), "--allowed-unstable-features", "doc_cfg"]),
        Some(0)
    );

    // Malformed names and contradictory gates are usage errors.
    for bad in [
        vec![p, "--allowed-unstable-features", "*"],
        vec![p, "--allowed-unstable-features", "doc_cfg", "--require-untainted"],
        vec![p, "--allowed-unstable-features", "doc_cfg", "--passive"],
        vec![p, "--forbid-incomplete-unstable-features", "--passive"],
    ] {
        assert_eq!(code(&bad), Some(2), "{bad:?}");
    }

    // A clean-to-tainted diff is a Tier A regression.
    let diff = run_inspect(&["--diff", clean_path.to_str().unwrap(), p, "--no-regressions"], None);
    assert_eq!(diff.status.code(), Some(1), "{diff:?}");
    let stdout = String::from_utf8_lossy(&diff.stdout);
    assert!(stdout.contains("unstable_features.allowed"), "{stdout}");
}

fn mk_tainted(base: &Value, all: &[&str], obs: &[&str], inc: &[&str]) -> Value {
    let mut r = base.clone();
    r["status"] = json!("tainted_crate_verified");
    r["taint_reasons"] = json!(["unmodeled_unstable_features"]);
    r["unstable_features"] = json!({"allowed": all, "observed": obs, "incomplete_observed": inc});
    let cfg = r["configuration"].as_object_mut().unwrap();
    for (k, v) in [
        ("allowed_unstable_features", all),
        ("observed_unstable_features", obs),
        ("incomplete_observed_unstable_features", inc),
    ] {
        if !v.is_empty() {
            cfg.insert(k.into(), json!(v));
        }
    }
    r["assumptions"].as_array_mut().unwrap().push(json!(
        "unmodeled unstable rustc features allowed by operator (see unstable_features); \
         non-interference with captured MIR semantics is unverified"
    ));
    r
}

fn wr(p: &Path, v: &Value) {
    fs::write(p, serde_json::to_vec(v).unwrap()).unwrap();
}

fn chk_out(args: &[&str], stdin: Option<&[u8]>, rc: i32, needle: &str) {
    let out = run_inspect(args, stdin);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(rc),
        "stdout={stdout}\nstderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains(needle), "missing {needle:?} in:\n{stdout}");
}

#[test]
fn unstable_features_and_taint_invariants_reject_corruption() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    let base = mk_tainted(&clean, &["doc_cfg"], &["doc_cfg"], &[]);
    let p = tmp.path().join("r.json");
    let ps = p.to_str().unwrap();
    let (mut c1, mut c2, mut c3) = (base.clone(), clean.clone(), clean.clone());
    let (mut c4, mut c5, mut c6, mut c7) = (clean.clone(), base.clone(), base.clone(), base);
    c1["taint_reasons"] = json!(["unmodeled_unstable_features", "sorry_in_proof"]);
    c2["status"] = json!("tainted_crate_verified");
    c2["taint_reasons"] = json!(["bogus"]);
    c3["taint_reasons"] = json!(["unmodeled_unstable_features"]);
    c4["status"] = json!("tainted_crate_verified");
    c4["taint_reasons"] = json!(["unmodeled_unstable_features"]);
    c5["assumptions"] = clean["assumptions"].clone();
    c6["configuration"]["allowed_unstable_features"] = json!(["f16"]);
    c7["configuration"]["stdlib_crate"] = json!("core");
    for (val, msg) in [
        (c1, "strictly sorted"),
        (c2, "unknown taint_reasons atom"),
        (c3, "contradicts taint_reasons"),
        (c4, "must match presence"),
        (c5, "must match the unstable-features assumption"),
        (c6, "disagrees with the capture configuration"),
        (c7, "stdlib_crate excludes unstable_features"),
        (mk_tainted(&clean, &[], &[], &[]), "must be non-empty"),
        (mk_tainted(&clean, &["doc_cfg"], &["f16"], &[]), "is not allowed"),
        (mk_tainted(&clean, &["doc_cfg"], &[], &["doc_cfg"]), "is not observed"),
        (mk_tainted(&clean, &["Bad"], &[], &[]), "invalid feature name"),
        (mk_tainted(&clean, &["f16", "doc_cfg"], &[], &[]), "strictly sorted"),
    ] {
        wr(&p, &val);
        chk_out(&[ps, "--passive", "--format", "json"], None, 1, msg);
    }
}

#[test]
fn allowed_unstable_features_blocks_residual_taints_partial_sets_and_bad_names() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    let (auf, fiuf) = ("--allowed-unstable-features", "--forbid-incomplete-unstable-features");
    let mut multi = mk_tainted(&clean, &["doc_cfg"], &["doc_cfg"], &[]);
    multi["elaboration_sandbox"] = json!("none");
    multi["deferred"] = json!(["hostile Lean elaborator effects"]);
    multi["taint_reasons"] = json!(["unmodeled_unstable_features", "unsandboxed_elaboration"]);
    let (mp, op) = (tmp.path().join("m.json"), tmp.path().join("ok.json"));
    wr(&mp, &multi);
    wr(&op, &mk_tainted(&clean, &["allocator_api", "doc_cfg"], &["doc_cfg"], &[]));
    let (mps, ops) = (mp.to_str().unwrap(), op.to_str().unwrap());
    chk_out(
        &[mps, auf, "doc_cfg", "--format", "json"],
        None,
        1,
        "receipt is tainted (unsandboxed_elaboration)",
    );
    chk_out(
        &[ops, auf, "allocator_api,doc_cfg", fiuf],
        None,
        0,
        "allowed=[allocator_api, doc_cfg], observed=[doc_cfg], incomplete=[]",
    );
    chk_out(&[ops, auf, "doc_cfg", "--format", "json"], None, 1, "unstable_features.allowed");
    for bad in ["", "1bad", "Bad", "bad-name"] {
        let out = run_inspect(&[ops, auf, bad], None);
        assert_eq!(out.status.code(), Some(2), "bad={bad}: {out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("invalid feature name"));
    }
}

#[test]
fn max_receipt_bytes_exact_boundary_accepts_exact_and_rejects_one_byte_over() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    let bytes = serde_json::to_vec(&clean).unwrap();
    let (cap, under, mrb) =
        (bytes.len().to_string(), (bytes.len() - 1).to_string(), "--max-receipt-bytes");
    let p = tmp.path().join("c.json");
    fs::write(&p, &bytes).unwrap();
    let ps = p.to_str().unwrap();
    for args in [
        vec![ps, mrb, &cap],
        vec!["-", mrb, &cap],
        vec!["--diff", ps, ps, mrb, &cap],
        vec![ps, mrb, "1073741824"],
    ] {
        let stdin = (args[0] == "-").then_some(bytes.as_slice());
        assert_eq!(run_inspect(&args, stdin).status.code(), Some(0), "{args:?}");
    }
    for (args, stdin) in
        [(vec![ps, mrb, &under], None), (vec!["-", mrb, &under], Some(bytes.as_slice()))]
    {
        let out = run_inspect(&args, stdin);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains("exceeds") && err.contains(mrb), "{err}");
    }
}

#[test]
fn unstable_features_diff_tracks_allowed_observed_and_incomplete_changes() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    let (bp, hp, sp) = (tmp.path().join("b.json"), tmp.path().join("h.json"), "specialization");
    wr(&bp, &mk_tainted(&clean, &["doc_cfg"], &[], &[]));
    wr(&hp, &mk_tainted(&clean, &["doc_cfg", sp], &[sp], &[sp]));
    let (bps, hps) = (bp.to_str().unwrap(), hp.to_str().unwrap());
    chk_out(&["--diff", bps, hps, "--no-regressions"], None, 1, "unstable_features.observed");
    chk_out(
        &["--diff", bps, hps, "--format", "json"],
        None,
        0,
        "unstable_features.incomplete_observed",
    );
}
