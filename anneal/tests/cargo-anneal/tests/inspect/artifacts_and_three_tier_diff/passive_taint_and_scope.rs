// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Failure receipt, `--passive`, sorry-taint, and `--require-crate-scope`
//! checks.

use super::*;

pub(super) fn checks_passive_taint_and_scope(tmp: &tempfile::TempDir) -> (Value, PathBuf) {
    // Failure receipt without result.json: bare inspect fails closed (`exit 1`
    // per D1-A) while still rendering JSON, whereas `--passive` exits `0` and
    // must NOT report VerifiedLocal.
    let fail_json = json!({
        "schema_version": 3,
        "status": "proof_failed",
        "taint_reasons": [],
        "phase": "audit",
        "detail": "proof failed",
        "artifacts": "missing_dir"
    });
    let fail_path = tmp.path().join("fail.json");
    fs::write(&fail_path, serde_json::to_vec(&fail_json).unwrap()).unwrap();
    let empty_art = tmp.path().join("empty_art");
    fs::create_dir(&empty_art).unwrap();
    let fail_default = run_inspect(
        &[
            fail_path.to_str().unwrap(),
            "--verify-artifacts",
            empty_art.to_str().unwrap(),
            "--format",
            "json",
        ],
        None,
    );
    assert_eq!(fail_default.status.code(), Some(1));
    let fail_art = run_inspect(
        &[
            fail_path.to_str().unwrap(),
            "--verify-artifacts",
            empty_art.to_str().unwrap(),
            "--format",
            "json",
            "--passive",
        ],
        None,
    );
    assert_eq!(fail_art.status.code(), Some(0));
    let fail_art_out: Value = serde_json::from_slice(&fail_art.stdout).unwrap();
    assert_ne!(fail_art_out["profile"]["artifacts"]["kind"], "verified_local");

    // Bare inspect on sorry-tainted receipt fails closed (`exit 1`), whereas
    // `--passive` exits `0`.
    let (mut sorry_tainted, ..) = sample_receipt_bundle(&tmp.path().join("art_sorry"));
    sorry_tainted["status"] = json!("tainted_crate_verified");
    sorry_tainted["taint_reasons"] = json!(["sorry_in_proof"]);
    sorry_tainted["sorry_declarations"] = json!(["Proof.hole"]);
    sorry_tainted["audit"]["axioms"] = json!(["propext", "sorryAx"]);
    sorry_tainted["audit"]["sorryDeclarations"] = json!(["Proof.hole"]);
    let sorry_path = tmp.path().join("sorry_tainted.json");
    fs::write(&sorry_path, serde_json::to_vec(&sorry_tainted).unwrap()).unwrap();
    assert_eq!(run_inspect(&[sorry_path.to_str().unwrap()], None).status.code(), Some(1));
    assert_eq!(
        run_inspect(&[sorry_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(0)
    );
    assert_eq!(
        run_inspect(&[sorry_path.to_str().unwrap(), "--passive", "--check"], None).status.code(),
        Some(2)
    );

    // Untainted `selected_unit_verified` exits `0` by default and `1` with
    // `--require-crate-scope`.
    let (mut scoped, ..) = sample_receipt_bundle(&tmp.path().join("art_scoped"));
    scoped["status"] = json!("selected_unit_verified");
    scoped["scope"] = json!({ "kind": "selected_unit", "roots": ["demo::zero"] });
    scoped["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheorem");
    let scoped_path = tmp.path().join("scoped.json");
    fs::write(&scoped_path, serde_json::to_vec(&scoped).unwrap()).unwrap();
    assert_eq!(run_inspect(&[scoped_path.to_str().unwrap()], None).status.code(), Some(0));
    assert_eq!(
        run_inspect(&[scoped_path.to_str().unwrap(), "--require-crate-scope"], None).status.code(),
        Some(1)
    );

    (sorry_tainted, sorry_path)
}
