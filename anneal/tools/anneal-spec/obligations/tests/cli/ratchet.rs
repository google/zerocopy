// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI `--ratchet` regression checks on unit and crate requests.

use super::*;

#[test]
fn ratchet_exit_codes() {
    let dir = Scratch::new("ratchet");
    let r = dir.write("r.json", &receipt());
    let q = dir.write("q.json", &request(&["b"]));

    let base = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r,
        Path::new("--request"),
        &q,
    ]);
    assert!(base.status.success(), "{}", stderr(&base));
    let baseline = dir.0.join("baseline.json");
    fs::write(&baseline, &base.stdout).unwrap();

    // Same inputs: no regression.
    let same = run([
        Path::new("--receipt"),
        &r,
        Path::new("--request"),
        &q,
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(same.status.code(), Some(0), "{}", stderr(&same));

    // Dropping the receipt loses the proof of `a` and the census entry `b`
    // keeps only its request contract.
    let weaker = run([
        Path::new("--request"),
        &q,
        Path::new("--crate"),
        Path::new("demo"),
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(weaker.status.code(), Some(1));
    let err = stderr(&weaker);
    assert!(err.contains("ratchet: missing: rust-path-v1::a (was proven_conditional)"), "{err}");
    assert!(err.contains("ratchet failed with 1 finding(s)"), "{err}");

    // `--audit-assumptions` reports `a` as assumed, which is not comparable.
    let audit = run([
        Path::new("--receipt"),
        &r,
        Path::new("--request"),
        &q,
        Path::new("--audit-assumptions"),
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(audit.status.code(), Some(2));
    assert!(stderr(&audit).contains("without --audit-assumptions"), "{}", stderr(&audit));
}

#[test]
fn crate_request_cli_ratchet_rejects_stale_and_partial_receipts() {
    let dir = Scratch::new("crate-req-ratchet");
    let crate_req = |spec: &str| {
        json!({
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "lib.rs",
                "crate_name": "demo",
                "source_files": ["lib.rs"],
            },
            "scope": {"kind": "crate"},
            "proof": {
                "source_root": ".",
                "specification": spec,
                "theorem": "Proof.verify",
                "sources": [
                    {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                    {"module": "Proof", "path": "Proof.lean", "role": "proof"},
                ],
            },
        })
    };
    let q1_val = crate_req("Spec.specs_v1");
    let q2_val = crate_req("Spec.specs_v2");
    let q1_sha = anneal_obligations::Request::from_json(&q1_val).unwrap().request_sha256.unwrap();
    let q2_sha = anneal_obligations::Request::from_json(&q2_val).unwrap().request_sha256.unwrap();
    let q1 = dir.write("q1.request.json", &q1_val);
    let q2 = dir.write("q2.request.json", &q2_val);

    let r_crate = dir.write(
        "r_crate.receipt.json",
        &json!({
            "schema_version": 3,
            "status": "crate_verified",
            "taint_reasons": [],
            "experimental": false,
            "spec_warnings": [],
            "request_sha256": q1_sha,
            "scope": {"kind": "crate"},
            "configuration": {"crate_name": "demo"},
            "correspondence_provenance": {"schema_version": 1},
            "census": [
                {"def_id": 1, "path": "a", "kind": "Fn", "has_body": true,
                 "selected": true, "required": true},
                {"def_id": 2, "path": "b", "kind": "Fn", "has_body": true,
                 "selected": true, "required": true},
            ],
            "selected": [
                {"def_id": 1, "path": "a", "body_index": 0},
                {"def_id": 2, "path": "b", "body_index": 1},
            ],
            "audit": {
                "canonicalRoot": "Trusted.MirSemantics.CrateTheorem",
                "axioms": ["propext"],
                "sorryDeclarations": [],
                "replay": true,
                "exactType": true,
            },
        }),
    );

    let base_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r_crate,
        Path::new("--request"),
        &q1,
    ]);
    assert!(base_out.status.success(), "{}", stderr(&base_out));
    let base_json: Value = serde_json::from_slice(&base_out.stdout).unwrap();
    assert_eq!(base_json["summary"]["tiers"]["proven_closed"], json!(2));
    let baseline = dir.0.join("baseline.json");
    fs::write(&baseline, &base_out.stdout).unwrap();

    // Stale whole-crate receipt (`q1_sha` != `q2_sha`) fails `--ratchet`.
    let stale_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r_crate,
        Path::new("--request"),
        &q2,
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(stale_out.status.code(), Some(1), "{}", stderr(&stale_out));
    let stale_json: Value = serde_json::from_slice(&stale_out.stdout).unwrap();
    assert_eq!(stale_json["summary"]["tiers"]["deferred"], json!(2));
    assert!(stderr(&stale_out).contains("proven_closed -> deferred"), "{}", stderr(&stale_out));

    // Partial `selected_unit` receipt fails `--ratchet` and leaves both `a` and
    // `b` as `deferred`.
    let mut r_unit_val = receipt();
    r_unit_val["request_sha256"] = json!(q2_sha);
    let r_unit = dir.write("r_unit.receipt.json", &r_unit_val);
    let partial_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r_unit,
        Path::new("--request"),
        &q2,
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(partial_out.status.code(), Some(1), "{}", stderr(&partial_out));
    let partial_json: Value = serde_json::from_slice(&partial_out.stdout).unwrap();
    assert_eq!(partial_json["summary"]["tiers"]["deferred"], json!(2));
}
