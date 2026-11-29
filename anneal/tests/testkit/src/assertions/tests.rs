// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit tests for strict receipt/verdict parsing and assertion helpers.

use super::*;

#[test]
fn verify_receipt_rejects_unknown_fields_and_checks_untainted() {
    let raw_ok = br#"{
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "elaboration_sandbox": "linux_bwrap",
            "experimental": true,
            "candidate_features": [],
            "request_sha256": "aaa",
            "capture_sha256": "bbb",
            "capture_binary_sha256": "ccc",
            "toolchain_identity": {},
            "model_manifest_sha256": "ddd",
            "specification_manifest_sha256": "eee",
            "correspondence_provenance": {},
            "scope": {"kind": "selected_unit", "roots": ["id"]},
            "selected": [],
            "census": [],
            "sources": {},
            "configuration": {},
            "audit": {"replay": true},
            "timing_ms": {"capture": 1, "proof_and_audit": 2, "total": 3},
            "assumptions": [],
            "deferred": []
        }"#;
    let parsed = VerifyReceipt::from_json_slice(raw_ok).unwrap();
    assert_verified_untainted(&parsed).unwrap();

    let with_extra = br#"{
            "schema_version": 3,
            "status": "proof_failed",
            "taint_reasons": [],
            "phase": "audit",
            "detail": "bad",
            "rogue_field": 123
        }"#;
    assert!(VerifyReceipt::from_json_slice(with_extra).is_err());

    let compiler_failed = br#"{
            "schema_version": 3,
            "taint_reasons": [],
            "status": "compiler_failed",
            "phase": "capture",
            "detail": "rustc rejected compilation",
            "artifacts": null
        }"#;
    let parsed_cf = VerifyReceipt::from_json_slice(compiler_failed).unwrap();
    assert_rejected(&parsed_cf, "compiler_failed", Some("capture"), "rustc").unwrap();

    // Ordinary `proof_failed` (absent `reason`) is credited as a rejection.
    let ordinary_pf = br#"{
            "schema_version": 3,
            "taint_reasons": [],
            "elaboration_sandbox": "linux_bwrap",
            "status": "proof_failed",
            "phase": "audit",
            "detail": "type mismatch",
            "artifacts": null
        }"#;
    let parsed_pf = VerifyReceipt::from_json_slice(ordinary_pf).unwrap();
    let pf = assert_rejected(&parsed_pf, "proof_failed", Some("audit"), "").unwrap();
    assert!(pf.reason.is_none());

    // Resource-limit `proof_failed` receipts parse strictly but are NEVER
    // credited as a proof rejection by `assert_rejected`.
    for reason in ["heartbeat_limit_exceeded", "recursion_depth_exceeded"] {
        let limited = format!(
            r#"{{
                    "schema_version": 3,
                    "taint_reasons": [],
                    "elaboration_sandbox": "linux_bwrap",
                    "status": "proof_failed",
                    "phase": "audit",
                    "reason": "{reason}",
                    "detail": "Lean exited Some(1) ({reason}): ...",
                    "artifacts": null
                }}"#
        );
        let parsed_lim = VerifyReceipt::from_json_slice(limited.as_bytes()).unwrap();
        let err = assert_rejected(&parsed_lim, "proof_failed", Some("audit"), "").unwrap_err();
        assert!(err.contains("refusing to credit resource-limit"), "{reason}: {err}");
    }
}

#[test]
fn capture_status_and_audit_report_strict_deserialization() {
    let cap = br#"{"status":"captured","capture":"/tmp/c.json","lean":"/tmp/C.lean","selected_count":2,"census_count":3,"source_count":1}"#;
    let parsed_cap = CaptureStatus::from_json_slice(cap).unwrap();
    assert_captured(&parsed_cap, 2).unwrap();

    let aud = br#"{
            "graph": {},
            "declarations": [],
            "kernelDeclarations": 10,
            "replayedDeclarations": 10,
            "checkedAlternateProofs": 0,
            "compilerOnlyNames": 0,
            "reachableDeclarations": 10,
            "axioms": ["propext"],
            "replay": true,
            "toolchain": "4.34.1",
            "guarantee": "ok",
            "vettedModules": [],
            "candidateFeatures": {}
        }"#;
    let parsed_aud = AuditReport::from_json_slice(aud).unwrap();
    assert_audit_passed(&parsed_aud, 10, &["propext"]).unwrap();
    assert!(parsed_aud.vetted_modules.is_empty());
    assert!(parsed_aud.candidate_features.is_empty());
    assert!(assert_audit_passed(&parsed_aud, 10, &[]).is_err());

    let aud_missing_tiers = br#"{
            "graph": {},
            "declarations": [],
            "kernelDeclarations": 10,
            "replayedDeclarations": 10,
            "checkedAlternateProofs": 0,
            "compilerOnlyNames": 0,
            "reachableDeclarations": 10,
            "axioms": ["propext"],
            "replay": true,
            "toolchain": "4.34.1",
            "guarantee": "ok"
        }"#;
    assert!(AuditReport::from_json_slice(aud_missing_tiers).is_err());
}
