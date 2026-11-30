// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rejection of tampered or incomplete exports and malformed stub input.

use super::*;

#[test]
fn synthetic_ndjson_comparator_rejects_tampered_expected_claim() {
    // 1. Tampering `Expected.claim` in the untrusted proof export diverges
    // from trusted `expected_cone.ndjson`.
    let proof_tamper = SyntheticComparatorHarness::new(SyntheticHarnessConfig {
        tamper_expected_claim_in_proof: true,
        ..Default::default()
    });
    let mut checker = proof_tamper.checker();
    let err = checker.run_target(&proof_tamper.request).unwrap_err();
    assert_eq!(err.code, 1, "proof-side Expected.claim tamper must fail with code 1: {err}");
    assert_eq!(err.phase, "ndjson-comparator", "{err}");
    assert!(
        err.message.contains("Expected.claim")
            && err.message.contains("differs between trusted expected export and proof export"),
        "{err}"
    );
    assert!(proof_tamper.invocations().is_empty());

    // 2. Tampering `Expected.claim` identically in BOTH exports still fails
    // canonical claim-body verification.
    let both_tamper = SyntheticComparatorHarness::new(SyntheticHarnessConfig {
        tamper_expected_claim_in_expected: true,
        tamper_expected_claim_in_proof: true,
        ..Default::default()
    });
    let mut checker = both_tamper.checker();
    let err = checker.run_target(&both_tamper.request).unwrap_err();
    assert_eq!(err.code, 1, "canonical Expected.claim tamper must fail with code 1: {err}");
    assert_eq!(err.phase, "ndjson-comparator", "{err}");
    assert!(
        err.message.contains("Expected.claim")
            && err.message.contains("differs from canonical root application"),
        "{err}"
    );
    assert!(both_tamper.invocations().is_empty());
}

#[test]
fn synthetic_ndjson_comparator_rejects_missing_init_primitive_and_custom_axiom() {
    // 1. Missing pinned `Init` primitive (`Nat.gcd`) fails closed.
    let missing_prim = SyntheticComparatorHarness::new(SyntheticHarnessConfig {
        omit_init_primitive: Some("Nat.gcd"),
        ..Default::default()
    });
    let mut checker = missing_prim.checker();
    let err = checker.run_target(&missing_prim.request).unwrap_err();
    assert_eq!(err.code, 2, "missing Init primitive must fail with operational code 2: {err}");
    assert_eq!(err.phase, "ndjson-comparator", "{err}");
    assert!(err.message.contains("Nat.gcd"), "{err}");
    assert!(missing_prim.invocations().is_empty());

    // 2. Unexpected custom axiom (`Proof.cheat`) in exported NDJSON fails
    // closed with policy code 1.
    let custom_ax = SyntheticComparatorHarness::new(SyntheticHarnessConfig {
        inject_custom_axiom_in_proof: Some("cheat"),
        ..Default::default()
    });
    let mut checker = custom_ax.checker();
    let err = checker.run_target(&custom_ax.request).unwrap_err();
    assert_eq!(err.code, 1, "custom axiom must fail with policy code 1: {err}");
    assert_eq!(err.phase, "ndjson-comparator", "{err}");
    assert!(
        err.message.contains("unpermitted axiom `Proof.cheat` in proof export"),
        "{err}"
    );
    assert!(custom_ax.invocations().is_empty());
}

#[test]
fn synthetic_inspecting_stubs_reject_malformed_cli_and_ndjson_directly() {
    let harness = SyntheticComparatorHarness::new(SyntheticHarnessConfig::default());
    let scratch = harness.tmp.path().join("direct_stub_cases");
    fs::create_dir_all(&scratch).unwrap();
    let valid_proof = harness.fixtures_dir.join("proof.ndjson");
    let staged_valid = scratch.join("proof_full.ndjson");
    fs::copy(&valid_proof, &staged_valid).unwrap();

    let write_nanoda_cfg = |name: &str, ndjson: &Path, hard_err: bool| -> PathBuf {
        let dir = scratch.join(name);
        fs::create_dir_all(&dir).unwrap();
        let cfg_path = dir.join("nanoda_config.json");
        let cfg = json!({
            "use_stdin": false,
            "export_file_path": ndjson.to_string_lossy(),
            "permitted_axioms": STANDARD_PERMITTED_AXIOMS,
            "unpermitted_axiom_hard_error": hard_err,
            "num_threads": 2,
            "nat_extension": true,
            "string_extension": true,
        });
        fs::write(&cfg_path, serde_json::to_vec(&cfg).unwrap()).unwrap();
        cfg_path
    };

    // 1. `nanoda_bin` rejects weakened config
    // (`unpermitted_axiom_hard_error: false`).
    let weak_cfg = write_nanoda_cfg("weak_cfg", &staged_valid, false);
    let out = Command::new(&harness.nanoda_bin).arg(&weak_cfg).output().unwrap();
    assert!(!out.status.success(), "nanoda_bin stub must reject hard_error=false");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("unpermitted_axiom_hard_error"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // 2. `con-ron` rejects wrong flag where `--verified` is required.
    let out = Command::new(&harness.con_ron_bin)
        .args(["--unverified", "--jobs=2", staged_valid.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!out.status.success(), "con-ron stub must reject --unverified");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("must be --verified"), "{stderr}");

    // 3. Both stubs reject tampered `Expected.claim`, custom axioms,
    // forbidden markers, and malformed JSON.
    let tampered_dir = scratch.join("tampered");
    fs::create_dir_all(&tampered_dir).unwrap();
    let tampered_ndjson = tampered_dir.join("proof_full.ndjson");
    fs::write(&tampered_ndjson, build_proof_ndjson(true, None)).unwrap();

    let axiom_dir = scratch.join("custom_axiom");
    fs::create_dir_all(&axiom_dir).unwrap();
    let axiom_ndjson = axiom_dir.join("proof_full.ndjson");
    fs::write(&axiom_ndjson, build_proof_ndjson(false, Some("cheat"))).unwrap();

    let marker_dir = scratch.join("forbidden_marker");
    fs::create_dir_all(&marker_dir).unwrap();
    let marker_ndjson = marker_dir.join("proof_full.ndjson");
    let mut with_marker = build_proof_ndjson(false, None);
    with_marker.push_str(r#"{"in":99,"str":{"pre":0,"str":"ANNEAL_FORBIDDEN_MARKER"}}"#);
    with_marker.push('\n');
    fs::write(&marker_ndjson, with_marker).unwrap();

    let malformed_dir = scratch.join("malformed");
    fs::create_dir_all(&malformed_dir).unwrap();
    let malformed_ndjson = malformed_dir.join("proof_full.ndjson");
    fs::write(&malformed_ndjson, format!("{SYNTHETIC_META}\n{{not-json\n")).unwrap();

    for (label, bad_ndjson, expected_substr) in [
        ("tampered-claim", &tampered_ndjson, "tampered Expected.claim"),
        ("custom-axiom", &axiom_ndjson, "unpermitted axiom Proof.cheat"),
        ("forbidden-marker", &marker_ndjson, "ANNEAL_FORBIDDEN_MARKER"),
        ("malformed-json", &malformed_ndjson, "invalid JSON"),
    ] {
        let cfg = write_nanoda_cfg(label, bad_ndjson, true);
        let nanoda_out = Command::new(&harness.nanoda_bin).arg(&cfg).output().unwrap();
        assert!(
            !nanoda_out.status.success(),
            "nanoda_bin stub must reject {label}"
        );
        let nanoda_err = String::from_utf8_lossy(&nanoda_out.stderr);
        assert!(
            nanoda_err.contains(expected_substr),
            "nanoda_bin {label}: expected `{expected_substr}` in `{nanoda_err}`"
        );

        let con_ron_out = Command::new(&harness.con_ron_bin)
            .args(["--verified", "--jobs=2", bad_ndjson.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(
            !con_ron_out.status.success(),
            "con-ron stub must reject {label}"
        );
        let con_ron_err = String::from_utf8_lossy(&con_ron_out.stderr);
        assert!(
            con_ron_err.contains(expected_substr),
            "con-ron {label}: expected `{expected_substr}` in `{con_ron_err}`"
        );
    }

    // 4. Fault-injection env vars work on direct stub invocations.
    let valid_cfg = write_nanoda_cfg("valid_fault_inject", &staged_valid, true);
    let out = Command::new(&harness.nanoda_bin)
        .arg(&valid_cfg)
        .env("ANNEAL_STUB_NANODA_EXIT", "1")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));

    let out = Command::new(&harness.con_ron_bin)
        .args(["--verified", "--jobs=2", staged_valid.to_str().unwrap()])
        .env("ANNEAL_STUB_CON_RON_EXIT", "1")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
}
