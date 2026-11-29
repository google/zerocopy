// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Scalar default dual-kernel, unfolded claim, and paranoid-quorum checks.

use super::*;

pub(super) fn run_scalar_default_dual_kernels_and_paranoid_quorum() {
    let Some(lean) =
        require_or_skip_v435_lean("scalar_ndjson_comparator_default_dual_kernels_and_paranoid_quorum")
    else {
        return;
    };
    let tmp = TempDir::new().unwrap();
    let req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, SCALAR_PROOF, false);

    // 1. Default run: 5a + 5b + 5c (`nanoda_bin` + `con-ron`), zero
    // `TrustedBoundary.lean` execution.
    let mut checker = new_v435_checker(&lean);
    let t0 = Instant::now();
    let report = checker.run_target(&req).expect("scalar NDJSON comparator must pass");
    let elapsed_ms = t0.elapsed().as_millis();
    eprintln!(
        "[real measurement] scalar full compile+audit: {elapsed_ms} ms | 5a+5b+5c breakdown: {}",
        report["timingMs"]
    );

    assert_eq!(report["auditMode"], json!("ndjson_comparator"));
    #[cfg(target_os = "linux")]
    assert_eq!(
        checker.active_sandbox(),
        Some(ActiveSandbox::LinuxBwrap),
        "must execute v4.35.0 NDJSON comparator under Tier-1 bwrap + seccomp"
    );
    assert_eq!(report["replay"], json!(true));
    assert_eq!(report["exactType"], json!(true));
    assert_eq!(report["pinnedPrimitivesCount"], json!(PINNED_INIT_PRIMITIVES.len()));
    assert_eq!(report["kernelsPassed"], json!(["nanoda_bin", "con-ron"]));
    assert_eq!(report["paranoidQuorum"], json!(false));
    assert!(report.get("kernelsSkipped").is_none());
    assert_eq!(report["sorryDeclarations"], json!([]));

    // `cargo anneal verify` accepts the audit metadata rather than failing
    // with `tool_failed`: the report carries the admitted import graph its
    // bundled-model trust-tier check requires. The scalar proof reaches the
    // `candidate:mir_ast` and `candidate:mir_semantics` model modules.
    assert_eq!(
        cargo_anneal::check_bundled_model_audit(&report),
        Ok(vec!["mir_ast", "mir_semantics"])
    );
    // Closures list only reached declarations: the imported but unreached
    // `Trusted.MirSemantics.CanaryFixtures` model module is in the graph but
    // in no closure, so `moduleIdentities` does not bind it either.
    const UNREACHED_MODEL: &str = "Trusted.MirSemantics.CanaryFixtures";
    assert!(report["graph"].get(UNREACHED_MODEL).is_some());
    for key in ["subjectClosure", "modelClosure", "specificationClosure"] {
        for entry in report[key].as_array().expect("closure array") {
            assert_ne!(entry["module"], json!(UNREACHED_MODEL), "{key}: {entry}");
        }
    }
    assert!(report["moduleIdentities"].get(UNREACHED_MODEL).is_none());
    for key in [
        "expectedToolchain",
        "observedVersion",
        "leanBinarySha256",
        "foundationModules",
        "sysrootModulesSha256",
        "admittedSysrootModuleCount",
    ] {
        assert!(report["unpinnedLean"].get(key).is_some(), "missing unpinnedLean.{key}");
    }

    // Verify export, primitive, and comparator binary SHA-256 digests are
    // 64-char hex strings.
    for key in [
        "expectedConeSha256",
        "proofNdjsonSha256",
        "initPrimitivesSha256",
        "sysrootPinsSha256",
        "leanexportSha256",
        "nanodaBinSha256",
        "conRonSha256",
    ] {
        let hex = report[key].as_str().expect("missing digest");
        assert!(cargo_anneal::is_sha256_hex(hex), "invalid digest for {key}: {hex}");
    }

    // Every sysroot-named constant either export uses is content-pinned to
    // the clean sysroot re-export (`5-pin`).
    assert!(
        report["sysrootPinnedDeclarations"].as_u64().is_some_and(|n| n > 0),
        "{}",
        report["sysrootPinnedDeclarations"]
    );

    // 2. Unfolded canonical theorem type
    // (`UnitTheorem ⟨Captured.program, Spec.specs⟩`, without importing
    // `Expected`, matching `spin/Proof.lean`).
    let unfolded_proof = SCALAR_PROOF.replace(
        "theorem verify : Expected.claim := by",
        "theorem verify : UnitTheorem ⟨Captured.program, Spec.specs⟩ := by",
    );
    let tmp_unfolded = TempDir::new().unwrap();
    let req_unfolded =
        build_scalar_target_request(tmp_unfolded.path(), SCALAR_SPEC, &unfolded_proof, false);
    let rep_unfolded = checker
        .run_target(&req_unfolded)
        .expect("unfolded canonical theorem type must pass");
    assert_eq!(rep_unfolded["auditMode"], json!("ndjson_comparator"));
    assert_eq!(rep_unfolded["kernelsPassed"], json!(["nanoda_bin", "con-ron"]));

    // 3. Optional `--paranoid-quorum` runs all four independent non-Replay
    // bundled Lean v4.35.0 NDJSON kernels (`nanoda_bin`, `con-ron`,
    // `con-leche`, `lean4lean`) directly inside `ExecSeal`.
    checker.set_paranoid_quorum(true);
    let t_paranoid = Instant::now();
    let rep_paranoid = checker
        .run_target(&req)
        .expect("scalar --paranoid-quorum must pass");
    eprintln!(
        "[real measurement] scalar --paranoid-quorum (4 kernels) full: {} ms | breakdown: {}",
        t_paranoid.elapsed().as_millis(),
        rep_paranoid["timingMs"]
    );
    for key in ["conLecheSha256", "lean4leanSha256"] {
        let hex = rep_paranoid[key].as_str().expect("missing quorum kernel digest");
        assert!(cargo_anneal::is_sha256_hex(hex), "invalid digest for {key}: {hex}");
    }
    assert_eq!(rep_paranoid["paranoidQuorum"], json!(true));
    assert_eq!(
        rep_paranoid["kernelsPassed"],
        json!(["nanoda_bin", "con-ron", "con-leche", "lean4lean"])
    );
    assert!(rep_paranoid.get("kernelsSkipped").is_none());
}
