// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Exported-name depth and length limits at the NDJSON target-audit
//! boundary.

use super::*;

/// Exercises `MAX_NAME_DEPTH` (512 components) and `MAX_NAME_BYTES` (16 KiB)
/// through the `cargo_anneal::Checker::run_target` NDJSON target-audit
/// boundary, confirming that exports at either limit succeed while exports
/// exceeding either limit fail closed with policy exit code `1` and the target
/// diagnostic before any external kernel runs.
#[cfg(unix)]
#[test]
fn ndjson_comparator_rejects_over_depth_and_over_length_names_at_audit_boundary() {
    use anneal_testkit::SyntheticNdjsonSysroot;
    use cargo_anneal::ndjson_comparator::{
        MAX_NAME_BYTES, MAX_NAME_DEPTH, PINNED_INIT_PRIMITIVES, PINNED_SYSTEM_PLATFORM_DECLS,
        STANDARD_PERMITTED_AXIOMS,
    };

    let tmp = tempfile::tempdir().unwrap();
    let harness = SyntheticNdjsonSysroot::new(
        tmp.path(),
        &PINNED_INIT_PRIMITIVES,
        &STANDARD_PERMITTED_AXIOMS,
        &PINNED_SYSTEM_PLATFORM_DECLS,
    )
    .unwrap();

    let target_dir = tmp.path().join("target");
    fs::create_dir_all(target_dir.join("Trusted")).unwrap();
    let mut modules = Vec::new();
    for (rel, role) in [
        ("Trusted/MirSemantics.lean", cargo_anneal::TargetRole::Model),
        ("Captured.lean", cargo_anneal::TargetRole::Capture),
        ("Spec.lean", cargo_anneal::TargetRole::Specification),
        ("Expected.lean", cargo_anneal::TargetRole::Expected),
        ("Proof.lean", cargo_anneal::TargetRole::Proof),
    ] {
        let p = target_dir.join(rel);
        fs::write(&p, b"prelude\n").unwrap();
        modules.push(cargo_anneal::TargetModule {
            module: rel.trim_end_matches(".lean").replace('/', "."),
            source: p,
            expected_sha256: sha256_bytes(b"prelude\n"),
            role,
        });
    }
    let z = "0".repeat(64);
    let request = cargo_anneal::TargetAuditRequest {
        modules,
        theorem_module: "Proof".into(),
        theorem_name: "Proof.verify".into(),
        expected_module: "Expected".into(),
        expected_declaration: "Expected.claim".into(),
        canonical_root: "Trusted.MirSemantics.UnitTheorem".into(),
        subject_declaration: "Captured.program".into(),
        specification_declaration: "Spec.specs".into(),
        allow_sorry_in_proof: false,
        bindings: cargo_anneal::TargetBindings {
            request_sha256: z.clone(),
            capture_sha256: z.clone(),
            model_manifest_sha256: z.clone(),
            specification_manifest_sha256: z,
        },
    };

    let run_case = |depth: usize, seg: &str| {
        harness.set_name_chain(depth, seg).unwrap();
        let mut checker = cargo_anneal::Checker::new(&repo_root(), Some(harness.lean_bin())).unwrap();
        checker.set_allow_unpinned_lean(true);
        checker.set_sandbox_mode(cargo_anneal::SandboxMode::Unsandboxed);
        checker.run_target(&request)
    };

    assert_eq!(run_case(MAX_NAME_DEPTH, "a").unwrap()["auditMode"], json!("ndjson_comparator"));
    assert_eq!(run_case(1, &"c".repeat(MAX_NAME_BYTES)).unwrap()["auditMode"], json!("ndjson_comparator"));

    let seg64 = "b".repeat(64);
    let over_len_depth = (MAX_NAME_BYTES + 1) / (seg64.len() + 1) + 1;
    let depth_msg = format!("name exceeds maximum depth ({MAX_NAME_DEPTH} components)");
    let len_msg = format!("name exceeds maximum length ({MAX_NAME_BYTES} bytes)");
    for (label, depth, seg, expected_diag) in [
        ("over-depth", MAX_NAME_DEPTH + 1, "a".to_owned(), depth_msg.as_str()),
        ("over-length-single", 1, "c".repeat(MAX_NAME_BYTES + 1), len_msg.as_str()),
        ("over-length-chained", over_len_depth, seg64, len_msg.as_str()),
    ] {
        let err = run_case(depth, &seg).unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "proof_full", "{label}: {err}");
        assert!(err.message.contains(expected_diag), "{label}: {err}");
        assert!(!harness.kernels_ran(), "{label}: kernels ran despite rejected name");
    }
}

#[cfg(unix)]
fn build_name_limit_fixture(
    base_dir: &Path,
) -> (anneal_testkit::SyntheticNdjsonSysroot, cargo_anneal::TargetAuditRequest) {
    use anneal_testkit::SyntheticNdjsonSysroot;
    use cargo_anneal::ndjson_comparator::{
        PINNED_INIT_PRIMITIVES, PINNED_SYSTEM_PLATFORM_DECLS, STANDARD_PERMITTED_AXIOMS,
    };

    let harness = SyntheticNdjsonSysroot::new(
        base_dir,
        &PINNED_INIT_PRIMITIVES,
        &STANDARD_PERMITTED_AXIOMS,
        &PINNED_SYSTEM_PLATFORM_DECLS,
    )
    .unwrap();
    let target_dir = base_dir.join("target");
    fs::create_dir_all(target_dir.join("Trusted")).unwrap();
    let mut modules = Vec::new();
    for (rel, role) in [
        ("Trusted/MirSemantics.lean", cargo_anneal::TargetRole::Model),
        ("Captured.lean", cargo_anneal::TargetRole::Capture),
        ("Spec.lean", cargo_anneal::TargetRole::Specification),
        ("Expected.lean", cargo_anneal::TargetRole::Expected),
        ("Proof.lean", cargo_anneal::TargetRole::Proof),
    ] {
        let p = target_dir.join(rel);
        fs::write(&p, b"prelude\n").unwrap();
        modules.push(cargo_anneal::TargetModule {
            module: rel.trim_end_matches(".lean").replace('/', "."),
            source: p,
            expected_sha256: sha256_bytes(b"prelude\n"),
            role,
        });
    }
    let z = "0".repeat(64);
    let request = cargo_anneal::TargetAuditRequest {
        modules,
        theorem_module: "Proof".into(),
        theorem_name: "Proof.verify".into(),
        expected_module: "Expected".into(),
        expected_declaration: "Expected.claim".into(),
        canonical_root: "Trusted.MirSemantics.UnitTheorem".into(),
        subject_declaration: "Captured.program".into(),
        specification_declaration: "Spec.specs".into(),
        allow_sorry_in_proof: false,
        bindings: cargo_anneal::TargetBindings {
            request_sha256: z.clone(),
            capture_sha256: z.clone(),
            model_manifest_sha256: z.clone(),
            specification_manifest_sha256: z,
        },
    };
    (harness, request)
}

#[cfg(unix)]
fn assert_name_limit_rejection(
    err: &cargo_anneal::Failure,
    harness: &anneal_testkit::SyntheticNdjsonSysroot,
    label: &str,
    expected_diag: &str,
    forbidden_diag: &str,
) {
    assert_eq!(err.code, 1, "{label}: {err}");
    assert_eq!(err.phase, "proof_full", "{label}: {err}");
    let suffix = err
        .message
        .strip_prefix("proof_full:")
        .unwrap_or_else(|| panic!("{label}: missing `proof_full:` prefix in {err}"));
    let (line_no, cause) = suffix
        .split_once(": ")
        .unwrap_or_else(|| panic!("{label}: missing `<line>: <cause>` separator in {err}"));
    assert!(
        !line_no.is_empty() && line_no.bytes().all(|b| b.is_ascii_digit()),
        "{label}: invalid line number {line_no:?} in {err}"
    );
    assert_eq!(cause, expected_diag, "{label}: {err}");
    assert!(
        !err.message.contains(forbidden_diag),
        "{label}: unexpected diagnostic {forbidden_diag:?} in {err}"
    );
    assert!(!harness.kernels_ran(), "{label}: kernels ran despite rejected name");
}

// Hardens separator accounting (`+ 1`), empty-segment handling, exact boundary
// passes (`MAX_NAME_DEPTH` / `MAX_NAME_BYTES`), and combined depth+length
// overflow precedence through `Checker::run_target`.
#[cfg(unix)]
#[test]
fn ndjson_comparator_name_limit_boundaries_and_precedence() {
    use cargo_anneal::ndjson_comparator::{MAX_NAME_BYTES, MAX_NAME_DEPTH};

    let tmp = tempfile::tempdir().unwrap();
    let (harness, request) = build_name_limit_fixture(tmp.path());
    let run_case = |depth: usize, seg: &str| {
        harness.set_name_chain(depth, seg).unwrap();
        let mut checker =
            cargo_anneal::Checker::new(&repo_root(), Some(harness.lean_bin())).unwrap();
        checker.set_allow_unpinned_lean(true);
        checker.set_sandbox_mode(cargo_anneal::SandboxMode::Unsandboxed);
        checker.run_target(&request)
    };

    for (label, depth, seg) in [
        ("empty-chain-zero", 0, String::new()),
        ("empty-seg-at-max-depth", MAX_NAME_DEPTH, String::new()),
        ("two-seg-just-under-len", 2, "a".repeat(8191)),
        ("five-seg-exact-max-len", 5, "a".repeat(3276)),
        ("max-depth-31b-seg", MAX_NAME_DEPTH, "x".repeat(31)),
    ] {
        assert_eq!(
            run_case(depth, &seg).unwrap()["auditMode"],
            json!("ndjson_comparator"),
            "{label}"
        );
    }

    let depth_msg = format!("name exceeds maximum depth ({MAX_NAME_DEPTH} components)");
    let len_msg = format!("name exceeds maximum length ({MAX_NAME_BYTES} bytes)");
    for (label, depth, seg, expected_diag, forbidden_diag) in [
        ("dot-push-over-len", 2, "a".repeat(8192), len_msg.as_str(), depth_msg.as_str()),
        (
            "empty-seg-over-depth",
            MAX_NAME_DEPTH + 1,
            String::new(),
            depth_msg.as_str(),
            len_msg.as_str(),
        ),
        (
            "depth-wins-over-length",
            MAX_NAME_DEPTH + 1,
            "x".repeat(31),
            depth_msg.as_str(),
            len_msg.as_str(),
        ),
        (
            "max-depth-32b-over-len",
            MAX_NAME_DEPTH,
            "x".repeat(32),
            len_msg.as_str(),
            depth_msg.as_str(),
        ),
    ] {
        let err = run_case(depth, &seg).unwrap_err();
        assert_name_limit_rejection(&err, &harness, label, expected_diag, forbidden_diag);
    }
}

// Retains a single `Checker` across cold and warm `proof_full` name-limit
// rejections followed by valid target audits, ensuring failed NDJSON parses do
// not corrupt staging or cached state on subsequent runs.
#[cfg(unix)]
#[test]
fn ndjson_comparator_reused_checker_recovers_after_name_limit_rejection() {
    use cargo_anneal::ndjson_comparator::{MAX_NAME_BYTES, MAX_NAME_DEPTH};

    let tmp = tempfile::tempdir().unwrap();
    let (harness, request) = build_name_limit_fixture(tmp.path());
    let mut checker = cargo_anneal::Checker::new(&repo_root(), Some(harness.lean_bin())).unwrap();
    checker.set_allow_unpinned_lean(true);
    checker.set_sandbox_mode(cargo_anneal::SandboxMode::Unsandboxed);

    let depth_msg = format!("name exceeds maximum depth ({MAX_NAME_DEPTH} components)");
    let len_msg = format!("name exceeds maximum length ({MAX_NAME_BYTES} bytes)");

    for (label, depth, seg, expected_diag, forbidden_diag) in [
        (
            "cold-over-depth",
            MAX_NAME_DEPTH + 1,
            "a".to_owned(),
            depth_msg.as_str(),
            len_msg.as_str(),
        ),
        ("warm-over-length", 2, "a".repeat(8192), len_msg.as_str(), depth_msg.as_str()),
        (
            "warm-depth-wins-over-length",
            MAX_NAME_DEPTH + 1,
            "x".repeat(31),
            depth_msg.as_str(),
            len_msg.as_str(),
        ),
    ] {
        harness.set_name_chain(depth, &seg).unwrap();
        let err = checker.run_target(&request).unwrap_err();
        assert_name_limit_rejection(&err, &harness, label, expected_diag, forbidden_diag);

        harness.set_name_chain(1, "ok").unwrap();
        assert_eq!(
            checker.run_target(&request).unwrap()["auditMode"],
            json!("ndjson_comparator"),
            "{label}: recovery on reused Checker"
        );
    }
}
