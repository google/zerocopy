// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit tests for fd-pinned capture resolution and report serialization.

#[cfg(target_os = "linux")]
use anneal_testkit::toolchain::{default_lean_path, default_rust_sysroot};

use super::*;
use crate::verdict::{IntKind, MirValue};

#[cfg(target_os = "linux")]
pub(super) fn resolve_toolchain_keeps_fd_pinned_anneal_capture_without_pathname_restage() {
    use std::os::unix::fs::PermissionsExt as _;

    let lean_bin = default_lean_path().expect("resolve pinned lean");
    let sysroot = default_rust_sysroot().expect("resolve rust sysroot");
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let fake_store = root.join("nix-store");
    fs::create_dir_all(&fake_store).unwrap();

    let stage_tmp = tempfile::Builder::new().prefix("fd-cap-").tempdir_in(&root).unwrap();
    let stage_disk = fs::canonicalize(stage_tmp.path()).unwrap();
    let rel_bin = Path::new(".anneal-isolated-bins/anneal-rustc-capture-0123456789abcdef");
    let (_, pre_staging) = crate::rustc_runner::ImmutableStagingDir::build_and_pin(
        stage_tmp,
        "fd-pinned capture",
        |_, pinned_root| {
            let iso_dir = pinned_root.join(".anneal-isolated-bins");
            fs::create_dir_all(&iso_dir).unwrap();
            let bin = pinned_root.join(rel_bin);
            fs::write(&bin, b"genuine-fd-pinned-capture").unwrap();
            fs::set_permissions(&bin, fs::Permissions::from_mode(0o555)).unwrap();
            Ok(())
        },
    )
    .unwrap();
    let pinned_cap = pre_staging.pin_path(rel_bin);
    assert!(pinned_cap.starts_with("/proc/self/fd/"), "{}", pinned_cap.display());
    let expected_sha = sha256_file_hex(&pinned_cap).unwrap();

    // Move the backing directory aside so unpinned `/tmp` resolution points
    // at a stale/deleted path; pre_staging must remain authoritative.
    let moved_disk = root.join("moved-fd-cap");
    fs::rename(&stage_disk, &moved_disk).unwrap();

    let prepared = resolve_toolchain_for_suite_with_store(None, &fake_store, |key| match key {
        "ANNEAL_CAPTURE" => Some(pinned_cap.as_os_str().to_os_string()),
        "ANNEAL_LEAN" => Some(lean_bin.as_os_str().to_os_string()),
        "ANNEAL_SYSROOT" => Some(sysroot.as_os_str().to_os_string()),
        _ => None,
    })
    .expect("fd-pinned ANNEAL_CAPTURE must resolve cleanly via pre_staged");
    assert_eq!(prepared.capture_bin_source, "env_anneal_capture");
    assert_eq!(prepared.capture_bin_sha256, expected_sha);
    let resolved_cap = prepared.tools.capture.as_deref().unwrap();
    assert!(resolved_cap.starts_with("/proc/self/fd/"), "{}", resolved_cap.display());
    assert_eq!(fs::read(resolved_cap).unwrap(), b"genuine-fd-pinned-capture");

    drop(prepared);
    drop(pre_staging);
    crate::rustc_runner::restore_dir_write_perms_top_down(&moved_disk);
    fs::remove_dir_all(&moved_disk).unwrap();
}

pub(super) fn differential_report_has_no_duplicate_kind_keys_and_round_trips() {
    let u32_val = MirValue::Int { int_kind: IntKind::U32, bits: 4 };
    let report = DifferentialReport {
        schema: "anneal-differential-run/v1".to_owned(),
        alpha_notice: ALPHA_NOTICE.to_owned(),
        mir_dialect: "profile_v1".to_owned(),
        manifest_path: DEFAULT_CORPUS_MANIFEST_REL.to_owned(),
        capture_bin_source: "explicit".to_owned(),
        capture_bin_sha256: "a".repeat(64),
        prebuilt_overlay: "none".to_owned(),
        legs: vec![
            "miri".to_owned(),
            "lean_step_core_captured".to_owned(),
            "lean_wp_kernel_single_block".to_owned(),
        ],
        metrics: SuiteMetrics {
            compared_count: 1,
            pass_agreed_count: 1,
            ub_agreed_count: 0,
            conservative_unsupported_count: 0,
            kernel_checked_pass_count: 1,
            kernel_checked_ub_count: 0,
            unsound_missed_fault_count: 0,
            value_mismatch_count: 0,
            unexpected_conservative_count: 0,
            leg_divergence_count: 0,
        },
        red_flags_passed: 0,
        red_flag_error: Some("partial synthetic".to_owned()),
        cases: vec![CaseReport {
            id: "arith_u32_wrapping_add".to_owned(),
            source: "src/arith_pass.rs".to_owned(),
            function: "u32_wrapping_add".to_owned(),
            category: "arith".to_owned(),
            expected: Expectation::Pass,
            allow_conservative_unsupported: false,
            kernel_checked: true,
            miri: ObservedOutcome::Returned { value: u32_val.clone() },
            lean: ObservedOutcome::Returned { value: u32_val.clone() },
            mir_eval: Some(ObservedOutcome::Returned { value: u32_val.clone() }),
            verdict: Verdict::AgreeValue { value: u32_val },
        }],
        mutant_check: None,
    };

    let serialized = serde_json::to_string_pretty(&report).expect("serialize DifferentialReport");
    assert!(serialized.contains("\"value\": {"), "{serialized}");
    let round_trip: DifferentialReport =
        serde_json::from_str(&serialized).expect("round-trip DifferentialReport JSON");
    assert_eq!(round_trip, report);
}
