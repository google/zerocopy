// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-differential-tests`: exact Profile v1
//! manifest contract verification and live multi-leg Miri / Lean `StepCore` /
//! kernel `WP` / AST-mutant differential runs.

use std::path::PathBuf;

use anneal_differential_tests::{
    RunOptions,
    corpus::load_manifest,
    default_manifest_path, run_differential_suite,
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome, Verdict},
};

#[test]
fn profile_v1_manifest_loads_without_waivers_or_escapes() {
    let manifest = default_manifest_path().expect("resolve default profile_v1 manifest");
    let loaded = load_manifest(&manifest).expect("load profile_v1 manifest");
    assert_eq!(loaded.mir_dialect, "profile_v1");
    assert_eq!(loaded.cases.len(), 39);
    assert_eq!(loaded.cases.iter().filter(|c| c.expected == Expectation::Pass).count(), 29);
    assert_eq!(loaded.cases.iter().filter(|c| c.expected == Expectation::Ub).count(), 8);
    assert_eq!(
        loaded.cases.iter().filter(|c| c.expected == Expectation::UnsupportedControl).count(),
        2
    );
}

fn isolated_capture_bin() -> (tempfile::TempDir, PathBuf) {
    let src = std::path::Path::new(env!("CARGO_BIN_EXE_anneal-diff-capture-test-bin"));
    let dir = tempfile::Builder::new()
        .prefix("anneal-diff-capture-iso-")
        .tempdir()
        .expect("create single-link capture tempdir");
    let canon_dir = std::fs::canonicalize(dir.path()).expect("canonicalize capture tempdir");
    let dest = canon_dir.join("anneal-diff-capture-test-bin");
    std::fs::copy(src, &dest).expect("copy capture test binary to single-link path");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        std::fs::set_permissions(&dest, std::fs::Permissions::from_mode(0o755))
            .expect("chmod isolated capture binary");
    }
    (dir, dest)
}

#[test]
fn profile_v1_differential_oracle_and_mutants_pass_live() {
    let manifest = default_manifest_path().expect("resolve default profile_v1 manifest");
    let (_cap_dir, capture_bin) = isolated_capture_bin();
    let report = run_differential_suite(&RunOptions {
        manifest_path: manifest.clone(),
        capture_bin: Some(capture_bin),
        mir_eval_bin: None,
        self_check_oracle: true,
        cache_root: None,
    })
    .expect("execute Stage-1 differential oracle suite");

    assert!(report.is_passing(), "differential oracle failed:\n{report:#?}");
    assert_eq!(report.capture_bin_source, "explicit");
    assert_eq!(report.capture_bin_sha256.len(), 64);
    assert!(report.capture_bin_sha256.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
    assert!(!report.prebuilt_overlay.is_empty());

    assert_eq!(report.metrics.compared_count, 39);
    assert_eq!(report.metrics.pass_agreed_count, 29);
    assert_eq!(report.metrics.ub_agreed_count, 8);
    assert_eq!(report.metrics.conservative_unsupported_count, 2);
    assert_eq!(report.metrics.kernel_checked_pass_count, 10);
    assert_eq!(report.metrics.kernel_checked_ub_count, 5);
    assert_eq!(report.metrics.unsound_missed_fault_count, 0);
    assert_eq!(report.metrics.value_mismatch_count, 0);
    assert_eq!(report.metrics.unexpected_conservative_count, 0);
    assert_eq!(report.metrics.leg_divergence_count, 0);
    assert_eq!(report.red_flags_passed, 7);

    let enum_seven = report
        .cases
        .iter()
        .find(|c| c.id == "enum_signed_seven")
        .expect("missing enum_signed_seven");
    assert_eq!(
        enum_seven.verdict,
        Verdict::AgreeValue { value: MirValue::Int { int_kind: IntKind::I32, bits: 70 } }
    );

    let enum_solo = report
        .cases
        .iter()
        .find(|c| c.id == "enum_repr_u8_singleton")
        .expect("missing enum_repr_u8_singleton");
    assert_eq!(
        enum_solo.verdict,
        Verdict::AgreeValue { value: MirValue::Int { int_kind: IntKind::U8, bits: 42 } }
    );

    let move_reinit = report
        .cases
        .iter()
        .find(|c| c.id == "cf_move_then_reinit")
        .expect("missing cf_move_then_reinit");
    assert_eq!(
        move_reinit.verdict,
        Verdict::AgreeValue { value: MirValue::Int { int_kind: IntKind::I16, bits: 5 } }
    );
    assert!(report.red_flag_error.is_none(), "expected captured Use(Move)+reinit check to pass");

    let pass_abort_benign = report
        .cases
        .iter()
        .find(|c| c.id == "pass_abort_control_benign")
        .expect("missing pass_abort_control_benign");
    assert_eq!(
        pass_abort_benign.verdict,
        Verdict::AgreeValue { value: MirValue::Int { int_kind: IntKind::U32, bits: 2 } }
    );

    let unsup_abort = report
        .cases
        .iter()
        .find(|c| c.id == "unsup_diverging_abort_call")
        .expect("missing unsup_diverging_abort_call");
    assert!(matches!(unsup_abort.miri, ObservedOutcome::AbnormalAbort { .. }));
    assert!(matches!(unsup_abort.lean, ObservedOutcome::Unsupported { .. }));
    assert!(matches!(unsup_abort.verdict, Verdict::SoundConservativeAbstraction { .. }));

    let unsup_hint = report
        .cases
        .iter()
        .find(|c| c.id == "unsup_hint_unreachable_call")
        .expect("missing unsup_hint_unreachable_call");
    assert!(matches!(unsup_hint.miri, ObservedOutcome::UndefinedBehavior { .. }));
    assert!(matches!(unsup_hint.lean, ObservedOutcome::Unsupported { .. }));
    assert!(matches!(unsup_hint.verdict, Verdict::SoundConservativeAbstraction { .. }));

    let mutants = report.mutant_check.expect("mutant check requested");
    assert_eq!(mutants.total_mutants, 5);
    assert_eq!(mutants.killed_mutants, 5);
    assert_eq!(mutants.synthetic_lean_probes.len(), 1);
    assert!(mutants.synthetic_lean_probes[0].passed);
}

#[test]
fn semantic_regressions_preserve_structured_verdicts_and_json() {
    // Verify that semantic regressions on single-block WP-eligible functions
    // still produce structured `DifferentialReport` verdicts and valid JSON
    // rather than aborting `Probe.lean` elaboration on failed `rfl` theorems.
    let manifest = default_manifest_path().expect("resolve default profile_v1 manifest");
    let reg_dir = tempfile::tempdir().expect("create regression manifest dir");
    let src_dir = reg_dir.path().join("src");
    std::fs::create_dir_all(&src_dir).expect("create regression src dir");
    let orig_arith = manifest.parent().expect("manifest parent").join("src/arith_pass.rs");
    std::fs::copy(&orig_arith, src_dir.join("arith_pass.rs")).expect("copy arith_pass.rs");
    let reg_manifest = reg_dir.path().join("manifest.toml");
    std::fs::write(
        &reg_manifest,
        r#"schema_version = 1
mir_dialect = "profile_v1"

[[case]]
id = "reg_ok"
source = "src/arith_pass.rs"
function = "u32_wrapping_add"
category = "arith"
expected = "pass"
args = [{ kind = "u32", value = "1" }, { kind = "u32", value = "3" }]
expected_return = { kind = "u32", value = "4" }
fuel = 16

[[case]]
id = "reg_val_mismatch"
source = "src/arith_pass.rs"
function = "u32_wrapping_add"
category = "arith"
expected = "pass"
args = [{ kind = "u32", value = "1" }, { kind = "u32", value = "3" }]
expected_return = { kind = "u32", value = "999" }
fuel = 16

[[case]]
id = "reg_ub_missed"
source = "src/arith_pass.rs"
function = "u32_wrapping_add"
category = "ub"
expected = "ub"
miri_ub_contains = "overflow"
args = [{ kind = "u32", value = "1" }, { kind = "u32", value = "3" }]
fuel = 16
"#,
    )
    .expect("write regression manifest");

    let (_cap_dir, capture_bin) = isolated_capture_bin();
    let reg_report = run_differential_suite(&RunOptions {
        manifest_path: reg_manifest,
        capture_bin: Some(capture_bin),
        mir_eval_bin: None,
        self_check_oracle: false,
        cache_root: None,
    })
    .expect("regression manifest must return structured report rather than aborting");

    assert!(!reg_report.is_passing());
    assert_eq!(reg_report.metrics.compared_count, 3);
    assert_eq!(reg_report.metrics.kernel_checked_pass_count, 1);
    assert_eq!(reg_report.metrics.value_mismatch_count, 1);
    assert_eq!(reg_report.metrics.leg_divergence_count, 1);
    let reg_json: serde_json::Value = serde_json::from_str(
        &serde_json::to_string(&reg_report).expect("serialize regression report"),
    )
    .expect("parse regression JSON");
    assert_eq!(reg_json["schema"], "anneal-differential-run/v1");
}

#[path = "differential_oracle/miri_auth_and_stage2.rs"]
mod miri_auth_and_stage2;
#[path = "differential_oracle/stage2_auth_probe.rs"]
mod stage2_auth_probe;
#[path = "differential_oracle/stage2_shrinker.rs"]
mod stage2_shrinker;

#[test]
fn miri_harness_keeps_auth_token_secret_from_cfg_miri_fixtures() {
    miri_auth_and_stage2::miri_harness_keeps_auth_token_secret_from_cfg_miri_fixtures();
}

#[test]
fn stage2_fuzz_campaign_admitted_subset_and_ub_probes_pass_live() {
    miri_auth_and_stage2::stage2_fuzz_campaign_admitted_subset_and_ub_probes_pass_live();
}

#[test]
fn stage2_shrinker_live_broken_oracle_reaches_1_minimal() {
    stage2_shrinker::stage2_shrinker_live_broken_oracle_reaches_1_minimal();
}

#[test]
fn stage2_miri_fuzz_keeps_auth_token_secret_from_cfg_miri_fixtures() {
    stage2_auth_probe::stage2_miri_fuzz_keeps_auth_token_secret_from_cfg_miri_fixtures();
}
