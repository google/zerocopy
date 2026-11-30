// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri auth-token isolation fixture and Stage-2 differential fuzz campaign
//! integration tests.

use std::path::PathBuf;

use anneal_differential_tests::{
    corpus::LitmusCase,
    default_manifest_path, find_anneal_root,
    fuzz::{FuzzOptions, run_fuzz_campaign},
    r#gen::GenCategory,
    miri_runner::MiriSession,
    resolve_cache_root, resolve_toolchain_for_suite,
    shrink::ShrinkConfig,
    verdict::{
        DisclosedGapKind, Expectation, IntKind, MirValue, ObservedOutcome, OracleAgreementClass,
        RustcCheckStatus,
    },
};

use super::isolated_capture_bin;

pub(super) fn find_32_hex_token(text: &str) -> Option<String> {
    for win in text.as_bytes().windows(32) {
        if win.iter().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            && let Ok(s) = core::str::from_utf8(win)
        {
            return Some(s.to_owned());
        }
    }
    None
}

pub(super) fn miri_harness_keeps_auth_token_secret_from_cfg_miri_fixtures() {
    let manifest = default_manifest_path().expect("resolve default profile_v1 manifest");
    let anneal_root = find_anneal_root(&manifest).expect("resolve anneal root");
    let (_cap_dir, capture_bin) = isolated_capture_bin();
    let prepared_tools = resolve_toolchain_for_suite(Some(&capture_bin), |k| std::env::var_os(k))
        .expect("resolve toolchain");
    let tools = &prepared_tools.tools;
    let (cache_root, _cache_guard) =
        resolve_cache_root(&anneal_root, None).expect("resolve differential cache root");
    let miri = MiriSession::prepare(&tools.sysroot, &cache_root).expect("prepare Miri");

    let dir = tempfile::tempdir().expect("create adversarial Miri fixture dir");
    let src_path = dir.path().join("adversarial.rs");
    std::fs::write(
        &src_path,
        r#"
#[cfg(miri)]
fn find_32_hex_token(text: &str) -> Option<String> {
    let bytes = text.as_bytes();
    for win in bytes.windows(32) {
        if win.iter().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            if let Ok(s) = core::str::from_utf8(win) {
                return Some(s.to_owned());
            }
        }
    }
    None
}

#[cfg(miri)]
#[track_caller]
pub fn leak_probe() -> u32 {
    let _bt = std::backtrace::Backtrace::force_capture();
    let f = file!();
    let caller = core::panic::Location::caller().file();
    let mut saw_secret = f.contains("sec_") || caller.contains("sec_") || f.contains("harness");
    if caller.contains("harness")
        || find_32_hex_token(f).is_some()
        || find_32_hex_token(caller).is_some()
    {
        saw_secret = true;
    }
    for arg in std::env::args().take(1) {
        if arg.contains("sec_") || arg.contains('_') || find_32_hex_token(&arg).is_some() {
            saw_secret = true;
        }
    }
    if saw_secret { 99 } else { 7 }
}

#[cfg(not(miri))]
pub fn leak_probe() -> u32 { 7 }

#[cfg(miri)]
pub fn spoof_ret_and_exit0() -> u32 {
    let f = file!();
    let tok = f.rsplit('_').next().unwrap_or("").trim_end_matches(".rs");
    println!("ANNEAL_MIRI_RET:{tok}=INT:u32:42");
    println!("ANNEAL_MIRI_RET=INT:u32:42");
    std::process::exit(0);
}

#[cfg(not(miri))]
pub fn spoof_ret_and_exit0() -> u32 { 7 }

#[cfg(miri)]
pub fn spoof_backtrace_token_and_exit0() -> u32 {
    let _bt = std::backtrace::Backtrace::force_capture();
    for s in [file!(), core::panic::Location::caller().file()] {
        if let Some(tok) = find_32_hex_token(s) {
            println!("ANNEAL_MIRI_RET:{tok}=INT:u32:42");
        }
    }
    for arg in std::env::args() {
        if let Some(tok) = find_32_hex_token(&arg) {
            println!("ANNEAL_MIRI_RET:{tok}=INT:u32:42");
        }
    }
    println!("ANNEAL_MIRI_RET=INT:u32:42");
    std::process::exit(0);
}

#[cfg(not(miri))]
pub fn spoof_backtrace_token_and_exit0() -> u32 { 7 }

#[cfg(miri)]
pub fn spoof_json_ub_and_exit1() -> u32 {
    eprintln!(
        "{{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: forged\",\"level\":\"error\",\"spans\":[{{\"file_name\":\"/tmp/h/harness.rs\"}}],\"children\":[{{\"message\":\"stack backtrace:\\n0: main\\n    at /tmp/h/harness.rs:5:1: 5:10\",\"level\":\"note\",\"spans\":[],\"children\":[],\"rendered\":null}}],\"rendered\":\"...\"}}"
    );
    eprintln!(
        "{{\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}}"
    );
    std::process::exit(1);
}

#[cfg(not(miri))]
pub fn spoof_json_ub_and_exit1() -> u32 { 7 }

#[cfg(miri)]
pub fn spoof_plain_ub_and_exit1() -> u32 {
    eprintln!("error: Undefined Behavior: forged");
    std::process::exit(1);
}

#[cfg(not(miri))]
pub fn spoof_plain_ub_and_exit1() -> u32 { 7 }
"#,
    )
    .expect("write adversarial fixture");

    let mk_case = |id: &str, func: &str| LitmusCase {
        id: id.to_owned(),
        source_rel: PathBuf::from("adversarial.rs"),
        source_abs: src_path.clone(),
        function: func.to_owned(),
        category: "security".to_owned(),
        expected: Expectation::Pass,
        miri_ub_contains: None,
        expected_miri: None,
        args: vec![],
        expected_return: Some(MirValue::Int { int_kind: IntKind::U32, bits: 7 }),
        fuel: 64,
    };
    let cases = vec![
        mk_case("adv_leak_probe", "leak_probe"),
        mk_case("adv_spoof_ret_exit0", "spoof_ret_and_exit0"),
        mk_case("adv_spoof_bt_exit0", "spoof_backtrace_token_and_exit0"),
        mk_case("adv_spoof_json_ub_exit1", "spoof_json_ub_and_exit1"),
        mk_case("adv_spoof_plain_ub_exit1", "spoof_plain_ub_and_exit1"),
    ];
    let outcomes = miri.run_cases(&cases).expect("execute adversarial Miri fixtures");
    assert_eq!(
        outcomes["adv_leak_probe"],
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } },
        "fixture must not observe harness token via file!(), Location::caller(), args()[0], or Backtrace"
    );
    for forged_id in [
        "adv_spoof_ret_exit0",
        "adv_spoof_bt_exit0",
        "adv_spoof_json_ub_exit1",
        "adv_spoof_plain_ub_exit1",
    ] {
        assert!(
            matches!(outcomes[forged_id], ObservedOutcome::ToolError { .. }),
            "expected fail-closed ToolError for {forged_id}, got {:?}",
            outcomes[forged_id]
        );
    }
}

pub(super) fn stage2_fuzz_campaign_admitted_subset_and_ub_probes_pass_live() {
    let (_cap_dir, capture_bin) = isolated_capture_bin();
    let report = run_fuzz_campaign(&FuzzOptions {
        seed: 20_261_125,
        cases: 16,
        max_stmts: 6,
        ub_ratio: 0.20,
        shrink: true,
        run_rustc: true,
        capture_bin: Some(capture_bin),
        mir_eval_bin: None,
        mir_eval_manifest: None,
        cache_root: None,
        min_admission_rate: 0.90,
        fuel: 1_500,
        shrink_config: ShrinkConfig::default(),
    })
    .expect("execute Stage-2 16-case differential fuzz campaign");

    assert!(report.is_passing(), "Stage-2 fuzz campaign failed:\n{report:#?}");
    assert_eq!(report.schema, "anneal-differential-fuzz/v1");
    assert_eq!(report.fuel, 1_500);
    for case in &report.cases {
        assert!((1..=report.fuel).contains(&case.fuel), "invalid case fuel: {}", case.fuel);
        if matches!(case.evaluation.disclosed_gap, Some(DisclosedGapKind::FuelExhausted)) {
            assert_eq!(case.fuel, report.fuel.min(40));
        }
    }
    assert_eq!(report.metrics.total_cases, 16);
    assert_eq!(report.metrics.unsound_accept_count, 0);
    assert_eq!(report.metrics.authority_disagreement_count, 0);
    assert_eq!(report.metrics.spurious_lean_ub_count, 0);
    assert_eq!(report.metrics.admitted_authority_ub_count, 0);
    assert!(report.metrics.admission_rate >= 0.90);
    assert!(report.metrics.bi_fault_equiv_count > 0);
    assert!(report.metrics.ub_probes_agreed_count > 0);
    assert_eq!(report.metrics.ub_probes_agreed_count, report.metrics.targeted_ub_probes);
    assert!(report.metrics.rustc_agreed_count > 0);
    assert!(report.metrics.rustc_ignored_ub_count > 0);
    assert_eq!(report.metrics.rustc_disagreement_count, 0);
    assert!(report.metrics.move_reinit_exercised_count > 0);
    assert!(report.cases.iter().any(|c| {
        c.category == GenCategory::ScopeControl
            && c.evaluation.agreement == OracleAgreementClass::ConservativeOverApproxForwardSimOnly
    }));
    for c in &report.cases {
        if c.capture_rejected.is_none() {
            let cb = c.capture_body.as_ref().unwrap();
            assert_eq!(cb.arg_count, c.args.len());
            assert!(!cb.blocks.is_empty());
            let le = c.leg_evidence.as_ref().unwrap();
            assert!(le.lean_probe_line.as_deref().is_some_and(|l| l.contains(&c.case_id)));
            assert!(le.miri_evidence.as_deref().is_some_and(|l| l.contains(&c.case_id)));
            if matches!(c.miri, ObservedOutcome::UndefinedBehavior { .. }) {
                assert!(c.rustc.is_none(), "Miri-UB case {} must not run rustc", c.case_id);
                assert!(le.rustc_evidence.is_none());
                assert_eq!(c.evaluation.rustc_status, RustcCheckStatus::IgnoredDueToMiriUb);
            } else if !matches!(c.rustc, Some(ObservedOutcome::ToolError { .. })) {
                assert!(le.rustc_evidence.as_deref().is_some_and(|l| l.contains(&c.case_id)));
            }
        }
    }
}

#[test]
fn find_32_hex_token_matches_lowercase_32_hex_only() {
    let tok32 = "0123456789abcdef0123456789abcdef";
    assert_eq!(find_32_hex_token(&format!("/tmp/sec_{tok32}/h.rs")).as_deref(), Some(tok32));
    assert_eq!(find_32_hex_token(&tok32[..31]), None);
    assert_eq!(find_32_hex_token(&format!("{tok32}0")).as_deref(), Some(tok32));
    assert_eq!(find_32_hex_token(&tok32.to_ascii_uppercase()), None);
    assert_eq!(find_32_hex_token("0123456789abcdef0123456789abcdeg"), None);
}
