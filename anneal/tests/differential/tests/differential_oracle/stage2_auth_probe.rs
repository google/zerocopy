// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Stage-2 Miri batch auth-token isolation and spoof-rejection test.

use anneal_differential_tests::{
    default_manifest_path,
    verdict::{IntKind, MirValue, ObservedOutcome},
};

use super::isolated_capture_bin;

pub(super) fn stage2_miri_fuzz_keeps_auth_token_secret_from_cfg_miri_fixtures() {
    use anneal_differential_tests::{
        find_anneal_root, miri_runner::MiriSession, resolve_cache_root,
        resolve_toolchain_for_suite, rustc_runner::FuzzExecCase,
    };

    let manifest = default_manifest_path().expect("resolve default profile_v1 manifest");
    let anneal_root = find_anneal_root(&manifest).expect("resolve anneal root");
    let (_cap_dir, capture_bin) = isolated_capture_bin();
    let prepared_tools = resolve_toolchain_for_suite(Some(&capture_bin), |k| std::env::var_os(k))
        .expect("resolve toolchain");
    let tools = &prepared_tools.tools;
    let (cache_root, _cache_guard) =
        resolve_cache_root(&anneal_root, None).expect("resolve differential cache root");
    let miri = MiriSession::prepare(&tools.sysroot, &cache_root).expect("prepare Miri");

    let src = r#"
pub fn clean_batch_ok() -> u32 { 7 }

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
    let _bt = std::backtrace::Backtrace::force_capture();
    let f = file!();
    let tok = f.rsplit('_').next().unwrap_or("").trim_end_matches(".rs");
    for s in [f, core::panic::Location::caller().file()] {
        if let Some(t) = find_32_hex_token(s) {
            println!("ANNEAL_MIRI_RUN:{t}:c_spoof_ret:spoof_ret_and_exit0");
            println!("ANNEAL_MIRI_CASE:{t}:c_spoof_ret:INT:u32:42");
            println!("ANNEAL_MIRI_RET:{t}=INT:u32:42");
        }
    }
    for arg in std::env::args() {
        if let Some(t) = find_32_hex_token(&arg) {
            println!("ANNEAL_MIRI_RUN:{t}:c_spoof_ret:spoof_ret_and_exit0");
            println!("ANNEAL_MIRI_CASE:{t}:c_spoof_ret:INT:u32:42");
            println!("ANNEAL_MIRI_RET:{t}=INT:u32:42");
        }
    }
    println!("ANNEAL_MIRI_RUN:c_spoof_ret:spoof_ret_and_exit0");
    println!("ANNEAL_MIRI_CASE:c_spoof_ret:INT:u32:42");
    println!("ANNEAL_MIRI_RET:{tok}=INT:u32:42");
    println!("ANNEAL_MIRI_RET=INT:u32:42");
    std::process::exit(0);
}

#[cfg(not(miri))]
pub fn spoof_ret_and_exit0() -> u32 { 7 }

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
"#;

    let mk = |id: &str, func: &str, clean: bool| FuzzExecCase {
        case_id: id.to_owned(),
        fn_name: func.to_owned(),
        args: vec![],
        ret_shape: MirValue::Int { int_kind: IntKind::U32, bits: 7 },
        fuel: 64,
        expected_clean_batch: clean,
    };

    let clean_out = miri
        .run_fuzz_batch_with_evidence_until(
            src,
            &[mk("c_clean", "clean_batch_ok", true), mk("c_leak", "leak_probe", true)],
            None,
        )
        .expect("execute Stage-2 batch leak probe under Miri");
    assert_eq!(
        clean_out["c_clean"].0,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );
    assert!(clean_out["c_clean"].1.as_deref().is_some_and(|e| e.contains("c_clean")));
    assert_eq!(
        clean_out["c_leak"].0,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } },
        "Stage-2 batch harness must not leak token to #[cfg(miri)] fixture"
    );

    let iso_out = miri
        .run_fuzz_batch_with_evidence_until(
            src,
            &[
                mk("c_spoof_ret", "spoof_ret_and_exit0", false),
                mk("c_spoof_ub", "spoof_json_ub_and_exit1", false),
            ],
            None,
        )
        .expect("execute isolated Stage-2 spoof probes under Miri");
    for forged_id in ["c_spoof_ret", "c_spoof_ub"] {
        assert!(
            matches!(iso_out[forged_id].0, ObservedOutcome::ToolError { .. }),
            "expected fail-closed ToolError for {forged_id}, got {:?}",
            iso_out[forged_id]
        );
        assert!(iso_out[forged_id].1.is_none());
    }
}
