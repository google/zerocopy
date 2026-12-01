// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Spine comparison and 4-way differential verdict classification.

use super::*;

mod four_way;
mod spines;
mod verdict;

pub use self::{
    four_way::{classify_four_way, classify_four_way_with_ub_guard, compare_ub_fault_results},
    spines::{compare_spines, normalize_unwind_reason},
    verdict::TraceVerdict,
};

/// Compute lowercase 64-char SHA-256 hex digest of `bytes`.
pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut hex = String::with_capacity(64);
    for b in digest {
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_auth(authority: &str, outcome: TerminalOutcome) -> AuthorityRunResult {
        AuthorityRunResult {
            authority: authority.to_string(),
            outcome,
            spine: ObservableSpine::default(),
            caller_frame_law: CallerFrameLaw::all_satisfied(),
            tool_error: None,
            raw_diagnostics: String::new(),
            elapsed_ms: 1,
            post_only_mem_digest: false,
            entry_mem_digest: None,
        }
    }

    #[test]
    fn sha256_hex_vectors_and_nibble_formatting() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        let nib = sha256_hex(&[0x00, 0x0f, 0xf0, 0xff]);
        let flip = sha256_hex(&[0x01, 0x0f, 0xf0, 0xff]);
        assert_eq!(nib, "18468ac83ad30a5794186af3abcbbfe310ab144ea15a908145a8f17890bf2e37");
        assert_eq!(flip, "051a7cbcd033a6eaf560e6db1ae5187e63aa5a85acd1d9824f67192f75135857");
        assert_ne!(nib, flip);
        assert_eq!(nib.len(), 64);
        assert!(nib.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()));
    }

    #[test]
    fn unwind_normalization_spine_comparison_and_verdict_classification() {
        assert_eq!(normalize_unwind_reason("  abort:trap "), "abort:trap");
        assert_eq!(normalize_unwind_reason("attempt to divide by zero"), "panic:div_by_zero");
        assert_eq!(normalize_unwind_reason("assert:rem_by_zero"), "panic:rem_by_zero");
        assert_eq!(normalize_unwind_reason("index out of bounds: 2"), "panic:bounds_check");
        assert_eq!(normalize_unwind_reason("attempt to add with overflow"), "panic:overflow");
        assert_eq!(normalize_unwind_reason(" custom "), "unwind:custom");

        let call_a = ObservableEvent::CallEnter {
            callee: "f".into(),
            arg_bytes: vec![vec![Some(0x0a), None]],
            arg_reprs: vec!["x".into()],
        };
        let call_b = ObservableEvent::CallEnter {
            callee: "f".into(),
            arg_bytes: vec![vec![Some(0x0b), None]],
            arg_reprs: vec!["x".into()],
        };
        let br1 = ObservableEvent::BranchTag { block: 1, discr: "1".into(), target: 2 };
        let br2 = ObservableEvent::BranchTag { block: 1, discr: "0".into(), target: 3 };
        let sp_a = ObservableSpine { events: vec![call_a.clone(), br1] };
        let sp_a2 = ObservableSpine { events: vec![call_a, br2] };
        let sp_b = ObservableSpine { events: vec![call_b] };
        assert!(compare_spines("r", &sp_a, "c", &sp_b, SpineCompareMode::OutcomeOnly).is_ok());
        assert!(
            compare_spines("r", &sp_a, "c", &sp_a2, SpineCompareMode::ObsErasedCallsOnly).is_ok()
        );
        let obs_err = compare_spines("r", &sp_a, "c", &sp_b, SpineCompareMode::ObsErasedCallsOnly)
            .unwrap_err();
        assert!(obs_err.contains("[0a__]"), "{obs_err}");
        let br_err =
            compare_spines("r", &sp_a, "c", &sp_a2, SpineCompareMode::FullBranchesAndCalls)
                .unwrap_err();
        assert!(br_err.contains("branch tag spine mismatch"), "{br_err}");

        assert!(!TraceVerdict::Agree.is_critical_failure());
        assert_eq!(TraceVerdict::Agree.label(), "AGREE");
        assert!(TraceVerdict::UnsoundAccept { detail: "x".into() }.is_critical_failure());
        let und = TraceVerdict::ConservativeOverApprox {
            reason: "u".into(),
            ub_refutation_disallowed: true,
            undeclared_ub_fault: true,
        };
        assert!(und.is_critical_failure());
        assert_eq!(und.label(), "UNDECLARED_UB_FAULT_REGRESSION");

        let mut u1 = mk_auth("miri", TerminalOutcome::FaultUb { detail: "use-after-free".into() });
        let mut u2 =
            mk_auth("lean", TerminalOutcome::FaultUb { detail: "dangling pointer".into() });
        u1.entry_mem_digest = Some("aa".into());
        assert!(compare_ub_fault_results(&u1, &u2).is_err());
        u2.post_only_mem_digest = true;
        assert!(compare_ub_fault_results(&u1, &u2).is_ok());
        u2.post_only_mem_digest = false;
        u2.entry_mem_digest = Some("bb".into());
        assert!(compare_ub_fault_results(&u1, &u2).unwrap_err().contains("digest mismatch"));

        let ret = TerminalOutcome::Returned { ret: TraceVal::u32(7), mem_digest: "m".into() };
        let r0 = mk_auth("rustc-O0", ret.clone());
        let r2 = mk_auth("rustc-O2", ret.clone());
        let miri_ok = mk_auth("miri", ret.clone());
        let lean_ok = mk_auth("lean", ret);
        let mode = SpineCompareMode::FullBranchesAndCalls;
        assert_eq!(
            classify_four_way_with_ub_guard(
                &r0,
                &r2,
                false,
                Some(&miri_ok),
                Some(&lean_ok),
                None,
                mode,
                None
            ),
            TraceVerdict::Agree
        );
        assert!(matches!(
            classify_four_way_with_ub_guard(
                &r0,
                &r2,
                false,
                None,
                Some(&lean_ok),
                None,
                mode,
                None
            ),
            TraceVerdict::DegradedNoMiri { .. }
        ));
        assert!(matches!(
            classify_four_way_with_ub_guard(
                &r0,
                &r2,
                false,
                Some(&miri_ok),
                None,
                None,
                mode,
                None
            ),
            TraceVerdict::DegradedNoLean { .. }
        ));
        let bad_r0 = AuthorityRunResult::tool_error("rustc-O0", "boom");
        u2.entry_mem_digest = Some("aa".into());
        assert_eq!(
            classify_four_way_with_ub_guard(
                &bad_r0,
                &r2,
                false,
                Some(&u1),
                Some(&u2),
                None,
                mode,
                None
            ),
            TraceVerdict::Agree
        );
    }
}
