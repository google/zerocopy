// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Seams 5 and 6 (`debug_assert!` erasure, `cfg(miri)` refusal, macro
//! expansion, `#[path]`/`include!` provenance, and shadowing) and the
//! `O1a-Dual` adversarial CLI cases.

use super::*;

#[path = "cfg_expansion_and_o1a_dual/o1a_dual.rs"]
mod o1a_dual;
#[path = "cfg_expansion_and_o1a_dual/seam_6_expansion.rs"]
mod seam_6_expansion;

/// Seam 5: `debug_assert!` expands to a disabled `cfg!(debug_assertions)`
/// (`bool` constant `false`) guard and `#[cfg(debug_assertions)]` is erased at
/// expansion time under `-Cdebug-assertions=no` (even when `--overflow-checks`
/// is enabled), and `cfg(miri)` is refused on all normal crates (both
/// `--select` and `--scope=crate`).
#[test]
fn seam_5_debug_assert_erasure_and_general_cfg_miri_refusal() {
    let dbg_src = b"pub fn selected(x: u64) -> u64 {\n\
        debug_assert!(x != 0);\n\
        #[cfg(debug_assertions)]\n\
        let delta = 1u64;\n\
        #[cfg(not(debug_assertions))]\n\
        let delta = 2u64;\n\
        x + delta\n\
    }\n";

    // Default profile: `-Cdebug-assertions=no -Coverflow-checks=no` keeps
    // `debug_assert!` guarded by `const false` (`BitVec.ofNat 128 0`) with zero
    // `TerminatorKind.assert`, and erases `#[cfg(debug_assertions)]` (`1u64`)
    // before MIR construction so only `delta = 2u64` survives.
    let no_overflow = Capture::new(dbg_src);
    let no_overflow_out =
        no_overflow.selected_command().output().expect("capture debug_assert default");
    assert!(no_overflow_out.status.success(), "{no_overflow_out:?}");
    let no_overflow_lean = no_overflow.lean_source();
    assert!(
        !no_overflow_lean.contains("TerminatorKind.assert"),
        "expected no Assert terminators under default profile:\n{no_overflow_lean}"
    );
    assert!(
        no_overflow_lean.contains("ConstOperand.mk Trusted.MirAst.MirTy.bool (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0))"),
        "expected debug_assert! cfg!(debug_assertions) guard to evaluate to false:\n{no_overflow_lean}"
    );
    assert!(
        no_overflow_lean.contains("BitVec.ofNat 128 2")
            && !no_overflow_lean.contains("BitVec.ofNat 128 1"),
        "expected #[cfg(debug_assertions)] branch erased leaving only `delta = 2`:\n{no_overflow_lean}"
    );

    // `--overflow-checks`: enables arithmetic overflow `Assert` on `x + delta`
    // without turning `debug_assertions` back on.
    let with_overflow = Capture::new(dbg_src);
    let with_overflow_out = with_overflow
        .selected_command()
        .arg("--overflow-checks")
        .output()
        .expect("capture debug_assert with overflow checks");
    assert!(with_overflow_out.status.success(), "{with_overflow_out:?}");
    let with_overflow_lean = with_overflow.lean_source();
    assert!(
        with_overflow_lean.contains("TerminatorKind.assert"),
        "expected overflow Assert under --overflow-checks:\n{with_overflow_lean}"
    );
    assert!(
        with_overflow_lean.contains("ConstOperand.mk Trusted.MirAst.MirTy.bool (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0))"),
        "expected debug_assert! guard to stay false under --overflow-checks:\n{with_overflow_lean}"
    );
    assert!(
        with_overflow_lean.contains("BitVec.ofNat 128 2")
            && !with_overflow_lean.contains("BitVec.ofNat 128 1"),
        "expected #[cfg(debug_assertions)] to stay erased under --overflow-checks:\n{with_overflow_lean}"
    );

    // General `cfg(miri)` refusal across all normal crates (protecting
    // `#[cfg(miri)]` branches like `zerocopy/src/util/mod.rs:61`).
    let miri_branch_src = b"#[cfg(miri)]\n\
        pub fn selected(_x: u64) -> u64 { 0 }\n\
        #[cfg(not(miri))]\n\
        pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n";

    let without_miri = Capture::new(miri_branch_src);
    let without_miri_out =
        without_miri.selected_command().output().expect("capture cfg(not(miri)) branch");
    assert!(without_miri_out.status.success(), "{without_miri_out:?}");
    assert!(
        without_miri.lean_source().contains("BitVec.ofNat 128 1"),
        "expected non-miri branch to be captured"
    );

    let miri_cases: &[(&str, &[&str])] = &[
        ("selected --cfg=miri", &["--select=selected", "--cfg=miri"]),
        ("whole-crate --cfg=miri", &["--scope=crate", "--cfg=miri"]),
        ("selected --cfg=miri=\"1\"", &["--select=selected", "--cfg=miri=\"1\""]),
    ];
    for (label, args) in miri_cases {
        let miri_fixture = Capture::new(miri_branch_src);
        let out = miri_fixture.command().args(*args).output().expect("capture with cfg(miri)");
        assert_refused(label, &miri_fixture, &out, "unsupported", "cfg(miri)");
    }

    // Even when the source never mentions `cfg(miri)`, passing `--cfg=miri`
    // is refused fail-closed.
    let plain_miri = Capture::new(b"pub fn selected(x: u64) -> u64 { x }\n");
    let plain_miri_out = plain_miri
        .selected_command()
        .arg("--cfg=miri")
        .output()
        .expect("capture plain crate with cfg(miri)");
    assert_refused("plain --cfg=miri", &plain_miri, &plain_miri_out, "unsupported", "cfg(miri)");
}

#[test]
fn seam_5_cfg_sorting_dedup_cfg_attr_and_manifest_parity() {
    let src = b"#[cfg_attr(all(test, not(alpha)), cfg(any()))]\n\
        #[cfg(all(feature = \"z\", test, doctest))]\n\
        pub fn selected(x: u64) -> u64 { x.wrapping_add(7) }\n\
        #[cfg(not(all(feature = \"z\", test, doctest)))]\n\
        pub fn selected(x: u64) -> u64 { x.wrapping_add(3) }\n";

    // Repeated, unsorted `--cfg` flags are sorted/deduped in `capture.json`
    // and drive `#[cfg]` / `#[cfg_attr]` with default profile flags recorded.
    let def_fix = Capture::new(src);
    let def_out = def_fix
        .selected_command()
        .args([
            "--cfg=feature=\"z\"",
            "--cfg=alpha",
            "--cfg=test",
            "--cfg=doctest",
            "--cfg=alpha",
            "--cfg=feature=\"z\"",
        ])
        .output()
        .expect("capture sorted deduped cfgs");
    assert!(def_out.status.success(), "{def_out:?}");
    let def_manifest = def_fix.manifest();
    let def_cfg = &def_manifest["configuration"];
    assert_eq!(def_cfg["cfg"], serde_json::json!(["alpha", "doctest", "feature=\"z\"", "test"]),);
    assert_eq!(def_cfg["opt_level"], serde_json::json!(0));
    assert_eq!(def_cfg["debug_assertions"], serde_json::json!(false));
    assert_eq!(def_cfg["overflow_checks"], serde_json::json!(false));
    assert_eq!(def_cfg["mir_preserve_ub"], serde_json::json!(true));
    assert_eq!(def_manifest["program"]["overflow_checks"], serde_json::json!(false));
    assert!(def_fix.lean_source().contains("BitVec.ofNat 128 7"));

    // `--overflow-checks` flips manifest and program parity without enabling
    // `debug_assertions`; missing `test`/`doctest` selects the fallback arm.
    let ovf_fix = Capture::new(src);
    let ovf_out = ovf_fix
        .selected_command()
        .args(["--overflow-checks", "--cfg=feature=\"z\""])
        .output()
        .expect("capture overflow-checks manifest parity");
    assert!(ovf_out.status.success(), "{ovf_out:?}");
    let ovf_manifest = ovf_fix.manifest();
    assert_eq!(ovf_manifest["configuration"]["cfg"], serde_json::json!(["feature=\"z\""]));
    assert_eq!(ovf_manifest["configuration"]["debug_assertions"], serde_json::json!(false));
    assert_eq!(ovf_manifest["configuration"]["overflow_checks"], serde_json::json!(true));
    assert_eq!(ovf_manifest["program"]["overflow_checks"], serde_json::json!(true));
    assert!(ovf_fix.lean_source().contains("BitVec.ofNat 128 3"));
}

#[test]
fn seam_5_debug_assertions_cfg_behavior_and_combined_miri_refusal() {
    let dbg_src = b"#[cfg(debug_assertions)]\n\
        pub fn selected(x: u64) -> u64 { x.wrapping_add(11) }\n\
        #[cfg(not(debug_assertions))]\n\
        pub fn selected(x: u64) -> u64 { x.wrapping_add(2) }\n";

    // Bare `--cfg=debug_assertions` hits `explicit_builtin_cfgs_in_flags`,
    // while `--cfg=debug_assertions="1"` keeps `cfg(debug_assertions)` false.
    let fix_bare = Capture::new(dbg_src);
    let out_bare = fix_bare
        .selected_command()
        .arg("--cfg=debug_assertions")
        .output()
        .expect("capture bare debug_assertions cfg");
    assert_refused(
        "--cfg=debug_assertions",
        &fix_bare,
        &out_bare,
        "compiler_failed",
        "rustc rejected",
    );
    assert!(stderr(&out_bare).contains("explicit_builtin_cfgs_in_flags"), "{}", stderr(&out_bare));

    let fix_kv = Capture::new(dbg_src);
    let out_kv = fix_kv
        .selected_command()
        .arg("--cfg=debug_assertions=\"1\"")
        .output()
        .expect("capture kv debug_assertions cfg");
    assert!(out_kv.status.success(), "{out_kv:?}");
    let m_kv = fix_kv.manifest();
    assert_eq!(m_kv["configuration"]["debug_assertions"], serde_json::json!(false));
    assert_eq!(m_kv["configuration"]["cfg"], serde_json::json!(["debug_assertions=\"1\""]));
    assert!(fix_kv.lean_source().contains("BitVec.ofNat 128 2"));

    // `cfg(miri)` combined with valid cfgs or `--overflow-checks` still fails
    // closed with zero Lean or manifest artifacts.
    let plain = b"pub fn selected(x: u64) -> u64 { x }\n";
    let miri_combos: &[(&str, &[&str])] = &[
        ("valid before miri", &["--select=selected", "--cfg=alpha", "--cfg=miri", "--cfg=zeta"]),
        ("valid + miri=1", &["--select=selected", "--cfg=alpha", "--cfg=miri=\"1\""]),
        ("overflow + miri", &["--select=selected", "--overflow-checks", "--cfg=miri"]),
    ];
    for (label, args) in miri_combos {
        let fix = Capture::new(plain);
        let out = fix.command().args(*args).output().expect("capture combined miri");
        assert_refused(label, &fix, &out, "unsupported", "cfg(miri)");
    }
}

#[test]
fn seam_5_rejects_empty_whitespace_malformed_and_missing_cfg_flags() {
    let plain = b"pub fn selected(x: u64) -> u64 { x }\n";

    // Empty, whitespace, and malformed `--cfg` values fail compilation cleanly
    // without producing `capture.json` or `Captured.lean`.
    for raw in ["", " ", "foo)", "a=1", "@bad"] {
        let fix = Capture::new(plain);
        let arg = format!("--cfg={raw}");
        let out = fix.selected_command().arg(&arg).output().expect("capture bad cfg");
        assert_refused(&arg, &fix, &out, "compiler_failed", "rustc rejected");
        assert!(stderr(&out).contains("invalid `--cfg` argument"), "{arg}: {}", stderr(&out));
    }

    // Trailing `--cfg` with no value is rejected by CLI parsing with exit 2.
    let missing = Capture::new(plain);
    let out = missing.selected_command().arg("--cfg").output().expect("capture missing cfg");
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert_eq!(status(&out)["status"], "tool_failed");
    missing.assert_no_capture_artifacts();
}
