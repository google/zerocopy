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
