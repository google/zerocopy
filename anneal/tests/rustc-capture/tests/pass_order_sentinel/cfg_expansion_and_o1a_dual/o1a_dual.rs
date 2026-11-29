// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `O1a-Dual` adversarial CLI cases: ill-formed `#[repr(...)]` and
//! dead-branch generic PME checks.

use super::*;

/// `O1a-Dual` CLI-level ill-formedness and dead-branch PME tests: conflicting
/// `#[repr(...)]` attributes fail compilation with the expected rustc error
/// codes and zero artifacts, and instantiated dead-branch `SizeEq` PMEs fail
/// closed during capture (`eval_required_consts`).
#[test]
fn o1a_dual_ill_formed_repr_and_dead_branch_pme_refused() {
    let repr_cases: &[(&str, &[u8], &str)] = &[
        (
            "repr(C, packed) + align conflict",
            b"#[repr(C, packed)]\n\
              #[repr(align(8))]\n\
              pub struct Bad { pub x: u32 }\n\
              pub fn selected(x: u64) -> u64 { x }\n",
            "E0587",
        ),
        (
            "duplicate repr(transparent)",
            b"#[repr(transparent, transparent)]\n\
              pub struct Dup(pub u32);\n\
              pub fn selected(x: u64) -> u64 { x }\n",
            "E0692",
        ),
        (
            "multi-field repr(transparent)",
            b"#[repr(transparent)]\n\
              pub struct Multi { pub a: u32, pub b: u32 }\n\
              pub fn selected(x: u64) -> u64 { x }\n",
            "E0690",
        ),
    ];

    for (label, src, code) in repr_cases {
        let fixture = Capture::new(src);
        let out = fixture.command().arg("--scope=crate").output().expect("capture ill-formed repr");
        assert_refused(label, &fixture, &out, "compiler_failed", "rustc rejected the compilation");
        let err = stderr(&out);
        assert!(
            err.contains(code),
            "{label}: expected rustc error code {code} in stderr, got:\n{err}"
        );
    }

    // Dead-branch generic `SizeEq` PME (`if false { ... }`): even though the
    // const assertion sits in a dead branch, instantiating `bad::<u8, u16>`
    // must fail closed via `eval_required_consts` during capture.
    let pme_src = b"pub fn bad<T, U>(x: u64) -> u64 {\n\
        if false {\n\
            const { assert!(core::mem::size_of::<T>() == core::mem::size_of::<U>()) }\n\
        }\n\
        x\n\
    }\n";
    let pme_ok = Capture::new(pme_src);
    let pme_ok_out = pme_ok
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"bad","args":["u16","u16"]}"#)
        .output()
        .expect("capture matching dead-branch PME instantiation");
    assert!(pme_ok_out.status.success(), "{pme_ok_out:?}");

    let pme_fail = Capture::new(pme_src);
    let pme_fail_out = pme_fail
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"bad","args":["u8","u16"]}"#)
        .output()
        .expect("capture failing dead-branch PME instantiation");
    assert_eq!(pme_fail_out.status.code(), Some(1), "{pme_fail_out:?}");
    let pme_status = status(&pme_fail_out);
    assert!(
        matches!(pme_status["status"].as_str(), Some("compiler_failed") | Some("unsupported")),
        "expected failing dead-branch PME to fail closed, got {pme_status}"
    );
    pme_fail.assert_no_capture_artifacts();
}
