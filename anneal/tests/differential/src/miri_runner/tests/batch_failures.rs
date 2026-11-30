// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests verifying global Miri failures fail fast without bisecting.

use super::*;

pub(super) fn miri_batch_global_failures_do_not_bisect() {
    use std::os::unix::process::ExitStatusExt;

    let exit_sig9 = std::process::ExitStatus::from_raw(9);
    let exit_1 = std::process::ExitStatus::from_raw(1 << 8);

    let timed_out = classify_miri_batch_failure(&Termination::TimedOut(exit_sig9), "stalled");
    assert!(matches!(timed_out, Some(MiriBatchFailure::Global(ref d)) if d.contains("timed out")));

    let launch_err =
        classify_miri_batch_failure(&Termination::LaunchFailed("ENOENT".to_owned()), "");
    assert!(matches!(
        launch_err,
        Some(MiriBatchFailure::Global(ref d)) if d.contains("launch failed")
    ));

    let ice_err = classify_miri_batch_failure(
        &Termination::Exited(exit_1),
        "error: internal compiler error: broken MIR\n",
    );
    assert!(matches!(
        ice_err,
        Some(MiriBatchFailure::Global(ref d)) if d.contains("compiler/sysroot failure")
    ));

    let rustc_panic_err = classify_miri_batch_failure(
        &Termination::Exited(exit_1),
        "thread 'rustc' panicked at compiler/rustc_mir_transform/src/lib.rs:1:1:\nice\n",
    );
    assert!(matches!(
        rustc_panic_err,
        Some(MiriBatchFailure::Global(ref d)) if d.contains("compiler/sysroot failure")
    ));

    let sysroot_err = classify_miri_batch_failure(
        &Termination::Exited(exit_1),
        "error[E0463]: can't find crate for `core`\n",
    );
    assert!(matches!(
        sysroot_err,
        Some(MiriBatchFailure::Global(ref d)) if d.contains("compiler/sysroot failure")
    ));

    // Ordinary per-function compile diagnostics classify as
    // `CompileDiagnostic`, NOT `Global`, so subset-crate bisection
    // isolates only the broken generated function.
    let type_err = classify_miri_batch_failure(
        &Termination::Exited(exit_1),
        "error[E0308]: mismatched types\n  --> harness.rs:10:5\n",
    );
    assert!(matches!(
        type_err,
        Some(MiriBatchFailure::CompileDiagnostic(ref d))
            if d.contains("error[E0308]: mismatched types")
    ));

    let syntax_err = classify_miri_batch_failure(
        &Termination::Exited(exit_1),
        "error: expected `;`, found `}`\n",
    );
    assert!(matches!(
        syntax_err,
        Some(MiriBatchFailure::CompileDiagnostic(ref d)) if d.contains("compile failure")
    ));

    // Case-local UB, abort, unsupported, and guest panics remain bisectable
    // (`None`) on the shared harness.
    assert!(
        classify_miri_batch_failure(
            &Termination::Exited(exit_1),
            "error: Undefined Behavior: dividing by zero\n",
        )
        .is_none()
    );
    assert!(
        classify_miri_batch_failure(
            &Termination::Exited(exit_1),
            "error: abnormal termination: the program aborted execution\n",
        )
        .is_none()
    );
    assert!(
        classify_miri_batch_failure(
            &Termination::Exited(exit_1),
            "error: unsupported operation: foreign function not supported\n",
        )
        .is_none()
    );
    assert!(
        classify_miri_batch_failure(
            &Termination::Exited(exit_1),
            "thread 'main' panicked at library/core/src/panicking.rs:1:1:\nexplicit panic\n",
        )
        .is_none()
    );

    // End-to-end: genuine global ICE fails the whole batch in 1 invocation
    // without bisecting 2*N - 1 times, and string-only legacy API without
    // `&[&GenProgram]` stops on CompileDiagnostic in 1 call too.
    let dir = tempfile::tempdir().unwrap();
    let fake_miri = dir.path().join("fake-miri");
    let count_file = dir.path().join("invocations.log");
    let harness = dir.path().join("harness.rs");
    let fake_sys = dir.path().join("sysroot");
    fs::create_dir_all(&fake_sys).unwrap();
    fs::write(&harness, "fn main() {}\n").unwrap();
    fs::write(
        &fake_miri,
        format!(
            "#!/bin/sh\necho x >> '{}'\necho 'error: internal compiler error: broken MIR' >&2\nexit 1\n",
            count_file.display()
        ),
    )
    .unwrap();
    use std::os::unix::fs::PermissionsExt;
    fs::set_permissions(&fake_miri, fs::Permissions::from_mode(0o755)).unwrap();

    let case_pairs: Vec<(String, String)> =
        (0..8).map(|i| (format!("c{i}"), format!("f{i}"))).collect();
    let bin_path_env = OsString::from("/bin");
    let out = run_miri_chunk_with_bisection(
        &fake_miri,
        None,
        &fake_sys,
        MiriChildEnv { ld_path: "", path_env: &bin_path_env, tmpdir: None },
        &harness,
        None,
        &case_pairs,
        None,
        false,
        None,
        None,
    );
    let calls = fs::read_to_string(&count_file).unwrap().lines().count();
    assert_eq!(calls, 1, "expected 1 global Miri invocation, saw {calls}");
    assert_eq!(out.len(), 8);
    assert!(out.values().all(|(o, _)| matches!(
        o,
        ObservedOutcome::ToolError { detail } if detail.contains("internal compiler error")
    )));
}

#[test]
fn rust_ident_fn_path_validation_and_split_crate_attrs() {
    for ok in ["foo_1", "_bar"] {
        assert!(validate_rust_ident(ok, "id").is_ok(), "{ok}");
    }
    for bad in ["", "1bad", "a-b", "a::b", "foo; evil()"] {
        assert!(validate_rust_ident(bad, "id").is_err(), "{bad}");
    }
    for ok in ["foo", "a::b::c_2"] {
        assert!(validate_rust_fn_path(ok).is_ok(), "{ok}");
    }
    for bad in ["", "::a", "a::", "a::::b", "a::1b"] {
        assert!(validate_rust_fn_path(bad).is_err(), "{bad}");
    }
    let src = "#![no_std]\n#![allow(\n  dead_code,\n)]\n// lead\n#[inline]\npub fn f() {}\n";
    let (attrs, body) = split_crate_attrs(src);
    assert_eq!(attrs, vec!["#![allow(", "  dead_code,", ")]"]);
    assert_eq!(body, vec!["// lead", "#[inline]", "pub fn f() {}"]);
}

#[test]
fn rust_arg_expr_ret_type_and_miri_ret_prefix_all_shapes() {
    let min_i32 = MirValue::Int { int_kind: IntKind::I32, bits: (i32::MIN as u32) as u128 };
    let neg_i8 = MirValue::Int { int_kind: IntKind::I8, bits: (-5i8 as u8) as u128 };
    let u64v = MirValue::Int { int_kind: IntKind::U64, bits: 42 };
    let b = MirValue::Bool { value: true };
    let ch = MirValue::Char { scalar: 'Z' as u32 };
    let ord = MirValue::Ordering { value: OrderingKind::Greater };
    let ovf = MirValue::OverflowPair { int_kind: IntKind::I16, bits: 0, overflow: false };
    let en = MirValue::Enum { enum_type: "MyE".into(), variant: "V".into(), variant_index: 0 };

    for (val, exp) in [
        (&min_i32, "i32::MIN"),
        (&neg_i8, "(-5i8)"),
        (&u64v, "42u64"),
        (&b, "true"),
        (&ch, "char::from_u32(90u32).unwrap()"),
        (&ord, "core::cmp::Ordering::Greater"),
        (&MirValue::Unit, "()"),
        (&en, "corpus::MyE::V"),
    ] {
        assert_eq!(rust_arg_expr_pub(val).as_deref(), Ok(exp), "{val:?}");
    }
    for bad in [
        MirValue::Char { scalar: 0xD800 },
        ovf.clone(),
        MirValue::Enum { enum_type: "1Bad".into(), variant: "V".into(), variant_index: 0 },
        MirValue::Enum { enum_type: "MyE".into(), variant: "a::b".into(), variant_index: 0 },
    ] {
        assert!(rust_arg_expr_pub(&bad).is_err(), "{bad:?}");
    }
    for (shape, exp) in [
        (&u64v, "u64"),
        (&b, "bool"),
        (&ch, "char"),
        (&ord, "core::cmp::Ordering"),
        (&MirValue::Unit, "()"),
        (&ovf, "(i16, bool)"),
    ] {
        assert_eq!(rust_ret_type_pub(shape).as_deref(), Ok(exp), "{shape:?}");
    }
    assert!(rust_ret_type_pub(&en).is_err());
    assert_eq!(miri_ret_prefix_for_token(None), "ANNEAL_MIRI_RET=");
    assert_eq!(miri_ret_prefix_for_token(Some("tok")), "ANNEAL_MIRI_RET:tok=");
    assert_eq!(miri_marker_prefix(MIRI_RUN_PREFIX, Some("tok")), "ANNEAL_MIRI_RUN:tok:");
}

#[test]
fn parse_miri_batch_stdout_with_token_authenticates_and_rejects_anomalies() {
    let pairs = vec![("c0".into(), "f0".into()), ("c1".into(), "f1".into())];
    let ok_out = "noise\nANNEAL_MIRI_RUN:t1:c0:f0\nANNEAL_MIRI_CASE:t1:c0:UNIT\n\
                  ANNEAL_MIRI_RUN:t1:c1:f1\nANNEAL_MIRI_CASE:t1:c1:BOOL:true\n";
    let parsed = parse_miri_batch_stdout_with_token(ok_out, &pairs, Some("t1")).unwrap();
    assert_eq!(parsed["c0"].0, ObservedOutcome::Returned { value: MirValue::Unit });
    assert_eq!(parsed["c1"].0, ObservedOutcome::Returned { value: MirValue::Bool { value: true } });
    assert_eq!(
        parsed["c1"].1.as_deref(),
        Some("ANNEAL_MIRI_RUN:c1:f1|ANNEAL_MIRI_CASE:c1:BOOL:true")
    );

    let untok = "ANNEAL_MIRI_RUN:c0:f0\nANNEAL_MIRI_CASE:c0:UNIT\n";
    assert!(parse_miri_batch_stdout_with_token(untok, &pairs[..1], None).is_some());

    for bad in [
        "ANNEAL_MIRI_RUN:t1:c0:f0\nANNEAL_MIRI_RUN:t1:c0:f0\nANNEAL_MIRI_CASE:t1:c0:UNIT\n\
         ANNEAL_MIRI_RUN:t1:c1:f1\nANNEAL_MIRI_CASE:t1:c1:BOOL:true\n",
        "ANNEAL_MIRI_RUN:t1:c0:f0\nANNEAL_MIRI_CASE:t1:c0:UNIT\n",
        "ANNEAL_MIRI_RUN:t1:c0:f0\nANNEAL_MIRI_CASE:t1:c0:UNIT\n\
         ANNEAL_MIRI_RUN:t1:c9:f1\nANNEAL_MIRI_CASE:t1:c9:UNIT\n",
        "ANNEAL_MIRI_RUN:t1:c0:wrong\nANNEAL_MIRI_CASE:t1:c0:UNIT\n\
         ANNEAL_MIRI_RUN:t1:c1:f1\nANNEAL_MIRI_CASE:t1:c1:BOOL:true\n",
        "ANNEAL_MIRI_RUN:t1:c0:f0\nANNEAL_MIRI_CASE:t1:c0:INT:u32:bad\n\
         ANNEAL_MIRI_RUN:t1:c1:f1\nANNEAL_MIRI_CASE:t1:c1:BOOL:true\n",
        "ANNEAL_MIRI_CASE:c0:UNIT\nANNEAL_MIRI_RUN:t1:c0:f0\nANNEAL_MIRI_CASE:t1:c0:UNIT\n\
         ANNEAL_MIRI_RUN:t1:c1:f1\nANNEAL_MIRI_CASE:t1:c1:BOOL:true\n",
        "ANNEAL_MIRI_RET=UNIT\nANNEAL_MIRI_RUN:t1:c0:f0\nANNEAL_MIRI_CASE:t1:c0:UNIT\n\
         ANNEAL_MIRI_RUN:t1:c1:f1\nANNEAL_MIRI_CASE:t1:c1:BOOL:true\n",
        "ANNEAL_MIRI_RET:evil=UNIT\nANNEAL_MIRI_RUN:t1:c0:f0\nANNEAL_MIRI_CASE:t1:c0:UNIT\n\
         ANNEAL_MIRI_RUN:t1:c1:f1\nANNEAL_MIRI_CASE:t1:c1:BOOL:true\n",
    ] {
        assert!(parse_miri_batch_stdout_with_token(bad, &pairs, Some("t1")).is_none(), "{bad}");
    }
}
