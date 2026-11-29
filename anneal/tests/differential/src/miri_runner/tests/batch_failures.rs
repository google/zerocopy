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
