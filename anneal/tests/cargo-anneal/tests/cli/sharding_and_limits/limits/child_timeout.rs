// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `--child-timeout-secs` Lean child timeout tests.

use super::*;

/// `--child-timeout-secs` bounds each Lean child: a fake Lean whose first
/// non-admission invocation sleeps for 3 seconds is killed under a 1-second
/// limit, with a hint naming the flag, but runs to the same later failure
/// under the default or a raised limit.
#[cfg(unix)]
#[test]
fn child_timeout_secs_bounds_lean_children() {
    let project = tempfile::tempdir().unwrap();
    let root = project.path();
    let marker = root.join("slept");
    for query_arg in ["--version", "--print-prefix"] {
        let (adm_lean, adm_capture, adm_sysroot) = write_fake_unpinned_toolchain(root, ":");
        let query_sleep_script = format!(
            "#!/bin/sh\n\
             set -eu\n\
             if [ \"${{1:-}}\" = {query_arg:?} ]; then\n\
               : > {m:?}\n\
               sleep 4\n\
             fi\n\
             if [ \"${{1:-}}\" = '--version' ]; then\n\
               printf 'Lean (version 4.35.0)\\n'\n\
               exit 0\n\
             fi\n\
             if [ \"${{1:-}}\" = '--print-prefix' ]; then\n\
               printf '%s\\n' {prefix:?}\n\
               exit 0\n\
             fi\n\
             exit 0\n",
            m = marker.display(),
            prefix = root.join("lean-prefix").display(),
        );
        std::fs::write(&adm_lean, query_sleep_script).unwrap();
        let _ = std::fs::remove_file(&marker);
        let mut cmd = command(Route::Direct, root);
        cmd.args(["verify", "--format", "json", "--no-cache", "--allow-unpinned-lean"])
            .args(["--allow-unsandboxed-elaboration", "--child-timeout-secs", "1", "--capture"])
            .arg(&adm_capture)
            .arg("--sysroot")
            .arg(&adm_sysroot)
            .arg("--lean")
            .arg(&adm_lean)
            .args(["rustc", "lib.rs", "--crate-name", "demo", "--select", "id"])
            .args(["--spec-file", "Spec=Spec.lean", "--proof-file", "Proof=Proof.lean"]);
        let output = cmd.output().unwrap();
        assert_eq!(output.status.code(), Some(2), "{query_arg}: {output:?}");
        assert!(marker.exists(), "{query_arg}: fake Lean never ran");
        let adm_timed_out: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(adm_timed_out["status"], "tool_failed", "{query_arg}: {adm_timed_out}");
        let adm_detail = adm_timed_out["detail"].as_str().unwrap();
        assert!(
            adm_detail.contains("exceeded wall-clock timeout of 1s"),
            "{query_arg}: {adm_timed_out}"
        );
        assert!(
            adm_timed_out["hint"].as_str().unwrap().contains("--child-timeout-secs"),
            "{query_arg}: {adm_timed_out}"
        );
    }

    let (fake_lean, fake_capture, sysroot) = write_fake_unpinned_toolchain(
        root,
        &format!("if [ ! -e {m:?} ]; then : > {m:?}; sleep 3; fi", m = marker.display()),
    );
    let run_verify = |timeout: Option<&str>| -> serde_json::Value {
        let _ = std::fs::remove_file(&marker);
        let mut cmd = command(Route::Direct, root);
        cmd.args(["verify", "--format", "json", "--no-cache", "--allow-unpinned-lean"])
            .args(["--allow-unsandboxed-elaboration", "--capture"])
            .arg(&fake_capture)
            .arg("--sysroot")
            .arg(&sysroot)
            .arg("--lean")
            .arg(&fake_lean);
        if let Some(timeout) = timeout {
            cmd.args(["--child-timeout-secs", timeout]);
        }
        cmd.args(["rustc", "lib.rs", "--crate-name", "demo", "--select", "id"]);
        cmd.args(["--spec-file", "Spec=Spec.lean", "--proof-file", "Proof=Proof.lean"]);
        let output = cmd.output().unwrap();
        assert_eq!(output.status.code(), Some(2), "timeout={timeout:?}: {output:?}");
        assert!(marker.exists(), "timeout={timeout:?}: fake Lean never ran");
        serde_json::from_slice(&output.stdout).unwrap()
    };

    let timed_out = run_verify(Some("1"));
    assert_eq!(timed_out["status"], "tool_failed", "{timed_out}");
    let detail = timed_out["detail"].as_str().unwrap();
    assert!(detail.contains("exceeded wall-clock timeout of 1s"), "{timed_out}");
    assert!(timed_out["hint"].as_str().unwrap().contains("--child-timeout-secs"), "{timed_out}");

    // The limit only bounds run time: every run carries the same taints.
    let default = run_verify(None);
    for (timeout, receipt) in [(None, &default), (Some("30"), &run_verify(Some("30")))] {
        let detail = receipt["detail"].as_str().unwrap();
        assert!(!detail.contains("wall-clock timeout"), "timeout={timeout:?}: {receipt}");
        assert!(
            detail.contains("unexpected inspector protocol response"),
            "timeout={timeout:?}: {receipt}"
        );
        assert_eq!(receipt["taint_reasons"], timed_out["taint_reasons"], "{receipt}");
    }
    assert_eq!(
        default["taint_reasons"],
        serde_json::json!(["unpinned_lean", "unsandboxed_elaboration"]),
        "{default}"
    );
}
