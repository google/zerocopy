// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Proof failure scope attribution, job-cap, and sandbox-retention tests.

use super::*;

#[test]
fn parse_proof_failure_matches_diagnostic_file_before_line_attribution() {
    let fn_ranges = vec![(10usize, 30usize, "alpha".to_owned())];
    for other_file in [
        "/tmp/anneal-trusted-abc/target-src/Spec.lean",
        "/tmp/anneal-trusted-abc/target-src/Sub/Proof.lean",
    ] {
        let diag = serde_json::json!({
            "fileName": other_file,
            "severity": "error",
            "pos": { "line": 15, "column": 4 },
            "data": "other file error"
        });
        let (scope, _msg) = parse_proof_failure(&diag.to_string(), &fn_ranges);
        assert_eq!(scope, "crate", "expected crate scope for {other_file}");
    }

    let combined = format!(
        "{}\n{}",
        serde_json::json!({
            "fileName": "/tmp/anneal-trusted-abc/target-src/Spec.lean",
            "severity": "error",
            "pos": { "line": 15, "column": 4 },
            "data": "spec warning-or-error"
        }),
        serde_json::json!({
            "fileName": "/tmp/anneal-trusted-abc/target-src/Proof.lean",
            "severity": "error",
            "pos": { "line": 20, "column": 4 },
            "data": "proof type mismatch"
        })
    );
    let (scope, msg) = parse_proof_failure(&combined, &fn_ranges);
    assert_eq!(scope, "alpha");
    assert_eq!(msg, "proof type mismatch");
}

#[test]
fn fixture_concurrency_honors_jobs_cli_and_env() {
    let s = |xs: &[&str]| xs.iter().map(|v| (*v).to_owned()).collect::<Vec<_>>();
    // `ANNEAL_TEST_JOBS` caps concurrency downward without overriding an
    // explicit `--test-threads` or `RUST_TEST_THREADS` limit upward.
    assert_eq!(
        fixture_concurrency_from(&s(&["bin", "--test-threads=1"]), Some("4"), Some("2"), 16),
        Ok(1)
    );
    assert_eq!(
        fixture_concurrency_from(&s(&["bin", "--test-threads", "2"]), Some("8"), Some("1"), 16),
        Ok(2)
    );
    assert_eq!(
        fixture_concurrency_from(&s(&["bin", "--test-threads=8"]), Some("2"), None, 16),
        Ok(2)
    );
    assert_eq!(fixture_concurrency_from(&s(&["bin", "--test-threads=64"]), None, None, 16), Ok(32));
    assert_eq!(
        fixture_concurrency_from(&s(&["bin", "--test-threads=64"]), Some("4"), None, 16),
        Ok(4)
    );
    assert_eq!(fixture_concurrency_from(&s(&["bin"]), Some("4"), Some("1"), 16), Ok(1));
    assert_eq!(fixture_concurrency_from(&s(&["bin"]), Some("2"), Some("8"), 16), Ok(2));
    assert_eq!(fixture_concurrency_from(&s(&["bin"]), None, Some("8"), 16), Ok(8));
    assert_eq!(fixture_concurrency_from(&s(&["bin"]), None, Some("64"), 16), Ok(32));
    assert_eq!(fixture_concurrency_from(&s(&["bin"]), Some("8"), None, 16), Ok(8));
    assert_eq!(fixture_concurrency_from(&s(&["bin"]), None, Some("1"), 16), Ok(1));
    assert_eq!(fixture_concurrency_from(&s(&["bin"]), None, None, 16), Ok(3));
    assert_eq!(fixture_concurrency_from(&s(&["bin"]), None, None, 1), Ok(1));
    for invalid in ["", "0", "33", "64", "abc"] {
        let err = fixture_concurrency_from(&s(&["bin"]), Some(invalid), Some("2"), 16)
            .expect_err(&format!("expected invalid ANNEAL_TEST_JOBS={invalid:?} to fail"));
        assert!(
            err.contains("ANNEAL_TEST_JOBS must be an integer in 1..=32"),
            "unexpected error for {invalid:?}: {err}"
        );
    }

    // `run_parallel` enforces the configured worker cap across items.
    let active = AtomicUsize::new(0);
    let peak = AtomicUsize::new(0);
    run_parallel((0..8).collect(), 2, |_| {
        let cur = active.fetch_add(1, Ordering::SeqCst) + 1;
        peak.fetch_max(cur, Ordering::SeqCst);
        thread::yield_now();
        active.fetch_sub(1, Ordering::SeqCst);
    });
    assert_eq!(active.load(Ordering::SeqCst), 0);
    assert!(peak.load(Ordering::SeqCst) <= 2, "run_parallel exceeded cap 2");
}

#[test]
fn keep_sandbox_honors_exact_one_value() {
    assert!(!keep_sandbox_enabled_from(None));
    for disabled in ["", "0", "false", "FALSE", "true", "yes", "2"] {
        assert!(
            !keep_sandbox_enabled_from(Some(OsStr::new(disabled))),
            "expected ANNEAL_KEEP_SANDBOX={disabled:?} not to retain sandbox"
        );
    }
    assert!(keep_sandbox_enabled_from(Some(OsStr::new("1"))));

    // Verify `StagedWorkspace::finish_with_options` deletes when `keep = false`
    // and retains on disk when `keep = true`.
    let dropped_staged = new_workspace("keep-false-").stage().unwrap();
    let dropped_root = dropped_staged.root_dir().to_path_buf();
    assert!(dropped_root.exists());
    dropped_staged.finish_with_options(Ok(()), false, None).unwrap();
    assert!(
        !dropped_root.exists(),
        "workspace must be removed when keep_sandbox = false: {}",
        dropped_root.display()
    );

    let kept_staged = new_workspace("keep-true-").stage().unwrap();
    let kept_root = kept_staged.root_dir().to_path_buf();
    kept_staged.finish_with_options(Ok(()), true, None).unwrap();
    let still_exists = kept_root.exists();
    let _ = fs::remove_dir_all(&kept_root);
    assert!(
        still_exists,
        "workspace must be retained on disk when keep_sandbox = true: {}",
        kept_root.display()
    );
}
