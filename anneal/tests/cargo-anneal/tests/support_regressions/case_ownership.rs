// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Case names are owned exclusively, checked before any case runs.

use super::*;

#[test]
fn overlapping_names_are_rejected_before_any_case_runs() {
    for invalid in ["", ".", "..", "a/b", "a/", "a/.", "/absolute"] {
        assert!(select_cases(&["a", invalid], Some("a")).is_err());
        let run = run_directory();
        let calls = AtomicUsize::new(0);
        assert!(
            run.run_cases(&["a", invalid], 2, |_, _| {
                calls.fetch_add(1, Ordering::SeqCst);
                Ok(())
            })
            .is_err()
        );
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        assert!(!run.path().join("cases").exists());
        assert!(run.case(invalid).is_err());
        assert!(!run.path().join("cases").exists());
    }

    let run = run_directory();
    assert!(run.run_cases(&["same", "same"], 2, |_, _| Ok(())).is_err());
    assert!(!run.path().join("cases").exists());

    let fixture = tempfile::tempdir().unwrap();
    fs::create_dir(fixture.path().join("nested")).unwrap();
    fs::write(fixture.path().join("nested/run.json"), b"fixture").unwrap();
    let case = run.case(".case with spaces").unwrap();
    case.copy(fixture.path(), "input/tree").unwrap();
    case.write("input/generated/deep.rs", b"generated").unwrap();
    assert_eq!(
        fs::read(case.path().join("input/tree/nested/run.json")).unwrap(),
        b"fixture"
    );
    assert_eq!(
        fs::read(case.path().join("input/generated/deep.rs")).unwrap(),
        b"generated"
    );
}

#[test]
fn case_creation_failure_prevents_every_case_body() {
    for jobs in [1, 2] {
        let run = run_directory();
        let existing = run.case("blocked").unwrap();
        existing.write("sentinel", b"keep").unwrap();
        let calls = AtomicUsize::new(0);
        let error = run
            .run_cases(&["first", "blocked"], jobs, |_, _| {
                calls.fetch_add(1, Ordering::SeqCst);
                Ok(())
            })
            .unwrap_err();
        assert!(error.contains(existing.path().to_str().unwrap()), "{error}");
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        assert_eq!(fs::read(existing.path().join("sentinel")).unwrap(), b"keep");
    }
}

#[test]
fn case_names_follow_the_host_filesystems_alias_rules() {
    let run = run_directory();
    fs::create_dir(run.path().join("case-fold-probe")).unwrap();
    let folds_case = run.path().join("CASE-FOLD-PROBE").exists();
    let calls = AtomicUsize::new(0);
    let result = run.run_cases(&["foo", "FOO"], 2, |name, case| {
        calls.fetch_add(1, Ordering::SeqCst);
        case.write("value", name.as_bytes())
    });
    if folds_case {
        assert!(result.is_err());
        assert_eq!(calls.load(Ordering::SeqCst), 0);
    } else {
        result.unwrap();
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        for name in ["foo", "FOO"] {
            assert_eq!(
                fs::read(run.path().join("cases").join(name).join("value")).unwrap(),
                name.as_bytes()
            );
        }
    }
}
