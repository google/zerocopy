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

// Verifies `select_cases` sorting, duplicate diagnostics, filtering, missing
// selection errors, and whitespace/special-character filenames.
#[test]
fn select_cases_sorts_filters_and_rejects_empty_selection() {
    assert_eq!(
        select_cases(&["z", " a", "a-1_b", "a b"], None).unwrap(),
        [" a", "a b", "a-1_b", "z"]
    );
    assert_eq!(select_cases(&["z", "a", "b"], Some("b")).unwrap(), ["b"]);

    let dup_err = select_cases(&["z", "a", "z"], None).unwrap_err();
    assert!(dup_err.contains("duplicate integration case name"), "{dup_err}");

    let missing_err = select_cases(&["z", "a"], Some("missing")).unwrap_err();
    assert!(
        missing_err.contains("no integration cases selected by Some(\"missing\"); available: a, z"),
        "{missing_err}"
    );

    let empty_err = select_cases(&[], None).unwrap_err();
    assert!(empty_err.contains("no integration cases selected"), "{empty_err}");
}

// Verifies `run_cases` / `run_cases_owned` validation for `jobs == 0`, empty
// case lists, sorted multi-case error formatting, panic isolation across
// sibling cases, `jobs > cases.len()`, and clean `finish(Ok(()), ...)`.
#[test]
fn run_cases_enforces_worker_bounds_error_sorting_and_panic_isolation() {
    for (cases, jobs) in [(&[][..], 2usize), (&["a"][..], 0usize)] {
        let run = run_directory();
        let calls = AtomicUsize::new(0);
        let err = run
            .run_cases(cases, jobs, |_, _| {
                calls.fetch_add(1, Ordering::SeqCst);
                Ok(())
            })
            .unwrap_err();
        assert!(err.contains("case list and worker count must be nonempty"), "{err}");
        assert_eq!(calls.load(Ordering::SeqCst), 0);
    }

    // `jobs = 1` runs `["z", "a"]` sequentially so sorted error output must
    // reorder `"a: a-err"` before `"z: z-err"`.
    let run_errs = run_directory();
    let err_sorted =
        run_errs.run_cases(&["z", "a"], 1, |name, _| Err(format!("{name}-err"))).unwrap_err();
    assert_eq!(err_sorted, "a: a-err\nz: z-err");

    // A panic in one case is isolated and reported as `<name>: case panicked`
    // while sibling cases still finish and write owned artifacts.
    let run_panic = run_directory();
    let panic_err = run_panic
        .run_cases_owned(&["panics", "ok"], 2, |name, case| {
            assert!(case.path().ends_with(Path::new("cases").join(name)));
            if name == "panics" {
                panic!("boom");
            }
            case.write("done", b"ok")
        })
        .unwrap_err();
    assert_eq!(panic_err, "panics: case panicked");
    assert_eq!(fs::read(run_panic.path().join("cases/ok/done")).unwrap(), b"ok");

    // `jobs > cases.len()` and `finish(Ok(()), Some(...))` succeed cleanly.
    let export_root = tempfile::tempdir().unwrap();
    let run_ok = run_directory();
    let ok_res = run_ok.run_cases(&["first", "second"], 8, |name, case| {
        assert!(case.write("../escape", b"x").is_err());
        assert!(case.write("", b"x").is_err());
        case.write("name", name.as_bytes())
    });
    assert_eq!(fs::read(run_ok.path().join("cases/first/name")).unwrap(), b"first");
    assert_eq!(fs::read(run_ok.path().join("cases/second/name")).unwrap(), b"second");
    run_ok.finish(ok_res, Some(export_root.path())).unwrap();
}

// Verifies `cases` regular-file and symlink collisions reject `run.case` and
// `run_cases` before any case body runs.
#[cfg(unix)]
#[test]
fn cases_file_or_symlink_blocks_case_creation_before_body_runs() {
    let run_file = run_directory();
    fs::write(run_file.path().join("cases"), b"file-blocks-cases").unwrap();
    let calls = AtomicUsize::new(0);
    assert!(run_file.case("a").is_err());
    assert!(
        run_file
            .run_cases(&["a"], 1, |_, _| {
                calls.fetch_add(1, Ordering::SeqCst);
                Ok(())
            })
            .is_err()
    );
    assert_eq!(calls.load(Ordering::SeqCst), 0);

    let target = tempfile::tempdir().unwrap();
    let run_link = run_directory();
    std::os::unix::fs::symlink(target.path(), run_link.path().join("cases")).unwrap();
    assert!(run_link.case("a").is_err());
    assert!(
        run_link
            .run_cases(&["a"], 1, |_, _| {
                calls.fetch_add(1, Ordering::SeqCst);
                Ok(())
            })
            .is_err()
    );
    assert_eq!(calls.load(Ordering::SeqCst), 0);
    assert!(!target.path().join("a").exists());
}
