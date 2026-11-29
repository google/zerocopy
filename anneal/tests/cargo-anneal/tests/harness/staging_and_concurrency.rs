// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Case discovery, bounded worker concurrency, and fixture staging tests.

use std::{
    fs,
    sync::atomic::{AtomicUsize, Ordering},
    time::Duration,
};

use anneal_testkit::select_cases;

use super::run_directory;

pub(super) fn discovery_selection_and_empty_selection_are_explicit() {
    let names = ["zeta", "alpha", "beta"];
    let first = select_cases(&names, None).unwrap();
    assert_eq!(first, ["alpha", "beta", "zeta"]);
    assert_eq!(first, select_cases(&names, None).unwrap());
    assert_eq!(select_cases(&names, Some("beta")).unwrap(), ["beta"]);
    let error = select_cases(&names, Some("absent")).unwrap_err();
    assert!(error.contains("absent") && error.contains("alpha, beta, zeta"));
    assert!(select_cases(&[], None).is_err());
    assert!(select_cases(&["same", "same"], None).is_err());

    let run = run_directory();
    let selected = select_cases(&names, Some("beta")).unwrap();
    run.run_cases(&selected, 2, |name, case| {
        assert_eq!(name, "beta");
        case.write("ran", b"beta")
    })
    .unwrap();
    assert!(run.path().join("cases/beta/ran").is_file());
    assert!(!run.path().join("cases/alpha").exists());
}

pub(super) fn workers_bound_concurrency_and_keep_case_directories_distinct() {
    let run = run_directory();
    let active = AtomicUsize::new(0);
    let peak = AtomicUsize::new(0);
    let names = select_cases(&["four", "three", "two", "one"], None).unwrap();
    run.run_cases(&names, 2, |name, case| {
        let current = active.fetch_add(1, Ordering::SeqCst) + 1;
        peak.fetch_max(current, Ordering::SeqCst);
        case.write("generated", name.as_bytes())?;
        std::thread::sleep(Duration::from_millis(30));
        active.fetch_sub(1, Ordering::SeqCst);
        Ok(())
    })
    .unwrap();
    assert!((1..=2).contains(&peak.load(Ordering::SeqCst)));
    for name in names {
        assert_eq!(
            fs::read(run.path().join("cases").join(name).join("generated")).unwrap(),
            name.as_bytes()
        );
    }
    assert!(run.run_cases(&["unused"], 0, |_, _| Ok(())).is_err());
}

pub(super) fn fixture_staging_and_cleanup_are_owned_and_errors_are_visible() {
    let fixture = tempfile::tempdir().unwrap();
    fs::create_dir(fixture.path().join("nested")).unwrap();
    fs::write(fixture.path().join("first"), b"one").unwrap();
    fs::write(fixture.path().join("nested/second"), b"two").unwrap();
    let sentinel = fixture.path().join("sentinel");
    fs::write(&sentinel, b"keep").unwrap();
    let run = run_directory();
    let root = run.path().to_path_buf();
    let case = run.case("stage").unwrap();
    case.copy(fixture.path(), "fixture").unwrap();
    case.write("fixture/generated", b"three").unwrap();
    assert_eq!(
        fs::read(case.path().join("fixture/nested/second")).unwrap(),
        b"two"
    );
    assert!(
        case.copy(&fixture.path().join("missing"), "missing")
            .unwrap_err()
            .contains("inspect")
    );
    assert!(
        case.write("fixture/first/blocked", b"x")
            .unwrap_err()
            .contains("create parent")
    );
    assert!(case.write("../escape", b"x").is_err());
    drop(run);
    assert!(!root.exists());
    assert_eq!(fs::read(&sentinel).unwrap(), b"keep");
}
