// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Path-safety regressions for the test kit's fixture writes, copies,
//! command logs, and outcome and evidence links.
//!
//! This file holds the command-log and link tests, including the two
//! subprocess fixtures that their parent tests run by exact name.
//! `writes_and_hard_links` and `link_rejection` hold the other tests.

#![allow(dead_code)]

use std::fs;
use std::time::Duration;

use anneal_testkit::{Invocation, RunDirectory, write_json};

#[path = "support_paths/link_rejection.rs"]
mod link_rejection;
#[path = "support_paths/writes_and_hard_links.rs"]
mod writes_and_hard_links;

fn run_directory() -> RunDirectory {
    RunDirectory::new("fixture-path-regression", Duration::from_secs(2)).unwrap()
}

#[test]
fn command_logs_do_not_reuse_existing_fixture_directories() {
    let run = run_directory();
    let mut case = run.case("existing-logs").unwrap();
    case.write("commands/0000/stdout", b"keep").unwrap();
    let missing = case.path().join("missing-tool");
    let error = case.run(&Invocation::new(missing, &[])).unwrap_err();
    assert!(error.contains("commands/0000"), "{error}");
    assert_eq!(
        fs::read(case.path().join("commands/0000/stdout")).unwrap(),
        b"keep"
    );
    assert!(!case.path().join("commands/0000/invocation.json").exists());
}

#[cfg(unix)]
#[test]
fn command_logs_reject_linked_roots_and_preexisting_output_links() {
    use std::os::unix::fs::symlink;

    for linked_log_root in [false, true] {
        let outside = tempfile::tempdir().unwrap();
        fs::write(outside.path().join("sentinel"), b"keep").unwrap();
        let run = run_directory();
        let mut case = run.case("linked-logs").unwrap();
        if linked_log_root {
            symlink(outside.path(), case.path().join("commands")).unwrap();
        } else {
            fs::create_dir_all(case.path().join("commands/0000")).unwrap();
            symlink(
                outside.path().join("sentinel"),
                case.path().join("commands/0000/stdout"),
            )
            .unwrap();
        }
        let missing = case.path().join("missing-tool");
        let error = case.run(&Invocation::new(missing, &[])).unwrap_err();
        assert!(error.contains("commands"), "{error}");
        assert_eq!(fs::read(outside.path().join("sentinel")).unwrap(), b"keep");
        assert!(!outside.path().join("0000").exists());
        assert!(!case.path().join("commands/0000/invocation.json").exists());
    }
}

#[cfg(unix)]
#[test]
fn child_created_outcome_links_preserve_the_target_and_process_status() {
    let outside = tempfile::tempdir().unwrap();
    let sentinel = outside.path().join("sentinel");
    fs::write(&sentinel, b"keep").unwrap();
    let run = run_directory();
    let mut case = run.case("child-outcome-link").unwrap();
    let mut invocation = Invocation::new(
        std::env::current_exe().unwrap(),
        &["--exact", "outcome_link_child_fixture", "--ignored"],
    );
    invocation.environment.insert(
        "ANNEAL_FIXTURE_OUTCOME_TARGET".into(),
        sentinel.to_str().unwrap().into(),
    );
    let error = case.run(&invocation).unwrap_err();
    assert!(
        error.contains("child exited") && error.contains("23"),
        "{error}"
    );
    assert!(error.contains("retain process outcome"), "{error}");
    assert!(error.contains("symlink"), "{error}");
    assert_eq!(fs::read(sentinel).unwrap(), b"keep");
}

#[cfg(unix)]
#[test]
#[ignore = "internal subprocess fixture"]
fn outcome_link_child_fixture() {
    std::os::unix::fs::symlink(
        std::env::var_os("ANNEAL_FIXTURE_OUTCOME_TARGET").unwrap(),
        "commands/0000/outcome.json",
    )
    .unwrap();
    std::process::exit(23);
}

#[test]
fn child_created_outcome_hard_links_preserve_external_files_and_status() {
    let outside = tempfile::tempdir().unwrap();
    let sentinel = outside.path().join("sentinel");
    fs::write(&sentinel, b"keep").unwrap();
    let run = run_directory();
    let mut case = run.case("child-outcome-hard-link").unwrap();
    let mut invocation = Invocation::new(
        std::env::current_exe().unwrap(),
        &["--exact", "outcome_hard_link_child_fixture", "--ignored"],
    );
    invocation.environment.insert(
        "ANNEAL_FIXTURE_OUTCOME_TARGET".into(),
        sentinel.to_str().unwrap().into(),
    );

    let outcome = case.run(&invocation).unwrap();

    outcome.expect_code(23).unwrap();
    assert_eq!(fs::read(sentinel).unwrap(), b"keep");
    let metadata: serde_json::Value =
        serde_json::from_slice(&fs::read(case.path().join("commands/0000/outcome.json")).unwrap())
            .unwrap();
    assert_eq!(metadata["kind"], "exited");
    assert_eq!(metadata["code"], 23);
}

#[test]
#[ignore = "internal subprocess fixture"]
fn outcome_hard_link_child_fixture() {
    fs::hard_link(
        std::env::var_os("ANNEAL_FIXTURE_OUTCOME_TARGET").unwrap(),
        "commands/0000/outcome.json",
    )
    .unwrap();
    std::process::exit(23);
}

#[cfg(unix)]
#[test]
fn run_evidence_links_do_not_overwrite_targets_or_hide_the_failure() {
    use std::os::unix::fs::symlink;

    let outside = tempfile::tempdir().unwrap();
    let sentinel = outside.path().join("sentinel");
    fs::write(&sentinel, b"keep").unwrap();
    let run = run_directory();
    let root = run.path().to_path_buf();
    symlink(&sentinel, root.join("summary.json")).unwrap();
    symlink(&sentinel, root.join("failure.txt")).unwrap();
    let json_error = write_json(
        &root.join("summary.json"),
        &serde_json::json!({"result": "changed"}),
    )
    .unwrap_err();
    assert!(json_error.contains("symlink"), "{json_error}");
    let error = run
        .finish(Err("original failure".into()), None)
        .unwrap_err();
    assert!(error.contains("original failure"), "{error}");
    assert!(error.contains("retain failure text"), "{error}");
    assert!(error.contains("symlink"), "{error}");
    assert!(error.contains("evidence retained at"), "{error}");
    assert_eq!(fs::read(sentinel).unwrap(), b"keep");
    fs::remove_dir_all(root).unwrap();
}
