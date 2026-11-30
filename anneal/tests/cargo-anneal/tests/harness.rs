// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Exercises runner failures without requiring installed Rust or Lean tools.

#[path = "harness/execution_and_timeouts.rs"]
mod execution_and_timeouts;
#[path = "harness/staging_and_concurrency.rs"]
mod staging_and_concurrency;

use std::{fs, io::Write, time::Duration};

use anneal_testkit::{Invocation, RunDirectory};

fn run_directory() -> RunDirectory {
    RunDirectory::new("runner-test-revision", Duration::from_secs(10)).unwrap()
}

fn helper(mode: &str) -> Invocation {
    let mut invocation = Invocation::new(
        std::env::current_exe().unwrap(),
        &["--exact", "child_fixture", "--ignored", "--nocapture"],
    );
    invocation
        .environment
        .insert("ANNEAL_CHILD_FIXTURE".into(), mode.into());
    invocation
}

// This is a subprocess fixture, invoked explicitly by the runner tests. It
// exits directly so the test runner cannot convert its exit code or raw bytes.
#[test]
#[ignore = "internal subprocess fixture"]
fn child_fixture() {
    match std::env::var("ANNEAL_CHILD_FIXTURE").unwrap().as_str() {
        "failure" => {
            std::io::stdout().write_all(b"raw stdout\xff\n").unwrap();
            std::io::stderr().write_all(b"raw stderr\xfe\n").unwrap();
            std::process::exit(23);
        }
        "retention-failure" => {
            fs::create_dir("commands/0000/outcome.json").unwrap();
            std::process::exit(23);
        }
        "environment" => {
            assert_eq!(std::env::var("KEPT").unwrap(), "yes");
            assert!(std::env::var_os("HOME").is_none());
            assert!(std::env::var_os("RUSTC_WRAPPER").is_none());
            assert!(std::env::args().any(|arg| arg == "argument with spaces"));
            assert_eq!(
                fs::read("input/argument with spaces").unwrap(),
                b"case input"
            );
            println!("cwd={}", std::env::current_dir().unwrap().display());
        }
        "slow" => {
            eprintln!("slow child started");
            std::thread::sleep(Duration::from_secs(60));
        }
        mode => panic!("unknown child fixture {mode}"),
    }
}

#[test]
fn discovery_selection_and_empty_selection_are_explicit() {
    staging_and_concurrency::discovery_selection_and_empty_selection_are_explicit();
}

#[test]
fn workers_bound_concurrency_and_keep_case_directories_distinct() {
    staging_and_concurrency::workers_bound_concurrency_and_keep_case_directories_distinct();
}

#[test]
fn fixture_staging_and_cleanup_are_owned_and_errors_are_visible() {
    staging_and_concurrency::fixture_staging_and_cleanup_are_owned_and_errors_are_visible();
}

#[test]
fn runner_preserves_launch_failures_and_raw_child_output() {
    execution_and_timeouts::runner_preserves_launch_failures_and_raw_child_output();
}

#[test]
fn requested_environment_and_working_directory_reach_the_child() {
    execution_and_timeouts::requested_environment_and_working_directory_reach_the_child();
}

#[test]
fn timeout_fails_visibly_and_retains_available_output() {
    execution_and_timeouts::timeout_fails_visibly_and_retains_available_output();
}

#[test]
fn retention_failure_does_not_hide_the_original_failure() {
    execution_and_timeouts::retention_failure_does_not_hide_the_original_failure();
}

#[cfg(test)]
mod tests {
    use std::ffi::{OsStr, OsString};

    use super::*;

    #[test]
    fn run_directory_creates_unique_directories_with_revision_and_timeout() {
        let (run1, run2) = (run_directory(), run_directory());
        let (p1, p2) = (run1.path().to_path_buf(), run2.path().to_path_buf());
        assert_ne!(p1, p2);
        assert!(p1.is_dir() && p2.is_dir() && p1.is_absolute());

        let meta: serde_json::Value =
            serde_json::from_slice(&fs::read(p1.join("run.json")).expect("read run.json"))
                .expect("parse run.json");
        assert_eq!(meta["source_revision_supplied_by_caller"], "runner-test-revision");
        assert_eq!(meta["original_run_root"], p1.to_string_lossy().as_ref());
        assert_eq!(meta["process_timeout_seconds"], 10.0);

        drop((run1, run2));
        assert!(!p1.exists() && !p2.exists());
    }

    #[test]
    fn helper_targets_current_exe_with_child_fixture_args_and_mode_env() {
        let inv_fail = helper("failure");
        let inv_env = helper("environment");
        assert_eq!(inv_fail.executable, std::env::current_exe().expect("current_exe"));
        let args: Vec<&OsStr> = inv_fail.arguments.iter().map(AsRef::as_ref).collect();
        assert_eq!(args, ["--exact", "child_fixture", "--ignored", "--nocapture"]);
        assert_eq!(inv_fail.environment.len(), 1);
        assert_eq!(
            inv_fail.environment.get(OsStr::new("ANNEAL_CHILD_FIXTURE")),
            Some(&OsString::from("failure"))
        );
        assert_eq!(
            inv_env.environment.get(OsStr::new("ANNEAL_CHILD_FIXTURE")),
            Some(&OsString::from("environment"))
        );
    }
}
