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
