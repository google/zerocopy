// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Check the `anneal-scaffold` command line: writing, drift checks, and the
//! file-handling refusals.

#[path = "cli/path_validation_and_utf8.rs"]
mod path_validation_and_utf8;
#[path = "cli/write_check_and_exit_codes.rs"]
mod write_check_and_exit_codes;

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

fn scaffold() -> Command {
    Command::new(env!("CARGO_BIN_EXE_anneal-scaffold"))
}

fn capture(identities: &[&str]) -> String {
    let bodies: Vec<_> = identities
        .iter()
        .map(|identity| {
            serde_json::json!({
                "identity": identity,
                "arg_count": 1,
                "is_unsafe": false,
                "local_tys": [
                    { "kind": "int", "width": "isize", "signed": false },
                    { "kind": "int", "width": "isize", "signed": false },
                ],
                "blocks": [{ "statements": [{}], "terminator": { "kind": "ret" } }],
            })
        })
        .collect();
    serde_json::json!({
        "schema_version": 5,
        "program": { "mir_profile_version": 1, "bodies": bodies },
    })
    .to_string()
}

struct Dir {
    dir: PathBuf,
}

impl Dir {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir()
            .join(format!("anneal-scaffold-test-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self { dir }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.join(name)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.path(name);
        fs::write(&path, text).unwrap();
        path
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn run(args: &[&Path]) -> Output {
    let mut command = scaffold();
    for arg in args {
        command.arg(arg);
    }
    command.output().unwrap()
}

fn code(output: &Output) -> Option<i32> {
    output.status.code()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn write_then_check_detects_drift_and_reordering() {
    write_check_and_exit_codes::write_then_check_detects_drift_and_reordering();
}

#[test]
fn unusable_captures_exit_one_and_usage_errors_exit_two() {
    write_check_and_exit_codes::unusable_captures_exit_one_and_usage_errors_exit_two();
}

#[test]
fn refuses_parent_components_symlinks_and_non_files() {
    path_validation_and_utf8::refuses_parent_components_symlinks_and_non_files();
}

#[cfg(unix)]
#[test]
fn non_utf8_arguments_are_usage_errors_or_paths() {
    path_validation_and_utf8::non_utf8_arguments_are_usage_errors_or_paths();
}

#[test]
fn refuses_an_output_that_names_the_capture() {
    path_validation_and_utf8::refuses_an_output_that_names_the_capture();
}
