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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scaffold_run_code_and_stderr_handle_cli_invocations() {
        let cmd = scaffold();
        assert_eq!(cmd.get_program(), env!("CARGO_BIN_EXE_anneal-scaffold"));
        assert!(cmd.get_args().next().is_none());

        let help = run(&[Path::new("--help")]);
        assert_eq!(code(&help), Some(0));
        assert_eq!(stderr(&help), "");

        let bad = run(&[Path::new("--unknown-flag")]);
        assert_eq!(code(&bad), Some(2));
        assert!(stderr(&bad).contains("unknown argument"));
    }

    #[cfg(unix)]
    #[test]
    fn stderr_decodes_non_utf8_bytes_lossily() {
        use std::{os::unix::process::ExitStatusExt, process::ExitStatus};

        let out = Output {
            status: ExitStatus::from_raw(1 << 8),
            stdout: Vec::new(),
            stderr: b"err:\xff".to_vec(),
        };
        assert_eq!(code(&out), Some(1));
        assert_eq!(stderr(&out), "err:\u{fffd}");
    }

    #[test]
    fn capture_builds_expected_schema_v5_json_payloads() {
        let empty: serde_json::Value = serde_json::from_str(&capture(&[])).unwrap();
        assert_eq!(empty["schema_version"], 5);
        assert_eq!(empty["program"]["mir_profile_version"], 1);
        assert_eq!(empty["program"]["bodies"], serde_json::json!([]));

        let populated: serde_json::Value =
            serde_json::from_str(&capture(&["crate::alpha", "crate::beta"])).unwrap();
        let bodies = populated["program"]["bodies"].as_array().unwrap();
        assert_eq!(bodies.len(), 2);
        assert_eq!(bodies[0]["identity"], "crate::alpha");
        assert_eq!(bodies[1]["identity"], "crate::beta");
        assert_eq!(bodies[0]["arg_count"], 1);
        assert_eq!(bodies[0]["is_unsafe"], false);
        assert_eq!(bodies[0]["local_tys"].as_array().unwrap().len(), 2);
        assert_eq!(bodies[0]["blocks"][0]["terminator"]["kind"], "ret");
    }

    #[test]
    fn dir_creates_clears_stale_writes_files_and_cleans_up_on_drop() {
        let d1 = Dir::new("unit-one");
        let d2 = Dir::new("unit-two");
        assert_ne!(d1.dir, d2.dir);
        assert!(d1.dir.is_dir());
        assert_eq!(
            d1.dir.file_name().unwrap().to_str().unwrap(),
            format!("anneal-scaffold-test-{}-unit-one", std::process::id())
        );

        let expected_path = d1.path("nested.txt");
        assert_eq!(expected_path, d1.dir.join("nested.txt"));
        let written = d1.write("nested.txt", "scaffold-body");
        assert_eq!(written, expected_path);
        assert_eq!(fs::read_to_string(&written).unwrap(), "scaffold-body");

        let saved_dir = d1.dir.clone();
        drop(d1);
        assert!(!saved_dir.exists());

        fs::create_dir_all(&saved_dir).unwrap();
        fs::write(saved_dir.join("stale.txt"), "old").unwrap();
        let recreated = Dir::new("unit-one");
        assert!(!recreated.path("stale.txt").exists());
    }
}
