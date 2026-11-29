// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Exercise compiler work through the private driver boundary.

use std::path::PathBuf;
use std::process::{Command, Output};

use anneal_testkit::default_rust_sysroot;

fn sysroot() -> PathBuf {
    default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

const CALLBACK: &str =
    "anneal-rustc-capture: compiler analysis callback reached; verification not performed";

struct Session {
    directory: tempfile::TempDir,
}

impl Session {
    fn new(source: &str) -> Self {
        let directory = tempfile::tempdir().expect("create compiler fixture");
        std::fs::write(directory.path().join("input.rs"), source).expect("write compiler fixture");
        Self { directory }
    }

    fn command_for(&self, executable: impl AsRef<std::ffi::OsStr>) -> Command {
        let mut command = Command::new(executable);
        command.current_dir(self.directory.path()).args([
            "input.rs",
            "--crate-name=session",
            "--edition=2024",
            "--crate-type=lib",
            "--emit=metadata",
            "--color=never",
            "-o",
            "session.rmeta",
        ]);
        command
    }

    fn command(&self) -> Command {
        let mut command = self.command_for(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
        command.arg("--sysroot").arg(sysroot());
        command
    }

    fn compile(&self) -> Output {
        self.command().output().expect("run capture driver")
    }
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn assert_failed(output: &Output, diagnostic: &str) {
    assert!(!output.status.success(), "unexpected success: {output:?}");
    assert!(stderr(output).contains(diagnostic), "{output:?}");
    assert!(!stdout(output).contains(CALLBACK), "{output:?}");
    assert!(!stderr(output).contains(CALLBACK), "{output:?}");
}

fn assert_callback(output: &Output) {
    assert!(output.status.success(), "{output:?}");
    assert_eq!(stderr(output).trim(), format!("note: {CALLBACK}"));
}

fn json_diagnostics(output: &Output) -> Vec<serde_json::Value> {
    let diagnostics: Vec<serde_json::Value> = stderr(output)
        .lines()
        .map(|line| serde_json::from_str(line).expect("JSON diagnostic line"))
        .collect();
    assert!(!diagnostics.is_empty(), "{output:?}");
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| diagnostic["$message_type"] == "diagnostic"),
        "{diagnostics:?}"
    );
    diagnostics
}

#[test]
fn compiler_arguments_reach_analysis_outside_the_checkout() {
    let session = Session::new(
        "#[cfg(not(anneal_driver_test))] compile_error!(\"missing compiler cfg\");\n\
         pub async fn edition_probe() -> u8 { 42 }\n",
    );
    let output = session
        .command()
        .args(["--cfg", "anneal_driver_test"])
        .output()
        .expect("run configured capture driver");
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert_callback(&output);
    assert!(
        std::fs::metadata(session.directory.path().join("session.rmeta"))
            .expect("compiler metadata output")
            .len()
            > 0
    );
}

#[path = "compiler_session/diagnostics.rs"]
mod diagnostics;
#[path = "compiler_session/information.rs"]
mod information;
