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

#[cfg(test)]
mod tests {
    use std::{ffi::OsStr, panic::catch_unwind, path::Path, process::ExitStatus};

    use super::*;

    #[test]
    fn session_staging_and_commands_set_workdir_flags_and_sysroot() {
        let session = Session::new("pub fn probe() {}\n");
        let input = std::fs::read_to_string(session.directory.path().join("input.rs"))
            .expect("read input.rs");
        assert_eq!(input, "pub fn probe() {}\n");

        let custom = session.command_for("/bin/custom-driver");
        assert_eq!(custom.get_program(), Path::new("/bin/custom-driver"));
        assert_eq!(custom.get_current_dir(), Some(session.directory.path()));
        let expected_base = [
            "input.rs",
            "--crate-name=session",
            "--edition=2024",
            "--crate-type=lib",
            "--emit=metadata",
            "--color=never",
            "-o",
            "session.rmeta",
        ];
        assert_eq!(custom.get_args().collect::<Vec<&OsStr>>(), expected_base);

        let full = session.command();
        assert_eq!(
            full.get_program(),
            Path::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        );
        assert_eq!(full.get_current_dir(), Some(session.directory.path()));
        let full_args: Vec<&OsStr> = full.get_args().collect();
        assert_eq!(&full_args[..expected_base.len()], expected_base);
        assert_eq!(
            &full_args[expected_base.len()..],
            [OsStr::new("--sysroot"), sysroot().as_os_str()]
        );
    }

    #[cfg(unix)]
    fn output(raw_status: i32, out: &[u8], err: &[u8]) -> Output {
        use std::os::unix::process::ExitStatusExt;
        Output {
            status: ExitStatus::from_raw(raw_status),
            stdout: out.to_vec(),
            stderr: err.to_vec(),
        }
    }

    #[cfg(unix)]
    #[test]
    fn assert_failed_and_assert_callback_enforce_status_and_markers() {
        let lossy = output(0, b"out\xff", b"err\xff");
        assert_eq!(stdout(&lossy), "out\u{fffd}");
        assert_eq!(stderr(&lossy), "err\u{fffd}");

        assert_failed(&output(1 << 8, b"", b"error: boom"), "boom");
        assert!(catch_unwind(|| assert_failed(&output(0, b"", b"boom"), "boom")).is_err());
        assert!(catch_unwind(|| assert_failed(&output(1 << 8, b"", b"other"), "boom")).is_err());
        let bad_out = format!("prefix {CALLBACK}");
        assert!(
            catch_unwind(|| assert_failed(&output(1 << 8, bad_out.as_bytes(), b"boom"), "boom"))
                .is_err()
        );
        let bad_err = format!("boom\nnote: {CALLBACK}");
        assert!(
            catch_unwind(|| assert_failed(&output(1 << 8, b"", bad_err.as_bytes()), "boom"))
                .is_err()
        );

        let ok_note = format!("  note: {CALLBACK}\n");
        assert_callback(&output(0, b"", ok_note.as_bytes()));
        assert!(
            catch_unwind(|| assert_callback(&output(1 << 8, b"", ok_note.as_bytes()))).is_err()
        );
        assert!(catch_unwind(|| assert_callback(&output(0, b"", b"note: other"))).is_err());
        let extra = format!("note: {CALLBACK}\nextra");
        assert!(catch_unwind(|| assert_callback(&output(0, b"", extra.as_bytes()))).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn json_diagnostics_parses_stream_and_rejects_invalid_entries() {
        let valid = b"{\"$message_type\":\"diagnostic\",\"code\":1}\n{\"$message_type\":\"diagnostic\",\"code\":2}\n";
        let diags = json_diagnostics(&output(0, b"", valid));
        assert_eq!(diags.len(), 2);
        assert_eq!(diags[1]["code"], 2);

        for bad in [&b""[..], b"not-json\n", b"{\"$message_type\":\"artifact\"}\n"] {
            assert!(catch_unwind(|| json_diagnostics(&output(0, b"", bad))).is_err());
        }
    }
}
