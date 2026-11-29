// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compiler errors, warnings, and early diagnostics, none of which may
//! produce callback evidence on failure.

use super::*;

#[test]
fn parse_errors_preserve_diagnostics_and_fail() {
    let output = Session::new("pub fn broken( {\n").compile();
    assert_failed(&output, "unclosed delimiter");
}

#[test]
fn type_errors_preserve_diagnostics_and_fail() {
    let output = Session::new("pub fn mismatch() -> u8 { \"wrong type\" }\n").compile();
    assert_failed(&output, "E0308");
}

#[test]
fn borrow_errors_preserve_diagnostics_and_fail() {
    let output = Session::new(
        "pub fn conflicting() -> usize {\n\
         let mut value = 0_usize;\n\
         let first = &mut value;\n\
         let second = &mut value;\n\
         *first + *second\n\
         }\n",
    )
    .compile();
    assert_failed(&output, "E0499");
}

#[test]
fn warnings_allow_callback_evidence_until_promoted_to_errors() {
    for json in [false, true] {
        for deny_warnings in [false, true] {
            let session = Session::new("pub fn warning() { let unused_variable = 0; }\n");
            let mut command = session.command();
            if json {
                command.arg("--error-format=json");
            }
            if deny_warnings {
                command.arg("-Dwarnings");
            }
            let output = command.output().expect("run compiler lint session");
            assert!(output.stdout.is_empty(), "{output:?}");
            if deny_warnings {
                assert_failed(&output, "unused variable");
                assert_eq!(output.status.code(), Some(1), "{output:?}");
            } else {
                assert!(output.status.success(), "{output:?}");
            }
            let level = if deny_warnings { "error" } else { "warning" };
            if json {
                let diagnostics = json_diagnostics(&output);
                assert!(
                    diagnostics.iter().any(|diagnostic| {
                        diagnostic["level"] == level
                            && diagnostic["code"]["code"] == "unused_variables"
                    }),
                    "{diagnostics:?}"
                );
                if !deny_warnings {
                    assert_eq!(
                        diagnostics
                            .iter()
                            .filter(|diagnostic| {
                                diagnostic["level"] == "note" && diagnostic["message"] == CALLBACK
                            })
                            .count(),
                        1,
                        "{diagnostics:?}"
                    );
                }
            } else {
                assert!(
                    stderr(&output).contains(&format!("{level}: unused variable")),
                    "{output:?}"
                );
                if !deny_warnings {
                    assert_eq!(stderr(&output).matches(CALLBACK).count(), 1, "{output:?}");
                }
            }
        }
    }
}

#[test]
fn invalid_compiler_options_use_early_diagnostics_without_callback_evidence() {
    for (argument, diagnostic) in [
        ("--unknown-anneal-test-flag", "Unrecognized option"),
        ("--crate-name", "Argument to option 'crate-name' missing"),
    ] {
        for json in [false, true] {
            let session = Session::new("pub fn valid() {}\n");
            let mut command = session.command();
            if json {
                command.arg("--error-format=json");
            }
            let output = command
                .arg(argument)
                .output()
                .expect("run compiler with invalid option");
            assert_failed(&output, diagnostic);
            assert_eq!(output.status.code(), Some(1), "{output:?}");
            assert!(output.stdout.is_empty(), "{output:?}");
            assert!(stderr(&output).starts_with("error: "), "{output:?}");
        }
    }
}

#[test]
fn missing_response_files_use_early_diagnostics_without_callback_evidence() {
    for json in [false, true] {
        let session = Session::new("pub fn valid() {}\n");
        let mut command = session.command();
        if json {
            command.arg("--error-format=json");
        }
        let output = command
            .arg("@missing-response")
            .output()
            .expect("run compiler with missing response file");
        assert_failed(&output, "failed to load argument file");
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert!(stderr(&output).starts_with("error: "), "{output:?}");
        assert!(stderr(&output).contains("missing-response"), "{output:?}");
    }
}

#[test]
fn missing_source_files_preserve_diagnostics_without_callback_evidence() {
    for json in [false, true] {
        let session = Session::new("pub fn valid() {}\n");
        std::fs::remove_file(session.directory.path().join("input.rs"))
            .expect("remove compiler fixture source");
        let mut command = session.command();
        if json {
            command.arg("--error-format=json");
        }
        let output = command.output().expect("run compiler with missing source");
        assert_failed(&output, "couldn't read");
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert!(stderr(&output).contains("input.rs"), "{output:?}");
        if json {
            json_diagnostics(&output);
        }
    }
}

#[test]
fn metadata_output_failures_emit_no_callback_evidence() {
    for json in [false, true] {
        let session = Session::new("pub fn valid() {}\n");
        std::fs::write(
            session.directory.path().join("output-parent"),
            "regular file\n",
        )
        .expect("write regular file in place of output directory");
        let mut command = session.command();
        command.arg("--emit=metadata=output-parent/session.rmeta");
        if json {
            command.arg("--error-format=json");
        }
        let output = command.output().expect("run failing metadata output");
        assert_failed(&output, "output-parent");
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        if json {
            json_diagnostics(&output);
        }
    }
}

#[cfg(unix)]
#[test]
fn non_utf8_arguments_fail_without_panicking_or_callback_evidence() {
    use std::os::unix::ffi::OsStringExt;

    for json in [false, true] {
        let session = Session::new("pub fn valid() {}\n");
        let mut command = session.command();
        if json {
            command.arg("--error-format=json");
        }
        let output = command
            .arg(std::ffi::OsString::from_vec(vec![0xff]))
            .env_remove("RUST_BACKTRACE")
            .output()
            .expect("run compiler with non-UTF-8 argument");
        assert_failed(&output, "compiler argument is not UTF-8");
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert!(stderr(&output).starts_with("error: "), "{output:?}");
        assert!(!stderr(&output).contains("panicked"), "{output:?}");
    }
}

#[cfg(unix)]
#[test]
fn non_utf8_program_names_fail_without_panicking_or_callback_evidence() {
    use std::os::unix::ffi::OsStringExt;
    use std::os::unix::process::CommandExt;

    for json in [false, true] {
        let session = Session::new("pub fn valid() {}\n");
        let mut command = session.command();
        if json {
            command.arg("--error-format=json");
        }
        let output = command
            .arg0(std::ffi::OsString::from_vec(vec![0xff]))
            .env_remove("RUST_BACKTRACE")
            .output()
            .expect("run compiler with non-UTF-8 program name");
        assert_failed(&output, "compiler program name is not UTF-8");
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert!(stderr(&output).starts_with("error: "), "{output:?}");
        assert!(!stderr(&output).contains("panicked"), "{output:?}");
    }
}
