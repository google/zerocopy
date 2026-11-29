// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Information requests, sysroot resolution, compiler artifacts, JSON
//! diagnostics, and compiler panics.

use super::*;

#[test]
fn linker_failure_after_analysis_emits_no_callback_evidence() {
    let session = Session::new("pub fn valid() {}\n");
    let missing_linker: PathBuf = session.directory.path().join("missing-linker");
    for json in [false, true] {
        let mut command = session.command();
        command
            .arg("--emit=link")
            .arg(format!("-Clinker={}", missing_linker.display()))
            .arg("--crate-type=cdylib");
        if json {
            command.arg("--error-format=json");
        }
        let output = command.output().expect("run failing linker session");
        assert_failed(&output, "linker");
        if json {
            json_diagnostics(&output);
        }
    }
}

#[test]
fn compiler_information_is_not_callback_evidence() {
    let session = Session::new("pub fn valid() {}\n");
    let output = session
        .command()
        .arg("--print=sysroot")
        .output()
        .expect("run compiler information request");
    assert_failed(&output, "without reaching a clean analysis callback");
}

#[test]
fn rustc_resolves_sysroot_options_in_response_files() {
    let session = Session::new("pub fn valid() {}\n");
    let sysroot = sysroot();
    std::fs::write(
        session.directory.path().join("options"),
        format!(
            "--sysroot\n{}\ninput.rs\n--crate-type=lib\n\
             --emit=metadata\n-o\nsession.rmeta\n",
            sysroot.display()
        ),
    )
    .expect("write compiler response file");
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(session.directory.path())
        .arg("@options")
        .output()
        .expect("run compiler response file");
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert_callback(&output);
}

#[test]
fn unbundled_driver_requires_an_explicit_sysroot() {
    let session = Session::new("pub fn valid() {}\n");
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(session.directory.path())
        .args([
            "input.rs",
            "--crate-type=lib",
            "--emit=metadata",
            "-o",
            "session.rmeta",
        ])
        .output()
        .expect("run unbundled driver without sysroot");
    assert_failed(&output, "packaged Rust sysroot is missing");
}

#[test]
fn help_and_version_do_not_claim_callback_execution() {
    for option in ["--help", "-h", "--version", "-V"] {
        let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .arg(option)
            .output()
            .expect("run informational command");
        assert!(output.status.success(), "{output:?}");
        assert!(stdout(&output).contains("anneal-rustc-capture"));
        assert!(!stdout(&output).contains(CALLBACK));
    }
}

#[test]
fn explicit_separator_routes_information_requests_to_rustc() {
    for (option, compiler_output) in [
        ("--help", "Usage: rustc"),
        ("--version", "rustc 1.98.0-nightly (f8a08b688 2026-05-30)"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .args(["--", option])
            .output()
            .expect("run compiler information command through separator");
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(stdout(&output).starts_with(compiler_output), "{output:?}");
        assert!(!stdout(&output).contains(CALLBACK), "{output:?}");
        assert!(!stderr(&output).contains(CALLBACK), "{output:?}");
    }
}

#[test]
fn compiler_artifacts_on_stdout_match_rustc_bytes() {
    let session = Session::new("pub fn valid() -> u8 { 42 }\n");
    // Use the build's pinned compiler command when set (Nix supplies a loader
    // wrapper because upstream rustc's host loader is absent from its build
    // sandbox), falling back to `<sysroot>/bin/rustc`.
    let rustc = std::env::var_os("RUSTC")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| sysroot().join("bin/rustc"));
    let version = Command::new(&rustc)
        .arg("--version")
        .output()
        .expect("run the pinned build compiler");
    assert!(version.status.success(), "{version:?}");
    assert_eq!(
        stdout(&version).trim(),
        "rustc 1.98.0-nightly (f8a08b688 2026-05-30)"
    );
    for emission in ["--emit=asm=-", "--emit=llvm-ir=-", "--emit=obj=-"] {
        let expected = session
            .command_for(&rustc)
            .arg(emission)
            .output()
            .expect("run rustc with artifact on stdout");
        assert!(expected.status.success(), "{expected:?}");
        assert!(!expected.stdout.is_empty(), "{expected:?}");
        let output = session
            .command()
            .arg(emission)
            .output()
            .expect("run capture driver with artifact on stdout");
        assert_callback(&output);
        assert_eq!(output.stdout, expected.stdout, "{emission}");
    }
}

#[test]
fn successful_json_compilation_emits_a_callback_note() {
    let output = Session::new("pub fn valid() {}\n")
        .command()
        .arg("--error-format=json")
        .output()
        .expect("run capture driver with JSON diagnostics");
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    let diagnostics = json_diagnostics(&output);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0]["level"], "note");
    assert_eq!(diagnostics[0]["message"], CALLBACK);
}

#[test]
fn json_compile_failures_contain_only_compiler_diagnostics() {
    for (source, diagnostic) in [
        ("pub fn broken( {\n", "unclosed delimiter"),
        ("pub fn mismatch() -> u8 { \"wrong type\" }\n", "E0308"),
    ] {
        let output = Session::new(source)
            .command()
            .arg("--error-format=json")
            .output()
            .expect("run failing compiler session with JSON diagnostics");
        assert_failed(&output, diagnostic);
        json_diagnostics(&output);
    }
}

#[test]
fn missing_packaged_sysroot_preserves_json_diagnostic_format() {
    let session = Session::new("pub fn valid() {}\n");
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(session.directory.path())
        .args(["input.rs", "--crate-type=lib", "--error-format=json"])
        .output()
        .expect("run unbundled driver with JSON diagnostics");
    assert_failed(&output, "packaged Rust sysroot is missing");
    json_diagnostics(&output);
}

#[test]
fn information_without_analysis_preserves_json_diagnostic_format() {
    let output = Session::new("pub fn valid() {}\n")
        .command()
        .args(["--print=sysroot", "--error-format=json"])
        .output()
        .expect("run compiler information request with JSON diagnostics");
    assert_failed(&output, "without reaching a clean analysis callback");
    json_diagnostics(&output);
}

#[test]
fn compiler_panics_use_rustcs_ice_hook() {
    let output = Session::new("pub fn mismatch() -> u8 { \"wrong type\" }\n")
        .command()
        .arg("-Ztreat-err-as-bug=1")
        .env("RUST_BACKTRACE", "0")
        .env("RUSTC_ICE", "0")
        .output()
        .expect("run compiler with error promoted to an ICE");
    assert_failed(&output, "the compiler unexpectedly panicked");
    let diagnostics = stderr(&output);
    assert!(
        diagnostics.contains("https://github.com/google/zerocopy/issues/new?template=anneal.yml"),
        "{diagnostics}"
    );
    assert!(diagnostics.contains("f8a08b688"), "{diagnostics}");
    assert!(
        diagnostics.contains("query stack during panic"),
        "{diagnostics}"
    );
}
