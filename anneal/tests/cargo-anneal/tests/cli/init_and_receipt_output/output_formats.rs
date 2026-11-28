// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `verify` output formats and broken pipes.

use super::*;

#[test]
fn default_verify_format_is_human_and_format_json_never_emits_ansi() {
    use std::fs;

    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    fs::write(&request, b"not JSON\n").unwrap();

    // 1. Default invocation (`--format` omitted) emits human `[FAIL]` card with
    //    zero ANSI on non-TTY pipes even when `CI=true`.
    let mut default_cmd = command(Route::Direct, project.path());
    default_cmd
        .env_remove("CARGO_TERM_COLOR")
        .env_remove("CLICOLOR_FORCE")
        .env_remove("FORCE_COLOR")
        .env("CI", "true")
        .args(["verify", "--request"])
        .arg(&request);
    #[cfg(not(feature = "setup"))]
    default_cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let default_out = default_cmd.output().unwrap();
    assert_result(
        &default_out,
        1,
        "[FAIL] VERIFICATION FAILED (unsupported in phase `request`, exit 1)",
        "",
    );
    let default_stdout = String::from_utf8(default_out.stdout).unwrap();
    assert!(
        !default_stdout.contains('\x1b'),
        "non-TTY pipe must omit ANSI even when CI=true:\n{default_stdout}"
    );
    assert!(!default_stdout.contains("[OK]"), "{default_stdout}");

    // 2. `--color always` styles human cards with SGR, while
    //    `--format json --color always` remains pure RFC 8259 JSON with zero
    //    ANSI escapes.
    let mut colored_human = command(Route::Direct, project.path());
    colored_human.args(["--color", "always", "verify", "--request"]).arg(&request);
    #[cfg(not(feature = "setup"))]
    colored_human.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let colored_out = colored_human.output().unwrap();
    let colored_stdout = String::from_utf8(colored_out.stdout).unwrap();
    assert!(colored_stdout.contains("\x1b[1;31m[FAIL]\x1b[0m"), "{colored_stdout}");

    let mut colored_json = command(Route::Direct, project.path());
    colored_json
        .args(["--color", "always", "verify", "--format", "json", "--request"])
        .arg(&request);
    #[cfg(not(feature = "setup"))]
    colored_json.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let json_out = colored_json.output().unwrap();
    assert_eq!(json_out.status.code(), Some(1));
    assert!(!json_out.stdout.contains(&0x1b), "JSON stdout must never contain ESC");
    let parsed: serde_json::Value = serde_json::from_slice(&json_out.stdout).unwrap();
    assert_eq!(parsed["schema_version"], 3);
    assert_eq!(parsed["status"], "unsupported");

    // 3. `--format auto` resolves to JSON when stdout is piped.
    let mut auto_cmd = command(Route::Direct, project.path());
    auto_cmd.args(["verify", "--format", "auto", "--request"]).arg(&request);
    #[cfg(not(feature = "setup"))]
    auto_cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let auto_out = auto_cmd.output().unwrap();
    assert_eq!(auto_out.status.code(), Some(1));
    let auto_parsed: serde_json::Value = serde_json::from_slice(&auto_out.stdout).unwrap();
    assert_eq!(auto_parsed["schema_version"], 3);
}

#[cfg(unix)]
#[test]
fn broken_pipe_exits_cleanly_and_preserves_nonzero_verify_exit_codes() {
    use std::fs;

    let project = tempfile::tempdir().unwrap();
    let binary = Path::new(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"));
    let request = project.path().join("bad-request.json");
    fs::write(&request, b"not JSON\n").unwrap();
    let missing_tmp = project.path().join("missing-tmp");

    // 1. `cargo-anneal skill | true`: closed read end triggers `EPIPE`;
    //    `computed_exit == 0` -> exits `0` with zero panic diagnostics on
    //    stderr.
    let skill_rc = project.path().join("skill.rc");
    let skill_pipe = Command::new("/bin/sh")
        .arg("-c")
        .arg("(\"$1\" skill 2>\"$2\"; printf '%d' \"$?\" > \"$3\") | true")
        .arg("sh")
        .arg(binary)
        .arg(project.path().join("skill.stderr"))
        .arg(&skill_rc)
        .output()
        .unwrap();
    assert!(skill_pipe.status.success(), "{skill_pipe:?}");
    assert_eq!(fs::read_to_string(&skill_rc).unwrap(), "0");
    assert!(fs::read(project.path().join("skill.stderr")).unwrap().is_empty());

    // 2. Failing `verify` (`exit 1` and `exit 2`) with an immediately closed
    //    stdout pipe preserves its exact non-zero exit code (`1` or `2`, never
    //    `0` or `101`) and still writes `--receipt-out` atomically before exit.
    let receipt_one = project.path().join("pipe-exit1.json");
    #[cfg(feature = "setup")]
    let extra = "";
    #[cfg(not(feature = "setup"))]
    let extra = "--capture cap --sysroot sys --lean lean";

    let verify_exit1 = Command::new("/bin/sh")
        .arg("-c")
        .arg(format!(
            "(\"$1\" verify --request \"$2\" --receipt-out \"$3\" {extra}; printf '%d' \"$?\" > \"$4\") | true"
        ))
        .arg("sh")
        .arg(binary)
        .arg(&request)
        .arg(&receipt_one)
        .arg(project.path().join("rc1.txt"))
        .output()
        .unwrap();
    assert!(verify_exit1.status.success());
    assert_eq!(fs::read_to_string(project.path().join("rc1.txt")).unwrap(), "1");
    let rec1: serde_json::Value = serde_json::from_slice(&fs::read(&receipt_one).unwrap()).unwrap();
    assert_eq!(rec1["status"], "unsupported");

    let verify_exit2 = Command::new("/bin/sh")
        .arg("-c")
        .arg(format!(
            "(TMPDIR=\"$3\" \"$1\" verify --request \"$2\" {extra}; printf '%d' \"$?\" > \"$4\") | true"
        ))
        .arg("sh")
        .arg(binary)
        .arg(&request)
        .arg(&missing_tmp)
        .arg(project.path().join("rc2.txt"))
        .output()
        .unwrap();
    assert!(verify_exit2.status.success());
    assert_eq!(fs::read_to_string(project.path().join("rc2.txt")).unwrap(), "2");
}
