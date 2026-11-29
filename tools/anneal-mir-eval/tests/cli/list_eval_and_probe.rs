// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Root CLI integration test covering `list`, `eval`, `probe`, and exit codes.

use super::*;

pub(super) fn cli_list_eval_probe_and_exit_codes() {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    let dir =
        TempDir(std::env::temp_dir().join(format!("anneal-mir-eval-cli-{}", std::process::id())));
    fs::create_dir_all(&dir.0).unwrap();
    let json_path = dir.0.join("program.json");
    fs::write(&json_path, fixture_program_json()).unwrap();
    let path_str = json_path.to_str().unwrap();

    // `list`
    let list_out = Command::new(bin_path()).args(["list", path_str]).output().unwrap();
    assert!(list_out.status.success());
    let list_stdout = String::from_utf8_lossy(&list_out.stdout);
    assert!(list_stdout.contains("demo::add(u32, u32) -> u32"));
    assert!(list_stdout.contains("demo::div(u32, u32) -> u32"));

    // `eval` success -> exit 0 (using suffix body name without rust-path-v1::)
    let eval_ok = Command::new(bin_path())
        .args(["eval", path_str, "--body", "demo::add", "--arg", "30", "--arg", "12", "--trace"])
        .output()
        .unwrap();
    assert!(eval_ok.status.success());
    let ok_stdout = String::from_utf8_lossy(&eval_ok.stdout);
    assert!(ok_stdout.contains("RETURNED 42u32"));
    assert!(ok_stdout.contains("assign(_0)"));

    // `eval` JSON encodes scalar bits as canonical decimal string
    let eval_json = Command::new(bin_path())
        .args([
            "eval",
            path_str,
            "--body",
            "rust-path-v1::demo::add",
            "--arg",
            "30",
            "--arg",
            "12",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(eval_json.status.success());
    let json_stdout = String::from_utf8_lossy(&eval_json.stdout);
    assert!(json_stdout.contains("\"bits\": \"42\""));

    // `eval` UB -> exit 2
    let eval_ub = Command::new(bin_path())
        .args(["eval", path_str, "--body", "demo::div", "--arg", "10", "--arg", "0", "--json"])
        .output()
        .unwrap();
    assert_eq!(eval_ub.status.code(), Some(2));
    let ub_stdout = String::from_utf8_lossy(&eval_ub.stdout);
    assert!(ub_stdout.contains("\"kind\": \"undefined\""));

    // `eval` Unsupported -> exit 3
    let eval_unsup =
        Command::new(bin_path()).args(["eval", path_str, "--body", "2"]).output().unwrap();
    assert_eq!(eval_unsup.status.code(), Some(3));

    // `probe` clean body -> exit 0 and text line reports
    // `unsupported_param_shape=false`
    let probe_ok = Command::new(bin_path())
        .args(["probe", path_str, "--body", "demo::add", "--cases", "32"])
        .output()
        .unwrap();
    assert!(probe_ok.status.success());
    let probe_ok_stdout = String::from_utf8_lossy(&probe_ok.stdout);
    assert!(
        probe_ok_stdout.contains("unsupported_param_shape=false"),
        "expected unsupported_param_shape=false in stdout: {probe_ok_stdout}"
    );

    // `probe` div body -> exit 2 with counterexample
    let probe_ub = Command::new(bin_path())
        .args(["probe", path_str, "--body", "demo::div", "--cases", "32"])
        .output()
        .unwrap();
    assert_eq!(probe_ub.status.code(), Some(2));
    let probe_stdout = String::from_utf8_lossy(&probe_ub.stdout);
    assert!(probe_stdout.contains("COUNTEREXAMPLE"));

    // `probe` unsupported body -> exit 3
    let probe_unsup = Command::new(bin_path())
        .args(["probe", path_str, "--body", "demo::unmodeled", "--cases", "4"])
        .output()
        .unwrap();
    assert_eq!(probe_unsup.status.code(), Some(3));

    // `probe` rejects conflicting `--all` and `--body` flags -> exit 1
    let probe_conflict = Command::new(bin_path())
        .args(["probe", path_str, "--all", "--body", "demo::add"])
        .output()
        .unwrap();
    assert_eq!(probe_conflict.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&probe_conflict.stderr).contains("cannot combine --all"));

    // Unknown subcommand -> exit 1
    let bad_cmd = Command::new(bin_path()).args(["bogus"]).output().unwrap();
    assert_eq!(bad_cmd.status.code(), Some(1));
}
