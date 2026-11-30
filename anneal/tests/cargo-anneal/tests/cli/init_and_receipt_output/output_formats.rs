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

const U: &str = "--allow-unsandboxed-elaboration";

fn run_out(d: &Path, rt: Route, args: &str, env: &[(&str, &str)]) -> Output {
    let mut c = command(rt, d);
    c.env_remove("NO_COLOR").env_remove("TERM");
    for &(k, v) in env {
        c.env(k, v);
    }
    c.arg("verify").args(args.split(' ')).args(["--request", "bad.json"]);
    if !cfg!(feature = "setup") {
        c.args(["--capture", "c", "--sysroot", "s", "--lean", "l"]);
    }
    c.output().unwrap()
}

fn bad_req() -> tempfile::TempDir {
    let p = tempfile::tempdir().unwrap();
    std::fs::write(p.path().join("bad.json"), b"not JSON\n").unwrap();
    p
}

fn jv(b: &[u8]) -> serde_json::Value {
    serde_json::from_slice(b).unwrap()
}

#[test]
fn output_color_precedence_and_env_matrix() {
    let p = bad_req();
    let d = p.path();
    let all = [("CARGO_TERM_COLOR", "always"), ("CLICOLOR_FORCE", "1"), ("FORCE_COLOR", "1")];
    for (fl, ev) in [
        ("--color never", &all[..]),
        ("--color auto", &[("CARGO_TERM_COLOR", "NEVER"), ("CLICOLOR_FORCE", "1")]),
        ("--color auto", &[("NO_COLOR", "1"), ("CLICOLOR_FORCE", "1")]),
        ("--color auto", &[("TERM", "dumb"), ("FORCE_COLOR", "1")]),
        ("--color auto", &[("CLICOLOR_FORCE", "0"), ("FORCE_COLOR", "0")]),
    ] {
        let o = run_out(d, Route::Direct, &format!("{U} {fl}"), ev);
        assert_eq!(o.status.code(), Some(1));
        assert!(!o.stdout.contains(&0x1b) && !o.stderr.contains(&0x1b));
    }
    for ev in [
        &[("CARGO_TERM_COLOR", "ALWAYS"), ("NO_COLOR", "1"), ("TERM", "dumb")][..],
        &[("NO_COLOR", ""), ("CLICOLOR_FORCE", "1")],
        &[("FORCE_COLOR", "1")],
    ] {
        let o = run_out(d, Route::Direct, U, ev);
        let (so, se) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        assert!(o.status.code() == Some(1) && so.contains("\x1b[1;31m[FAIL]\x1b[0m"));
        assert!(se.contains("\x1b[1;33mWARNING:") && se.contains("TAINTED\x1b[0m"));
    }
    let j = run_out(d, Route::Direct, "--format json --receipt-out rec.json", &all);
    let (v, f) = (jv(&j.stdout), jv(&std::fs::read(d.join("rec.json")).unwrap()));
    assert_eq!((j.status.code(), j.stdout.contains(&0x1b), &f), (Some(1), false, &v));
    assert!(v["schema_version"] == 3 && v["status"] == "unsupported");
}

#[test]
fn output_formats_cli_rejects_invalid_and_quiet_parity_via_cargo() {
    let p = bad_req();
    let d = p.path();
    for rt in [Route::Direct, Route::Cargo] {
        for (a, pat) in [
            ("verify --format bogus", "invalid value 'bogus' for '--format <FORMAT>'"),
            ("--color bogus verify", "invalid value 'bogus' for '--color <WHEN>'"),
            ("-q --verbose verify", "cannot be used with"),
        ] {
            let o = command(rt, d).args(a.split(' ')).output().unwrap();
            assert!(o.status.code() == Some(2) && o.stdout.is_empty());
            assert!(String::from_utf8_lossy(&o.stderr).contains(pat));
        }
        let rec_human = format!("rec-human-{rt:?}.json");
        let qh = run_out(d, rt, &format!("-q --format human {U} --receipt-out {rec_human}"), &[]);
        let hs = String::from_utf8_lossy(&qh.stdout);
        assert_eq!(qh.status.code(), Some(1));
        assert!(hs.contains("[TAINTED RUN: unsandboxed_elaboration]") && !hs.contains("  Detail"));
        assert!(hs.contains("! TAINT    : unsandboxed_elaboration") && !hs.contains("  Receipt"));
        let hr = jv(&std::fs::read(d.join(&rec_human)).unwrap());
        assert_eq!(
            (hr["schema_version"].as_u64(), hr["status"].as_str(), hr["phase"].as_str()),
            (Some(3), Some("unsupported"), Some("request"))
        );
        assert_eq!(hr["taint_reasons"], serde_json::json!(["unsandboxed_elaboration"]));
        let rec_json = format!("rec-json-{rt:?}.json");
        let qj =
            run_out(d, rt, &format!("--quiet --format json {U} --receipt-out {rec_json}"), &[]);
        let v = jv(&qj.stdout);
        assert_eq!((qj.status.code(), v["status"].as_str()), (Some(1), Some("unsupported")));
        assert!(v["phase"] == "request" && jv(&std::fs::read(d.join(&rec_json)).unwrap()) == v);
        assert_eq!(v["taint_reasons"], serde_json::json!(["unsandboxed_elaboration"]));
    }
}

#[cfg(unix)]
#[test]
fn output_broken_pipe_json_and_stdout_write_failure() {
    use std::fs;
    let p = bad_req();
    let d = p.path();
    let ex = if cfg!(feature = "setup") { "" } else { "--capture c --sysroot s --lean l" };
    let sh = format!(
        "(\"$1\" anneal verify --format json --request bad.json --receipt-out pj.json {ex} 2>err; printf '%d' \"$?\" > rc) | true"
    );
    let c = Command::new("/bin/sh")
        .current_dir(d)
        .args(["-c", &sh, "sh", env!("CARGO_BIN_EXE_cargo-anneal-test-bin")])
        .output()
        .unwrap();
    assert!(c.status.success() && fs::read_to_string(d.join("rc")).unwrap() == "1");
    assert!(fs::read(d.join("err")).unwrap().is_empty());
    assert_eq!(jv(&fs::read(d.join("pj.json")).unwrap())["status"], "unsupported");
    if Path::new("/dev/full").exists() {
        let mut f = command(Route::Direct, d);
        f.env_remove("TERM").env_remove("NO_COLOR").env("CLICOLOR_FORCE", "1");
        f.args(["verify", "--format", "json", "--request", "bad.json"]).args(ex.split_whitespace());
        let fo = f.stdout(fs::File::create("/dev/full").unwrap()).output().unwrap();
        let es = String::from_utf8_lossy(&fo.stderr);
        assert_eq!(fo.status.code(), Some(2));
        assert!(es.contains("\x1b[1;31merror:\x1b[0m stdout write failed:"));
    }
}
