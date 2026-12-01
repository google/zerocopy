// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Stdin handling, external executable prefixes, and deadlines in replay.

use super::super::*;

pub(super) fn replay_tolerates_a_wrapper_that_closes_stdin() {
    let fixture = tempfile::tempdir().unwrap();
    let script = fixture.path().join("close-stdin.py");
    fs::write(&script, b"import os\nos.close(0)\nprint('stdin closed')\n").unwrap();
    let output = replay(&python(), &script, &vec![b'x'; 1024 * 1024]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"stdin closed\n");
}

pub(super) fn replay_preserves_an_external_executable_with_a_similar_prefix() {
    let python = python();
    let run = run_directory();
    let root = run.path().to_path_buf();
    let mut case = run.case("missing").unwrap();
    let missing = PathBuf::from(format!("{}-archive/missing", root.display()));
    let outcome = case.run(&Invocation::new(&missing, &[])).unwrap();
    assert!(matches!(outcome.termination, Termination::LaunchFailed(_)));
    let diagnostics = tempfile::tempdir().unwrap();
    let error = run
        .finish(
            Err("retain launch failure".into()),
            Some(diagnostics.path()),
        )
        .unwrap_err();
    assert!(error.contains("evidence exported to"));
    fs::remove_dir_all(&root).unwrap();
    let output = replay(
        &python,
        &diagnostics
            .path()
            .join(root.file_name().unwrap())
            .join("cases/missing/commands/0000/reproduce.py"),
        b"",
    );
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains(missing.to_str().unwrap()));
}

pub(super) fn replay_reapplies_the_recorded_process_deadline() {
    let python = python();
    let run = RunDirectory::new("replay-timeout", Duration::from_millis(200)).unwrap();
    let mut case = run.case("timeout").unwrap();
    let outcome = case
        .run(&Invocation::new(
            &python,
            &["-c", "import time; time.sleep(3)"],
        ))
        .unwrap();
    assert!(matches!(outcome.termination, Termination::TimedOut(_)));
    let metadata: Value =
        serde_json::from_slice(&fs::read(case.path().join("commands/0000/outcome.json")).unwrap())
            .unwrap();
    assert_eq!(metadata["kind"], "timed_out");
    let output = replay(
        &python,
        &case.path().join("commands/0000/reproduce.py"),
        b"",
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(124), "replay stderr: {stderr}");
    assert!(
        stderr.contains("process timed out after 0.2 seconds"),
        "replay stderr: {stderr}"
    );

    // Some Python versions put a remaining wait interval in TimeoutExpired.
    // Force a different interval to keep the diagnostic version-independent.
    case.write(
        "remaining-timeout.py",
        br#"import os, pathlib, runpy, subprocess

class FakePopen:
    def __init__(self, cmd, **kwargs):
        self.cmd = cmd
        self.pid = 12345
    def wait(self, timeout=None):
        if timeout is not None:
            raise subprocess.TimeoutExpired(self.cmd, timeout / 2)
        return 0
    def kill(self):
        pass
    def terminate(self):
        pass

os.killpg = lambda pid, sig: None
subprocess.Popen = FakePopen
script = pathlib.Path(__file__).parent / 'commands/0000/reproduce.py'
runpy.run_path(str(script), run_name='__main__')
"#,
    )
    .unwrap();
    let output = replay(&python, &case.path().join("remaining-timeout.py"), b"");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(124), "replay stderr: {stderr}");
    assert!(
        stderr.contains("process timed out after 0.2 seconds"),
        "replay stderr: {stderr}"
    );
}

#[test]
fn live_and_replay_preserve_exit_code_streams_and_outcome_json() {
    let py = python();
    let run = run_directory();
    let mut case = run.case("exit-streams").unwrap();
    let script = "import sys; sys.stdout.write('out-1\\nout-2\\n'); sys.stderr.write('e'+'rr-1\\n'); sys.exit(7)";
    let out = case.run(&Invocation::new(&py, &["-c", script])).unwrap();
    assert!(matches!(out.termination, Termination::Exited(s) if s.code() == Some(7)));
    out.expect_code(7).unwrap();
    let err = out.expect_code(0).unwrap_err();
    assert!(err.contains("expected exit code 0:") && err.contains("err-1"), "{err}");
    assert_eq!(out.stdout, b"out-1\nout-2\n");
    assert_eq!(out.stderr, b"err-1\n");
    assert_eq!(fs::read(case.path().join("commands/0000/stdout")).unwrap(), b"out-1\nout-2\n");
    assert_eq!(fs::read(case.path().join("commands/0000/stderr")).unwrap(), b"err-1\n");
    let meta: Value =
        serde_json::from_slice(&fs::read(case.path().join("commands/0000/outcome.json")).unwrap())
            .unwrap();
    assert_eq!((&meta["kind"], &meta["code"]), (&Value::from("exited"), &Value::from(7)));
    assert!(meta["status"].as_str().is_some_and(|s| !s.is_empty()));

    let rep = replay(&py, &case.path().join("commands/0000/reproduce.py"), b"");
    assert_eq!(rep.status.code(), Some(7));
    assert_eq!(rep.stdout, b"out-1\nout-2\n");
    assert!(String::from_utf8_lossy(&rep.stderr).contains("err-1\n"));
}

#[test]
fn env_isolation_and_shell_metacharacters_survive_live_and_replay() {
    let py = python();
    let run = run_directory();
    let mut case = run.case("env-quote").unwrap();
    case.write("space dir/f.txt", b"ok").unwrap();
    let spaced = case.path().join("space dir/f.txt");
    let val = "a b 'c' $DOLLAR\nline2";
    let code =
        "import json, os, sys; print(json.dumps({'args': sys.argv[1:], 'env': dict(os.environ)}))";
    let inv = Invocation::new(&py, &["-c", code, "a b", "'single'", "$DOLLAR", "line1\nline2"])
        .arg(&spaced)
        .env("ONLY_EXPLICIT", val);
    let live = case.run(&inv).unwrap();
    live.expect_code(0).unwrap();
    let live_v: Value = serde_json::from_slice(&live.stdout).unwrap();
    let expected_args =
        serde_json::json!(["a b", "'single'", "$DOLLAR", "line1\nline2", spaced.to_str().unwrap()]);
    assert_eq!(live_v["args"], expected_args);
    assert_eq!(live_v["env"]["ONLY_EXPLICIT"], val);
    assert!(live_v["env"].get("PATH").is_none());

    let rep = Command::new(&py)
        .arg(case.path().join("commands/0000/reproduce.py"))
        .env("HOST_CANARY", "leaked")
        .output()
        .unwrap();
    assert!(rep.status.success(), "{rep:?}");
    let rep_v: Value = serde_json::from_slice(&rep.stdout).unwrap();
    assert_eq!(rep_v["args"], expected_args);
    assert_eq!(rep_v["env"]["ONLY_EXPLICIT"], val);
    assert!(rep_v["env"].get("HOST_CANARY").is_none());
}

#[cfg(unix)]
#[test]
fn signal_termination_sigterm_and_sigkill_surface_distinguished_from_timeout() {
    use std::os::unix::process::ExitStatusExt;

    let py = python();
    let run = run_directory();
    let case = run.case("signals-meta").unwrap();
    for (slot, sig, name) in
        [("0000", libc::SIGTERM, "SIGTERM"), ("0001", libc::SIGKILL, "SIGKILL")]
    {
        let script = format!("import os, signal; os.kill(os.getpid(), signal.{name})");
        let out = case.run_shared(&Invocation::new(&py, &["-c", &script])).unwrap();
        assert!(
            matches!(out.termination, Termination::Exited(s) if s.signal() == Some(sig)),
            "{out:?}"
        );
        assert!(out.expect_code(0).is_err());
        let om_p = case.path().join("commands").join(slot).join("outcome.json");
        let meta: Value = serde_json::from_slice(&fs::read(om_p).unwrap()).unwrap();
        assert_eq!((&meta["kind"], meta["code"].is_null()), (&Value::from("exited"), true));
        let rep = replay(&py, &case.path().join("commands").join(slot).join("reproduce.py"), b"");
        assert_eq!(rep.status.signal(), Some(sig));
    }
}

#[test]
fn launch_failed_records_metadata_and_diagnostic_without_timeout() {
    let run = run_directory();
    let mut case = run.case("launch-fail").unwrap();
    let missing = case.path().join("no_such_bin");
    let out = case.run(&Invocation::new(&missing, &[])).unwrap();
    assert!(
        matches!(&out.termination, Termination::LaunchFailed(msg) if !msg.is_empty()),
        "{out:?}"
    );
    let err = out.expect_code(0).unwrap_err();
    assert!(err.contains("child did not start:"), "{err}");
    let meta: Value =
        serde_json::from_slice(&fs::read(case.path().join("commands/0000/outcome.json")).unwrap())
            .unwrap();
    assert_eq!(meta["kind"], "launch_failed");
    assert!(meta["error"].as_str().is_some_and(|s| !s.is_empty()));
}
