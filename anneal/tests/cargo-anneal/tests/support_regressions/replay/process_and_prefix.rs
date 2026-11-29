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
