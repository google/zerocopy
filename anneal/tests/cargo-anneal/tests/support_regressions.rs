// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Regressions for case ownership, evidence export, and command replay.

use std::fs;
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use anneal_testkit::{Invocation, RunDirectory, Termination, select_cases};
use serde_json::Value;
use wait_timeout::ChildExt;

#[path = "support_regressions/case_ownership.rs"]
mod case_ownership;
#[path = "support_regressions/export.rs"]
mod export;
#[path = "support_regressions/replay.rs"]
mod replay;

fn run_directory() -> RunDirectory {
    RunDirectory::new("support-regression", Duration::from_secs(10)).unwrap()
}

// Python is required for replay tests. Resolve it through the caller's PATH,
// then pass the absolute interpreter path to the isolated process runner.
fn python() -> PathBuf {
    let output = Command::new("python3")
        .args(["-c", "import json, sys; print(json.dumps(sys.executable))"])
        .output()
        .expect("Python 3 must be available on PATH for replay tests");
    assert!(output.status.success());
    let path = PathBuf::from(serde_json::from_slice::<String>(&output.stdout).unwrap());
    assert!(path.is_absolute());
    path
}

fn replay(python: &Path, script: &Path, input: &[u8]) -> Output {
    let mut child = Command::new(python)
        .arg(script)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // The wrapper never consumes stdin and may close its read end before
    // this write. A closed pipe is harmless; other write failures are errors.
    if let Err(error) = child.stdin.take().unwrap().write_all(input) {
        assert_eq!(
            error.kind(),
            ErrorKind::BrokenPipe,
            "write replay stdin: {error}"
        );
    }
    if child
        .wait_timeout(Duration::from_secs(10))
        .unwrap()
        .is_none()
    {
        child.kill().unwrap();
        child.wait().unwrap();
        panic!("replay exceeded the test's outer deadline");
    }
    child.wait_with_output().unwrap()
}

// Run in a subprocess so TMPDIR and the working directory cannot affect other
// test threads. Unix temp_dir uses TMPDIR without requiring an absolute path.
#[cfg(unix)]
#[test]
#[ignore = "internal subprocess fixture"]
fn relative_tmpdir_child_fixture() {
    assert_eq!(std::env::temp_dir(), Path::new("relative-temp"));
    let python = PathBuf::from(std::env::var_os("ANNEAL_SUPPORT_PYTHON").unwrap());
    let run = run_directory();
    let root = run.path().to_path_buf();
    assert!(root.is_absolute(), "{}", root.display());
    assert_eq!(root, fs::canonicalize(&root).unwrap());
    let mut case = run.case("relative-temp").unwrap();
    case.write("input/value", b"owned input").unwrap();
    let input = case.path().join("input/value");
    let invocation = Invocation::new(
        &python,
        &[
            "-c",
            "import os, pathlib, sys; print(pathlib.Path(sys.argv[1]).read_text()); print(os.getcwd())",
            input.to_str().unwrap(),
        ],
    );
    case.run(&invocation).unwrap().expect_code(0).unwrap();
    let recorded: Value = serde_json::from_slice(
        &fs::read(case.path().join("commands/0000/invocation.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(recorded["original_run_root"], root.to_str().unwrap());
    assert_eq!(recorded["working_directory"], case.path().to_str().unwrap());
    assert_eq!(recorded["arguments"][2], input.to_str().unwrap());
    let metadata: Value =
        serde_json::from_slice(&fs::read(root.join("run.json")).unwrap()).unwrap();
    assert_eq!(metadata["original_run_root"], root.to_str().unwrap());

    let cwd = std::env::current_dir().unwrap();
    let diagnostics = cwd.join("diagnostics");
    let error = run
        .finish(
            Err("retain relative TMPDIR replay".into()),
            Some(&diagnostics),
        )
        .unwrap_err();
    assert!(error.contains("evidence exported to"), "{error}");
    let moved = cwd.join("moved evidence");
    fs::rename(diagnostics.join(root.file_name().unwrap()), &moved).unwrap();
    fs::remove_dir_all(root).unwrap();
    let output = replay(
        &python,
        &moved.join("cases/relative-temp/commands/0000/reproduce.py"),
        b"",
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        format!(
            "owned input\n{}\n",
            moved.join("cases/relative-temp").display()
        )
    );
}

#[cfg(unix)]
#[test]
#[ignore = "internal umask subprocess fixture"]
fn export_permissions_child_fixture() {
    use std::os::unix::fs::PermissionsExt;

    let run = run_directory();
    let root = run.path().to_path_buf();
    let initial_mode = fs::metadata(&root).unwrap().permissions().mode() & 0o777;
    // Restrict the retained run explicitly so export privacy is independent
    // of allocator defaults. Check the initial allocation mode below as well.
    fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).unwrap();
    let case = run.case("private-input").unwrap();
    let bytes = b"private fixture\xff\0";
    fs::write(case.path().join("sensitive"), bytes).unwrap();
    let diagnostics = tempfile::tempdir().unwrap();
    fs::set_permissions(diagnostics.path(), fs::Permissions::from_mode(0o755)).unwrap();
    let error = run
        .finish(
            Err("original command failure".into()),
            Some(diagnostics.path()),
        )
        .unwrap_err();
    assert!(error.starts_with("original command failure"), "{error}");
    assert!(error.contains("evidence exported to"), "{error}");
    let exported = diagnostics.path().join(root.file_name().unwrap());
    assert_eq!(
        fs::metadata(&exported).unwrap().permissions().mode() & 0o777,
        0o700
    );
    assert_eq!(
        initial_mode, 0o700,
        "new run exposed evidence before export"
    );
    assert_eq!(
        fs::metadata(diagnostics.path())
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o755
    );
    assert_eq!(
        fs::read(exported.join("cases/private-input/sensitive")).unwrap(),
        bytes
    );
    assert_eq!(
        fs::read(root.join("cases/private-input/sensitive")).unwrap(),
        bytes
    );
    fs::remove_dir_all(root).unwrap();
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn run_directory_and_python_resolve_isolated_staging_and_interpreter() {
        let run = run_directory();
        let root = run.path().to_path_buf();
        assert!(root.is_absolute() && root.is_dir());
        let meta: Value =
            serde_json::from_slice(&fs::read(root.join("run.json")).unwrap()).unwrap();
        assert_eq!(meta["source_revision_supplied_by_caller"], "support-regression");
        assert_eq!(meta["process_timeout_seconds"], 10.0);
        assert_eq!(meta["original_run_root"], root.to_str().unwrap());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(fs::metadata(&root).unwrap().permissions().mode() & 0o777, 0o700);
        }
        let case = run.case("unit-case").unwrap();
        case.write("in.txt", b"payload").unwrap();
        assert_eq!(fs::read(case.path().join("in.txt")).unwrap(), b"payload");
        run.finish(Ok(()), None).unwrap();
        assert!(!root.exists());

        let py = python();
        assert!(py.is_absolute() && py.is_file());
    }

    #[test]
    fn replay_pipes_stdin_stdout_stderr_and_handles_early_exit_broken_pipe() {
        let py = python();
        let dir = tempfile::tempdir().unwrap();

        let echo_script = dir.path().join("echo.py");
        fs::write(
            &echo_script,
            "import sys\n\
             sys.stdout.buffer.write(sys.stdin.buffer.read())\n\
             sys.stderr.write('err-msg\\n')\n\
             sys.exit(7)\n",
        )
        .unwrap();
        let out = replay(&py, &echo_script, b"stdin-bytes");
        assert_eq!(out.status.code(), Some(7));
        assert_eq!(out.stdout, b"stdin-bytes");
        assert_eq!(out.stderr, b"err-msg\n");

        let close_early = dir.path().join("close_early.py");
        fs::write(&close_early, "import sys\nsys.exit(0)\n").unwrap();
        let big_input = vec![b'x'; 256 * 1024];
        let early_out = replay(&py, &close_early, &big_input);
        assert!(early_out.status.success());

        let missing = replay(&py, &dir.path().join("missing.py"), b"");
        assert_eq!(missing.status.code(), Some(2));
    }
}
