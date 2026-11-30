// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Command replay: stdin handling, relocated evidence, external executables,
//! and recorded deadlines.

#[path = "replay/path_relocation.rs"]
mod path_relocation;
#[path = "replay/process_and_prefix.rs"]
mod process_and_prefix;

#[test]
fn replay_tolerates_a_wrapper_that_closes_stdin() {
    process_and_prefix::replay_tolerates_a_wrapper_that_closes_stdin();
}

#[cfg(unix)]
#[test]
fn relative_tmpdir_records_absolute_paths_and_replays_moved_evidence() {
    path_relocation::relative_tmpdir_records_absolute_paths_and_replays_moved_evidence();
}

#[test]
fn moved_replay_relocates_owned_paths_and_preserves_literal_values() {
    path_relocation::moved_replay_relocates_owned_paths_and_preserves_literal_values();
}

#[test]
fn replay_preserves_an_external_executable_with_a_similar_prefix() {
    process_and_prefix::replay_preserves_an_external_executable_with_a_similar_prefix();
}

#[test]
fn replay_reapplies_the_recorded_process_deadline() {
    process_and_prefix::replay_reapplies_the_recorded_process_deadline();
}
#[cfg(unix)]
use anneal_testkit::{ProcessSupervisor, write_json};

use super::*;

#[cfg(unix)]
#[test]
fn rejects_invalid_supervisor_inputs_and_records_at_depth_two() {
    use std::os::unix::{ffi::OsStrExt, fs::symlink};

    let py = python();
    let err = ProcessSupervisor::new(Duration::ZERO).unwrap_err();
    assert!(err.contains("process timeout must be positive"), "{err}");
    let err =
        RunDirectory::new("zero-timeout", Duration::ZERO).err().expect("zero timeout must fail");
    assert!(err.contains("process timeout must be positive"), "{err}");

    let td = tempfile::tempdir().unwrap();
    let td_path = fs::canonicalize(td.path()).unwrap();
    let root = td_path.join("run");
    fs::create_dir(&root).unwrap();
    let sup = ProcessSupervisor::new(Duration::from_secs(5)).unwrap();
    let err = sup
        .run(&Invocation::new("rel/py", &[]), &td_path, &root.join("commands/0000"), &root)
        .unwrap_err();
    assert!(err.contains("tool path must be absolute"), "{err}");

    let bad = std::ffi::OsStr::from_bytes(b"bad-\xff");
    for (slot, inv, expected_err) in [
        ("bad-arg", Invocation::new(&py, &[]).arg(bad), "command argument is not valid UTF-8"),
        ("bad-env-key", Invocation::new(&py, &[]).env(bad, "v"), "env key is not valid UTF-8"),
        (
            "bad-env-val",
            Invocation::new(&py, &[]).env("K", bad),
            "env value for K is not valid UTF-8",
        ),
    ] {
        let err = sup.run(&inv, &td_path, &root.join("commands").join(slot), &root).unwrap_err();
        assert!(err.contains(expected_err), "{slot}: {err}");
    }

    let sym = root.join("sym_logs");
    symlink(&td_path, &sym).unwrap();
    let err = sup
        .run(&Invocation::new(&py, &["-c", "pass"]), &td_path, &sym.join("0000"), &root)
        .unwrap_err();
    assert!(err.contains("symlink"), "{err}");

    write_json(&root.join("run.json"), &serde_json::json!({"process_timeout_seconds": 5.0}))
        .unwrap();
    let log_dir = root.join("case/commands/0000");
    let out = sup
        .run(
            &Invocation::new(
                &py,
                &["-c", "import sys; print(\"d2\"); print(\"e2\", file=sys.stderr); sys.exit(42)"],
            ),
            &td_path,
            &log_dir,
            &root,
        )
        .unwrap();
    assert!(out.expect_code(0).is_err());
    assert!(out.expect_code(42).is_ok());
    let om: Value =
        serde_json::from_slice(&fs::read(log_dir.join("outcome.json")).unwrap()).unwrap();
    assert_eq!(om["code"], 42);
    let err =
        sup.run(&Invocation::new(&py, &["-c", "pass"]), &td_path, &log_dir, &root).unwrap_err();
    assert!(err.contains(&format!("create {}", log_dir.display())), "{err}");

    let rep = replay(&py, &log_dir.join("reproduce.py"), b"");
    assert_eq!(rep.status.code(), Some(42));
    assert_eq!(rep.stdout, b"d2\n");
    let err = String::from_utf8(rep.stderr).unwrap();
    assert!(err.contains("\"process_timeout_seconds\"") && err.contains("e2\n"));
}

#[cfg(unix)]
#[test]
fn replays_signal_termination_and_increments_shared_slots() {
    use std::os::unix::process::ExitStatusExt;

    let py = python();
    let run = run_directory();
    let case = run.case("signals").unwrap();

    let sig = case
        .run_shared(&Invocation::new(
            &py,
            &[
                "-c",
                "import os, signal; signal.signal(signal.SIGPIPE, signal.SIG_DFL); os.kill(os.getpid(), signal.SIGPIPE)",
            ],
        ))
        .unwrap();
    assert!(matches!(sig.termination, Termination::Exited(s) if s.signal() == Some(libc::SIGPIPE)));
    let meta: Value =
        serde_json::from_slice(&fs::read(case.path().join("commands/0000/outcome.json")).unwrap())
            .unwrap();
    assert!(meta["kind"] == "exited" && meta["code"].is_null());

    let rep_sig = replay(&py, &case.path().join("commands/0000/reproduce.py"), b"");
    assert_eq!(rep_sig.status.signal(), Some(libc::SIGPIPE));
    assert!(
        String::from_utf8_lossy(&rep_sig.stderr)
            .contains(&format!("process terminated by signal {}", libc::SIGPIPE))
    );

    let second = case.run_shared(&Invocation::new(&py, &["-c", "print('slot1')"])).unwrap();
    second.expect_code(0).unwrap();
    assert!(case.path().join("commands/0001/invocation.json").is_file());
}

#[cfg(target_os = "linux")]
#[test]
fn reaps_orphaned_pgid_grandchild() {
    let py = python();
    let run = run_directory();
    let case = run.case("orphan").unwrap();

    let started = std::time::Instant::now();
    let orphan = case
        .run_shared(&Invocation::new(
            &py,
            &[
                "-c",
                "import subprocess, sys; p = subprocess.Popen([sys.executable, \"-c\", \"import time; time.sleep(30)\"]); print(p.pid)",
            ],
        ))
        .unwrap();
    orphan.expect_code(0).unwrap();
    assert!(started.elapsed() < Duration::from_secs(15));
    let child_pid: libc::pid_t = String::from_utf8_lossy(&orphan.stdout).trim().parse().unwrap();
    // SAFETY: `kill(pid, 0)` only probes process existence without sending a
    // signal or dereferencing any pointer.
    let rc = unsafe { libc::kill(child_pid, 0) };
    assert_eq!(rc, -1);
    assert_eq!(std::io::Error::last_os_error().raw_os_error(), Some(libc::ESRCH));
}

#[cfg(unix)]
#[test]
fn relocates_owned_executable_and_blocks_dotdot_escape_and_env_leak() {
    let py = python();
    let run = run_directory();
    let root = run.path().to_path_buf();
    let mut case = run.case("exec").unwrap();
    let body = format!(
        "#!{}\nimport json, os, sys\nprint(json.dumps({{\"args\": sys.argv[1:], \"env\": dict(os.environ), \"stdin\": sys.stdin.read()}}))\n",
        py.display()
    );
    let bin_dir = case.path().join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let tool = bin_dir.join("tool.py");
    // Create the executable from a child process so this multi-threaded test
    // binary never holds a writable file descriptor open across a concurrent
    // fork (avoiding ETXTBSY on Linux).
    let write_status = Command::new(&py)
        .args([
            "-c",
            "import os, pathlib, sys; p = pathlib.Path(sys.argv[1]); p.write_text(sys.argv[2]); os.chmod(p, 0o700)",
        ])
        .arg(&tool)
        .arg(&body)
        .status()
        .unwrap();
    assert!(write_status.success(), "{write_status:?}");

    let dotdot = format!("{}/sub/../../escape", root.display());
    let owned = case.path().join("data");
    let inv = Invocation::with_os_args(&tool, [&dotdot, owned.to_str().unwrap()])
        .env("KEEP", "yes")
        .env("ROOT_ENV", root.to_str().unwrap());
    let orig = case.run(&inv).unwrap();
    orig.expect_code(0).unwrap();
    let orig_v: Value = serde_json::from_slice(&orig.stdout).unwrap();
    assert!(orig_v["env"].get("PATH").is_none());

    let diag = tempfile::tempdir().unwrap();
    let diag_path = fs::canonicalize(diag.path()).unwrap();
    let _ = run.finish(Err("retain".into()), Some(&diag_path)).unwrap_err();
    let moved = diag_path.join("moved");
    fs::rename(diag_path.join(root.file_name().unwrap()), &moved).unwrap();
    fs::remove_dir_all(&root).unwrap();

    let mut child = Command::new(&py)
        .arg(moved.join("cases/exec/commands/0000/reproduce.py"))
        .env("AMBIENT_LEAK", "bad")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Err(error) = child.stdin.take().unwrap().write_all(b"stdin-must-not-leak") {
        assert_eq!(error.kind(), ErrorKind::BrokenPipe, "write replay stdin: {error}");
    }
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["args"][0], dotdot);
    assert_eq!(v["args"][1], moved.join("cases/exec/data").to_str().unwrap());
    assert_eq!(v["env"]["KEEP"], "yes");
    assert_eq!(v["env"]["ROOT_ENV"], moved.to_str().unwrap());
    assert!(v["env"].get("AMBIENT_LEAK").is_none());
    assert_eq!(v["stdin"], "");
}

#[test]
fn rejects_corrupt_replay_metadata_and_records_invocation_fields() {
    let py = python();
    let run = run_directory();
    let mut case = run.case("meta").unwrap();
    let inv = Invocation::new(&py, &["-c", "print(\"ok\")"]).arg("-B").env("FOO", "bar");
    case.run(&inv).unwrap().expect_code(0).unwrap();

    let inv_p = case.path().join("commands/0000/invocation.json");
    let repro = case.path().join("commands/0000/reproduce.py");
    let orig_inv = fs::read(&inv_p).unwrap();
    let rec: Value = serde_json::from_slice(&orig_inv).unwrap();
    assert_eq!(rec["executable"], py.to_str().unwrap());
    assert_eq!(rec["arguments"], serde_json::json!(["-c", "print(\"ok\")", "-B"]));
    assert_eq!(rec["environment"]["FOO"], "bar");

    let ok = replay(&py, &repro, b"");
    assert!(ok.status.success(), "{ok:?}");
    assert_eq!(ok.stdout, b"ok\n");

    fs::write(&inv_p, b"{bad").unwrap();
    let bad_inv = replay(&py, &repro, b"");
    assert!(!bad_inv.status.success());
    let bad_inv_err = String::from_utf8_lossy(&bad_inv.stderr);
    assert!(bad_inv_err.contains("JSONDecodeError"), "{bad_inv_err}");

    fs::write(&inv_p, &orig_inv).unwrap();
    fs::remove_file(run.path().join("run.json")).unwrap();
    let missing_run = replay(&py, &repro, b"");
    assert!(!missing_run.status.success());
    let missing_run_err = String::from_utf8_lossy(&missing_run.stderr);
    assert!(
        missing_run_err.contains("FileNotFoundError") && missing_run_err.contains("run.json"),
        "{missing_run_err}"
    );
}
