// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;
use std::os::unix::fs::PermissionsExt;

#[test]
fn timeout_kills_and_reaps_detached_grandchild_synchronously() {
    let dir = tempfile::tempdir().unwrap();
    let work = dir.path().join("work");
    let logs = dir.path().join("logs/commands/0000");
    fs::create_dir_all(&work).unwrap();

    let pid_file = work.join("grandchild.pid");
    let sentinel_file = work.join("grandchild.ran");
    let pid_file_str = pid_file.to_str().unwrap();
    let sentinel_str = sentinel_file.to_str().unwrap();

    // Spawn a parent `/bin/sh` that forks a grandchild sleeping 30s and
    // waits; the supervisor must kill the entire process group at timeout
    // and reap the grandchild synchronously before returning.
    let script = format!(
        "python3 -c 'import os, time; open({pid:?}, \"w\").write(str(os.getpid())); time.sleep(30); open({sent:?}, \"w\").write(\"alive\")' & wait",
        pid = pid_file_str,
        sent = sentinel_str,
    );
    let sup = ProcessSupervisor::new(Duration::from_millis(250)).unwrap();
    let inv = Invocation::new("/bin/sh", &["-c", &script])
        .env("PATH", "/usr/bin:/bin");

    let started = Instant::now();
    let outcome = sup.run(&inv, &work, &logs, dir.path()).unwrap();
    assert!(
        matches!(outcome.termination, Termination::TimedOut(_)),
        "{outcome:?}"
    );
    assert!(started.elapsed() < Duration::from_secs(5));

    if let Ok(pid_text) = fs::read_to_string(&pid_file) {
        let gpid: i32 = pid_text.trim().parse().unwrap();
        // Waitpid reaped the grandchild synchronously, so `kill(gpid, 0)`
        // must fail with `ESRCH` (not even a zombie remains).
        // SAFETY: probing PID liveness with signal 0.
        let alive = unsafe { libc::kill(gpid, 0) };
        assert_eq!(alive, -1, "grandchild {gpid} still alive after timeout");
        assert_eq!(
            std::io::Error::last_os_error().raw_os_error(),
            Some(libc::ESRCH)
        );
    }
    assert!(!sentinel_file.exists());
}

#[test]
fn subreaper_kills_and_reaps_reparented_orphan_when_parent_exits_early() {
    let dir = tempfile::tempdir().unwrap();
    let work = dir.path().join("work");
    let logs = dir.path().join("logs/commands/0000");
    fs::create_dir_all(&work).unwrap();

    let pid_file = work.join("orphan.pid");
    let pid_file_str = pid_file.to_str().unwrap();

    // Direct child spawns an orphan grandchild inheriting the same pgid,
    // waits until the grandchild writes its PID file and signals readiness
    // over a pipe, and immediately exits 0 without waiting.
    let script = format!(
        concat!(
            "import os, subprocess, sys; ",
            "r, w = os.pipe(); ",
            "subprocess.Popen([sys.executable, '-c', ",
            "'import os, sys, time; ",
            "open(sys.argv[1], \"w\").write(str(os.getpid())); ",
            "os.write(int(sys.argv[2]), b\"1\"); ",
            "time.sleep(30)', ",
            "{pid:?}, str(w)], pass_fds=(w,)); ",
            "os.close(w); os.read(r, 1); os._exit(0)"
        ),
        pid = pid_file_str,
    );
    let sup = ProcessSupervisor::new(Duration::from_secs(5)).unwrap();
    let inv = Invocation::new("/usr/bin/python3", &["-c", &script]);

    let started = Instant::now();
    let outcome = sup.run(&inv, &work, &logs, dir.path()).unwrap();
    outcome.expect_code(0).unwrap();
    assert!(started.elapsed() < Duration::from_secs(3));

    // `sup.run` already ran `reap_or_kill_pgid_after_exit`, so the
    // reparented grandchild was already killed and synchronously reaped.
    let pid_text = fs::read_to_string(&pid_file).unwrap();
    let gpid: i32 = pid_text.trim().parse().unwrap();
    // SAFETY: probing PID liveness with signal 0.
    let alive = unsafe { libc::kill(gpid, 0) };
    assert_eq!(alive, -1, "reparented orphan {gpid} outlived sup.run");
    assert_eq!(
        std::io::Error::last_os_error().raw_os_error(),
        Some(libc::ESRCH)
    );
}

#[test]
fn file_backed_stdio_handles_large_output_without_pipe_deadlock() {
    let dir = tempfile::tempdir().unwrap();
    let work = dir.path().join("work");
    let logs = dir.path().join("logs/commands/0000");
    fs::create_dir_all(&work).unwrap();

    let sup = ProcessSupervisor::new(Duration::from_secs(5)).unwrap();
    let inv = Invocation::new(
        "/usr/bin/python3",
        &["-c", "import sys; sys.stdout.write('A' * 262144); sys.stderr.write('B' * 262144)"],
    );
    let outcome = sup.run(&inv, &work, &logs, dir.path()).unwrap();
    outcome.expect_code(0).unwrap();
    assert_eq!(outcome.stdout.len(), 262_144);
    assert_eq!(outcome.stderr.len(), 262_144);
}

#[test]
fn reproduce_script_relocates_and_forwards_timeout() {
    let dir = tempfile::tempdir().unwrap();
    let work = dir.path().join("work");
    let logs = dir.path().join("logs/commands/0000");
    fs::create_dir_all(&work).unwrap();
    write_json(
        &dir.path().join("run.json"),
        &json!({
            "original_run_root": dir.path(),
            "process_timeout_seconds": 0.2,
        }),
    )
    .unwrap();
    let sup = ProcessSupervisor::new(Duration::from_millis(200)).unwrap();
    let inv = Invocation::new(
        "/usr/bin/python3",
        &["-c", "import time; time.sleep(5)"],
    );
    let outcome = sup.run(&inv, &work, &logs, dir.path()).unwrap();
    assert!(matches!(outcome.termination, Termination::TimedOut(_)));

    let replay = Command::new("/usr/bin/python3")
        .arg(logs.join("reproduce.py"))
        .output()
        .unwrap();
    assert_eq!(replay.status.code(), Some(124));
    assert!(String::from_utf8_lossy(&replay.stderr).contains("process timed out after 0.2 seconds"));
    assert!(logs.join("reproduce.py").metadata().unwrap().permissions().mode() & 0o777 != 0);
}

#[test]
fn path_validation_and_symlink_guards_cover_edge_cases() {
    use std::os::unix::{ffi::OsStrExt, fs::symlink};

    let dir = tempfile::tempdir().unwrap();
    assert_eq!(files::path_utf8(Path::new("ok/path"), "slot").unwrap(), "ok/path");
    let bad = std::ffi::OsStr::from_bytes(b"bad-\xff");
    let utf8_err = files::path_utf8(Path::new(bad), "slot").unwrap_err();
    assert!(utf8_err.contains("slot") && utf8_err.contains("UTF-8"), "{utf8_err}");

    validate_single_component("case_01", "slot").unwrap();
    for bad_name in ["", ".", "..", "a/b", "/abs", "foo/"] {
        assert!(validate_single_component(bad_name, "slot").is_err(), "{bad_name:?}");
    }

    let real_dir = dir.path().join("real");
    fs::create_dir(&real_dir).unwrap();
    let existing = real_dir.join("present.txt");
    fs::write(&existing, b"ok").unwrap();
    reject_symlink_components(&existing).unwrap();
    reject_symlink_components(&real_dir.join("missing/nested/file.txt")).unwrap();

    let dir_link = dir.path().join("link_dir");
    symlink(&real_dir, &dir_link).unwrap();
    let mid_err = reject_symlink_components(&dir_link.join("file.txt")).unwrap_err();
    assert!(mid_err.contains("symlink"), "{mid_err}");

    let dangling = dir.path().join("dangling");
    symlink(dir.path().join("does_not_exist"), &dangling).unwrap();
    let end_err = reject_symlink_components(&dangling).unwrap_err();
    assert!(end_err.contains("symlink"), "{end_err}");
}

#[test]
fn atomic_regular_and_json_writes_preserve_mode_break_hardlinks_and_reject_bad_paths() {
    use std::os::unix::fs::symlink;

    let dir = tempfile::tempdir().unwrap();
    let dest = dir.path().join("dest.bin");
    let twin = dir.path().join("twin.bin");
    fs::write(&dest, b"before").unwrap();
    fs::set_permissions(&dest, fs::Permissions::from_mode(0o750)).unwrap();
    fs::hard_link(&dest, &twin).unwrap();

    write_regular_file(&dest, b"after").unwrap();
    assert_eq!(fs::read(&dest).unwrap(), b"after");
    assert_eq!(fs::read(&twin).unwrap(), b"before");
    assert_eq!(fs::metadata(&dest).unwrap().permissions().mode() & 0o777, 0o750);

    let target = dir.path().join("target.json");
    fs::write(&target, b"keep").unwrap();
    let link = dir.path().join("link.json");
    symlink(&target, &link).unwrap();
    assert!(write_json(&link, &json!({"x": 1})).unwrap_err().contains("symlink"));
    assert_eq!(fs::read(&target).unwrap(), b"keep");

    let root_err = write_json(Path::new("/"), &json!({})).unwrap_err();
    assert!(root_err.contains("no parent directory"), "{root_err}");

    let out_json = dir.path().join("out.json");
    write_json(&out_json, &json!({"k": [1, 2]})).unwrap();
    let raw = fs::read_to_string(&out_json).unwrap();
    assert!(raw.contains('\n'), "expected pretty JSON: {raw:?}");
    assert_eq!(serde_json::from_str::<Value>(&raw).unwrap(), json!({"k": [1, 2]}));
}

#[test]
fn invocation_termination_and_process_outcome_describe_and_expect_code() {
    use std::{ffi::OsString, os::unix::process::ExitStatusExt, process::ExitStatus};

    let inv = Invocation::with_os_args("/bin/echo", ["one"]).arg("two").env("KEY", "VAL");
    assert_eq!(inv.executable, Path::new("/bin/echo"));
    assert_eq!(inv.arguments, vec![OsString::from("one"), OsString::from("two")]);
    assert_eq!(inv.environment.get(std::ffi::OsStr::new("KEY")), Some(&OsString::from("VAL")));

    let fail = Termination::LaunchFailed("enoent".into());
    assert!(fail.describe().contains("enoent"));
    assert_eq!(fail.metadata(), json!({"kind": "launch_failed", "error": "enoent"}));

    let exited = Termination::Exited(ExitStatus::from_raw(7 << 8));
    assert!(exited.describe().contains("exited"));
    assert_eq!(exited.metadata()["kind"], json!("exited"));
    assert_eq!(exited.metadata()["code"], json!(7));

    let timed = Termination::TimedOut(ExitStatus::from_raw(9));
    assert!(timed.describe().contains("timed out"));
    assert_eq!(timed.metadata()["kind"], json!("timed_out"));

    let mk = |term| ProcessOutcome {
        invocation: inv.clone(),
        working_directory: "/work/dir".into(),
        log_dir: "/log/dir".into(),
        termination: term,
        stdout: b"out-bytes".to_vec(),
        stderr: b"err-bytes".to_vec(),
    };
    mk(Termination::Exited(ExitStatus::from_raw(7 << 8))).expect_code(7).unwrap();
    for bad in [
        mk(Termination::Exited(ExitStatus::from_raw(7 << 8))).expect_code(0).unwrap_err(),
        mk(Termination::TimedOut(ExitStatus::from_raw(9))).expect_code(0).unwrap_err(),
        mk(Termination::LaunchFailed("boom".into())).expect_code(0).unwrap_err(),
    ] {
        for needle in ["/bin/echo", "two", "/work/dir", "out-bytes", "err-bytes"] {
            assert!(bad.contains(needle), "missing {needle:?} in {bad}");
        }
    }
}
