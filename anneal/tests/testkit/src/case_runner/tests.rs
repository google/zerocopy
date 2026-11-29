// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit tests for `select_cases` and subreaper grandchild reaping.

use super::*;

#[test]
fn select_cases_sorts_dedups_and_filters() {
    let sorted = select_cases(&["z", "a", "m"], None).unwrap();
    assert_eq!(sorted, ["a", "m", "z"]);
    assert_eq!(select_cases(&["z", "a"], Some("z")).unwrap(), ["z"]);
    assert!(select_cases(&["dup", "dup"], None).is_err());
    assert!(select_cases(&["a/b"], None).is_err());
    assert!(select_cases(&["a"], Some("missing")).is_err());
}

#[cfg(target_os = "linux")]
#[test]
fn case_directory_reaps_timed_out_grandchild_via_subreaper() {
    let run = RunDirectory::new("subreaper-check", Duration::from_millis(1500)).unwrap();
    let mut case = run.case("grandchild").unwrap();
    let pid_file = case.path().join("grandchild.pid");
    // Spawn a fresh `/bin/sh -c` grandchild that atomically publishes its
    // own `$$` via temp-file rename and `exec`s `sleep 30` in-place so the
    // PID file is always complete before the 1.5s deadline fires.
    let inner = "echo $$ > \"$1.tmp\" && mv \"$1.tmp\" \"$1\" && exec sleep 30";
    let script = format!("/bin/sh -c '{inner}' _ {:?} & wait", pid_file.to_str().unwrap(),);
    let inv = Invocation::new("/bin/sh", &["-c", &script]).env("PATH", "/usr/bin:/bin");
    let outcome = case.run(&inv).unwrap();
    assert!(matches!(outcome.termination, Termination::TimedOut(_)));
    let pid_text = fs::read_to_string(&pid_file)
        .expect("grandchild pid file must be published before timeout");
    let gpid: i32 = pid_text.trim().parse().expect("valid grandchild pid");
    assert!(gpid > 0, "unexpected grandchild pid {gpid}");
    // SAFETY: probing PID liveness with signal 0.
    let alive = unsafe { libc::kill(gpid, 0) };
    assert_eq!(alive, -1, "grandchild {gpid} survived case timeout");
    assert_eq!(std::io::Error::last_os_error().raw_os_error(), Some(libc::ESRCH));
}

#[test]
fn export_evidence_copies_case_tree_while_excluding_installation_dir() {
    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path().join("case-root");
    let dst = tmp.path().join("exported");
    fs::create_dir_all(src.join("workspace")).unwrap();
    fs::create_dir_all(src.join("installation/bin")).unwrap();
    fs::write(src.join("workspace/out.txt"), b"evidence-log").unwrap();
    fs::write(src.join("summary.json"), b"{\"ok\":true}\n").unwrap();
    fs::write(src.join("installation/bin/tool"), b"large-toolchain-binary").unwrap();

    export_evidence(&src, &dst).unwrap();

    assert_eq!(fs::read(dst.join("workspace/out.txt")).unwrap(), b"evidence-log");
    assert_eq!(fs::read(dst.join("summary.json")).unwrap(), b"{\"ok\":true}\n");
    assert!(!dst.join("installation").exists(), "export_evidence must exclude `installation/`");
}
