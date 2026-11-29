// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Diagnostic evidence export: recursion and alias checks and private
//! permissions.

use super::*;

fn assert_rejected_export(run: RunDirectory, destination: &Path) {
    let root = run.path().to_path_buf();
    let export = destination.join(root.file_name().unwrap());
    let error = run
        .finish(Err("original case failure".into()), Some(destination))
        .unwrap_err();
    assert!(error.starts_with("original case failure"));
    assert!(error.contains("retention export incomplete"));
    assert!(error.contains("disjoint from the retained run"));
    assert!(!export.exists());
    assert_eq!(
        fs::read_to_string(root.join("failure.txt")).unwrap(),
        "original case failure"
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn diagnostic_exports_cannot_recurse_into_the_retained_run() {
    let run = run_directory();
    let root = run.path().to_path_buf();
    assert_rejected_export(run, &root);

    let run = run_directory();
    let destination = run.path().join("new/deep/diagnostics");
    assert_rejected_export(run, &destination);

    let run = run_directory();
    let destination = run.path().join("missing/../diagnostics");
    assert_rejected_export(run, &destination);
}

#[cfg(unix)]
#[test]
fn diagnostic_export_checks_resolve_directory_aliases() {
    let aliases = tempfile::tempdir().unwrap();
    let run = run_directory();
    let alias = aliases.path().join("retained-alias");
    std::os::unix::fs::symlink(run.path(), &alias).unwrap();
    assert_rejected_export(run, &alias.join("new/deep"));

    let run = run_directory();
    let alias = aliases.path().join("existing-export-alias");
    fs::create_dir(&alias).unwrap();
    std::os::unix::fs::symlink(run.path(), alias.join(run.path().file_name().unwrap())).unwrap();
    let root = run.path().to_path_buf();
    let error = run
        .finish(Err("original".into()), Some(&alias))
        .unwrap_err();
    assert!(error.starts_with("original"));
    assert!(error.contains("disjoint from the retained run"));
    fs::remove_dir_all(root).unwrap();
}

// A subprocess sets umask without changing shared state for other tests.
// A public diagnostics parent must not make private runs public.
#[cfg(unix)]
#[test]
fn exported_evidence_remains_private_under_a_permissive_umask() {
    let mut child = Command::new("/bin/sh")
        .args(["-c", "umask 022; exec \"$@\"", "evidence-permissions"])
        .arg(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "export_permissions_child_fixture",
            "--ignored",
            "--nocapture",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if child
        .wait_timeout(Duration::from_secs(10))
        .unwrap()
        .is_none()
    {
        child.kill().unwrap();
        child.wait().unwrap();
        panic!("evidence permissions fixture exceeded its outer deadline");
    }
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("test export_permissions_child_fixture ... ok"),
        "fixture did not run: {output:?}"
    );
    assert!(stdout.contains("1 passed; 0 failed"), "{output:?}");
}

#[cfg(unix)]
#[test]
fn diagnostic_export_tightens_only_its_existing_run_root() {
    use std::os::unix::fs::PermissionsExt;

    let run = run_directory();
    let root = run.path().to_path_buf();
    let diagnostics = tempfile::tempdir().unwrap();
    fs::set_permissions(diagnostics.path(), fs::Permissions::from_mode(0o755)).unwrap();
    let existing = diagnostics.path().join(root.file_name().unwrap());
    fs::create_dir(&existing).unwrap();
    fs::set_permissions(&existing, fs::Permissions::from_mode(0o755)).unwrap();
    let outside = tempfile::NamedTempFile::new().unwrap();
    fs::write(outside.path(), b"unrelated existing evidence").unwrap();
    fs::hard_link(outside.path(), existing.join("sentinel")).unwrap();
    let outside_permissions = fs::metadata(outside.path()).unwrap().permissions();

    let error = run
        .finish(
            Err("original command failure".into()),
            Some(diagnostics.path()),
        )
        .unwrap_err();

    assert!(error.starts_with("original command failure"), "{error}");
    assert!(error.contains("evidence exported to"), "{error}");
    assert_eq!(
        fs::read(existing.join("sentinel")).unwrap(),
        b"unrelated existing evidence"
    );
    assert_eq!(
        fs::read(outside.path()).unwrap(),
        b"unrelated existing evidence"
    );
    assert_eq!(
        fs::metadata(outside.path()).unwrap().permissions(),
        outside_permissions
    );
    assert_eq!(
        fs::read(existing.join("failure.txt")).unwrap(),
        b"original command failure"
    );
    assert_eq!(
        fs::metadata(&existing).unwrap().permissions().mode() & 0o777,
        0o700
    );
    assert_eq!(
        fs::metadata(diagnostics.path())
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o755
    );
    fs::remove_dir_all(root).unwrap();
}
