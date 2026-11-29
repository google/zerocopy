// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rejection of overlapping copies and of symlinked or replaced
//! destinations.

use super::*;

#[test]
fn copy_rejects_sources_containing_the_destination_before_creation() {
    for source_is_run in [false, true] {
        let run = run_directory();
        let case = run.case("overlap").unwrap();
        case.write("sentinel", b"keep").unwrap();
        // A long component bounds accidental recursion on an old helper to a
        // few directory levels before the filesystem's path-length limit.
        let relative = "nested".repeat(35);
        let source = if source_is_run {
            run.path()
        } else {
            case.path()
        };
        let error = case.copy(source, &relative).unwrap_err();
        assert!(error.contains("must be disjoint"), "{error}");
        assert!(!case.path().join(relative).exists());
        assert_eq!(fs::read(case.path().join("sentinel")).unwrap(), b"keep");
    }
}

#[test]
fn copy_rejects_equal_and_reverse_overlaps_without_changing_sources() {
    let run = run_directory();
    let case = run.case("overlap").unwrap();
    case.write("fixture/nested/sentinel", b"keep").unwrap();
    for source in ["fixture", "fixture/nested"] {
        let error = case.copy(&case.path().join(source), "fixture").unwrap_err();
        assert!(error.contains("must be disjoint"), "{error}");
        assert_eq!(
            fs::read(case.path().join("fixture/nested/sentinel")).unwrap(),
            b"keep"
        );
    }
}

#[cfg(unix)]
#[test]
fn writes_reject_directory_file_and_dangling_symlinks() {
    use std::os::unix::fs::symlink;

    let outside = tempfile::tempdir().unwrap();
    fs::write(outside.path().join("sentinel"), b"keep").unwrap();
    let run = run_directory();
    let case = run.case("write-links").unwrap();
    symlink(outside.path(), case.path().join("directory")).unwrap();
    symlink(outside.path().join("sentinel"), case.path().join("file")).unwrap();
    symlink(outside.path().join("absent"), case.path().join("dangling")).unwrap();
    for relative in [
        "directory/sentinel",
        "directory/new/file",
        "file",
        "dangling",
    ] {
        let error = case.write(relative, b"changed").unwrap_err();
        assert!(error.contains("symlink"), "{error}");
    }
    assert_eq!(fs::read(outside.path().join("sentinel")).unwrap(), b"keep");
    assert!(!outside.path().join("new").exists());
    assert!(!outside.path().join("absent").exists());
}

#[cfg(unix)]
#[test]
fn copies_reject_linked_destinations_including_nested_existing_entries() {
    use std::os::unix::fs::symlink;

    let fixture = tempfile::tempdir().unwrap();
    fs::create_dir(fixture.path().join("nested")).unwrap();
    fs::write(fixture.path().join("nested/value"), b"source").unwrap();
    let outside = tempfile::tempdir().unwrap();
    fs::write(outside.path().join("sentinel"), b"keep").unwrap();
    let run = run_directory();
    let case = run.case("copy-links").unwrap();
    symlink(outside.path(), case.path().join("directory")).unwrap();
    symlink(outside.path().join("sentinel"), case.path().join("file")).unwrap();
    symlink(outside.path().join("absent"), case.path().join("dangling")).unwrap();
    for relative in ["directory/new", "file", "dangling"] {
        let error = case
            .copy(&fixture.path().join("nested/value"), relative)
            .unwrap_err();
        assert!(error.contains("symlink"), "{error}");
    }
    fs::create_dir(case.path().join("copied")).unwrap();
    symlink(outside.path(), case.path().join("copied/nested")).unwrap();
    let error = case.copy(fixture.path(), "copied").unwrap_err();
    assert!(error.contains("symlink"), "{error}");
    assert_eq!(fs::read(outside.path().join("sentinel")).unwrap(), b"keep");
    assert!(!outside.path().join("new").exists());
    assert!(!outside.path().join("absent").exists());
    assert!(!outside.path().join("value").exists());
}

#[cfg(unix)]
#[test]
fn writes_and_copies_reject_replaced_case_roots_and_ancestors() {
    use std::os::unix::fs::symlink;

    for replace_case_parent in [false, true] {
        let outside = tempfile::tempdir().unwrap();
        fs::write(outside.path().join("sentinel"), b"keep").unwrap();
        let fixture = tempfile::NamedTempFile::new().unwrap();
        fs::write(fixture.path(), b"source").unwrap();
        let run = run_directory();
        let case = run.case("replaced").unwrap();
        let replaced = if replace_case_parent {
            case.path().parent().unwrap()
        } else {
            case.path()
        };
        let saved = run.path().join("saved-cases");
        fs::rename(replaced, &saved).unwrap();
        symlink(outside.path(), replaced).unwrap();
        let write = case.write("sentinel", b"changed").unwrap_err();
        let copy = case.copy(fixture.path(), "sentinel").unwrap_err();
        assert!(write.contains("symlink"), "{write}");
        assert!(copy.contains("symlink"), "{copy}");
        assert_eq!(fs::read(outside.path().join("sentinel")).unwrap(), b"keep");
        assert!(!outside.path().join("replaced").exists());
        fs::remove_file(replaced).unwrap();
        fs::rename(saved, replaced).unwrap();
    }
}
