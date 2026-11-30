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

#[test]
fn writes_and_copies_reject_non_relative_and_parent_traversal_paths() {
    let outside = tempfile::tempdir().unwrap();
    let outside_abs = outside.path().join("outside_abs");
    let fixture = tempfile::NamedTempFile::new().unwrap();
    fs::write(fixture.path(), b"source").unwrap();
    let run = run_directory();
    let case = run.case("rel-guard").unwrap();
    case.write("sentinel", b"keep").unwrap();

    for bad in ["", ".", "./sub", "../escape", "sub/../escape", outside_abs.to_str().unwrap()] {
        let w_err = case.write(bad, b"changed").unwrap_err();
        assert!(w_err.contains("expected a case-relative path:"), "{bad}: {w_err}");
        let c_err = case.copy(fixture.path(), bad).unwrap_err();
        assert!(c_err.contains("expected a case-relative path:"), "{bad}: {c_err}");
    }
    assert_eq!(fs::read(case.path().join("sentinel")).unwrap(), b"keep");
    assert!(!case.path().join("sub").exists());
    assert!(!run.path().join("cases/escape").exists());
    assert!(!outside_abs.exists());
}

#[test]
fn copy_allows_disjoint_sibling_directories_sharing_string_prefix() {
    let run = run_directory();
    let case = run.case("prefix-sibling").unwrap();
    case.write("fixture/a", b"from-fixture").unwrap();
    case.write("fixture-extra/keep", b"from-extra").unwrap();

    case.copy(&case.path().join("fixture"), "fixture-extra/copied").unwrap();
    case.copy(&case.path().join("fixture-extra"), "fixture").unwrap();
    assert_eq!(fs::read(case.path().join("fixture-extra/copied/a")).unwrap(), b"from-fixture");
    assert_eq!(fs::read(case.path().join("fixture/keep")).unwrap(), b"from-extra");
}

#[cfg(unix)]
#[test]
fn rejects_multi_level_symlink_ancestors_and_nested_source_symlinks() {
    use std::os::unix::fs::symlink;

    let outside = tempfile::tempdir().unwrap();
    let secret = outside.path().join("secret");
    fs::write(&secret, b"keep").unwrap();
    let fixture = tempfile::NamedTempFile::new().unwrap();
    fs::write(fixture.path(), b"source").unwrap();

    let run = run_directory();
    let case = run.case("nested-links").unwrap();
    fs::create_dir(case.path().join("a")).unwrap();
    symlink(outside.path(), case.path().join("a/b")).unwrap();
    let w_err = case.write("a/b/c/file", b"changed").unwrap_err();
    assert!(w_err.contains("symlink"), "{w_err}");
    let c_err = case.copy(fixture.path(), "a/b/c/file").unwrap_err();
    assert!(c_err.contains("symlink"), "{c_err}");
    assert!(!outside.path().join("c").exists());

    // Direct and nested symlinks inside a copy source tree must fail closed.
    let src_dir = tempfile::tempdir().unwrap();
    let direct_link = src_dir.path().join("direct_link");
    symlink(&secret, &direct_link).unwrap();
    let d_err = case.copy(&direct_link, "dst_direct").unwrap_err();
    assert!(d_err.contains("expected regular fixture file or directory:"), "{d_err}");
    let dangling_src = src_dir.path().join("dangling_src");
    symlink(src_dir.path().join("absent"), &dangling_src).unwrap();
    let dl_err = case.copy(&dangling_src, "dst_dangling").unwrap_err();
    assert!(dl_err.contains("expected regular fixture file or directory:"), "{dl_err}");
    assert!(!case.path().join("dst_direct").exists());

    let tree_src = src_dir.path().join("tree");
    fs::create_dir_all(tree_src.join("sub")).unwrap();
    symlink(&secret, tree_src.join("sub/bad_link")).unwrap();
    let t_err = case.copy(&tree_src, "dst_tree").unwrap_err();
    assert!(t_err.contains("expected regular fixture file or directory:"), "{t_err}");
    assert!(!case.path().join("dst_tree/sub/bad_link").exists());
}
