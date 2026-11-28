// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fixture writes and copies that replace hard links, keep permissions,
//! and reject empty or root JSON destinations.

use super::*;

#[test]
fn nested_regular_writes_and_disjoint_copies_still_work() {
    let fixture = tempfile::tempdir().unwrap();
    fs::create_dir(fixture.path().join("directory")).unwrap();
    fs::write(fixture.path().join("directory/value"), b"copied").unwrap();
    let run = run_directory();
    let case = run.case("regular").unwrap();
    case.write("nested/value", b"first").unwrap();
    case.write("nested/value", b"replacement").unwrap();
    case.copy(fixture.path(), "copied").unwrap();
    case.copy(&fixture.path().join("directory/value"), "single-file")
        .unwrap();
    assert_eq!(
        fs::read(case.path().join("nested/value")).unwrap(),
        b"replacement"
    );
    assert_eq!(
        fs::read(case.path().join("copied/directory/value")).unwrap(),
        b"copied"
    );
    assert_eq!(
        fs::read(case.path().join("single-file")).unwrap(),
        b"copied"
    );
}

#[test]
fn writes_replace_hard_links_without_changing_the_external_file() {
    let outside = tempfile::tempdir().unwrap();
    let sentinel = outside.path().join("sentinel");
    fs::write(&sentinel, b"keep").unwrap();
    let run = run_directory();
    let case = run.case("write-hard-link").unwrap();
    fs::hard_link(&sentinel, case.path().join("value")).unwrap();

    case.write("value", b"replacement").unwrap();

    assert_eq!(fs::read(&sentinel).unwrap(), b"keep");
    assert_eq!(fs::read(case.path().join("value")).unwrap(), b"replacement");
}

#[cfg(unix)]
#[test]
fn rewriting_an_executable_fixture_keeps_it_executable() {
    use std::os::unix::fs::PermissionsExt;

    let run = run_directory();
    let mut case = run.case("executable-rewrite").unwrap();
    case.write("script", b"#!/bin/sh\nexit 1\n").unwrap();
    let script = case.path().join("script");
    fs::set_permissions(&script, fs::Permissions::from_mode(0o751)).unwrap();

    case.write("script", b"#!/bin/sh\nexit 23\n").unwrap();

    assert_eq!(
        fs::metadata(&script).unwrap().permissions().mode() & 0o777,
        0o751
    );
    case.run(&Invocation::new(script, &[]))
        .unwrap()
        .expect_code(23)
        .unwrap();
}

#[test]
fn copies_replace_direct_and_nested_hard_links_without_changing_targets() {
    for copy_directory in [false, true] {
        let fixture = tempfile::tempdir().unwrap();
        fs::create_dir(fixture.path().join("nested")).unwrap();
        let source = fixture.path().join("nested/value");
        fs::write(&source, b"source").unwrap();
        let outside = tempfile::tempdir().unwrap();
        let sentinel = outside.path().join("sentinel");
        fs::write(&sentinel, b"keep").unwrap();
        let run = run_directory();
        let case = run.case("copy-hard-link").unwrap();
        let destination = if copy_directory {
            let nested = case.path().join("copied/nested");
            fs::create_dir_all(&nested).unwrap();
            nested.join("value")
        } else {
            case.path().join("copied")
        };
        fs::hard_link(&sentinel, &destination).unwrap();

        case.copy(
            if copy_directory {
                fixture.path()
            } else {
                &source
            },
            "copied",
        )
        .unwrap();

        assert_eq!(fs::read(&sentinel).unwrap(), b"keep");
        assert_eq!(fs::read(destination).unwrap(), b"source");
    }
}

#[cfg(unix)]
#[test]
fn copied_replacements_keep_source_permissions_without_chmoding_aliases() {
    use std::os::unix::fs::PermissionsExt;

    let fixture = tempfile::NamedTempFile::new().unwrap();
    fs::write(fixture.path(), b"source").unwrap();
    fs::set_permissions(fixture.path(), fs::Permissions::from_mode(0o751)).unwrap();
    let outside = tempfile::tempdir().unwrap();
    let sentinel = outside.path().join("sentinel");
    fs::write(&sentinel, b"keep").unwrap();
    fs::set_permissions(&sentinel, fs::Permissions::from_mode(0o640)).unwrap();
    let run = run_directory();
    let case = run.case("copy-mode").unwrap();
    let destination = case.path().join("copied");
    fs::hard_link(&sentinel, &destination).unwrap();

    case.copy(fixture.path(), "copied").unwrap();

    assert_eq!(
        fs::metadata(&sentinel).unwrap().permissions().mode() & 0o777,
        0o640
    );
    assert_eq!(
        fs::metadata(destination).unwrap().permissions().mode() & 0o777,
        0o751
    );
    assert_eq!(fs::read(sentinel).unwrap(), b"keep");
}

#[test]
fn json_writes_to_an_empty_destination_return_an_error() {
    assert!(
        write_json(
            std::path::Path::new(""),
            &serde_json::json!({"result": "unused"}),
        )
        .is_err()
    );
}

#[cfg(unix)]
#[test]
fn json_writes_to_a_root_destination_return_an_error() {
    assert!(
        write_json(
            std::path::Path::new("/"),
            &serde_json::json!({"result": "unused"}),
        )
        .is_err()
    );
}

#[test]
fn json_replacements_preserve_external_hard_link_targets() {
    let outside = tempfile::tempdir().unwrap();
    let run = run_directory();
    let root = run.path().to_path_buf();
    let sentinel = outside.path().join("sentinel");
    fs::write(&sentinel, b"keep").unwrap();
    fs::hard_link(&sentinel, root.join("summary.json")).unwrap();

    write_json(
        &root.join("summary.json"),
        &serde_json::json!({"result": "replacement"}),
    )
    .unwrap();
    assert_eq!(fs::read(sentinel).unwrap(), b"keep");
    let summary: serde_json::Value =
        serde_json::from_slice(&fs::read(root.join("summary.json")).unwrap()).unwrap();
    assert_eq!(summary["result"], "replacement");
}

#[test]
fn failure_text_replacements_preserve_external_hard_link_targets() {
    let outside = tempfile::tempdir().unwrap();
    let sentinel = outside.path().join("sentinel");
    fs::write(&sentinel, b"keep").unwrap();
    let run = run_directory();
    let root = run.path().to_path_buf();
    fs::hard_link(&sentinel, root.join("failure.txt")).unwrap();

    let error = run
        .finish(Err("original failure".into()), None)
        .unwrap_err();

    assert!(error.contains("original failure"), "{error}");
    assert!(error.contains("evidence retained at"), "{error}");
    assert_eq!(fs::read(sentinel).unwrap(), b"keep");
    assert_eq!(
        fs::read(root.join("failure.txt")).unwrap(),
        b"original failure"
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn evidence_export_replaces_hard_links_without_changing_external_files() {
    let outside = tempfile::tempdir().unwrap();
    let sentinel = outside.path().join("sentinel");
    fs::write(&sentinel, b"keep").unwrap();
    let run = run_directory();
    let root = run.path().to_path_buf();
    let diagnostics = tempfile::tempdir().unwrap();
    let exported = diagnostics.path().join(root.file_name().unwrap());
    fs::create_dir(&exported).unwrap();
    fs::hard_link(&sentinel, exported.join("failure.txt")).unwrap();

    let error = run
        .finish(Err("original failure".into()), Some(diagnostics.path()))
        .unwrap_err();

    assert!(error.contains("original failure"), "{error}");
    assert!(error.contains("evidence exported to"), "{error}");
    assert_eq!(fs::read(&sentinel).unwrap(), b"keep");
    assert_eq!(
        fs::read(exported.join("failure.txt")).unwrap(),
        b"original failure"
    );
    fs::remove_dir_all(root).unwrap();
}
