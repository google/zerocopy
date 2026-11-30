// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for CLI path validation, aliasing, and non-UTF-8 args.

use super::*;

pub(super) fn refuses_parent_components_symlinks_and_non_files() {
    let dir = Dir::new("paths");
    let flag = |s: &str| PathBuf::from(s);
    let good = dir.write("good.json", &capture(&["rust-path-v1::a"]));

    let traversal = dir.path("sub").join("..").join("AutoScaffold.lean");
    assert_eq!(code(&run(&[&flag("--capture"), &good, &flag("--out"), &traversal])), Some(2));
    let traversal_in = dir.path("sub").join("..").join("good.json");
    let out = dir.path("AutoScaffold.lean");
    assert_eq!(code(&run(&[&flag("--capture"), &traversal_in, &flag("--out"), &out])), Some(2));

    // An output directory is not overwritten.
    fs::create_dir(dir.path("outdir")).unwrap();
    assert_eq!(
        code(&run(&[&flag("--capture"), &good, &flag("--out"), &dir.path("outdir")])),
        Some(2)
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        // A symlinked capture is refused rather than followed.
        let linked_capture = dir.path("linked.json");
        symlink(&good, &linked_capture).unwrap();
        assert_eq!(
            code(&run(&[&flag("--capture"), &linked_capture, &flag("--out"), &out])),
            Some(2)
        );
        // A symlinked output is refused, and its target is left untouched.
        let target = dir.write("target.lean", "untouched");
        let linked_out = dir.path("linked.lean");
        symlink(&target, &linked_out).unwrap();
        assert_eq!(code(&run(&[&flag("--capture"), &good, &flag("--out"), &linked_out])), Some(2));
        assert_eq!(fs::read_to_string(&target).unwrap(), "untouched");
        assert_eq!(
            code(&run(&[&flag("--capture"), &good, &flag("--check"), &linked_out])),
            Some(2)
        );
    }
}

#[cfg(unix)]
pub(super) fn non_utf8_arguments_are_usage_errors_or_paths() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt as _};

    let dir = Dir::new("non-utf8");
    let good = dir.write("good.json", &capture(&["rust-path-v1::a"]));
    let out = dir.path("AutoScaffold.lean");
    let bad = OsStr::from_bytes(b"A\xff");
    let flag = |s: &str| PathBuf::from(s);
    // A non-UTF-8 flag or `--module` value is a usage error, not a panic.
    for args in [
        vec![flag("--capture"), good.clone(), flag("--out"), out.clone(), PathBuf::from(bad)],
        vec![
            flag("--capture"),
            good.clone(),
            flag("--out"),
            out.clone(),
            flag("--module"),
            PathBuf::from(bad),
        ],
    ] {
        let refs: Vec<&Path> = args.iter().map(PathBuf::as_path).collect();
        assert_eq!(code(&run(&refs)), Some(2), "{args:?}");
        assert!(!out.exists(), "a usage error must not write output: {args:?}");
    }
    // A non-UTF-8 output path is an ordinary path.
    let odd_out = dir.path("x").with_file_name(bad);
    let output = run(&[&flag("--capture"), &good, &flag("--out"), &odd_out]);
    assert_eq!(code(&output), Some(0), "{}", stderr(&output));
    assert!(odd_out.is_file());
}

pub(super) fn refuses_an_output_that_names_the_capture() {
    let dir = Dir::new("alias");
    let text = capture(&["rust-path-v1::a"]);
    let good = dir.write("capture.json", &text);
    let flag = |s: &str| PathBuf::from(s);
    // Another spelling of the capture's path, and a hard link to it.
    let spelled = dir.path(".").join("capture.json");
    let linked = dir.path("linked.json");
    fs::hard_link(&good, &linked).unwrap();
    for out in [good.clone(), spelled, linked] {
        let output = run(&[&flag("--capture"), &good, &flag("--out"), &out]);
        assert_eq!(code(&output), Some(2), "{out:?}: {}", stderr(&output));
        assert!(stderr(&output).contains("names the --capture file"), "{}", stderr(&output));
        assert_eq!(fs::read_to_string(&good).unwrap(), text, "{out:?}");
    }
    // `--check` against the capture only reads it, so it is not refused.
    let output = run(&[&flag("--capture"), &good, &flag("--check"), &good]);
    assert_eq!(code(&output), Some(1), "{}", stderr(&output));
}

#[test]
fn empty_dot_and_dotdot_paths_validated_across_flags() {
    let dir = Dir::new("dot_paths");
    let flag = |s: &str| PathBuf::from(s);
    let good = dir.write("good.json", &capture(&["rust-path-v1::a"]));
    let out = dir.path("AutoScaffold.lean");

    for args in [
        [flag("--capture"), flag(""), flag("--out"), out.clone()],
        [flag("--capture"), good.clone(), flag("--out"), flag("")],
        [flag("--capture"), good.clone(), flag("--check"), flag("")],
    ] {
        let refs: Vec<&Path> = args.iter().map(PathBuf::as_path).collect();
        let res = run(&refs);
        assert_eq!(code(&res), Some(2), "{args:?}");
        assert!(stderr(&res).contains("non-empty"), "{}", stderr(&res));
    }

    fs::create_dir(dir.path("sub")).unwrap();
    let dotdot_chk = dir.path("sub").join("..").join("AutoScaffold.lean");
    let res = run(&[&flag("--capture"), &good, &flag("--check"), &dotdot_chk]);
    assert_eq!(code(&res), Some(2));
    assert!(stderr(&res).contains("contain no `..`"), "{}", stderr(&res));

    let dot_cap = dir.path(".").join("good.json");
    let dot_out = dir.path(".").join("AutoScaffold.lean");
    assert_eq!(code(&run(&[&flag("--capture"), &dot_cap, &flag("--out"), &dot_out])), Some(0));
    assert_eq!(code(&run(&[&flag("--capture"), &dot_cap, &flag("--check"), &dot_out])), Some(0));
}

#[cfg(unix)]
#[test]
fn non_utf8_capture_and_check_paths_roundtrip_and_detect_drift() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt as _};

    let dir = Dir::new("non_utf8_io");
    let flag = |s: &str| PathBuf::from(s);
    let cap_a = dir.path("x").with_file_name(OsStr::from_bytes(b"cap\xff.json"));
    let cap_b = dir.path("x").with_file_name(OsStr::from_bytes(b"cap2\xff.json"));
    let out = dir.path("x").with_file_name(OsStr::from_bytes(b"out\xfe.lean"));
    fs::write(&cap_a, capture(&["rust-path-v1::a"])).unwrap();
    fs::write(&cap_b, capture(&["rust-path-v1::b"])).unwrap();

    let w = run(&[&flag("--capture"), &cap_a, &flag("--out"), &out]);
    assert_eq!(code(&w), Some(0), "{}", stderr(&w));
    assert_eq!(code(&run(&[&flag("--capture"), &cap_a, &flag("--check"), &out])), Some(0));
    let drift = run(&[&flag("--capture"), &cap_b, &flag("--check"), &out]);
    assert_eq!(code(&drift), Some(1));
    assert!(stderr(&drift).contains("is stale"), "{}", stderr(&drift));

    let linked = dir.path("x").with_file_name(OsStr::from_bytes(b"link\xfe.json"));
    fs::hard_link(&cap_a, &linked).unwrap();
    let alias = run(&[&flag("--capture"), &cap_a, &flag("--out"), &linked]);
    assert_eq!(code(&alias), Some(2));
    assert!(stderr(&alias).contains("names the --capture file"), "{}", stderr(&alias));

    let bad_bytes = dir.path("x").with_file_name(OsStr::from_bytes(b"bad\xff.json"));
    fs::write(&bad_bytes, [0xffu8, 0xfe]).unwrap();
    let non_utf8 = run(&[&flag("--capture"), &bad_bytes, &flag("--check"), &out]);
    assert_eq!(code(&non_utf8), Some(2));
    assert!(stderr(&non_utf8).contains("is not UTF-8"), "{}", stderr(&non_utf8));
}

#[test]
fn write_output_overwrites_cleanly_and_rejects_directories_without_temps() {
    let dir = Dir::new("atomic_out");
    let flag = |s: &str| PathBuf::from(s);
    let good = dir.write("good.json", &capture(&["rust-path-v1::a"]));
    let out = dir.write("AutoScaffold.lean", "stale content");

    let ok = run(&[&flag("--capture"), &good, &flag("--out"), &out]);
    assert_eq!(code(&ok), Some(0), "{}", stderr(&ok));
    assert!(fs::read_to_string(&out).unwrap().contains("namespace AutoScaffold"));

    for bad_dir in [dir.path("sub"), PathBuf::from("/")] {
        if bad_dir != Path::new("/") {
            fs::create_dir(&bad_dir).unwrap();
        }
        assert_eq!(code(&run(&[&flag("--capture"), &good, &flag("--check"), &bad_dir])), Some(2));
        assert_eq!(code(&run(&[&flag("--capture"), &bad_dir, &flag("--out"), &out])), Some(2));
        assert_eq!(code(&run(&[&flag("--capture"), &good, &flag("--out"), &bad_dir])), Some(2));
    }
    let no_parent = dir.path("absent").join("AutoScaffold.lean");
    assert_eq!(code(&run(&[&flag("--capture"), &good, &flag("--out"), &no_parent])), Some(2));

    let entries: Vec<_> = fs::read_dir(&dir.dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert!(!entries.iter().any(|n| n.contains(".tmp-")), "stray temp: {entries:?}");
}

#[cfg(unix)]
#[test]
fn dangling_symlinks_refused_for_capture_out_and_check() {
    use std::os::unix::fs::symlink;

    let dir = Dir::new("dangling");
    let flag = |s: &str| PathBuf::from(s);
    let good = dir.write("good.json", &capture(&["rust-path-v1::a"]));
    let absent_target = dir.path("missing_target");
    let dangling = dir.path("dangling_link");
    symlink(&absent_target, &dangling).unwrap();

    for mode in ["--out", "--check"] {
        let res = run(&[&flag("--capture"), &good, &flag(mode), &dangling]);
        assert_eq!(code(&res), Some(2), "{mode}: {}", stderr(&res));
        assert!(stderr(&res).contains("is not a regular file"), "{}", stderr(&res));
        assert!(!absent_target.exists());
    }
    let out = dir.path("Out.lean");
    let cap_res = run(&[&flag("--capture"), &dangling, &flag("--out"), &out]);
    assert_eq!(code(&cap_res), Some(2));
    assert!(stderr(&cap_res).contains("is not a regular file"), "{}", stderr(&cap_res));
    assert!(!out.exists());
}
