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
