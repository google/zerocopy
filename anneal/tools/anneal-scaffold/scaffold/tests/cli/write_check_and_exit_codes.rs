// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `--out`/`--check` drift and exit-code semantics.

use super::*;

pub(super) fn write_then_check_detects_drift_and_reordering() {
    let dir = Dir::new("drift");
    let forward = dir.write("forward.json", &capture(&["rust-path-v1::a", "rust-path-v1::b"]));
    let reverse = dir.write("reverse.json", &capture(&["rust-path-v1::b", "rust-path-v1::a"]));
    let out = dir.path("AutoScaffold.lean");
    let flag = |s: &str| PathBuf::from(s);

    let output = run(&[&flag("--capture"), &forward, &flag("--out"), &out]);
    assert_eq!(code(&output), Some(0), "{}", stderr(&output));
    let written = fs::read_to_string(&out).unwrap();
    assert!(written.contains("namespace AutoScaffold"));
    assert!(written.contains("namespace b_a"));

    // Writing is deterministic, and --check accepts the file it wrote.
    let output = run(&[&flag("--capture"), &forward, &flag("--out"), &out]);
    assert_eq!(code(&output), Some(0));
    assert_eq!(fs::read_to_string(&out).unwrap(), written);
    let output = run(&[&flag("--capture"), &forward, &flag("--check"), &out]);
    assert_eq!(code(&output), Some(0), "{}", stderr(&output));

    // Reordered bodies, a hand edit, and a missing file are all drift.
    let output = run(&[&flag("--capture"), &reverse, &flag("--check"), &out]);
    assert_eq!(code(&output), Some(1));
    assert!(stderr(&output).contains("is stale"), "{}", stderr(&output));
    fs::write(&out, written.replace("rfl", "sorry")).unwrap();
    let output = run(&[&flag("--capture"), &forward, &flag("--check"), &out]);
    assert_eq!(code(&output), Some(1));
    let output = run(&[&flag("--capture"), &forward, &flag("--check"), &dir.path("absent.lean")]);
    assert_eq!(code(&output), Some(1));

    // A custom module name names the namespace.
    let output = scaffold()
        .args(["--module", "Proof.AutoScaffold", "--capture"])
        .arg(&forward)
        .arg("--out")
        .arg(&out)
        .output()
        .unwrap();
    assert_eq!(code(&output), Some(0), "{}", stderr(&output));
    assert!(fs::read_to_string(&out).unwrap().contains("namespace Proof.AutoScaffold"));
}

pub(super) fn unusable_captures_exit_one_and_usage_errors_exit_two() {
    let dir = Dir::new("errors");
    let out = dir.path("AutoScaffold.lean");
    let flag = |s: &str| PathBuf::from(s);

    let stale_schema = dir.write("old.json", r#"{"schema_version": 4, "program": {}}"#);
    let output = run(&[&flag("--capture"), &stale_schema, &flag("--out"), &out]);
    assert_eq!(code(&output), Some(1));
    assert!(stderr(&output).contains("schema_version"), "{}", stderr(&output));
    assert!(!out.exists(), "a rejected capture must not write output");

    let malformed = dir.write("bad.json", "{");
    assert_eq!(code(&run(&[&flag("--capture"), &malformed, &flag("--out"), &out])), Some(1));

    let good = dir.write("good.json", &capture(&["rust-path-v1::a"]));
    for args in [
        vec![flag("--capture"), good.clone()],
        vec![flag("--out"), out.clone()],
        vec![
            flag("--capture"),
            good.clone(),
            flag("--out"),
            out.clone(),
            flag("--check"),
            out.clone(),
        ],
        vec![flag("--capture"), good.clone(), flag("--out"), out.clone(), flag("--bogus")],
        vec![
            flag("--capture"),
            good.clone(),
            flag("--out"),
            out.clone(),
            flag("--module"),
            flag("lower"),
        ],
        vec![
            flag("--capture"),
            good.clone(),
            flag("--out"),
            out.clone(),
            flag("--module"),
            flag("Trusted.AutoScaffold"),
        ],
        vec![flag("--capture"), dir.path("missing.json"), flag("--out"), out.clone()],
    ] {
        let refs: Vec<&Path> = args.iter().map(PathBuf::as_path).collect();
        assert_eq!(code(&run(&refs)), Some(2), "{args:?}");
        assert!(!out.exists(), "a usage error must not write output: {args:?}");
    }
}
