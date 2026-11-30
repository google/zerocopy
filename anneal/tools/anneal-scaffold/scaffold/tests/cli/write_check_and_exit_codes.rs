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

#[test]
fn help_missing_option_values_and_duplicate_mode_flags() {
    let dir = Dir::new("help_dup");
    let flag = |s: &str| PathBuf::from(s);
    let good = dir.write("good.json", &capture(&["rust-path-v1::a"]));
    let out = dir.path("Out.lean");
    let alt = dir.path("Alt.lean");

    for args in
        [vec![flag("-h")], vec![flag("--help")], vec![flag("--out"), out.clone(), flag("--help")]]
    {
        let refs: Vec<&Path> = args.iter().map(PathBuf::as_path).collect();
        let output = run(&refs);
        assert_eq!(code(&output), Some(0), "{args:?}");
        assert!(String::from_utf8_lossy(&output.stdout).contains("usage: anneal-scaffold"));
        assert!(output.stderr.is_empty(), "{}", stderr(&output));
        assert!(!out.exists());
    }

    for args in [
        vec![flag("--capture")],
        vec![flag("--out")],
        vec![flag("--check")],
        vec![flag("--capture"), good.clone(), flag("--out"), out.clone(), flag("--module")],
    ] {
        let refs: Vec<&Path> = args.iter().map(PathBuf::as_path).collect();
        let output = run(&refs);
        assert_eq!(code(&output), Some(2), "{args:?}");
        assert!(stderr(&output).contains("needs a value"), "{}", stderr(&output));
        assert!(!out.exists());
    }

    for dup in [
        vec![
            flag("--capture"),
            good.clone(),
            flag("--out"),
            out.clone(),
            flag("--out"),
            alt.clone(),
        ],
        vec![flag("--capture"), good, flag("--check"), out.clone(), flag("--check"), alt.clone()],
    ] {
        let refs: Vec<&Path> = dup.iter().map(PathBuf::as_path).collect();
        let output = run(&refs);
        assert_eq!(code(&output), Some(2), "{dup:?}");
        assert!(stderr(&output).contains("give exactly one of --out or --check"));
        assert!(!out.exists() && !alt.exists());
    }
}

#[test]
fn check_directory_non_utf8_and_missing_out_parent() {
    let dir = Dir::new("check_edge");
    let flag = |s: &str| PathBuf::from(s);
    let good = dir.write("good.json", &capture(&["rust-path-v1::a"]));

    let sub = dir.path("subdir");
    fs::create_dir(&sub).unwrap();
    let chk_dir = run(&[&flag("--capture"), &good, &flag("--check"), &sub]);
    assert_eq!(code(&chk_dir), Some(2));
    assert!(stderr(&chk_dir).contains("is not a regular file"), "{}", stderr(&chk_dir));

    let cap_dir = run(&[&flag("--capture"), &sub, &flag("--out"), &dir.path("Out.lean")]);
    assert_eq!(code(&cap_dir), Some(2));
    assert!(stderr(&cap_dir).contains("is not a regular file"), "{}", stderr(&cap_dir));

    let non_utf8_chk = dir.path("raw.lean");
    fs::write(&non_utf8_chk, [0xffu8, 0xfe]).unwrap();
    let stale = run(&[&flag("--capture"), &good, &flag("--check"), &non_utf8_chk]);
    assert_eq!(code(&stale), Some(1));
    assert!(stderr(&stale).contains("is stale"), "{}", stderr(&stale));

    let non_utf8_cap = dir.path("raw.json");
    fs::write(&non_utf8_cap, [0xffu8]).unwrap();
    let out_bad_cap = dir.path("Never.lean");
    let bad_cap = run(&[&flag("--capture"), &non_utf8_cap, &flag("--out"), &out_bad_cap]);
    assert_eq!(code(&bad_cap), Some(2));
    assert!(stderr(&bad_cap).contains("is not UTF-8"), "{}", stderr(&bad_cap));
    assert!(!out_bad_cap.exists());

    let no_parent = dir.path("missing_parent").join("AutoScaffold.lean");
    let missing_par = run(&[&flag("--capture"), &good, &flag("--out"), &no_parent]);
    assert_eq!(code(&missing_par), Some(2));
    assert!(stderr(&missing_par).contains("cannot write"), "{}", stderr(&missing_par));
    assert!(!dir.path("missing_parent").exists());
}

#[test]
fn module_name_validation_and_multi_segment_roundtrip() {
    let dir = Dir::new("mod_names");
    let flag = |s: &str| PathBuf::from(s);
    let good = dir.write("good.json", &capture(&["rust-path-v1::a"]));
    let out = dir.path("Multi.lean");

    for bad in ["Init.Foo", "Lean.Bar", "Anneal.Baz", "", "A..B", "A.1B"] {
        let output =
            run(&[&flag("--capture"), &good, &flag("--out"), &out, &flag("--module"), &flag(bad)]);
        assert_eq!(code(&output), Some(2), "{bad}");
        assert!(!out.exists(), "{bad}");
    }

    let ok = run(&[
        &flag("--capture"),
        &good,
        &flag("--out"),
        &out,
        &flag("--module"),
        &flag("Foo.Bar_1"),
    ]);
    assert_eq!(code(&ok), Some(0), "{}", stderr(&ok));
    assert!(fs::read_to_string(&out).unwrap().contains("namespace Foo.Bar_1"));

    let chk = run(&[
        &flag("--capture"),
        &good,
        &flag("--check"),
        &out,
        &flag("--module"),
        &flag("Foo.Bar_1"),
    ]);
    assert_eq!(code(&chk), Some(0), "{}", stderr(&chk));
    assert!(chk.stdout.is_empty() && chk.stderr.is_empty());
}

#[test]
fn unusable_capture_contents_exit_one_without_writing() {
    let dir = Dir::new("bad_cap");
    let flag = |s: &str| PathBuf::from(s);
    let out = dir.path("Bad.lean");

    let empty = dir.write("empty.json", &capture(&[]));
    let r_empty = run(&[&flag("--capture"), &empty, &flag("--out"), &out]);
    assert_eq!(code(&r_empty), Some(1));
    assert!(stderr(&r_empty).contains("program.bodies is empty"), "{}", stderr(&r_empty));
    assert!(!out.exists());

    let dup = dir.write("dup.json", &capture(&["rust-path-v1::same", "rust-path-v1::same"]));
    let r_dup = run(&[&flag("--capture"), &dup, &flag("--out"), &out]);
    assert_eq!(code(&r_dup), Some(1));
    assert!(!out.exists());

    let bad_prof = dir.write(
        "prof.json",
        r#"{"schema_version":5,"program":{"mir_profile_version":99,"bodies":[]}}"#,
    );
    let r_prof = run(&[&flag("--capture"), &bad_prof, &flag("--out"), &out]);
    assert_eq!(code(&r_prof), Some(1));
    assert!(stderr(&r_prof).contains("mir_profile_version"), "{}", stderr(&r_prof));
    assert!(!out.exists());
}
