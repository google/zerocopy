// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `init` scaffolding, failure-receipt hints, output formats, and broken
//! pipes.

use super::*;

#[path = "init_and_receipt_output/failure_hints.rs"]
mod failure_hints;
#[path = "init_and_receipt_output/output_formats.rs"]
mod output_formats;

#[test]
fn testkit_parses_cli_failure_receipt_cleanly() {
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    std::fs::write(&request, b"not JSON\n").unwrap();
    let mut cmd = command(Route::Direct, project.path());
    cmd.args(["verify", "--format", "json"]).arg("--request").arg(&request);
    #[cfg(not(feature = "setup"))]
    cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let output = cmd.output().unwrap();
    assert_result(&output, 1, "", "");
    let parsed = anneal_testkit::VerifyReceipt::from_json_slice(&output.stdout).unwrap();
    anneal_testkit::assert_rejected(&parsed, "unsupported", Some("request"), "").unwrap();
}

#[test]
fn init_scaffolds_cargo_and_standalone_without_overwriting() {
    use std::fs;

    for route in [Route::Direct, Route::Cargo] {
        let project = tempfile::tempdir().unwrap();
        let no_manifest = command(route, project.path()).arg("init").output().unwrap();
        assert_result(&no_manifest, 1, "", "no Cargo.toml found");

        fs::write(project.path().join("Cargo.toml"), "[workspace]\nmembers = [\"a\"]\n").unwrap();
        let workspace = command(route, project.path()).arg("init").output().unwrap();
        assert_result(&workspace, 1, "", "virtual workspace");

        fs::write(
            project.path().join("Cargo.toml"),
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        let ok = command(route, project.path()).arg("init").output().unwrap();
        assert_result(&ok, 0, "Initialized Anneal proof files:", "");
        assert!(project.path().join("proof/Spec.lean").is_file());
        assert!(project.path().join("proof/Proof.lean").is_file());
        let spec_text = fs::read_to_string(project.path().join("proof/Spec.lean")).unwrap();
        let proof_text = fs::read_to_string(project.path().join("proof/Proof.lean")).unwrap();
        assert!(spec_text.starts_with("module\nprelude\npublic import Trusted.MirSemantics"));
        assert!(spec_text.contains("@[expose] public section"));
        assert!(!spec_text.contains("sorry"));
        assert!(proof_text.starts_with("module\nprelude\npublic import Expected"));
        assert!(proof_text.contains("public theorem verify : Expected.claim"));

        let second = command(route, project.path()).arg("init").output().unwrap();
        assert_result(&second, 1, "", "refusing to overwrite existing file");

        let standalone_dir = project.path().join("hello");
        let standalone = command(route, project.path())
            .args(["init", "--standalone", "--proof-dir"])
            .arg(&standalone_dir)
            .output()
            .unwrap();
        assert_result(&standalone, 0, "cargo anneal verify --request", "");
        for name in ["lib.rs", "request.json", "Spec.lean", "Proof.lean"] {
            assert!(standalone_dir.join(name).is_file(), "missing {name}");
        }
        let sa_spec = fs::read_to_string(standalone_dir.join("Spec.lean")).unwrap();
        let sa_proof = fs::read_to_string(standalone_dir.join("Proof.lean")).unwrap();
        assert!(sa_spec.starts_with("module\nprelude\npublic import Trusted.MirSemantics"));
        assert!(sa_proof.contains("public theorem verify : Expected.claim"));
    }
}

#[test]
fn init_profile_v2_scaffolds_specs_v2_and_conflicts_with_standalone() {
    use std::fs;

    for route in [Route::Direct, Route::Cargo] {
        let project = tempfile::tempdir().unwrap();
        fs::write(
            project.path().join("Cargo.toml"),
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        let ok = command(route, project.path()).args(["init", "--profile", "v2"]).output().unwrap();
        assert_result(&ok, 0, "mir_profile_version = 2", "");
        let spec_text = fs::read_to_string(project.path().join("proof/Spec.lean")).unwrap();
        let proof_text = fs::read_to_string(project.path().join("proof/Proof.lean")).unwrap();
        assert!(spec_text.contains("def specs : SpecsV2 where"), "{spec_text}");
        assert!(proof_text.contains("public theorem verify : Expected.claim"), "{proof_text}");

        let conflict = command(route, project.path())
            .args(["init", "--standalone", "--profile", "v2", "--proof-dir"])
            .arg(project.path().join("standalone"))
            .output()
            .unwrap();
        assert_result(&conflict, 2, "", "cannot be used with");
        assert!(!project.path().join("standalone").exists());
    }
}

#[test]
fn init_validates_manifests_select_profile_and_atomicity() {
    use std::fs;
    let pkg = "[package]\nname = \"w\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    for route in [Route::Direct, Route::Cargo] {
        let dir = tempfile::tempdir().unwrap();
        let chk = |a: &[&str], rc, out, err| {
            assert_result(&command(route, dir.path()).args(a).output().unwrap(), rc, out, err);
        };
        fs::write(dir.path().join("Cargo.toml"), "[workspace]\n# [package]\n").unwrap();
        chk(&["init"], 1, "", "virtual workspace");
        fs::write(dir.path().join("Cargo.toml"), format!("[workspace]\n{pkg}")).unwrap();
        chk(&["init"], 0, "proof", "");

        let (sub, part, sa) = (dir.path().join("sub"), dir.path().join("p"), dir.path().join("s"));
        for d in [&sub, &part, &sa] {
            fs::create_dir_all(d).unwrap();
        }
        let sub_m = sub.join("Cargo.toml");
        fs::write(&sub_m, pkg).unwrap();
        fs::write(part.join("Proof.lean"), "-- keep\n").unwrap();
        fs::write(sa.join("request.json"), "{}").unwrap();
        let (sm, ps, sas) = (sub_m.to_str().unwrap(), part.to_str().unwrap(), sa.to_str().unwrap());

        chk(&["init", "--manifest-path", sm, "--select", "m::f"], 0, "--select m::f", "");
        assert!(sub.join("proof/Spec.lean").is_file());
        for bad in ["  ", "a\nb"] {
            chk(&["init", "--manifest-path", sm, "--select", bad], 1, "", "empty or multiline");
        }
        chk(&["init", "--manifest-path", sm, "--proof-dir", ps], 1, "", "refusing to overwrite");
        assert!(!part.join("Spec.lean").exists());
        chk(&["init", "--standalone", "--proof-dir", sas], 1, "", "refusing to overwrite");
        assert!(!sa.join("lib.rs").exists() && !sa.join("Spec.lean").exists());
        chk(&["init", "--manifest-path", sub.to_str().unwrap()], 1, "", "regular non-symlink file");
        for a in [
            &["init", "--profile", "v3"][..],
            &["init", "--standalone", "--manifest-path", sm],
            &["init", "--standalone", "--select", "f"],
        ] {
            chk(a, 2, "", "");
        }
    }
}

#[test]
fn init_rejects_bad_proof_dir_paths_and_symlinks() {
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname=\"d\"\nversion=\"0.1.0\"\nedition=\"2024\"\n",
    )
    .unwrap();
    let f = dir.path().join("f");
    fs::write(&f, b"x").unwrap();
    let chk = |a: &[&str], rc, err| {
        assert_result(&command(Route::Direct, dir.path()).args(a).output().unwrap(), rc, "", err);
    };
    chk(&["init", "--proof-dir", ""], 2, "");
    chk(&["init", "--proof-dir", "sub/.."], 1, "ending in '..'");
    chk(&["init", "--proof-dir", f.to_str().unwrap()], 1, "found non-directory");
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let lm = dir.path().join("l.toml");
        symlink(dir.path().join("Cargo.toml"), &lm).unwrap();
        chk(&["init", "--manifest-path", lm.to_str().unwrap()], 1, "regular non-symlink file");
        let out = tempfile::tempdir().unwrap();
        fs::write(out.path().join("Spec.lean"), b"-- keep\n").unwrap();
        let ld = dir.path().join("ld");
        symlink(out.path(), &ld).unwrap();
        for p in [ld.clone(), ld.join(".")] {
            chk(&["init", "--proof-dir", p.to_str().unwrap()], 1, "symlink");
        }
        assert!(!out.path().join("Proof.lean").exists());
    }
}

#[test]
fn cli_dispatch_skill_global_flags_and_colored_stderr_errors() {
    let dir = tempfile::tempdir().unwrap();
    for route in [Route::Direct, Route::Cargo] {
        for (a, rc, out) in [
            (&["skill"][..], 0, "cargo anneal verify"),
            (&["skill", "list"], 0, "spec-authoring"),
            (&["skill", "spec-authoring"], 0, "name: spec-authoring"),
            (&["skill", "proof-scaling"], 0, "name: proof-scaling"),
            (&["skill", "--example"], 0, "pub fn zero()"),
            (&["--version"], 0, "cargo-anneal "),
            (&["bogus"], 2, ""),
            (&["skill", "list", "--example"], 2, ""),
            (&["-q", "-v", "skill"], 2, ""),
        ] {
            assert_result(&command(route, dir.path()).args(a).output().unwrap(), rc, out, "");
        }
        let col = command(route, dir.path()).args(["--color", "always", "init"]).output().unwrap();
        assert_result(&col, 1, "", "\x1b[1;31merror:\x1b[0m");
        let mut nc_cmd = command(route, dir.path());
        let nocol =
            nc_cmd.env("FORCE_COLOR", "1").args(["--color", "never", "init"]).output().unwrap();
        assert_result(&nocol, 1, "", "error:");
        assert!(!nocol.stderr.contains(&0x1b));
    }
}

#[test]
fn verify_output_color_precedence_and_format_errors() {
    let dir = tempfile::tempdir().unwrap();
    let req = dir.path().join("req.json");
    std::fs::write(&req, b"bad\n").unwrap();
    let run = |extra: &[&str], envs: &[(&str, &str)]| {
        let mut c = command(Route::Direct, dir.path());
        c.env_remove("NO_COLOR").env_remove("TERM").env_remove("CI");
        for (k, v) in envs {
            c.env(k, v);
        }
        c.args(["verify", "--request"]).arg(&req).args(extra);
        #[cfg(not(feature = "setup"))]
        c.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
        c.output().unwrap()
    };
    assert_result(&run(&["--format", "bogus"], &[]), 2, "", "");
    for envs in [
        &[("CARGO_TERM_COLOR", "always")][..],
        &[("CARGO_TERM_COLOR", "always"), ("NO_COLOR", "1")],
    ] {
        assert_result(&run(&[], envs), 1, "\x1b[1;31m[FAIL]\x1b[0m", "");
    }
    for (extra, envs) in [
        (&[][..], &[("NO_COLOR", "1"), ("FORCE_COLOR", "1")][..]),
        (&[], &[("TERM", "dumb"), ("FORCE_COLOR", "1")]),
        (&["--color", "never"], &[("CARGO_TERM_COLOR", "always"), ("FORCE_COLOR", "1")]),
    ] {
        let out = run(extra, envs);
        assert_result(&out, 1, "[FAIL]", "");
        assert!(!out.stdout.contains(&0x1b));
    }
}
