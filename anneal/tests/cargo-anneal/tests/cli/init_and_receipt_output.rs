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
