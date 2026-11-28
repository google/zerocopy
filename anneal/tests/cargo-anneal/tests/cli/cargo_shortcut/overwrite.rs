// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--overwrite-artifacts` in the Cargo-mode shortcut: skipping its own
//! artifact directory and refusing destinations that hold a target root.

use super::*;

/// A Cargo-shortcut rerun with `--overwrite-artifacts` leaves an artifact
/// directory inside the package or proof directory out of source discovery,
/// instead of refusing to replace its own staged copies, yet still refuses
/// a Cargo target root inside that directory.
#[test]
fn cargo_shortcut_overwrite_skips_its_own_artifacts() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let package = project.path().join("package");
    fs::create_dir_all(package.join("src")).unwrap();
    fs::create_dir(package.join("proof")).unwrap();
    let manifest = "[package]\nname = \"rerun\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    fs::write(package.join("Cargo.toml"), manifest).unwrap();
    fs::write(package.join("src/lib.rs"), b"pub fn zero() -> u64 { 0 }\n").unwrap();
    fs::write(package.join("proof/Spec.lean"), b"-- not compiled by this check\n").unwrap();
    for evidence in [package.join("proof/out"), package.join("out")] {
        for run in 0..2 {
            let (output, receipt) = run_cargo_shortcut_probe(
                project.path(),
                &package,
                &evidence,
                &["--overwrite-artifacts"],
            );
            assert_result(&output, 2, "", "");
            assert_eq!(receipt["phase"], "capture-tool", "run {run}: {receipt}");
            let request: serde_json::Value =
                serde_json::from_slice(&fs::read(evidence.join("request.json")).unwrap()).unwrap();
            assert_eq!(request["compilation"]["source_files"], serde_json::json!(["src/lib.rs"]));
            let modules: Vec<_> = request["proof"]["sources"]
                .as_array()
                .unwrap()
                .iter()
                .map(|source| source["module"].as_str().unwrap().to_owned())
                .collect();
            assert_eq!(modules, ["Spec"], "{request}");
            assert!(evidence.join("rust/src/lib.rs").is_file());
            // A Lean file left in an earlier run's evidence is no proof input.
            fs::create_dir_all(evidence.join("authored")).unwrap();
            fs::write(evidence.join("authored/Stale.lean"), b"-- earlier copy\n").unwrap();
        }
        // Any other directory in the package is ordinary source discovery.
        if evidence.starts_with(package.join("proof")) {
            fs::remove_dir_all(&evidence).unwrap();
        }
    }

    // A target root inside the destination is a verification input.
    let out = package.join("out");
    fs::write(
        package.join("Cargo.toml"),
        format!("{manifest}\n[lib]\npath = \"out/rust/src/lib.rs\"\n"),
    )
    .unwrap();
    let (output, receipt) =
        run_cargo_shortcut_probe(project.path(), &package, &out, &["--overwrite-artifacts"]);
    assert_result(&output, 2, "", "");
    assert_eq!(receipt["phase"], "retention", "{receipt}");
    assert!(receipt["detail"].as_str().unwrap().contains("verification input"), "{receipt}");
    assert_eq!(fs::read(out.join("rust/src/lib.rs")).unwrap(), b"pub fn zero() -> u64 { 0 }\n");
}

/// Before it modifies an existing `--overwrite-artifacts` destination, a
/// Cargo-mode run refuses one that holds the root of any package target,
/// and one whose package targets it cannot list, even when the run would
/// fail early anyway (here: a missing `--proof-dir`).
#[test]
fn cargo_overwrite_refuses_destinations_holding_any_target_root() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let package = project.path().join("package");
    let out = package.join("out");
    let header = "[package]\nname = \"targets\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    let lib = b"pub fn zero() -> u64 { 0 }\n";
    for (manifest, config, expected) in [
        ("[lib]\npath = \"out/rust/src/lib.rs\"\n", None, "verification input"),
        ("[lib]\npath = \"out/lean-lib/lib.rs\"\n", None, "verification input"),
        (
            "[[bin]]\nname = \"extra\"\npath = \"out/rust/src/main.rs\"\n",
            None,
            "verification input",
        ),
        ("", Some("[build]\nrustflags = []\n"), "cannot list the Cargo targets"),
    ] {
        let _ = fs::remove_dir_all(&package);
        fs::create_dir_all(package.join("src")).unwrap();
        fs::create_dir_all(out.join("rust/src")).unwrap();
        fs::create_dir_all(out.join("lean-lib")).unwrap();
        fs::write(package.join("Cargo.toml"), format!("{header}\n{manifest}")).unwrap();
        fs::write(package.join("src/lib.rs"), lib).unwrap();
        fs::write(out.join(".cargo-anneal-artifacts"), "cargo-anneal verification artifacts\n")
            .unwrap();
        fs::write(out.join("result.json"), b"{\"status\":\"crate_verified\"}").unwrap();
        for file in ["rust/src/lib.rs", "rust/src/main.rs", "lean-lib/lib.rs"] {
            fs::write(out.join(file), lib).unwrap();
        }
        if let Some(config) = config {
            fs::create_dir(package.join(".cargo")).unwrap();
            fs::write(package.join(".cargo/config.toml"), config).unwrap();
        }
        let (output, receipt) =
            run_cargo_shortcut_probe(project.path(), &package, &out, &["--overwrite-artifacts"]);
        assert_result(&output, 2, "", "");
        assert_eq!(receipt["phase"], "retention", "{receipt}");
        assert!(receipt["detail"].as_str().unwrap().contains(expected), "{receipt}");
        assert_eq!(fs::read(out.join("result.json")).unwrap(), b"{\"status\":\"crate_verified\"}");
        for file in ["rust/src/lib.rs", "rust/src/main.rs", "lean-lib/lib.rs"] {
            assert_eq!(fs::read(out.join(file)).unwrap(), lib, "{file}");
        }
    }
}
