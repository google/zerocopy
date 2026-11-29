// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture confinement, response-file rejection, and binary Cargo shortcuts.

mod capture_ordering;
mod cargo_binaries;

use std::{ffi::OsStr, fs};

use serde_json::json;

use crate::helpers::{
    SCALAR_PROOF, SCALAR_SOURCE, SCALAR_SPEC, corpus_path, expect_failed, expect_verified,
    lean_source, new_workspace, run_verify_inv, run_verify_strs, stage_work_files,
    verify_invocation, with_host_cargo_env, write_json_file, write_scalar_baseline,
};

#[test]
fn rejects_external_file_inclusion_via_path_attribute() {
    let staged = stage_work_files(
        "anneal-path-escape-",
        &[
            ("outside/secret.rs", b"pub fn helper(x: usize) -> usize { x }\n"),
            ("lean/Spec.lean", SCALAR_SPEC.as_bytes()),
            ("lean/Proof.lean", SCALAR_PROOF.as_bytes()),
        ],
    );
    let work = staged.work_dir();
    let ext_file = work.join("outside/secret.rs");
    fs::create_dir_all(work.join("rust")).unwrap();
    fs::write(
        work.join("rust/lib.rs"),
        format!(
            "#[path = {:?}]\npub mod outside;\n\
             pub fn id(x: usize) -> usize {{ outside::helper(x) }}\n",
            ext_file.display().to_string()
        ),
    )
    .unwrap();

    let req = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": work.join("rust"),
            "crate_root": "lib.rs",
            "crate_name": "escape_test",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": { "kind": "crate" },
        "proof": {
            "source_root": work.join("lean"),
            "sources": [
                { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                { "module": "Proof", "path": "Proof.lean", "role": "proof" }
            ]
        }
    });
    let req_path = write_json_file(&work.join("req.json"), &req);
    let res = run_verify_strs(&staged, &["--request", req_path.to_str().unwrap()]);
    expect_failed(&res, 1, "unsupported", Some("capture"), "undeclared compiler read");
}

#[test]
fn declared_cfg_cannot_expand_compiler_response_files() {
    let staged = new_workspace("anneal-rsp-cfg-").stage().unwrap();
    let work = staged.work_dir();
    let base_req = write_scalar_baseline(work);
    fs::write(
        work.join("rust/lib.rs"),
        format!(
            "{SCALAR_SOURCE}\n#[cfg(not(injected))]\ncompile_error!(\"missing declared cfg\");\n"
        ),
    )
    .unwrap();

    // Existing response file would make compilation succeed if rustc treated
    // `--cfg=@file` as response-file expansion rather than a literal cfg value.
    let response = work.join("compiler-flags.rsp");
    fs::write(&response, b"dummy\n--cfg\ninjected\n").unwrap();
    for (name, path) in
        [("cfg-existing-response", response), ("cfg-missing-response", work.join("missing.rsp"))]
    {
        let mut req = base_req.clone();
        req["compilation"]["cfg"] = json!([format!("@{}", path.display())]);
        let req_path = write_json_file(&work.join(format!("{name}.json")), &req);
        let art = work.join(name);
        let res = run_verify_strs(
            &staged,
            &["--request", req_path.to_str().unwrap(), "--artifacts", art.to_str().unwrap()],
        );
        expect_failed(&res, 2, "compiler_failed", Some("capture"), "rustc rejected");
        let stderr = String::from_utf8_lossy(&res.process.stderr);
        assert!(stderr.contains("invalid `--cfg` argument"), "missing stderr diag: {stderr}");
        let diagnostic = fs::read_to_string(art.join("capture.stderr")).unwrap();
        assert!(diagnostic.contains("invalid `--cfg` argument"));
        assert!(!diagnostic.contains("failed to load argument file"));
        assert!(!art.join("capture/capture.json").exists());
    }

    // Normal cfg flags and quoted `@` strings preserve round-trip parity.
    let mut ok_req = base_req;
    let cfg = json!([r#"feature="@literal""#, "injected"]);
    ok_req["compilation"]["cfg"] = cfg.clone();
    let ok_path = write_json_file(&work.join("cfg-literal-values.json"), &ok_req);
    let ok_res = run_verify_strs(&staged, &["--request", ok_path.to_str().unwrap()]);
    let ok = expect_verified(&ok_res, "crate_verified", true);
    assert_eq!(ok.configuration["cfg"], cfg);
}
