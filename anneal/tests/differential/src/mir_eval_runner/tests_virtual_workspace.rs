// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Virtual-workspace executable extraction tests.

use super::*;

pub(super) fn extract_built_executable_supports_virtual_workspace_and_fails_closed() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let root = fs::canonicalize(tmp.path()).expect("canon root");
    let vws_manifest = root.join("Cargo.toml");
    fs::write(
        &vws_manifest,
        "[workspace]\nresolver = \"2\"\nmembers = [\"tools/*\", \"tools/excluded_group/*\"]\nexclude = [\"tools/excluded\", \"tools/excluded_group\"]\n",
    )
    .unwrap();
    let member_dir = root.join("tools/anneal-mir-eval");
    fs::create_dir_all(&member_dir).unwrap();
    let member_manifest = member_dir.join("Cargo.toml");
    fs::write(&member_manifest, "[package]\nname = \"anneal-mir-eval\"\n").unwrap();

    let excl_dir = root.join("tools/excluded");
    fs::create_dir_all(&excl_dir).unwrap();
    let excl_manifest = excl_dir.join("Cargo.toml");
    fs::write(&excl_manifest, "[package]\nname = \"anneal-mir-eval\"\n").unwrap();

    let other_dir = root.join("tools/other");
    fs::create_dir_all(&other_dir).unwrap();
    let other_manifest = other_dir.join("Cargo.toml");
    fs::write(&other_manifest, "[package]\nname = \"other\"\n").unwrap();

    let exe_path = root.join("target/debug/anneal-mir-eval");
    let member_line = serde_json::json!({
        "reason": "compiler-artifact",
        "manifest_path": member_manifest,
        "target": { "kind": ["bin"], "name": "anneal-mir-eval" },
        "profile": { "test": false },
        "executable": exe_path,
    })
    .to_string();

    assert_eq!(
        extract_built_executable(&member_line, "anneal-mir-eval", &vws_manifest).unwrap(),
        exe_path
    );
    assert_eq!(
        extract_built_executable(&member_line, "anneal-mir-eval", &member_manifest).unwrap(),
        exe_path
    );
    assert!(extract_built_executable("", "anneal-mir-eval", &member_manifest).is_err());

    let excl_line = serde_json::json!({
        "reason": "compiler-artifact",
        "manifest_path": excl_manifest,
        "target": { "kind": ["bin"], "name": "anneal-mir-eval" },
        "profile": { "test": false },
        "executable": exe_path,
    })
    .to_string();
    assert!(extract_built_executable(&excl_line, "anneal-mir-eval", &vws_manifest).is_err());

    // Excluded parent directory without its own `Cargo.toml` must still
    // exclude descendant member crates (`tools/excluded_group/nested`).
    let nested_excl_dir = root.join("tools/excluded_group/nested");
    fs::create_dir_all(&nested_excl_dir).unwrap();
    let nested_excl_manifest = nested_excl_dir.join("Cargo.toml");
    fs::write(&nested_excl_manifest, "[package]\nname = \"anneal-mir-eval\"\n").unwrap();
    let nested_excl_line = serde_json::json!({
        "reason": "compiler-artifact",
        "manifest_path": nested_excl_manifest,
        "target": { "kind": ["bin"], "name": "anneal-mir-eval" },
        "profile": { "test": false },
        "executable": exe_path,
    })
    .to_string();
    assert!(extract_built_executable(&nested_excl_line, "anneal-mir-eval", &vws_manifest).is_err());

    let conflict_stdout = format!(
        "{member_line}\n{}",
        serde_json::json!({
            "reason": "compiler-artifact",
            "manifest_path": other_manifest,
            "target": { "kind": ["bin"], "name": "anneal-mir-eval" },
            "profile": { "test": false },
            "executable": root.join("target/debug/other-bin"),
        })
    );
    assert!(extract_built_executable(&conflict_stdout, "anneal-mir-eval", &vws_manifest).is_err());
}
