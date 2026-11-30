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

#[test]
fn extract_built_executable_filters_duplicates_and_parentless() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let root = fs::canonicalize(tmp.path()).expect("canon root");
    let manifest = root.join("Cargo.toml");
    fs::write(&manifest, "[package]\nname = \"anneal-mir-eval\"\n").unwrap();
    let exe = root.join("target/debug/anneal-mir-eval");
    let art = |reason: &str, name: &str, kind: &str, test: bool, exec: Option<&Path>| {
        serde_json::json!({
            "reason": reason,
            "manifest_path": manifest,
            "target": { "kind": [kind], "name": name },
            "profile": { "test": test },
            "executable": exec,
        })
        .to_string()
    };

    let ignored = [
        "not json noise".to_string(),
        art("compiler-message", "anneal-mir-eval", "bin", false, Some(&exe)),
        serde_json::json!({ "reason": "compiler-artifact", "executable": exe }).to_string(),
        art("compiler-artifact", "wrong-bin", "bin", false, Some(&exe)),
        art("compiler-artifact", "anneal-mir-eval", "lib", false, Some(&exe)),
        art("compiler-artifact", "anneal-mir-eval", "example", false, Some(&exe)),
        art("compiler-artifact", "anneal-mir-eval", "bin", true, Some(&exe)),
        art("compiler-artifact", "anneal-mir-eval", "bin", false, Some(Path::new(""))),
        art("compiler-artifact", "anneal-mir-eval", "bin", false, None),
    ]
    .join("\n");
    let err = extract_built_executable(&ignored, "anneal-mir-eval", &manifest).unwrap_err();
    assert!(err.contains("lacked compiler-artifact executable"), "unexpected err: {err}");

    let valid = art("compiler-artifact", "anneal-mir-eval", "bin", false, Some(&exe));
    let mixed = format!("{ignored}\n{valid}\n{valid}");
    assert_eq!(extract_built_executable(&mixed, "anneal-mir-eval", &manifest).unwrap(), exe);

    let err_parent =
        extract_built_executable(&valid, "anneal-mir-eval", Path::new("/")).unwrap_err();
    assert!(err_parent.contains("has no parent"), "unexpected err: {err_parent}");
}

#[test]
fn validate_dir_and_manifest_reject_symlinks_traversal_and_non_dirs() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let root = fs::canonicalize(tmp.path()).expect("canon root");
    let sub = root.join("sub");
    fs::create_dir_all(&sub).unwrap();
    let reg_file = root.join("file.txt");
    fs::write(&reg_file, "hi").unwrap();
    let manifest = root.join("Cargo.toml");
    fs::write(&manifest, "[package]\nname = \"anneal-mir-eval\"\n").unwrap();

    assert_eq!(validate_dir_path_no_symlinks(Path::new("sub"), &root).unwrap(), sub);
    assert_eq!(validate_dir_path_no_symlinks(Path::new("sub/."), &root).unwrap(), sub);
    assert_eq!(validate_dir_path_no_symlinks(&sub, &root).unwrap(), sub);
    assert!(
        validate_dir_path_no_symlinks(Path::new("../sub"), &sub)
            .unwrap_err()
            .contains("parent-directory traversal")
    );
    assert!(
        validate_dir_path_no_symlinks(&reg_file, &root)
            .unwrap_err()
            .contains("is not a real directory")
    );
    assert!(
        validate_dir_path_no_symlinks(Path::new("missing"), &root)
            .unwrap_err()
            .contains("stat workspace dir")
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let link_dir = root.join("link_dir");
        symlink(&sub, &link_dir).unwrap();
        assert!(
            validate_dir_path_no_symlinks(&link_dir, &root)
                .unwrap_err()
                .contains("must not traverse a symlink")
        );
        fs::create_dir_all(sub.join("nested")).unwrap();
        assert!(
            validate_dir_path_no_symlinks(&link_dir.join("nested"), &root)
                .unwrap_err()
                .contains("must not traverse a symlink")
        );

        let link_manifest = root.join("LinkCargo.toml");
        symlink(&manifest, &link_manifest).unwrap();
        let exe = root.join("target/debug/anneal-mir-eval");
        let symlinked_line = serde_json::json!({
            "reason": "compiler-artifact",
            "manifest_path": link_manifest,
            "target": { "kind": ["bin"], "name": "anneal-mir-eval" },
            "profile": { "test": false },
            "executable": exe,
        })
        .to_string();
        assert!(extract_built_executable(&symlinked_line, "anneal-mir-eval", &manifest).is_err());
    }
}
