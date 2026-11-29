// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `probe` exit code `3` for empty 64-bit, invalid, and duplicate IDs.

use super::super::*;

pub(super) fn cli_probe_exits_3_on_empty_64_invalid_skipped_unsafe_and_empty_identity() {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let dir = TempDir(
        std::env::temp_dir().join(format!("anneal-mir-eval-probe-edge-{}", std::process::id())),
    );
    fs::create_dir_all(&dir.0).unwrap();

    // 1. Empty `bodies` with 64-bit v1 must exit 3 (not 0).
    let empty_64 = dir.0.join("empty_64.json");
    fs::write(
        &empty_64,
        r#"{
            "scope": { "kind": "crate" },
            "pointer_width_bits": 64,
            "mir_profile_version": 1,
            "bodies": []
        }"#,
    )
    .unwrap();
    for args in [
        vec!["probe", empty_64.to_str().unwrap(), "--all"],
        vec!["probe", empty_64.to_str().unwrap(), "--all", "--json"],
    ] {
        let out = Command::new(bin_path()).args(&args).output().unwrap();
        assert_eq!(out.status.code(), Some(3), "{}", String::from_utf8_lossy(&out.stderr));
    }

    // 2. Statically invalid `is_unsafe: true` bodies (`blocks: []` or
    // `Ty::Unsupported`) must fail with exit 3 even without `--include-unsafe`.
    let invalid_unsafe_cases = [
        (
            "unsafe_empty_blocks.json",
            r#"{
                "scope": { "kind": "selected_unit", "roots": ["demo::u"] },
                "pointer_width_bits": 64,
                "mir_profile_version": 1,
                "bodies": [{
                    "arg_count": 0,
                    "is_unsafe": true,
                    "identity": "rust-path-v1::demo::u",
                    "local_tys": [{ "kind": "unit" }],
                    "blocks": []
                }]
            }"#,
        ),
        (
            "unsafe_unsup_ty.json",
            r#"{
                "scope": { "kind": "selected_unit", "roots": ["demo::u"] },
                "pointer_width_bits": 64,
                "mir_profile_version": 1,
                "bodies": [{
                    "arg_count": 0,
                    "is_unsafe": true,
                    "identity": "rust-path-v1::demo::u",
                    "local_tys": [{ "kind": "unsupported" }],
                    "blocks": [{ "statements": [], "terminator": { "kind": "ret" } }]
                }]
            }"#,
        ),
    ];
    for (name, body_json) in invalid_unsafe_cases {
        let p = dir.0.join(name);
        fs::write(&p, body_json).unwrap();
        let out = Command::new(bin_path())
            .args(["probe", p.to_str().unwrap(), "--all"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(3), "{name}: {}", String::from_utf8_lossy(&out.stderr));
        let json_out = Command::new(bin_path())
            .args(["probe", p.to_str().unwrap(), "--all", "--json"])
            .output()
            .unwrap();
        assert_eq!(json_out.status.code(), Some(3));
        let json_str = String::from_utf8_lossy(&json_out.stdout);
        assert!(json_str.contains("\"skipped_unsafe\": false"), "{name}: {json_str}");
        assert!(json_str.contains("\"unsupported_count\": 1"), "{name}: {json_str}");
    }

    // 3. Empty `body.identity` (safe or unsafe) must fail with exit 3 on
    // `probe` and `eval`.
    for (name, is_unsafe) in [("empty_id_safe.json", false), ("empty_id_unsafe.json", true)] {
        let p = dir.0.join(name);
        fs::write(
            &p,
            format!(
                r#"{{
                    "scope": {{ "kind": "selected_unit", "roots": [""] }},
                    "pointer_width_bits": 64,
                    "mir_profile_version": 1,
                    "bodies": [{{
                        "arg_count": 0,
                        "is_unsafe": {is_unsafe},
                        "identity": "",
                        "local_tys": [{{ "kind": "unit" }}],
                        "blocks": [{{ "statements": [], "terminator": {{ "kind": "ret" }} }}]
                    }}]
                }}"#
            ),
        )
        .unwrap();
        let p_str = p.to_str().unwrap();
        let probe_out = Command::new(bin_path()).args(["probe", p_str, "--all"]).output().unwrap();
        assert_eq!(probe_out.status.code(), Some(3), "{name}");
        let eval_out =
            Command::new(bin_path()).args(["eval", p_str, "--body", "0"]).output().unwrap();
        assert_eq!(eval_out.status.code(), Some(3), "{name}");
    }

    // 4. Positive control: statically valid `is_unsafe: true` body still skips
    // with exit 0 unless `--include-unsafe` is passed.
    let valid_unsafe = dir.0.join("valid_unsafe.json");
    fs::write(
        &valid_unsafe,
        r#"{
            "scope": { "kind": "selected_unit", "roots": ["demo::u"] },
            "pointer_width_bits": 64,
            "mir_profile_version": 1,
            "bodies": [{
                "arg_count": 0,
                "is_unsafe": true,
                "identity": "rust-path-v1::demo::u",
                "local_tys": [{ "kind": "unit" }],
                "blocks": [{ "statements": [], "terminator": { "kind": "ret" } }]
            }]
        }"#,
    )
    .unwrap();
    let ok_out = Command::new(bin_path())
        .args(["probe", valid_unsafe.to_str().unwrap(), "--all", "--json"])
        .output()
        .unwrap();
    assert!(ok_out.status.success(), "{}", String::from_utf8_lossy(&ok_out.stderr));
    let ok_str = String::from_utf8_lossy(&ok_out.stdout);
    assert!(ok_str.contains("\"skipped_unsafe\": true"), "{ok_str}");

    // 5. Duplicate `body.identity` across `bodies` must fail with exit 3 on
    // `probe --all` and `eval`.
    let dup_ids = dir.0.join("dup_identities.json");
    fs::write(
        &dup_ids,
        r#"{
            "scope": { "kind": "selected_unit", "roots": ["demo::f"] },
            "pointer_width_bits": 64,
            "mir_profile_version": 1,
            "bodies": [
                {
                    "arg_count": 0,
                    "is_unsafe": false,
                    "identity": "rust-path-v1::demo::f",
                    "local_tys": [{ "kind": "unit" }],
                    "blocks": [{ "statements": [], "terminator": { "kind": "ret" } }]
                },
                {
                    "arg_count": 0,
                    "is_unsafe": false,
                    "identity": "rust-path-v1::demo::f",
                    "local_tys": [{ "kind": "unit" }],
                    "blocks": [{ "statements": [], "terminator": { "kind": "ret" } }]
                }
            ]
        }"#,
    )
    .unwrap();
    let dup_str = dup_ids.to_str().unwrap();
    assert_eq!(
        Command::new(bin_path()).args(["probe", dup_str, "--all"]).output().unwrap().status.code(),
        Some(3)
    );
    assert_eq!(
        Command::new(bin_path())
            .args(["eval", dup_str, "--body", "rust-path-v1::demo::f"])
            .output()
            .unwrap()
            .status
            .code(),
        Some(3)
    );
}
