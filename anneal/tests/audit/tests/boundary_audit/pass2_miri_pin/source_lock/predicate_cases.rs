// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Single-predicate mutation checks for `upstream/source-lock.json`.

use super::*;

pub(super) fn check_single_predicate_mutations(source_lock_bytes: &[u8]) {
    // Each case violates exactly one admission predicate of an otherwise valid
    // lock, so deleting that predicate lets the case pass validation or fail
    // with a different message.
    const ACQ: &str = "invalid `acquisition` metadata";
    const EXT: &str = "invalid `external_dependencies` metadata";
    const COV: &str = "invalid coverage or feature metadata";
    const FILE_COMPONENT: &str = "invalid `files` component name";
    type Mutation = fn(&mut serde_json::Value);
    let cases: &[(&str, Mutation)] = &[
        (ACQ, |v| v["acquisition"]["note"] = serde_json::json!(" ")),
        (ACQ, |v| v["acquisition"]["note"] = serde_json::json!("note ")),
        (ACQ, |v| {
            v["acquisition"]["pin_markers"]["extra"] =
                serde_json::json!("upstream/.pins/extra.commit");
        }),
        (ACQ, |v| {
            let markers = v["acquisition"]["pin_markers"].as_object_mut().unwrap();
            let aes = markers.remove("aes").unwrap();
            markers.insert("aes2".to_owned(), aes);
        }),
        ("invalid `resolution_file` record", |v| {
            v["external_dependencies"]["resolution_file"]["note"] = serde_json::json!("");
        }),
        ("invalid `rustc_upstream_resolution_file` record", |v| {
            v["external_dependencies"]["rustc_upstream_resolution_file"]["note"] =
                serde_json::json!(" padded");
        }),
        (EXT, |v| v["external_dependencies"]["cargo_packages"][0]["scope"] = serde_json::json!("")),
        (EXT, |v| {
            v["external_dependencies"]["cargo_packages"][0]["version"] = serde_json::json!(" ");
        }),
        (EXT, |v| {
            v["external_dependencies"]["cargo_packages"][1]["requirement"] = serde_json::json!("");
        }),
        (EXT, |v| {
            let pkg = &mut v["external_dependencies"]["cargo_packages"][20];
            assert!(pkg.get("path").is_some(), "fixture package 20 must set `path`");
            pkg["path"] = serde_json::json!(" ");
        }),
        (EXT, |v| {
            v["external_dependencies"]["cargo_packages"][0]["features"] =
                serde_json::json!(["hazmat", " "]);
        }),
        (EXT, |v| v["external_dependencies"]["rustc_private_crates"] = serde_json::json!([])),
        (EXT, |v| {
            v["external_dependencies"]["rustc_private_crates"][0]["name"] = serde_json::json!("");
        }),
        (EXT, |v| {
            v["external_dependencies"]["rustc_private_crates"][0]["status"] =
                serde_json::json!(" ");
        }),
        (EXT, |v| {
            v["external_dependencies"]["rustc_private_crates"][0]["evidence"] =
                serde_json::json!("");
        }),
        (EXT, |v| {
            v["external_dependencies"]["rustc_private_crates"][1]["version"] =
                serde_json::json!(" ");
        }),
        (EXT, |v| {
            v["external_dependencies"]["rustc_private_crates"][1]["git_commit"] =
                serde_json::json!("short");
        }),
        (EXT, |v| v["external_dependencies"]["toolchain_and_native"] = serde_json::json!([])),
        (COV, |v| v["coverage_roots"] = serde_json::json!([])),
        (COV, |v| v["coverage_roots"][0] = serde_json::json!("upstream//escape")),
        (COV, |v| v["coverage_expected_rust_modules"] = serde_json::json!({})),
        (COV, |v| v["coverage_expected_rust_modules"]["upstream/./src"] = serde_json::json!(1)),
        (COV, |v| {
            let modules = v["coverage_expected_rust_modules"].as_object_mut().unwrap();
            *modules.values_mut().next().unwrap() = serde_json::json!(0);
        }),
        (COV, |v| v["features"] = serde_json::json!({})),
        (COV, |v| v["features"][" "] = serde_json::json!(["stack-cache"])),
        (COV, |v| v["features"]["default"] = serde_json::json!(["stack-cache", ""])),
        (COV, |v| v["scope_notes"] = serde_json::json!([" "])),
        ("invalid `rustc` pin record", |v| {
            v["pins"]["rustc"]["extracted_paths_manifest"] = serde_json::json!("../paths.txt");
        }),
        ("invalid `rustc` pin record", |v| {
            v["pins"]["rustc"].as_object_mut().unwrap().remove("extracted_paths_manifest");
        }),
        ("invalid `aes` pin record", |v| {
            v["pins"]["aes"]["checksum_source"] = serde_json::json!(" ");
        }),
        ("invalid `aes` pin record", |v| {
            v["pins"]["aes"]["package_version"] = serde_json::json!("");
        }),
        ("invalid `miri` pin record", |v| {
            v["pins"]["miri"]["commit_date_utc"] = serde_json::json!("");
        }),
        ("invalid `miri` pin record", |v| v["pins"]["miri"]["commit_url"] = serde_json::json!(" ")),
        ("invalid `miri` pin record", |v| v["pins"]["miri"]["pinned_via"] = serde_json::json!("")),
        ("invalid `miri` pin record", |v| {
            v["pins"]["miri"]["archive_url"] = serde_json::json!(" padded");
        }),
        ("invalid `miri` pin record", |v| {
            v["pins"]["miri"]["repository"] = serde_json::json!("padded ");
        }),
        ("invalid `rustc_apfloat` pin record", |v| {
            v["pins"]["rustc_apfloat"]["registry"] = serde_json::json!(" ");
        }),
        (FILE_COMPONENT, |v| v["files"][0]["component"] = serde_json::json!("rustc_")),
        (FILE_COMPONENT, |v| v["files"][0]["component"] = serde_json::json!("rustc_Abi")),
    ];
    for (needle, mutate) in cases {
        let mut lock: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
        mutate(&mut lock);
        expect_policy(&lock, needle);
    }
}
