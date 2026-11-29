// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unknown-field, malformed-record, path-normalization, and duplicate checks
//! for `upstream/source-lock.json`.

use super::*;

pub(super) fn check_unknown_fields_and_records(source_lock_bytes: &[u8]) {
    // Unknown fields at top level and across nested `deny_unknown_fields`
    // structs must fail closed.
    let mut top_extra: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    top_extra.as_object_mut().unwrap().insert("unexpected".to_string(), serde_json::json!(true));
    expect_policy(&top_extra, "unknown field `unexpected`");

    let mut file_rec_extra: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    file_rec_extra["files"][0]
        .as_object_mut()
        .unwrap()
        .insert("extra_file_key".to_string(), serde_json::json!(1));
    expect_policy(&file_rec_extra, "unknown field `extra_file_key`");

    let mut pins_extra: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    pins_extra["pins"]
        .as_object_mut()
        .unwrap()
        .insert("extra_pins_key".to_string(), serde_json::json!(1));
    expect_policy(&pins_extra, "unknown field `extra_pins_key`");

    let mut pin_extra: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    pin_extra["pins"]["rustc"]
        .as_object_mut()
        .unwrap()
        .insert("extra_pin_key".to_string(), serde_json::json!(1));
    expect_policy(&pin_extra, "unknown field `extra_pin_key`");

    let mut acq_extra: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    acq_extra["acquisition"]
        .as_object_mut()
        .unwrap()
        .insert("extra_acq_key".to_string(), serde_json::json!(1));
    expect_policy(&acq_extra, "unknown field `extra_acq_key`");

    let mut sel_extra: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    sel_extra["acquisition"]["rustc_selected_archive_paths"]
        .as_object_mut()
        .unwrap()
        .insert("extra_sel_key".to_string(), serde_json::json!(1));
    expect_policy(&sel_extra, "unknown field `extra_sel_key`");

    let mut ext_extra: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    ext_extra["external_dependencies"]
        .as_object_mut()
        .unwrap()
        .insert("extra_ext_key".to_string(), serde_json::json!(1));
    expect_policy(&ext_extra, "unknown field `extra_ext_key`");

    let mut cargo_pkg_extra: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    cargo_pkg_extra["external_dependencies"]["cargo_packages"][0]
        .as_object_mut()
        .unwrap()
        .insert("extra_pkg_key".to_string(), serde_json::json!(1));
    expect_policy(&cargo_pkg_extra, "unknown field `extra_pkg_key`");

    let mut rustc_crate_extra: serde_json::Value =
        serde_json::from_slice(source_lock_bytes).unwrap();
    rustc_crate_extra["external_dependencies"]["rustc_private_crates"][0]
        .as_object_mut()
        .unwrap()
        .insert("extra_crate_key".to_string(), serde_json::json!(1));
    expect_policy(&rustc_crate_extra, "unknown field `extra_crate_key`");

    let mut res_extra: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    res_extra["external_dependencies"]["resolution_file"]
        .as_object_mut()
        .unwrap()
        .insert("extra_res_key".to_string(), serde_json::json!(1));
    expect_policy(&res_extra, "unknown field `extra_res_key`");

    // Schema version, acquisition, resolution file, and pin field validations.
    let mut bad_ver: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_ver["schema_version"] = serde_json::json!(2);
    expect_policy(&bad_ver, "unsupported upstream/source-lock.json schema_version: 2");

    let mut bad_acq: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_acq["acquisition"]["rustc_selected_archive_paths"]["count"] = serde_json::json!(0);
    expect_policy(&bad_acq, "invalid `acquisition` metadata");

    let mut bad_res: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_res["external_dependencies"]["resolution_file"]["sha256"] = serde_json::json!("bad");
    expect_policy(&bad_res, "invalid `resolution_file` record");

    let mut bad_pin: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_pin["pins"]["rustc"]["commit"] = serde_json::json!("short");
    expect_policy(&bad_pin, "invalid `rustc` pin record");

    // Malformed `files` and `supporting_files` records, non-canonical paths,
    // padded components, and intra/cross-section duplicate paths.
    let mut empty_files: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    empty_files["files"] = serde_json::json!([]);
    expect_policy(&empty_files, "upstream/source-lock.json `files` must not be empty");

    let mut bad_file_blob: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_file_blob["files"][0]["git_blob"] = serde_json::json!("bad-blob");
    expect_policy(&bad_file_blob, "invalid `files` git_blob");

    let mut bad_blob: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_blob["supporting_files"][0]["git_blob"] = serde_json::json!("not-a-40-hex-oid");
    expect_policy(&bad_blob, "invalid `supporting_files` git_blob");

    let mut bad_sha: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_sha["supporting_files"][0]["sha256"] = serde_json::json!("deadbeef");
    expect_policy(&bad_sha, "invalid `supporting_files` sha256");

    for bad_component in ["   ", " aes", "aes "] {
        let mut bad_comp: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
        bad_comp["supporting_files"][0]["component"] = serde_json::json!(bad_component);
        expect_policy(&bad_comp, "invalid `supporting_files` component name");
    }

    for non_canon in
        ["../escape", "upstream//a", "upstream/./a", "upstream/a/", "/abs/path", "upstream\\a"]
    {
        let mut dirty_path: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
        dirty_path["supporting_files"][0]["path"] = serde_json::json!(non_canon);
        expect_policy(&dirty_path, "invalid `supporting_files` path");
    }

    let mut dup_path: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    let dup_entry = dup_path["supporting_files"][0].clone();
    dup_path["supporting_files"].as_array_mut().unwrap().push(dup_entry);
    expect_policy(&dup_path, "duplicate `supporting_files` path");

    let mut cross_dup: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    let file_entry = cross_dup["files"][0].clone();
    cross_dup["supporting_files"].as_array_mut().unwrap().push(file_entry);
    expect_policy(&cross_dup, "duplicate `supporting_files` path");

    // Unknown component, unpaired manifest fields, non-canonical
    // `extracted_root`, malformed `pin_markers`, and blank metadata.
    let mut bad_component: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_component["files"][0]["component"] = serde_json::json!("unknown_dep");
    expect_policy(&bad_component, "invalid `files` component name");

    let mut unpaired_manifest: serde_json::Value =
        serde_json::from_slice(source_lock_bytes).unwrap();
    unpaired_manifest["pins"]["rustc"]
        .as_object_mut()
        .unwrap()
        .remove("extracted_paths_manifest_sha256");
    expect_policy(&unpaired_manifest, "invalid `rustc` pin record");

    let mut bad_extracted_root: serde_json::Value =
        serde_json::from_slice(source_lock_bytes).unwrap();
    bad_extracted_root["pins"]["aes"]["extracted_root"] = serde_json::json!("../aes");
    expect_policy(&bad_extracted_root, "invalid `aes` pin record");

    let mut bad_marker: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_marker["acquisition"]["pin_markers"]["miri"] = serde_json::json!("/abs/miri.commit");
    expect_policy(&bad_marker, "invalid `acquisition` metadata");

    let mut empty_notes: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    empty_notes["scope_notes"] = serde_json::json!([]);
    expect_policy(&empty_notes, "invalid coverage or feature metadata");

    let mut empty_cargo_pkgs: serde_json::Value =
        serde_json::from_slice(source_lock_bytes).unwrap();
    empty_cargo_pkgs["external_dependencies"]["cargo_packages"] = serde_json::json!([]);
    expect_policy(&empty_cargo_pkgs, "invalid `external_dependencies` metadata");

    let mut blank_cargo_name: serde_json::Value =
        serde_json::from_slice(source_lock_bytes).unwrap();
    blank_cargo_name["external_dependencies"]["cargo_packages"][0]["name"] =
        serde_json::json!(" ");
    expect_policy(&blank_cargo_name, "invalid `external_dependencies` metadata");

    let mut bad_rustc_sha: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_rustc_sha["external_dependencies"]["rustc_private_crates"][0]["checksum"] =
        serde_json::json!("not-a-sha256");
    expect_policy(&bad_rustc_sha, "invalid `external_dependencies` metadata");

    let mut bad_cov_root: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    bad_cov_root["external_dependencies"]["rustc_private_crates"][0]["coverage_roots"] =
        serde_json::json!(["../escape"]);
    expect_policy(&bad_cov_root, "invalid `external_dependencies` metadata");

    let mut blank_native: serde_json::Value = serde_json::from_slice(source_lock_bytes).unwrap();
    blank_native["external_dependencies"]["toolchain_and_native"] = serde_json::json!([""]);
    expect_policy(&blank_native, "invalid `external_dependencies` metadata");
}
