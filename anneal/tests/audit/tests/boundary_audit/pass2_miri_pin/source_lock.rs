// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The closed schema of `upstream/source-lock.json`.

use super::*;

#[path = "source_lock/predicate_cases.rs"]
mod predicate_cases;
#[path = "source_lock/unknown_fields_and_records.rs"]
mod unknown_fields_and_records;

/// Asserts that `verify_source_lock_bytes` rejects `val` with exit code `1`
/// and a message containing `needle`.
fn expect_policy(val: &serde_json::Value, needle: &str) {
    let err =
        anneal_audit::verify_source_lock_bytes(&serde_json::to_vec(val).unwrap()).unwrap_err();
    assert_eq!(err.code, 1, "expected policy error for {needle}, got {err}");
    assert!(err.message.contains(needle), "expected {needle:?} in: {err}");
}

/// Verifies that `upstream/source-lock.json` conforms to `SourceLock`'s closed
/// schema (admitting only the upstream `c92d1d97` `null` `**HASH**` on
/// `upstream/rustc-source/Cargo.lock`) and rejects unknown top-level or nested
/// fields, stray `**HASH**` elsewhere, malformed digests, blank/padded
/// components, non-canonical paths, bad `schema_version`, and duplicate paths.
#[test]
fn verifies_source_lock_schema_and_rejects_malformed_records() {
    let checkout = repo_root();
    let source_lock_bytes =
        fs::read(checkout.join("vendor/lean-miri/upstream/source-lock.json")).unwrap();
    let parsed = anneal_audit::verify_source_lock_bytes(&source_lock_bytes).unwrap();
    assert_eq!(parsed.schema_version, 1);
    assert_eq!(parsed.files.len(), 707);
    assert_eq!(parsed.supporting_files.len(), 12);

    // Future upstream lockfiles that remove the legacy `"**HASH**": null` on
    // `upstream/rustc-source/Cargo.lock` must still validate cleanly.
    let mut cleaned_lock: serde_json::Value = serde_json::from_slice(&source_lock_bytes).unwrap();
    cleaned_lock["supporting_files"][11].as_object_mut().unwrap().remove("**HASH**");
    anneal_audit::verify_source_lock_bytes(&serde_json::to_vec(&cleaned_lock).unwrap()).unwrap();

    // On-disk modification of `upstream/source-lock.json` is rejected by
    // `verify_upstream_pin`.
    let tmp = tempfile::tempdir().unwrap();
    let vendor_copy = tmp.path().join("vendor/lean-miri");
    copy_dir_all(&checkout.join("vendor/lean-miri"), &vendor_copy).unwrap();
    let mut disk_lock: serde_json::Value = serde_json::from_slice(&source_lock_bytes).unwrap();
    disk_lock["supporting_files"][0]
        .as_object_mut()
        .unwrap()
        .insert("**HASH**".to_string(), serde_json::Value::Null);
    fs::write(
        vendor_copy.join("upstream/source-lock.json"),
        serde_json::to_vec(&disk_lock).unwrap(),
    )
    .unwrap();
    let err_disk = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
    assert_eq!(err_disk.code, 1);
    assert!(
        err_disk.message.contains("vendor aux file SHA-256 mismatch for upstream/source-lock.json"),
        "unexpected error: {err_disk}"
    );

    // Stray `**HASH**` is rejected on any other record, when non-null on the
    // legacy record, or anywhere in `files`.
    expect_policy(&disk_lock, "unexpected `**HASH**` field in `supporting_files`");

    let mut non_null_legacy: serde_json::Value =
        serde_json::from_slice(&source_lock_bytes).unwrap();
    non_null_legacy["supporting_files"][11]["**HASH**"] = serde_json::json!("override");
    expect_policy(&non_null_legacy, "unexpected `**HASH**` field in `supporting_files`");

    let mut file_stray: serde_json::Value = serde_json::from_slice(&source_lock_bytes).unwrap();
    file_stray["files"][0]
        .as_object_mut()
        .unwrap()
        .insert("**HASH**".to_string(), serde_json::Value::Null);
    expect_policy(&file_stray, "unexpected `**HASH**` field in `files`");

    let mut moved_legacy: serde_json::Value = serde_json::from_slice(&source_lock_bytes).unwrap();
    let legacy_record = moved_legacy["supporting_files"].as_array_mut().unwrap().pop().unwrap();
    assert_eq!(legacy_record["path"].as_str(), Some("upstream/rustc-source/Cargo.lock"));
    moved_legacy["files"].as_array_mut().unwrap().push(legacy_record);
    expect_policy(
        &moved_legacy,
        "unexpected `**HASH**` field in `files` record for upstream/rustc-source/Cargo.lock",
    );

    unknown_fields_and_records::check_unknown_fields_and_records(&source_lock_bytes);
    predicate_cases::check_single_predicate_mutations(&source_lock_bytes);
}

// Verifies malformed JSON rejection, optional-field admission, and remaining
// single-predicate invariants on `acquisition`, resolution files, package
// records, and component pins in `verify_source_lock_bytes`.
#[test]
fn rejects_malformed_json_and_unprobed_source_lock_invariants() {
    let checkout = repo_root();
    let source_lock_bytes =
        fs::read(checkout.join("vendor/lean-miri/upstream/source-lock.json")).unwrap();

    let err_json = anneal_audit::verify_source_lock_bytes(b"{").unwrap_err();
    assert_eq!(err_json.code, 1);
    assert!(
        err_json.message.contains("malformed upstream/source-lock.json"),
        "unexpected error: {err_json}"
    );

    let mut null_pkg_ver: serde_json::Value = serde_json::from_slice(&source_lock_bytes).unwrap();
    null_pkg_ver["external_dependencies"]["cargo_packages"][0]["version"] = serde_json::Value::Null;
    anneal_audit::verify_source_lock_bytes(&serde_json::to_vec(&null_pkg_ver).unwrap()).unwrap();

    const ACQ: &str = "invalid `acquisition` metadata";
    const EXT: &str = "invalid `external_dependencies` metadata";
    const RES: &str = "invalid `resolution_file` record";
    const UP_RES: &str = "invalid `rustc_upstream_resolution_file` record";
    type Mutation = fn(&mut serde_json::Value);
    let cases: &[(&str, Mutation)] = &[
        ("unsupported upstream/source-lock.json schema_version: 0", |v| {
            v["schema_version"] = serde_json::json!(0);
        }),
        (ACQ, |v| {
            v["acquisition"]["pin_markers"].as_object_mut().unwrap().remove("miri");
        }),
        (ACQ, |v| v["acquisition"]["procedure"] = serde_json::json!("../proc.md")),
        (ACQ, |v| v["acquisition"]["procedure_sha256"] = serde_json::json!("bad")),
        (ACQ, |v| {
            v["acquisition"]["rustc_selected_archive_paths"]["path"] =
                serde_json::json!("../sel.txt");
        }),
        (ACQ, |v| {
            v["acquisition"]["rustc_selected_archive_paths"]["sha256"] = serde_json::json!("bad");
        }),
        (RES, |v| {
            v["external_dependencies"]["resolution_file"]["path"] = serde_json::json!("../res")
        }),
        (UP_RES, |v| {
            v["external_dependencies"]["rustc_upstream_resolution_file"]["path"] =
                serde_json::json!("../up");
        }),
        (UP_RES, |v| {
            v["external_dependencies"]["rustc_upstream_resolution_file"]["sha256"] =
                serde_json::json!("bad");
        }),
        (EXT, |v| {
            v["external_dependencies"]["cargo_packages"][0]["version"] = serde_json::json!("")
        }),
        (EXT, |v| {
            v["external_dependencies"]["cargo_packages"][0]["requirement"] = serde_json::json!(" ");
        }),
        (EXT, |v| v["external_dependencies"]["cargo_packages"][0]["path"] = serde_json::json!("")),
        (EXT, |v| {
            v["external_dependencies"]["rustc_private_crates"][0]["version"] =
                serde_json::json!("");
        }),
        (EXT, |v| {
            v["external_dependencies"]["rustc_private_crates"][0]["checksum"] =
                serde_json::json!("bad");
        }),
        (EXT, |v| {
            v["external_dependencies"]["rustc_private_crates"][0]["git_commit"] =
                serde_json::json!("bad");
        }),
        ("invalid `aes` pin record", |v| v["pins"]["aes"]["commit"] = serde_json::json!("short")),
        ("invalid `miri` pin record", |v| v["pins"]["miri"]["commit"] = serde_json::json!("short")),
        ("invalid `rustc_apfloat` pin record", |v| {
            v["pins"]["rustc_apfloat"]["commit"] = serde_json::json!("short");
        }),
        ("invalid `rustc` pin record", |v| {
            v["pins"]["rustc"]["archive_path"] = serde_json::json!("../arch.tar.gz");
        }),
        ("invalid `rustc` pin record", |v| {
            v["pins"]["rustc"]["archive_sha256"] = serde_json::json!("bad");
        }),
        ("invalid `rustc` pin record", |v| v["pins"]["rustc"]["tree"] = serde_json::json!("bad")),
        ("invalid `rustc` pin record", |v| {
            v["pins"]["rustc"].as_object_mut().unwrap().remove("extracted_paths_manifest");
        }),
        ("invalid `rustc` pin record", |v| {
            v["pins"]["rustc"]["extracted_paths_manifest_sha256"] = serde_json::json!("bad");
        }),
    ];
    for (needle, mutate) in cases {
        let mut lock: serde_json::Value = serde_json::from_slice(&source_lock_bytes).unwrap();
        mutate(&mut lock);
        expect_policy(&lock, needle);
    }
}
