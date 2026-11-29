// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verify canonical Schema v5 capture output against the committed golden
//! manifest in `anneal/tests/corpora/schema_v5_golden.json` (pinned by SHA-256
//! alongside the `tools/anneal-mir-eval` fixture copy).

// The packaged compiler has only its native standard library. The typed
// capture profile requires the x86-64 Linux standard library.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{path::Path, process::Command};

use serde_json::{Map, Value};
use sha2::{Digest, Sha256};

const GOLDEN_SOURCE: &str = r#"#![no_std]

#[repr(u8)]
#[derive(Clone, Copy)]
pub enum Tag {
    Zero = 0,
    One = 1,
}

pub fn tag_add(tag: Tag, x: u32) -> Option<u32> {
    let base = match tag {
        Tag::Zero => x,
        Tag::One => 1,
    };
    base.checked_add(x)
}

pub fn slice_byte(bytes: &[u8]) -> u8 {
    bytes[0]
}

pub fn bytes_and_rodata(x: u32) -> ([u8; 4], &'static [u8]) {
    (x.to_le_bytes(), b"ab")
}

pub fn call_tag_add(tag: Tag, x: u32) -> Option<u32> {
    tag_add(tag, x)
}

pub unsafe fn ptr_add(p: *const u8) -> *const u8 {
    unsafe { p.add(1) }
}
"#;

const GOLDEN_JSON: &str = include_str!("../../corpora/schema_v5_golden.json");

// Keep in sync with `tools/anneal-mir-eval/tests/schema_v5_golden.rs` and
// `tools/anneal-mir-eval/tests/fixtures/schema_v5_golden.json` until a
// follow-up CI configuration change mounts one shared fixture across both
// hermetic sandboxes.
const EXPECTED_SCHEMA_V5_GOLDEN_SHA256: &str =
    "056bf8b63b8f736d2d20f88ca9ea175446e5e36b9d4994b3a2bfe72d708acee0";

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn assert_and_normalize_host_fields(manifest: &mut Value, expected_root: &Path) {
    let compiler = manifest
        .get_mut("compiler")
        .and_then(Value::as_object_mut)
        .expect("capture manifest must contain a `compiler` object");

    let mut compiler_keys: Vec<&str> = compiler.keys().map(String::as_str).collect();
    compiler_keys.sort_unstable();
    assert_eq!(
        compiler_keys,
        ["commit", "driver", "rustc_sha256", "sysroot", "version"],
        "unexpected key set in `compiler` object; update golden test explicitly on schema change"
    );

    for (key, placeholder) in [
        ("commit", "<normalized-compiler-commit>"),
        ("version", "<normalized-compiler-version>"),
        ("sysroot", "<normalized-sysroot>"),
        ("rustc_sha256", "0000000000000000000000000000000000000000000000000000000000000000"),
    ] {
        let val = compiler
            .get(key)
            .and_then(Value::as_str)
            .unwrap_or_else(|| panic!("compiler.{key} must be a string"));
        assert!(!val.is_empty(), "compiler.{key} must be non-empty");
        compiler.insert(key.into(), Value::String(placeholder.into()));
    }

    let driver = compiler
        .get_mut("driver")
        .and_then(Value::as_object_mut)
        .expect("compiler.driver must be an object");
    let mut driver_keys: Vec<&str> = driver.keys().map(String::as_str).collect();
    driver_keys.sort_unstable();
    assert_eq!(
        driver_keys,
        ["driver_sha256", "dso_digests", "linkage"],
        "unexpected key set in `compiler.driver`; update golden test explicitly on schema change"
    );
    assert!(
        matches!(driver.get("linkage").and_then(Value::as_str), Some("dynamic_dso" | "static_exe")),
        "unexpected compiler.driver.linkage: {:?}",
        driver.get("linkage")
    );
    assert!(
        driver.get("driver_sha256").and_then(Value::as_str).is_some_and(|s| s.len() == 64),
        "compiler.driver.driver_sha256 must be a 64-char hex digest"
    );
    assert!(
        driver.get("dso_digests").is_some_and(Value::is_object),
        "compiler.driver.dso_digests must be an object"
    );
    driver.insert("linkage".into(), Value::String("dynamic_dso".into()));
    driver.insert(
        "driver_sha256".into(),
        Value::String("0000000000000000000000000000000000000000000000000000000000000000".into()),
    );
    driver.insert("dso_digests".into(), Value::Object(Map::new()));

    // Normalize the tempdir prefix on source paths while asserting they resolve
    // to the exact canonicalized `lib.rs` in the temporary fixture directory.
    let expected_str = expected_root
        .canonicalize()
        .expect("canonicalize expected lib.rs")
        .to_string_lossy()
        .into_owned();
    let config = manifest
        .get_mut("configuration")
        .and_then(Value::as_object_mut)
        .expect("capture manifest must contain a `configuration` object");
    assert_eq!(config.get("crate_root").and_then(Value::as_str), Some(expected_str.as_str()));
    config.insert("crate_root".into(), Value::String("lib.rs".into()));
    let declared = config
        .get_mut("declared_source_files")
        .and_then(Value::as_array_mut)
        .expect("configuration.declared_source_files must be an array");
    assert_eq!(declared.as_slice(), &[Value::String(expected_str.clone())]);
    declared[0] = Value::String("lib.rs".into());

    let source_files = manifest
        .get_mut("source_files")
        .and_then(Value::as_array_mut)
        .expect("capture manifest must contain a `source_files` array");
    assert_eq!(source_files.len(), 1);
    let sf = source_files[0].as_object_mut().expect("source_files[0] must be an object");
    assert_eq!(sf.get("path").and_then(Value::as_str), Some(expected_str.as_str()));
    sf.insert("path".into(), Value::String("lib.rs".into()));
}

#[test]
fn schema_v5_golden_matches_live_capture_serialization() {
    let sysroot = anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot");
    let dir = tempfile::tempdir().expect("create capture tempdir");
    std::fs::write(dir.path().join("lib.rs"), GOLDEN_SOURCE).expect("write golden source");

    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(dir.path())
        .args([
            "capture",
            "--crate-root",
            "lib.rs",
            "--crate-name=schema_v5_golden",
            "--crate-type=lib",
            "--edition=2021",
            "--target=x86_64-unknown-linux-gnu",
            "--source-file",
            "lib.rs",
            "--select=tag_add",
            "--select=slice_byte",
            "--select=bytes_and_rodata",
            "--select=call_tag_add",
            "--select=ptr_add",
            "--out-dir",
            "out",
        ])
        .arg("--sysroot")
        .arg(&sysroot)
        .output()
        .expect("invoke anneal-rustc-capture-test-bin");

    assert!(
        output.status.success(),
        "capture failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let mut actual: Value = serde_json::from_slice(
        &std::fs::read(dir.path().join("out/capture.json")).expect("read capture.json"),
    )
    .expect("parse live capture.json");
    assert_and_normalize_host_fields(&mut actual, &dir.path().join("lib.rs"));

    assert_eq!(
        sha256_hex(GOLDEN_JSON.as_bytes()),
        EXPECTED_SCHEMA_V5_GOLDEN_SHA256,
        "anneal/tests/corpora/schema_v5_golden.json digest changed; update \
         EXPECTED_SCHEMA_V5_GOLDEN_SHA256 and the tools/anneal-mir-eval \
         fixture copy in lockstep"
    );

    let expected: Value =
        serde_json::from_str(GOLDEN_JSON).expect("parse committed schema_v5_golden.json");
    assert_eq!(
        actual, expected,
        "live anneal-rustc-capture Schema v5 output drifted from \
         anneal/tests/corpora/schema_v5_golden.json; update both \
         anneal/tests/corpora/schema_v5_golden.json and \
         tools/anneal-mir-eval/tests/fixtures/schema_v5_golden.json \
         (plus EXPECTED_SCHEMA_V5_GOLDEN_SHA256 in both crates) in lockstep"
    );
}

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use serde_json::json;

    use super::*;

    fn sample(r: &str) -> Value {
        let a64 = "a".repeat(64);
        json!({
            "compiler": {"commit": "abc", "version": "1.98", "sysroot": "/sys", "rustc_sha256": "11",
                "driver": {"linkage": "static_exe", "driver_sha256": a64, "dso_digests": {"x": "1"}}},
            "configuration": {"crate_root": r, "declared_source_files": [r]}, "source_files": [{"path": r}]
        })
    }

    #[test]
    fn sha256_and_normalize_host_fields_work_and_reject_malformed() {
        let (h, norm) = (sha256_hex, assert_and_normalize_host_fields);
        assert_eq!(h(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(h(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        let dir = tempfile::tempdir().unwrap();
        let lib = dir.path().join("lib.rs");
        std::fs::write(&lib, "").unwrap();
        let canon = lib.canonicalize().unwrap().to_string_lossy().into_owned();
        let (mut got, z64, mut want) = (sample(&canon), "0".repeat(64), sample("lib.rs"));
        norm(&mut got, &lib);
        want["compiler"] = json!({
            "commit": "<normalized-compiler-commit>", "version": "<normalized-compiler-version>",
            "sysroot": "<normalized-sysroot>", "rustc_sha256": z64,
            "driver": {"linkage": "dynamic_dso", "driver_sha256": z64, "dso_digests": {}}
        });
        assert_eq!(got, want);
        for mutate in [
            |m: &mut Value| m["compiler"]["commit"] = json!(""),
            |m: &mut Value| m["compiler"]["extra"] = json!("x"),
            |m: &mut Value| m["compiler"]["driver"]["linkage"] = json!("bad"),
            |m: &mut Value| m["compiler"]["driver"]["driver_sha256"] = json!("short"),
            |m: &mut Value| m["compiler"]["driver"]["dso_digests"] = json!([]),
            |m: &mut Value| m["configuration"]["crate_root"] = json!("/wrong"),
            |m: &mut Value| m["configuration"]["declared_source_files"] = json!([]),
            |m: &mut Value| m["source_files"][0]["path"] = json!("/wrong"),
        ] as [fn(&mut Value); 8]
        {
            let mut bad = sample(&canon);
            mutate(&mut bad);
            assert!(catch_unwind(AssertUnwindSafe(|| norm(&mut bad, &lib))).is_err());
        }
    }
}
