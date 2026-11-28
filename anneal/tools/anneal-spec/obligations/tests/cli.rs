// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end tests of `cargo-anneal-obligations`, including a ledger over the
//! real `zerocopy` proof units and inline specifications.
//!
//! This file holds the shared helpers and the CLI tests on synthetic inputs.
//! The modules under `cli/` hold the tests over real `zerocopy` units.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::{json, Value};

#[path = "cli/zerocopy_instantiations.rs"]
mod zerocopy_instantiations;
#[path = "cli/zerocopy_ledger.rs"]
mod zerocopy_ledger;
#[path = "cli/zerocopy_must_use.rs"]
mod zerocopy_must_use;

/// A scratch directory removed on drop.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let dir =
            std::env::temp_dir().join(format!("anneal-obligations-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Scratch(dir)
    }

    fn write(&self, name: &str, value: &Value) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, serde_json::to_string_pretty(value).unwrap()).unwrap();
        path
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run<I, S>(args: I) -> Output
where
    I: IntoIterator<Item = S>,
    S: AsRef<std::ffi::OsStr>,
{
    Command::new(env!("CARGO_BIN_EXE_cargo-anneal-obligations")).args(args).output().unwrap()
}

fn stdout(out: &Output) -> String {
    String::from_utf8(out.stdout.clone()).unwrap()
}

fn stderr(out: &Output) -> String {
    String::from_utf8(out.stderr.clone()).unwrap()
}

/// A verified selected-unit receipt for crate `demo` that selects `a` out of
/// functions `a` and `b`.
fn receipt() -> Value {
    json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "experimental": true,
        "spec_warnings": [],
        "scope": {"kind": "selected_unit", "roots": ["a"]},
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": [
            {"def_id": 1, "path": "a", "kind": "Fn", "has_body": true,
             "selected": true, "required": true},
            {"def_id": 2, "path": "b", "kind": "Fn", "has_body": true,
             "selected": false, "required": true},
        ],
        "selected": [{"def_id": 1, "path": "a", "body_index": 0}],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
        },
    })
}

fn request(roots: &[&str]) -> Value {
    json!({
        "schema_version": 1,
        "compilation": {"crate_name": "demo"},
        "scope": {"kind": "selected_unit", "roots": roots},
    })
}

#[test]
fn help_and_usage_errors() {
    for args in [&["--help"][..], &["anneal-obligations", "-h"]] {
        let out = run(args);
        assert!(out.status.success(), "{}", stderr(&out));
        assert!(stdout(&out).contains("--audit-assumptions"));
    }
    for (args, needle) in [
        (&[][..], "at least one --receipt"),
        (&["--format", "yaml", "--spec", "x.rs"], "unknown format"),
        (&["--receipt"], "--receipt needs a value"),
        (&["--bogus"], "unknown argument"),
        (&["--spec-src-root", "src", "--receipt", "r.json"], "needs at least one --spec"),
        (&["--crate", "a", "--crate", "b", "--spec", "x.rs"], "--crate may be given once"),
    ] {
        let out = run(args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(stderr(&out).contains(needle), "{args:?}: {}", stderr(&out));
    }
}

#[test]
fn malformed_inputs_exit_2() {
    let dir = Scratch::new("malformed");
    let mut bad = receipt();
    bad["taint_reasons"] = json!(["unpinned_lean"]);
    let bad = dir.write("bad.json", &bad);
    let out = run([Path::new("--receipt"), &bad]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).contains("disagrees with taint_reasons"), "{}", stderr(&out));

    let text = dir.0.join("text.json");
    fs::write(&text, "not json").unwrap();
    let out = run([Path::new("--request"), &text]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).contains("is not valid JSON"), "{}", stderr(&out));

    let out = run(["--receipt", "/nonexistent/receipt.json"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).contains("cannot read"), "{}", stderr(&out));

    // `--spec` diagnostics and CLI flag diagnostics escape control, bidi, and
    // Unicode line/paragraph-separator characters before printing to stderr.
    let bad_spec = dir.0.join("bad_spec.rs");
    fs::write(&bad_spec, "#[anneal::spec(bogus(\"\x1b[2J\u{202e}\u{2028}\r\"))]\npub fn f() {}\n")
        .unwrap();
    let out = run([Path::new("--spec"), &bad_spec]);
    assert_eq!(out.status.code(), Some(2));
    let err = stderr(&out);
    assert!(
        !err.contains('\x1b')
            && !err.contains('\r')
            && !err.contains('\u{202e}')
            && !err.contains('\u{2028}'),
        "{err:?}"
    );
    assert!(err.contains("\\u{1b}[2J"), "{err}");

    let out = run(["--unknown-\x1b[31m\u{202e}"]);
    assert_eq!(out.status.code(), Some(2));
    let err = stderr(&out);
    assert!(!err.contains('\x1b') && !err.contains('\u{202e}'), "{err:?}");
}

#[test]
fn json_ledger_is_independent_of_argument_order() {
    let dir = Scratch::new("order");
    let r = dir.write("r.json", &receipt());
    let q = dir.write("q.json", &request(&["b"]));
    // Repeating an input changes nothing.
    let repeated = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r,
        Path::new("--receipt"),
        &r,
        Path::new("--request"),
        &q,
    ]);
    let forward = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r,
        Path::new("--request"),
        &q,
    ]);
    let backward = run([
        Path::new("--request"),
        &q,
        Path::new("--receipt"),
        &r,
        Path::new("--format"),
        Path::new("json"),
    ]);
    assert!(forward.status.success(), "{}", stderr(&forward));
    assert_eq!(forward.stdout, backward.stdout);
    assert_eq!(forward.stdout, repeated.stdout);
    let ledger: Value = serde_json::from_slice(&forward.stdout).unwrap();
    assert_eq!(ledger["schema"], json!("anneal-obligations/1"));
    assert_eq!(ledger["crate"], json!("demo"));
    let items: Vec<(&str, &str)> = ledger["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| (i["id"].as_str().unwrap(), i["tier"].as_str().unwrap()))
        .collect();
    assert_eq!(items, [("rust-path-v1::a", "proven_conditional"), ("rust-path-v1::b", "deferred")]);
    assert_eq!(
        ledger["items"][0]["conditions"],
        json!(["candidate_tier_model", "selected_unit_scope"])
    );
}

#[test]
fn ratchet_exit_codes() {
    let dir = Scratch::new("ratchet");
    let r = dir.write("r.json", &receipt());
    let q = dir.write("q.json", &request(&["b"]));

    let base = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r,
        Path::new("--request"),
        &q,
    ]);
    assert!(base.status.success(), "{}", stderr(&base));
    let baseline = dir.0.join("baseline.json");
    fs::write(&baseline, &base.stdout).unwrap();

    // Same inputs: no regression.
    let same = run([
        Path::new("--receipt"),
        &r,
        Path::new("--request"),
        &q,
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(same.status.code(), Some(0), "{}", stderr(&same));

    // Dropping the receipt loses the proof of `a` and the census entry `b`
    // keeps only its request contract.
    let weaker = run([
        Path::new("--request"),
        &q,
        Path::new("--crate"),
        Path::new("demo"),
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(weaker.status.code(), Some(1));
    let err = stderr(&weaker);
    assert!(err.contains("ratchet: missing: rust-path-v1::a (was proven_conditional)"), "{err}");
    assert!(err.contains("ratchet failed with 1 finding(s)"), "{err}");

    // `--audit-assumptions` reports `a` as assumed, which is not comparable.
    let audit = run([
        Path::new("--receipt"),
        &r,
        Path::new("--request"),
        &q,
        Path::new("--audit-assumptions"),
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(audit.status.code(), Some(2));
    assert!(stderr(&audit).contains("without --audit-assumptions"), "{}", stderr(&audit));
}

/// The `zerocopy` crate root.
fn zerocopy() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../zerocopy")
}

#[test]
fn crate_request_cli_ratchet_rejects_stale_and_partial_receipts() {
    let dir = Scratch::new("crate-req-ratchet");
    let crate_req = |spec: &str| {
        json!({
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "lib.rs",
                "crate_name": "demo",
                "source_files": ["lib.rs"],
            },
            "scope": {"kind": "crate"},
            "proof": {
                "source_root": ".",
                "specification": spec,
                "theorem": "Proof.verify",
                "sources": [
                    {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                    {"module": "Proof", "path": "Proof.lean", "role": "proof"},
                ],
            },
        })
    };
    let q1_val = crate_req("Spec.specs_v1");
    let q2_val = crate_req("Spec.specs_v2");
    let q1_sha = anneal_obligations::Request::from_json(&q1_val).unwrap().request_sha256.unwrap();
    let q2_sha = anneal_obligations::Request::from_json(&q2_val).unwrap().request_sha256.unwrap();
    let q1 = dir.write("q1.request.json", &q1_val);
    let q2 = dir.write("q2.request.json", &q2_val);

    let r_crate = dir.write(
        "r_crate.receipt.json",
        &json!({
            "schema_version": 3,
            "status": "crate_verified",
            "taint_reasons": [],
            "experimental": false,
            "spec_warnings": [],
            "request_sha256": q1_sha,
            "scope": {"kind": "crate"},
            "configuration": {"crate_name": "demo"},
            "correspondence_provenance": {"schema_version": 1},
            "census": [
                {"def_id": 1, "path": "a", "kind": "Fn", "has_body": true,
                 "selected": true, "required": true},
                {"def_id": 2, "path": "b", "kind": "Fn", "has_body": true,
                 "selected": true, "required": true},
            ],
            "selected": [
                {"def_id": 1, "path": "a", "body_index": 0},
                {"def_id": 2, "path": "b", "body_index": 1},
            ],
            "audit": {
                "canonicalRoot": "Trusted.MirSemantics.CrateTheorem",
                "axioms": ["propext"],
                "sorryDeclarations": [],
                "replay": true,
                "exactType": true,
            },
        }),
    );

    let base_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r_crate,
        Path::new("--request"),
        &q1,
    ]);
    assert!(base_out.status.success(), "{}", stderr(&base_out));
    let base_json: Value = serde_json::from_slice(&base_out.stdout).unwrap();
    assert_eq!(base_json["summary"]["tiers"]["proven_closed"], json!(2));
    let baseline = dir.0.join("baseline.json");
    fs::write(&baseline, &base_out.stdout).unwrap();

    // Stale whole-crate receipt (`q1_sha` != `q2_sha`) fails `--ratchet`.
    let stale_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r_crate,
        Path::new("--request"),
        &q2,
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(stale_out.status.code(), Some(1), "{}", stderr(&stale_out));
    let stale_json: Value = serde_json::from_slice(&stale_out.stdout).unwrap();
    assert_eq!(stale_json["summary"]["tiers"]["deferred"], json!(2));
    assert!(stderr(&stale_out).contains("proven_closed -> deferred"), "{}", stderr(&stale_out));

    // Partial `selected_unit` receipt fails `--ratchet` and leaves both `a` and
    // `b` as `deferred`.
    let mut r_unit_val = receipt();
    r_unit_val["request_sha256"] = json!(q2_sha);
    let r_unit = dir.write("r_unit.receipt.json", &r_unit_val);
    let partial_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r_unit,
        Path::new("--request"),
        &q2,
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(partial_out.status.code(), Some(1), "{}", stderr(&partial_out));
    let partial_json: Value = serde_json::from_slice(&partial_out.stdout).unwrap();
    assert_eq!(partial_json["summary"]["tiers"]["deferred"], json!(2));
}
