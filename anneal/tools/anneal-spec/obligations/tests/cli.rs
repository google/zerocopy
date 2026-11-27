// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end tests of `cargo-anneal-obligations`, including a ledger over the
//! real `zerocopy` proof units and inline specifications.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::{json, Value};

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

/// The ledger over every `zerocopy/proofs` request and every inline
/// specification in `zerocopy/src`, without receipts: each stated
/// specification is `deferred`, and the IDs that inline specifications and
/// request roots give the same function must coincide, or the ledger would
/// list one function twice.
#[test]
fn zerocopy_requests_and_inline_specs_share_item_ids() {
    let root = zerocopy();
    let mut args = vec!["--format".to_owned(), "json".to_owned()];
    let mut roots_by_claim: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut source_files = BTreeSet::new();
    let mut all_roots = BTreeSet::new();
    let mut units: Vec<PathBuf> =
        fs::read_dir(root.join("proofs")).unwrap().map(|e| e.unwrap().path()).collect();
    units.sort();
    for unit in units.iter().filter(|u| u.join("request.json").is_file()) {
        let request = unit.join("request.json");
        let value: Value = serde_json::from_str(&fs::read_to_string(&request).unwrap()).unwrap();
        let roots: BTreeSet<String> = value["scope"]["roots"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r.as_str().unwrap().to_owned())
            .collect();
        all_roots.extend(roots.iter().cloned());
        for file in value["compilation"]["source_files"].as_array().unwrap() {
            source_files.insert(file.as_str().unwrap().to_owned());
        }
        if let Ok(text) = fs::read_to_string(unit.join("spec_sources.json")) {
            let sources: Value = serde_json::from_str(&text).unwrap();
            let claim = sources["claim"].as_str().unwrap().to_owned();
            roots_by_claim.entry(claim).or_default().extend(roots);
        }
        args.extend(["--request".to_owned(), request.to_str().unwrap().to_owned()]);
    }
    assert!(!roots_by_claim.is_empty(), "no claim-bound units under {}", root.display());
    let src = root.join("src");
    args.extend(["--spec-src-root".to_owned(), src.to_str().unwrap().to_owned()]);
    // The files the units compile, which omit `doctests.rs`.
    for file in &source_files {
        args.extend(["--spec".to_owned(), file.clone()]);
    }

    let out = run(&args);
    assert!(out.status.success(), "{}", stderr(&out));
    let ledger: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(ledger["crate"], json!("zerocopy"));
    let items = ledger["items"].as_array().unwrap();
    let ids: BTreeSet<&str> = items.iter().map(|i| i["id"].as_str().unwrap()).collect();
    assert!(items.iter().all(|i| i["tier"] == json!("deferred")), "{ledger}");
    for path in &all_roots {
        assert!(ids.contains(format!("rust-path-v1::{path}").as_str()), "{path}");
    }

    // Each claim-bound unit's roots are exactly the inline targets of its
    // claim, and each such function is contracted by both its request and its
    // source file.
    let lower = anneal_spec_lower_targets(&src, &source_files);
    for (claim, roots) in &roots_by_claim {
        let targets: BTreeSet<String> =
            lower.iter().filter(|(c, _)| c == claim).map(|(_, t)| t.clone()).collect();
        assert_eq!(&targets, roots, "claim {claim}");
        for path in roots {
            let id = format!("rust-path-v1::{path}");
            let item = items.iter().find(|i| i["id"] == json!(id)).unwrap();
            let contracts: Vec<&str> =
                item["contracts"].as_array().unwrap().iter().map(|c| c.as_str().unwrap()).collect();
            assert!(contracts.iter().any(|c| c.starts_with("request:")), "{id}: {contracts:?}");
            assert!(contracts.iter().any(|c| c.starts_with("spec:")), "{id}: {contracts:?}");
        }
    }
}

/// `(claim, target)` for every inline specification in `files` under `src`.
fn anneal_spec_lower_targets(src: &Path, files: &BTreeSet<String>) -> Vec<(String, String)> {
    let sources: Vec<anneal_spec_lower::Source> = files
        .iter()
        .map(|file| anneal_spec_lower::Source {
            text: fs::read_to_string(src.join(file)).unwrap(),
            module: anneal_spec_lower::module_path(file),
            label: file.clone(),
        })
        .collect();
    let targets = match anneal_spec_lower::list_targets(&sources) {
        Ok(targets) => targets,
        Err(errors) => panic!("{}", errors.iter().map(|e| e.render(&sources)).collect::<String>()),
    };
    targets.into_iter().map(|t| (t.claim, t.target)).collect()
}

/// Real `zerocopy` overlap (`util::macros::__unsafe` shared between claim-bound
/// unit `03_macros_unsafe` and hand-written unit
/// `04_substantive_and_frombytes_markers`): losing unit `03`'s receipt cannot
/// be masked by unit `04`'s receipt.
#[test]
fn zerocopy_overlapping_units_bind_receipts_to_their_own_contracts() {
    let dir = Scratch::new("zc-overlap");
    let root = zerocopy();
    let req03_path = root.join("proofs/03_macros_unsafe/request.json");
    let req04_path = root.join("proofs/04_substantive_and_frombytes_markers/request.json");
    let req03_val: Value = serde_json::from_str(&fs::read_to_string(&req03_path).unwrap()).unwrap();
    let req04_val: Value = serde_json::from_str(&fs::read_to_string(&req04_path).unwrap()).unwrap();
    let parsed_req03 = anneal_obligations::Request::from_json(&req03_val).unwrap();
    let parsed_req04 = anneal_obligations::Request::from_json(&req04_val).unwrap();

    // Unit 03's checked-in generated Lean module must hash to the exact
    // `specification_manifest_sha256` that `--spec util/macros.rs` expects.
    let spec03_lean =
        fs::read(root.join("proofs/03_macros_unsafe/Specs/zerocopy/zc03_macros_unsafe.lean"))
            .unwrap();
    let sha256_cmd = |bytes: &[u8]| -> String {
        use std::io::Write as _;
        let mut child = std::process::Command::new("sha256sum")
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.as_mut().unwrap().write_all(bytes).unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        String::from_utf8(out.stdout).unwrap().split_whitespace().next().unwrap().to_owned()
    };
    let spec03_lean_sha = sha256_cmd(&spec03_lean);
    let spec03_manifest =
        serde_json::to_vec_pretty(&json!([["Specs.zerocopy.zc03_macros_unsafe", spec03_lean_sha]]))
            .unwrap();
    let spec03_manifest_sha = sha256_cmd(&spec03_manifest);
    let spec04_lean_sha = sha256_cmd(
        &fs::read(root.join("proofs/04_substantive_and_frombytes_markers/Spec.lean")).unwrap(),
    );
    let spec04_manifest_sha =
        sha256_cmd(&serde_json::to_vec_pretty(&json!([["Spec", spec04_lean_sha]])).unwrap());

    let make_unit_receipt = |roots: &[String], req_sha: &str, spec_sha: &str| -> Value {
        let mut census = Vec::new();
        let mut selected = Vec::new();
        for (i, p) in roots.iter().enumerate() {
            census.push(json!({
                "def_id": i + 1,
                "path": p,
                "kind": "Fn",
                "has_body": true,
                "selected": true,
                "required": true,
            }));
            selected.push(json!({"def_id": i + 1, "path": p, "body_index": i}));
        }
        json!({
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "experimental": false,
            "spec_warnings": [],
            "request_sha256": req_sha,
            "specification_manifest_sha256": spec_sha,
            "scope": {"kind": "selected_unit", "roots": roots},
            "configuration": {"crate_name": "zerocopy"},
            "correspondence_provenance": {"schema_version": 1},
            "census": census,
            "selected": selected,
            "audit": {
                "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
                "axioms": ["propext"],
                "sorryDeclarations": [],
                "replay": true,
                "exactType": true,
            },
        })
    };

    let r03 = dir.write(
        "r03.json",
        &make_unit_receipt(
            &parsed_req03.roots,
            parsed_req03.request_sha256.as_deref().unwrap(),
            &spec03_manifest_sha,
        ),
    );
    let r04 = dir.write(
        "r04.json",
        &make_unit_receipt(
            &parsed_req04.roots,
            parsed_req04.request_sha256.as_deref().unwrap(),
            &spec04_manifest_sha,
        ),
    );
    let src_root = root.join("src");

    let base_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r03,
        Path::new("--receipt"),
        &r04,
        Path::new("--request"),
        &req03_path,
        Path::new("--request"),
        &req04_path,
        Path::new("--spec-src-root"),
        &src_root,
        Path::new("--spec"),
        Path::new("util/macros.rs"),
    ]);
    assert!(base_out.status.success(), "{}", stderr(&base_out));
    let base_json: Value = serde_json::from_slice(&base_out.stdout).unwrap();
    let mac_item = base_json["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|i| i["id"] == json!("rust-path-v1::util::macros::__unsafe"))
        .unwrap();
    assert_eq!(mac_item["tier"], json!("proven_conditional"), "{mac_item}");
    let baseline = dir.0.join("baseline.json");
    fs::write(&baseline, &base_out.stdout).unwrap();

    // Omitting `r03` while `r04` still verifies must regress
    // `util::macros::__unsafe`.
    let dropped = run([
        Path::new("--receipt"),
        &r04,
        Path::new("--request"),
        &req03_path,
        Path::new("--request"),
        &req04_path,
        Path::new("--spec-src-root"),
        &src_root,
        Path::new("--spec"),
        Path::new("util/macros.rs"),
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(dropped.status.code(), Some(1), "{}", stderr(&dropped));
    assert!(
        stderr(&dropped).contains(
            "regressed: rust-path-v1::util::macros::__unsafe: proven_conditional -> deferred"
        ),
        "{}",
        stderr(&dropped)
    );
}

/// Real `zerocopy` unit `14_known_layout_and_dst_layout` verifies 40
/// non-generic `<impl KnownLayout for ...>` methods through zero-argument
/// `scope.instantiations` entries (including 12 `core::num::NonZero<*>` entries
/// whose `selected[].path` expands to `core::num::nonzero::NonZero<*>` under
/// `with_no_visible_paths!`, as recorded in unit 14's `Spec.lean`).
/// A receipt with those real `selected` paths is accepted, normalized to the
/// census item IDs without splitting duplicates, and discharged only by a
/// receipt matching unit 14's `request_sha256`.
#[test]
fn zerocopy_zero_argument_instantiations_are_proven_through_their_request() {
    let dir = Scratch::new("zc-zero-arg");
    let unit14 = zerocopy().join("proofs/14_known_layout_and_dst_layout");
    let req_path = unit14.join("request.json");
    let req: Value = serde_json::from_str(&fs::read_to_string(&req_path).unwrap()).unwrap();
    let parsed = anneal_obligations::Request::from_json(&req).unwrap();

    // Cross-check `canonical_request_sha256` against an independent external
    // `sha256sum` over a verbatim `cargo-anneal` `Request` serialization so
    // encoding drift cannot go unnoticed.
    let canonical_sample = "{\n  \"schema_version\": 1,\n  \"compilation\": {\n    \"source_root\": \"src\",\n    \"crate_root\": \"lib.rs\",\n    \"crate_name\": \"demo\",\n    \"crate_type\": \"lib\",\n    \"panic\": \"unwind\",\n    \"edition\": \"2024\",\n    \"target\": \"x86_64-unknown-linux-gnu\",\n    \"cfg\": [],\n    \"env\": {},\n    \"source_files\": [\n      \"lib.rs\"\n    ]\n  },\n  \"scope\": {\n    \"kind\": \"selected_unit\",\n    \"roots\": [\n      \"a\"\n    ],\n    \"instantiations\": [\n      {\n        \"path\": \"g\",\n        \"args\": [\n          \"u8\"\n        ]\n      }\n    ]\n  },\n  \"proof\": {\n    \"source_root\": \".\",\n    \"specification\": \"Spec.specs\",\n    \"theorem\": \"Proof.verify\",\n    \"specification_module\": null,\n    \"theorem_module\": null,\n    \"sources\": [\n      {\n        \"module\": \"Spec\",\n        \"path\": \"Spec.lean\",\n        \"role\": \"specification\"\n      }\n    ]\n  }\n}";
    let mut sha_child = Command::new("sha256sum")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    std::io::Write::write_all(sha_child.stdin.as_mut().unwrap(), canonical_sample.as_bytes())
        .unwrap();
    let sha_out = sha_child.wait_with_output().unwrap();
    assert!(sha_out.status.success());
    let sample_sha =
        String::from_utf8(sha_out.stdout).unwrap().split_whitespace().next().unwrap().to_owned();
    let sample_val: Value = serde_json::from_str(canonical_sample).unwrap();
    assert_eq!(
        anneal_obligations::Request::from_json(&sample_val).unwrap().request_sha256.as_deref(),
        Some(sample_sha.as_str())
    );

    let roots: Vec<&str> =
        req["scope"]["roots"].as_array().unwrap().iter().map(|r| r.as_str().unwrap()).collect();
    let insts: Vec<&str> = req["scope"]["instantiations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| {
            assert_eq!(i["args"], json!([]), "{i}");
            i["path"].as_str().unwrap()
        })
        .collect();
    assert_eq!(insts.len(), 40);
    assert!(insts.iter().all(|p| p.contains("<impl KnownLayout for ")));
    assert!(parsed.instantiated.is_empty());
    assert_eq!(parsed.roots.len(), roots.len() + insts.len());

    // Extract the real `extract::instance_path` strings from unit 14's
    // `Spec.lean` (`core::num::nonzero::NonZero<*>`), verifying all 12 NonZero
    // entries differ from their `census` paths.
    let spec14 = fs::read_to_string(unit14.join("Spec.lean")).unwrap();
    let spec14_paths: Vec<String> = spec14
        .lines()
        .filter_map(|line| {
            let trimmed = line.trim().trim_end_matches(',');
            trimmed
                .strip_prefix("\"rust-path-v1::")
                .and_then(|s| s.strip_suffix('"'))
                .map(str::to_owned)
        })
        .collect();
    assert_eq!(spec14_paths.len(), 41);
    assert_eq!(
        spec14_paths.iter().filter(|p| p.contains("core::num::nonzero::NonZero<")).count(),
        12
    );

    let real_selected_path = |census_p: &str| -> String {
        if census_p.contains("core::num::NonZero<") {
            let expanded = census_p.replace("core::num::NonZero<", "core::num::nonzero::NonZero<");
            assert!(spec14_paths.contains(&expanded), "missing {expanded} in Spec.lean");
            expanded
        } else {
            assert!(spec14_paths.contains(&census_p.to_owned()), "missing {census_p}");
            census_p.to_owned()
        }
    };

    let receipt = |req_sha: &str| -> Value {
        let mut census = Vec::new();
        let mut selected = Vec::new();
        for (i, p) in roots.iter().chain(&insts).enumerate() {
            let root = i < roots.len();
            let sel_path = if root { (*p).to_owned() } else { real_selected_path(p) };
            census.push(json!({
                "def_id": i + 1, "path": p, "kind": "AssocFn", "has_body": true,
                "selected": root, "required": true,
            }));
            selected.push(json!({"def_id": i + 1, "path": sel_path, "body_index": i}));
        }
        json!({
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "experimental": false,
            "spec_warnings": [],
            "request_sha256": req_sha,
            "scope": req["scope"],
            "configuration": {"crate_name": "zerocopy"},
            "correspondence_provenance": {"schema_version": 1},
            "census": census,
            "selected": selected,
            "audit": {
                "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
                "axioms": ["propext"],
                "sorryDeclarations": [],
                "replay": true,
                "exactType": true,
            },
        })
    };
    let ledger = |receipt: &Value| -> Value {
        let path = dir.write("r14.json", receipt);
        let out = run([
            Path::new("--format"),
            Path::new("json"),
            Path::new("--receipt"),
            &path,
            Path::new("--request"),
            &req_path,
        ]);
        assert!(out.status.success(), "{}", stderr(&out));
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let tiers = |ledger: &Value| -> BTreeMap<String, String> {
        ledger["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|i| (i["id"].as_str().unwrap().to_owned(), i["tier"].as_str().unwrap().to_owned()))
            .collect()
    };

    let own = tiers(&ledger(&receipt(parsed.request_sha256.as_deref().unwrap())));
    assert_eq!(own.len(), 41, "expected 41 unified items without split duplicates: {own:?}");
    for p in roots.iter().chain(&insts) {
        assert_eq!(own[&format!("rust-path-v1::{p}")], "proven_conditional", "{p}");
    }
    let other = tiers(&ledger(&receipt(&"0".repeat(64))));
    assert_eq!(other.len(), 41);
    for p in roots.iter().chain(&insts) {
        assert_eq!(other[&format!("rust-path-v1::{p}")], "deferred", "{p}");
    }
}

/// Real `zerocopy` unit `15_generic_wrapper_and_array_markers` verifies 85
/// generic trait-impl methods across 7 traits, 14 wrapper/array types, and 4
/// modules that all share leaf `only_derive_is_allowed_to_implement_this_trait`
/// (plus 4 `util::macro_util::must_use` instances). Adding a second request
/// for another `impl` sharing that leaf must not attach its contract to unit
/// 15's unrelated `impl` instances.
#[test]
fn zerocopy_unit_15_impl_instantiations_isolate_contracts_per_impl() {
    let dir = Scratch::new("zc-unit-15");
    let req15_path = zerocopy().join("proofs/15_generic_wrapper_and_array_markers/request.json");
    let req15: Value = serde_json::from_str(&fs::read_to_string(&req15_path).unwrap()).unwrap();
    let parsed15 = anneal_obligations::Request::from_json(&req15).unwrap();
    assert_eq!(parsed15.roots, ["util::macros::__unsafe"]);
    assert_eq!(parsed15.instantiated.len(), 89);

    let instantiate_path = |path: &str, args: &[String]| -> String {
        let expand_reexports = |s: String| -> String {
            s.replace("core::mem::ManuallyDrop<", "core::mem::manually_drop::ManuallyDrop<")
                .replace("core::mem::MaybeUninit<", "core::mem::maybe_uninit::MaybeUninit<")
                .replace("core::num::Wrapping<", "core::num::wrapping::Wrapping<")
                .replace("core::num::NonZero<", "core::num::nonzero::NonZero<")
                .replace("core::ptr::NonNull<", "core::ptr::non_null::NonNull<")
        };
        if path == "util::macro_util::must_use" {
            return expand_reexports(format!("{path}::<{}>", args[0]));
        }
        if args.len() == 2 {
            let len = args[1].strip_suffix("usize").unwrap_or(&args[1]);
            return expand_reexports(path.replace("[T; N]", &format!("[{}; {}]", args[0], len)));
        }
        expand_reexports(
            path.replace("<T>", &format!("<{}>", args[0]))
                .replace("*const T>", &format!("*const {}>", args[0]))
                .replace("*mut T>", &format!("*mut {}>", args[0]))
                .replace("<&T>", &format!("<&{}>", args[0])),
        )
    };

    let mut census = vec![json!({
        "def_id": 1,
        "path": "util::macros::__unsafe",
        "kind": "Fn",
        "has_body": true,
        "selected": true,
        "required": true,
    })];
    let mut selected = vec![json!({
        "def_id": 1,
        "path": "util::macros::__unsafe",
        "body_index": 0,
    })];
    let mut def_ids: BTreeMap<String, u64> = BTreeMap::new();
    let mut expected_instances = Vec::new();
    for (idx, (ip, args)) in parsed15.instantiated.iter().enumerate() {
        let next_id = (def_ids.len() + 2) as u64;
        let def_id = *def_ids.entry(ip.clone()).or_insert_with(|| {
            census.push(json!({
                "def_id": next_id,
                "path": ip,
                "kind": if ip.contains("<impl ") { "AssocFn" } else { "Fn" },
                "has_body": true,
                "selected": false,
                "required": true,
            }));
            next_id
        });
        let inst_path = instantiate_path(ip, args);
        assert_ne!(&inst_path, ip, "uninstantiated path for {ip} {args:?}");
        selected.push(json!({
            "def_id": def_id,
            "path": inst_path,
            "body_index": idx + 1,
        }));
        expected_instances.push(inst_path);
    }
    let spec15 = fs::read_to_string(
        zerocopy().join("proofs/15_generic_wrapper_and_array_markers/Spec.lean"),
    )
    .unwrap();
    for inst in &expected_instances {
        let needle = format!("\"rust-path-v1::{inst}\"");
        assert!(spec15.contains(&needle), "unit 15 Spec.lean missing {needle}");
    }
    let r15 = dir.write(
        "r15.json",
        &json!({
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "experimental": false,
            "spec_warnings": [],
            "request_sha256": parsed15.request_sha256.as_deref().unwrap(),
            "scope": req15["scope"],
            "configuration": {"crate_name": "zerocopy"},
            "correspondence_provenance": {"schema_version": 1},
            "census": census,
            "selected": selected,
            "audit": {
                "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
                "axioms": ["propext"],
                "sorryDeclarations": [],
                "replay": true,
                "exactType": true,
            },
        }),
    );

    // Real `zerocopy` unit `17_slice_array_ref_tuple_instantiations` lists 21
    // distinct `<impl ...>::only_derive_is_allowed_to_implement_this_trait`
    // entries with NO receipt passed here: unit 15's 85 impl instances must
    // still remain `proven_conditional` without acquiring unit 17's contract.
    let req17_path = zerocopy().join("proofs/17_slice_array_ref_tuple_instantiations/request.json");

    let out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r15,
        Path::new("--request"),
        &req15_path,
        Path::new("--request"),
        &req17_path,
    ]);
    assert!(out.status.success(), "{}", stderr(&out));
    let ledger: Value = serde_json::from_slice(&out.stdout).unwrap();
    let by_id: BTreeMap<&str, &Value> = ledger["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| (i["id"].as_str().unwrap(), i))
        .collect();
    let req17_contract = format!("request:{}", req17_path.display());
    for inst in &expected_instances {
        let item = by_id[format!("rust-path-v1::{inst}").as_str()];
        assert_eq!(item["tier"], json!("proven_conditional"), "{inst}: {item}");
        let contracts: Vec<&str> =
            item["contracts"].as_array().unwrap().iter().map(|c| c.as_str().unwrap()).collect();
        assert!(!contracts.contains(&req17_contract.as_str()), "{inst}: {contracts:?}");
    }
    let ref_impl = "_::<impl KnownLayout for &T>::only_derive_is_allowed_to_implement_this_trait";
    assert_eq!(by_id[format!("rust-path-v1::{ref_impl}").as_str()]["tier"], json!("deferred"));
}

/// Real `zerocopy` units `15_generic_wrapper_and_array_markers` (4 `must_use`
/// scalars), `18_must_use_profile_v2_identities` (12 `must_use` types including
/// `Ordering`, `Range<usize>`, `Option<u32>`, and shared/mutable references),
/// `19_must_use_profile_v2_aggregates` (16 `must_use` types including
/// `RangeFrom<usize>`, `RangeTo<usize>`, `Option<&u8>`, `Option<bool>`, arrays,
/// and tuples), and `10_byteorder_endian_wrappers` (`BigEndian` vs
/// `LittleEndian` ADT arguments) must all reach `proven_conditional` together
/// without cross-unit contract contamination, and losing one unit's receipt
/// must affect only that unit's own instances.
#[test]
fn zerocopy_must_use_and_byteorder_units_isolate_disjoint_instantiations() {
    let dir = Scratch::new("zc-must-use-15-18-19-10");
    let proofs = zerocopy().join("proofs");
    let expand_reexports = |s: String| -> String {
        s.replace("core::mem::ManuallyDrop<", "core::mem::manually_drop::ManuallyDrop<")
            .replace("core::mem::MaybeUninit<", "core::mem::maybe_uninit::MaybeUninit<")
            .replace("core::num::Wrapping<", "core::num::wrapping::Wrapping<")
            .replace("core::num::NonZero<", "core::num::nonzero::NonZero<")
            .replace("core::ptr::NonNull<", "core::ptr::non_null::NonNull<")
            .replace("core::ops::Range<", "core::ops::range::Range<")
            .replace("core::ops::RangeFrom<", "core::ops::range::RangeFrom<")
            .replace("core::ops::RangeTo<", "core::ops::range::RangeTo<")
    };
    let instantiate_zc = |path: &str, args: &[String]| -> String {
        if args.is_empty() {
            return expand_reexports(path.to_owned());
        }
        if path == "util::macro_util::must_use" {
            return expand_reexports(format!("{path}::<{}>", args[0]));
        }
        if args.len() == 2 && path.contains("[T; N]") {
            let len = args[1].strip_suffix("usize").unwrap_or(&args[1]);
            return expand_reexports(path.replace("[T; N]", &format!("[{}; {}]", args[0], len)));
        }
        expand_reexports(
            path.replace("<O>", &format!("<{}>", args[0]))
                .replace("<T>", &format!("<{}>", args[0]))
                .replace("*const T>", &format!("*const {}>", args[0]))
                .replace("*mut T>", &format!("*mut {}>", args[0]))
                .replace("<&T>", &format!("<&{}>", args[0])),
        )
    };

    let build_unit_receipt = |unit_dir: &Path, profile_v2: bool| -> (PathBuf, Vec<String>) {
        let req_path = unit_dir.join("request.json");
        let req_val: Value = serde_json::from_str(&fs::read_to_string(&req_path).unwrap()).unwrap();
        let parsed = anneal_obligations::Request::from_json(&req_val).unwrap();
        let raw_roots: Vec<String> = req_val["scope"]["roots"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r.as_str().unwrap().to_owned())
            .collect();
        let raw_insts = req_val["scope"]
            .get("instantiations")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();

        let mut census = Vec::new();
        let mut selected = Vec::new();
        let mut def_ids: BTreeMap<String, u64> = BTreeMap::new();
        let mut expected_items = Vec::new();
        for root_p in &raw_roots {
            let next_id = (def_ids.len() + 1) as u64;
            let did = *def_ids.entry(root_p.clone()).or_insert_with(|| {
                census.push(json!({
                    "def_id": next_id,
                    "path": root_p,
                    "kind": if root_p.contains('<') { "AssocFn" } else { "Fn" },
                    "has_body": true,
                    "selected": true,
                    "required": true,
                }));
                next_id
            });
            selected.push(json!({"def_id": did, "path": root_p, "body_index": selected.len()}));
            expected_items.push(root_p.clone());
        }
        for inst_obj in &raw_insts {
            let ip = inst_obj["path"].as_str().unwrap();
            let args: Vec<String> = inst_obj["args"]
                .as_array()
                .unwrap()
                .iter()
                .map(|a| a.as_str().unwrap().to_owned())
                .collect();
            let next_id = (def_ids.len() + 1) as u64;
            let did = *def_ids.entry(ip.to_owned()).or_insert_with(|| {
                census.push(json!({
                    "def_id": next_id,
                    "path": ip,
                    "kind": if ip.contains('<') { "AssocFn" } else { "Fn" },
                    "has_body": true,
                    "selected": raw_roots.iter().any(|r| r == ip),
                    "required": true,
                }));
                next_id
            });
            let sel_path = instantiate_zc(ip, &args);
            selected.push(json!({"def_id": did, "path": sel_path, "body_index": selected.len()}));
            expected_items.push(if args.is_empty() { ip.to_owned() } else { sel_path });
        }
        let name = unit_dir.file_name().unwrap().to_str().unwrap();
        let rec_path = dir.write(
            &format!("{name}.receipt.json"),
            &json!({
                "schema_version": 3,
                "status": "selected_unit_verified",
                "taint_reasons": [],
                "experimental": false,
                "spec_warnings": [],
                "request_sha256": parsed.request_sha256.as_deref().unwrap(),
                "scope": req_val["scope"],
                "configuration": {"crate_name": "zerocopy"},
                "correspondence_provenance": {"schema_version": 1},
                "census": census,
                "selected": selected,
                "audit": {
                    "canonicalRoot": if profile_v2 {
                        "Trusted.MirSemantics.UnitTheoremV2"
                    } else {
                        "Trusted.MirSemantics.UnitTheorem"
                    },
                    "axioms": ["propext"],
                    "sorryDeclarations": [],
                    "replay": true,
                    "exactType": true,
                },
            }),
        );
        (rec_path, expected_items)
    };

    let u10 = proofs.join("10_byteorder_endian_wrappers");
    let u15 = proofs.join("15_generic_wrapper_and_array_markers");
    let u18 = proofs.join("18_must_use_profile_v2_identities");
    let u19 = proofs.join("19_must_use_profile_v2_aggregates");
    let (r10, items10) = build_unit_receipt(&u10, false);
    let (r15, items15) = build_unit_receipt(&u15, false);
    let (r18, items18) = build_unit_receipt(&u18, true);
    let (r19, items19) = build_unit_receipt(&u19, true);
    assert_eq!(items18.len(), 12);
    assert_eq!(items19.len(), 16);

    // Cross-check unit 10's synthesized paths against its real `Spec.lean`.
    let spec10 = fs::read_to_string(u10.join("Spec.lean")).unwrap();
    for item in &items10 {
        let needle = format!("\"rust-path-v1::{item}\"");
        assert!(spec10.contains(&needle), "unit 10 Spec.lean missing {needle}");
    }
    // Cross-check unit 18 and 19's `must_use` type suffixes against their
    // checked-in `Spec.lean` `mustUseTypes` lists.
    for (unit_dir, items) in [(&u18, &items18), (&u19, &items19)] {
        let spec_text = fs::read_to_string(unit_dir.join("Spec.lean")).unwrap();
        for item in items {
            let ty_suffix = item
                .strip_prefix("util::macro_util::must_use::<")
                .and_then(|s| s.strip_suffix('>'))
                .unwrap();
            assert!(
                spec_text.contains(&format!("\"{ty_suffix}\"")),
                "{} Spec.lean missing {ty_suffix}",
                unit_dir.display()
            );
        }
    }

    let req10 = u10.join("request.json");
    let req15 = u15.join("request.json");
    let req18 = u18.join("request.json");
    let req19 = u19.join("request.json");
    let all_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r10,
        Path::new("--receipt"),
        &r15,
        Path::new("--receipt"),
        &r18,
        Path::new("--receipt"),
        &r19,
        Path::new("--request"),
        &req10,
        Path::new("--request"),
        &req15,
        Path::new("--request"),
        &req18,
        Path::new("--request"),
        &req19,
    ]);
    assert!(all_out.status.success(), "{}", stderr(&all_out));
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    let by_id: BTreeMap<&str, &Value> = all_json["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| (i["id"].as_str().unwrap(), i))
        .collect();
    // All 32 `must_use` instances across units 15, 18, and 19 plus all 175
    // unit-10 `byteorder` items reach `proven_conditional`.
    let must_use_proven = by_id
        .iter()
        .filter(|(id, _)| id.starts_with("rust-path-v1::util::macro_util::must_use::<"))
        .count();
    assert_eq!(must_use_proven, 32);
    for item in items10.iter().chain(&items15).chain(&items18).chain(&items19) {
        let entry = by_id[format!("rust-path-v1::{item}").as_str()];
        assert_eq!(entry["tier"], json!("proven_conditional"), "{item}: {entry}");
    }
    assert_eq!(by_id["rust-path-v1::util::macro_util::must_use"]["tier"], json!("deferred"));

    // Dropping unit 18's receipt leaves unit 15's 4 and unit 19's 16 `must_use`
    // instances `proven_conditional`, with zero cross-unit contamination.
    let without_18 = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r15,
        Path::new("--receipt"),
        &r19,
        Path::new("--request"),
        &req15,
        Path::new("--request"),
        &req18,
        Path::new("--request"),
        &req19,
    ]);
    assert!(without_18.status.success(), "{}", stderr(&without_18));
    let w18_json: Value = serde_json::from_slice(&without_18.stdout).unwrap();
    let w18_by_id: BTreeMap<&str, &Value> = w18_json["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| (i["id"].as_str().unwrap(), i))
        .collect();
    for item in items15.iter().chain(&items19) {
        let entry = w18_by_id[format!("rust-path-v1::{item}").as_str()];
        assert_eq!(entry["tier"], json!("proven_conditional"), "{item}: {entry}");
    }
    for item in &items18 {
        assert!(!w18_by_id.contains_key(format!("rust-path-v1::{item}").as_str()), "{item}");
    }

    // Adding an unproven request for `byteorder::BigEndian` on `U16<O>` makes
    // only `U16<BigEndian>` deferred while `U16<LittleEndian>` stays proven.
    let extra_be = dir.write(
        "extra_be.request.json",
        &json!({
            "schema_version": 1,
            "compilation": {"crate_name": "zerocopy"},
            "scope": {
                "kind": "selected_unit",
                "roots": [],
                "instantiations": [{
                    "path": "byteorder::_::<impl KnownLayout for byteorder::U16<O>>::only_derive_is_allowed_to_implement_this_trait",
                    "args": ["byteorder::BigEndian"],
                }],
            },
        }),
    );
    let endian_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r10,
        Path::new("--request"),
        &req10,
        Path::new("--request"),
        &extra_be,
    ]);
    assert!(endian_out.status.success(), "{}", stderr(&endian_out));
    let endian_json: Value = serde_json::from_slice(&endian_out.stdout).unwrap();
    let endian_by_id: BTreeMap<&str, &Value> = endian_json["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| (i["id"].as_str().unwrap(), i))
        .collect();
    assert_eq!(
        endian_by_id["rust-path-v1::byteorder::_::<impl KnownLayout for byteorder::U16<byteorder::BigEndian>>::only_derive_is_allowed_to_implement_this_trait"]["tier"],
        json!("deferred")
    );
    assert_eq!(
        endian_by_id["rust-path-v1::byteorder::_::<impl KnownLayout for byteorder::U16<byteorder::LittleEndian>>::only_derive_is_allowed_to_implement_this_trait"]["tier"],
        json!("proven_conditional")
    );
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
