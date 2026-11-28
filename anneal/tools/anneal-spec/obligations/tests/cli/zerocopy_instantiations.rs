// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Real `zerocopy` units whose contracts bind through
//! `scope.instantiations` entries.

use super::*;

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
