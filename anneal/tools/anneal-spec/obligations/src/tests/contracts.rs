// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Overlapping contracts and checked arguments for ADT, compound, and
//! lifetime instantiations.

use super::*;

mod adt_and_compound;
mod params_and_lifetimes;

#[test]
fn overlapping_contracts_require_matching_receipts_and_ratchet_catches_loss() {
    let req_json = |spec_decl: &str, spec_mod: &str, spec_path: &str| {
        json!({
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "lib.rs",
                "crate_name": "demo",
                "source_files": ["lib.rs"],
            },
            "scope": {"kind": "selected_unit", "roots": ["a"]},
            "proof": {
                "source_root": ".",
                "specification": spec_decl,
                "theorem": "Proof.verify",
                "sources": [
                    {"module": spec_mod, "path": spec_path, "role": "specification"},
                    {"module": "Proof", "path": "Proof.lean", "role": "proof"},
                ],
            },
        })
    };
    let src_v1 = [Source {
        label: "lib.rs".into(),
        text: "#[cfg_attr(anneal, anneal::spec(claim = \"c_a\", ensures(|r| r == 0)))]\n\
               pub fn a() -> u8 { 0 }\n"
            .into(),
        module: vec![],
    }];
    let spec_in = spec_inputs(&src_v1).unwrap().into_iter().next().unwrap();
    let lowered_v2 = anneal_spec_lower::lower_with(
        &src_v1,
        &anneal_spec_lower::Options {
            targets: vec![],
            claim: Some("c_a".into()),
            format: anneal_spec_lower::Format::V2Module,
            crate_slug: Some("demo".into()),
            ..Default::default()
        },
    )
    .ok()
    .unwrap();
    let spec_sha_03 =
        binding::single_module_spec_manifest_sha256("Specs.demo.c_a", &lowered_v2.spec_lean);
    let spec_sha_04 = binding::single_module_spec_manifest_sha256("Spec", "-- other spec\n");

    let q03 = Request::from_json(&req_json(
        "Specs.demo.c_a.specs",
        "Specs.demo.c_a",
        "Specs/demo/c_a.lean",
    ))
    .unwrap();
    let q04 = Request::from_json(&req_json("Spec.specs", "Spec", "Spec.lean")).unwrap();
    assert_ne!(q03.request_sha256, q04.request_sha256);

    let mut r03_json = receipt_json(&["a"]);
    r03_json["request_sha256"] = json!(q03.request_sha256.clone().unwrap());
    r03_json["specification_manifest_sha256"] = json!(spec_sha_03);
    let mut r04_json = receipt_json(&["a"]);
    r04_json["request_sha256"] = json!(q04.request_sha256.clone().unwrap());
    r04_json["specification_manifest_sha256"] = json!(spec_sha_04);

    // Both units verified: `a`'s two requests and inline spec are all proven.
    let full = build(
        &[
            input("r03.json", Input::Receipt(parse(&r03_json))),
            input("r04.json", Input::Receipt(parse(&r04_json))),
            input("q03.json", Input::Request(q03.clone())),
            input("q04.json", Input::Request(q04.clone())),
            spec_in.clone(),
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(full.items["rust-path-v1::a"].tier, Tier::ProvenConditional);
    let baseline = Baseline::from_json(&full.to_json()).unwrap();

    // Omitting `r03.json` while `r04.json` still verifies leaves `q03` and
    // `spec:lib.rs` unproven, so `a` drops to `deferred` and `--ratchet` fails.
    let missing_r03 = build(
        &[
            input("r04.json", Input::Receipt(parse(&r04_json))),
            input("q03.json", Input::Request(q03.clone())),
            input("q04.json", Input::Request(q04.clone())),
            spec_in.clone(),
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(missing_r03.items["rust-path-v1::a"].tier, Tier::Deferred);
    assert!(ratchet(&baseline, &missing_r03)
        .unwrap()
        .contains(&"regressed: rust-path-v1::a: proven_conditional -> deferred".to_owned()));

    // Making `r03` sorry-tainted likewise leaves `a` deferred with
    // `sorry_in_proof`.
    let mut r03_sorry = r03_json.clone();
    r03_sorry["audit"]["sorryDeclarations"] = json!(["Proof.verify"]);
    let tainted_r03 = build(
        &[
            input("r03.json", Input::Receipt(parse(&r03_sorry))),
            input("r04.json", Input::Receipt(parse(&r04_json))),
            input("q03.json", Input::Request(q03.clone())),
            input("q04.json", Input::Request(q04.clone())),
            spec_in,
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(tainted_r03.items["rust-path-v1::a"].tier, Tier::Deferred);
    assert!(tainted_r03.items["rust-path-v1::a"].conditions.contains("sorry_in_proof"));
    assert!(!ratchet(&baseline, &tainted_r03).unwrap().is_empty());

    // Strengthening the inline spec invalidates `r03`'s
    // `specification_manifest_sha256`.
    let strengthened = [Source {
        label: "lib.rs".into(),
        text: "#[cfg_attr(anneal, anneal::spec(claim = \"c_a\", ensures(|r| r == 1)))]\n\
               pub fn a() -> u8 { 0 }\n"
            .into(),
        module: vec![],
    }];
    let strengthened_in = spec_inputs(&strengthened).unwrap().into_iter().next().unwrap();
    let stale_spec = build(
        &[
            input("r03.json", Input::Receipt(parse(&r03_json))),
            input("r04.json", Input::Receipt(parse(&r04_json))),
            input("q03.json", Input::Request(q03)),
            input("q04.json", Input::Request(q04)),
            strengthened_in,
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(stale_spec.items["rust-path-v1::a"].tier, Tier::Deferred);
    assert!(!ratchet(&baseline, &stale_spec).unwrap().is_empty());

    // Passing a second `--spec` file whose clause `list_targets` accepts
    // without type-checking (calling an out-of-file helper, rejected by
    // `lower_with`'s `analyze`) must not drop `lib.rs`'s `Format::V2Module`
    // binding for `a`.
    let multi_src = [
        Source {
            label: src_v1[0].label.clone(),
            text: src_v1[0].text.clone(),
            module: src_v1[0].module.clone(),
        },
        Source {
            label: "unlowerable.rs".into(),
            text: "#[cfg_attr(anneal, anneal::spec(ensures(|r| out_of_file_helper(r))))]\n\
                   pub fn b() -> u8 { 0 }\n"
                .into(),
            module: vec!["unlowerable".into()],
        },
    ];
    let multi_specs = spec_inputs(&multi_src).unwrap();
    assert_eq!(multi_specs.len(), 2);
    let mut r03_with_b = receipt_json(&["a"]);
    r03_with_b["specification_manifest_sha256"] = json!(spec_sha_03);
    let multi_ledger = build(
        &[
            input("r03.json", Input::Receipt(parse(&r03_with_b))),
            multi_specs[0].clone(),
            multi_specs[1].clone(),
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(multi_ledger.items["rust-path-v1::a"].tier, Tier::ProvenConditional);
    assert_eq!(multi_ledger.items["rust-path-v1::unlowerable::b"].tier, Tier::Deferred);

    // `canonical_request_sha256` handles arbitrary string payloads without any
    // in-band sentinel collision.
    let mut req_with_nul = req_json("Spec.specs", "Spec", "Spec.lean");
    req_with_nul["compilation"]["env"] = json!({"K": "\0RAW_JSON\0{\"injected\":1}"});
    let parsed_nul = Request::from_json(&req_with_nul).unwrap();
    assert!(parsed_nul.request_sha256.is_some());
}

#[test]
fn request_spec_closure_participates_in_canonical_request_sha256() {
    let base_req = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": ".",
            "crate_root": "lib.rs",
            "crate_name": "demo",
            "source_files": ["lib.rs"],
        },
        "scope": {"kind": "selected_unit", "roots": ["a"]},
        "proof": {
            "source_root": ".",
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"},
            ],
        },
    });
    let sha_none = Request::from_json(&base_req).unwrap().request_sha256.unwrap();

    let mut null_req = base_req.clone();
    null_req["proof"]["spec_closure"] = Value::Null;
    assert_eq!(
        Request::from_json(&null_req).unwrap().request_sha256.as_deref(),
        Some(sha_none.as_str())
    );

    let mut sc_req = base_req.clone();
    sc_req["proof"]["spec_closure"] = json!("spec-surface.golden.json");
    let sha_sc = Request::from_json(&sc_req).unwrap().request_sha256.unwrap();
    assert_ne!(sha_sc, sha_none);

    let mut bad_req = base_req;
    bad_req["proof"]["spec_closure"] = json!(42);
    assert!(Request::from_json(&bad_req).unwrap_err().contains("/proof/spec_closure"));
}
