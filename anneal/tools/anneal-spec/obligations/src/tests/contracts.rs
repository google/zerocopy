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
fn checked_arg_isolates_concrete_adt_and_compound_instantiations() {
    // A receipt declaring `must_use` at `core::cmp::Ordering` must reject a
    // `selected` entry for `must_use::<u8>` or another ADT.
    for bad_sel in [
        "util::macro_util::must_use::<u8>",
        "util::macro_util::must_use::<core::option::Option<u8>>",
    ] {
        let mut bad = receipt_json(&["a"]);
        bad["census"].as_array_mut().unwrap().push(json!({
            "def_id": 7,
            "path": "util::macro_util::must_use",
            "kind": "Fn",
            "has_body": true,
            "selected": false,
            "required": true,
        }));
        bad["scope"]["instantiations"] = json!([{
            "path": "util::macro_util::must_use",
            "args": ["core::cmp::Ordering"],
        }]);
        bad["selected"].as_array_mut().unwrap().push(json!({"def_id": 7, "path": bad_sel}));
        let err = Receipt::from_json(&bad).unwrap_err();
        assert!(err.contains("neither a selected census function nor an instantiation"), "{err}");
    }

    // Disjoint ADT, reference, slice, array, tuple, unit, and literal arguments
    // never cross-match one another.
    let f = "util::macro_util::must_use";
    for (sel, non_matching_arg) in [
        ("util::macro_util::must_use::<u8>", "core::cmp::Ordering"),
        ("util::macro_util::must_use::<&u8>", "u8"),
        ("util::macro_util::must_use::<&mut u8>", "&u8"),
        ("util::macro_util::must_use::<&[u8; 4]>", "&mut [u8; 4]"),
        ("util::macro_util::must_use::<&mut [u8; 4]>", "&[u8; 4]"),
        ("util::macro_util::must_use::<&mut [u8; 4]>", "&[u8]"),
        ("util::macro_util::must_use::<&[u8; 4]>", "[u8; 4]"),
        ("util::macro_util::must_use::<(char, ())>", "()"),
        ("util::macro_util::must_use::<(u8, u32)>", "u8"),
        ("util::macro_util::must_use::<core::option::Option<u32>>", "core::option::Option<bool>"),
        ("util::macro_util::must_use::<core::option::Option<&u8>>", "&u8"),
        (
            "util::macro_util::must_use::<core::ops::range::RangeFrom<usize>>",
            "core::ops::Range<usize>",
        ),
    ] {
        assert!(
            !matches_instantiation(f, sel, &[(f.into(), vec![non_matching_arg.into()])]),
            "{sel} should not match {non_matching_arg}"
        );
    }

    // Multi-parameter impl headers reject duplicate-slot and wrong-const args.
    let tup_impl = "impls::tuples::_::<impl FromBytes for (A, B)>::only_derive";
    assert!(matches_instantiation(
        tup_impl,
        "impls::tuples::_::<impl FromBytes for (u8, u32)>::only_derive",
        &[(tup_impl.into(), vec!["u8".into(), "u32".into()])],
    ));
    assert!(!matches_instantiation(
        tup_impl,
        "impls::tuples::_::<impl FromBytes for (u8, u32)>::only_derive",
        &[(tup_impl.into(), vec!["u8".into(), "u8".into()])],
    ));
    let arr_impl = "_::<impl KnownLayout for [T; N]>::pointer_to_metadata";
    assert!(!matches_instantiation(
        arr_impl,
        "_::<impl KnownLayout for [u8; 4]>::pointer_to_metadata",
        &[(arr_impl.into(), vec!["u8".into(), "0usize".into()])],
    ));

    // Re-exported stdlib ADTs, `NonZero*` stdlib aliases, `crate::` prefixes,
    // elided default type parameters (`WithDefault<u32, u8>` ->
    // `WithDefault<u32>`), and `0x..i8` integer suffixes match cleanly.
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<core::ops::range::Range<usize>>",
        &[(f.into(), vec!["core::ops::Range<usize>".into()])],
    ));
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<core::num::nonzero::NonZero<u8>>",
        &[(f.into(), vec!["core::num::NonZeroU8".into()])],
    ));
    assert!(!matches_instantiation(
        f,
        "util::macro_util::must_use::<core::num::nonzero::NonZero<u16>>",
        &[(f.into(), vec!["core::num::NonZeroU8".into()])],
    ));
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<WithDefault<u32>>",
        &[(f.into(), vec!["WithDefault<u32, u8>".into()])],
    ));
    assert!(!matches_instantiation(
        f,
        "util::macro_util::must_use::<WithDefault<u32>>",
        &[(f.into(), vec!["WithDefault<u16, u8>".into()])],
    ));
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<wrappers::Unalign<u32>>",
        &[(f.into(), vec!["crate::wrappers::Unalign<u32>".into()])],
    ));
    assert_eq!(binding::normalize_uint_word("0x10i8"), "16");
    assert!(matches_instantiation("c", "c::<16>", &[("c".into(), vec!["0x10i8".into()])]));
    assert!(matches_instantiation("c", "c::<-16>", &[("c".into(), vec!["-0x10i8".into()])]));
    assert!(!matches_instantiation("c", "c::<17>", &[("c".into(), vec!["0x10i8".into()])]));

    // A local `type` alias recorded with `kind: "TyAlias"` in `census` matches
    // its normalized target in `selected` and binds overlapping alias requests.
    let mut alias_rec = receipt_json(&["a"]);
    alias_rec["request_sha256"] = json!(SHA_1);
    alias_rec["census"].as_array_mut().unwrap().extend([
        json!({
            "def_id": 7, "path": "take_def", "kind": "Fn", "has_body": true,
            "selected": false, "required": true,
        }),
        json!({
            "def_id": 8, "path": "LocalAlias", "kind": "TyAlias", "has_body": false,
            "selected": false, "required": false,
        }),
    ]);
    alias_rec["scope"]["instantiations"] = json!([{"path": "take_def", "args": ["LocalAlias"]}]);
    alias_rec["selected"]
        .as_array_mut()
        .unwrap()
        .push(json!({"def_id": 7, "path": "take_def::<u16>"}));
    let parsed_alias = parse(&alias_rec);
    assert!(parsed_alias.selected.contains("take_def::<u16>"));
    let q_alias = Request {
        crate_name: Some("demo".into()),
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(SHA_2.into()),
        roots: vec!["a".into()],
        instantiated: vec![("take_def".into(), vec!["LocalAlias".into()])],
    };
    let alias_ledger = build(
        &[input("r.json", Input::Receipt(parsed_alias)), input("q.json", Input::Request(q_alias))],
        None,
        false,
    )
    .unwrap();
    assert_eq!(alias_ledger.items["rust-path-v1::take_def::<u16>"].tier, Tier::Deferred);
}

#[test]
fn generic_trait_impl_type_param_name_collision_never_proves_generic_item() {
    let census_impl = "<W<T> as Tr>::m";
    let selected_inst = "<W<x::T> as Tr>::m";

    for inst_entry in [
        json!({"path": "Tr::m", "args": ["W<x::T>"]}),
        json!({"path": census_impl, "args": ["x::T"]}),
    ] {
        let mut r = receipt_json(&["a"]);
        r["request_sha256"] = json!(SHA_1);
        r["census"].as_array_mut().unwrap().push(json!({
            "def_id": 8,
            "path": census_impl,
            "kind": "AssocFn",
            "has_body": true,
            "selected": false,
            "required": true,
        }));
        r["scope"]["instantiations"] = json!([inst_entry.clone()]);
        r["selected"].as_array_mut().unwrap().push(json!({"def_id": 8, "path": selected_inst}));
        let parsed = parse(&r);
        assert!(parsed.selected.contains(selected_inst));
        assert!(!parsed.selected.contains(census_impl));

        let q = Request::from_json(&json!({
            "schema_version": 1,
            "compilation": {"crate_name": "demo"},
            "scope": {
                "kind": "selected_unit",
                "roots": ["a"],
                "instantiations": [inst_entry],
            },
        }))
        .unwrap();
        let q_ok = Request { request_sha256: Some(SHA_1.into()), ..q.clone() };
        let ledger = build(
            &[
                input("r.json", Input::Receipt(parsed.clone())),
                input("q.json", Input::Request(q_ok)),
            ],
            None,
            false,
        )
        .unwrap();
        assert_eq!(
            ledger.items[&format!("rust-path-v1::{selected_inst}")].tier,
            Tier::ProvenConditional
        );
        // The generic census item `<W<T> as Tr>::m` is never marked proven by a
        // single concrete instance.
        assert!(!ledger.items[&format!("rust-path-v1::{census_impl}")].tier.is_proven());

        let q_other = Request { request_sha256: Some(SHA_2.into()), ..q };
        let other_ledger = build(
            &[input("r.json", Input::Receipt(parsed)), input("q.json", Input::Request(q_other))],
            None,
            false,
        )
        .unwrap();
        assert_eq!(
            other_ledger.items[&format!("rust-path-v1::{selected_inst}")].tier,
            Tier::Deferred
        );
    }

    // When a crate-root `struct T` collides verbatim with a generic impl's
    // `TyParam` `T` recorded in `census`, `Receipt::from_json` rejects the
    // ambiguous `selected` path rather than marking the generic item proven.
    let mut root_collision = receipt_json(&["a"]);
    root_collision["census"].as_array_mut().unwrap().extend([
        json!({
            "def_id": 8,
            "path": "<W<T> as Tr>::T",
            "kind": "TyParam",
            "has_body": false,
            "selected": false,
            "required": false,
        }),
        json!({
            "def_id": 9,
            "path": census_impl,
            "kind": "AssocFn",
            "has_body": true,
            "selected": false,
            "required": true,
        }),
    ]);
    root_collision["scope"]["instantiations"] = json!([{"path": "Tr::m", "args": ["W<T>"]}]);
    root_collision["selected"]
        .as_array_mut()
        .unwrap()
        .push(json!({"def_id": 9, "path": census_impl}));
    let err = Receipt::from_json(&root_collision).unwrap_err();
    assert!(err.contains("collides with generic census function"), "{err}");
}

#[test]
fn lifetime_only_instantiations_discharge_request_contracts() {
    for (census_p, selected_p, region_arg) in [
        ("life_early", "life_early::<'_>", "'static"),
        ("life_early", "life_early", "'static"),
        (
            "<&'a [u8] as IntoByteSlice<'a>>::into_byte_slice",
            "<&[u8] as IntoByteSlice<'_>>::into_byte_slice",
            "'_",
        ),
    ] {
        let make_rec = |sha: &str| {
            let mut r = receipt_json(&["a"]);
            r["request_sha256"] = json!(sha);
            r["census"].as_array_mut().unwrap().push(json!({
                "def_id": 8,
                "path": census_p,
                "kind": if census_p.contains('<') { "AssocFn" } else { "Fn" },
                "has_body": true,
                "selected": false,
                "required": true,
            }));
            r["scope"]["instantiations"] = json!([{"path": census_p, "args": [region_arg]}]);
            r["selected"].as_array_mut().unwrap().push(json!({"def_id": 8, "path": selected_p}));
            parse(&r)
        };
        let parsed_rec = make_rec(SHA_1);
        assert!(parsed_rec.selected.contains(census_p), "{census_p}");
        assert!(parsed_rec.instances.is_empty(), "{census_p}");

        let parsed_q = Request::from_json(&json!({
            "schema_version": 1,
            "compilation": {"crate_name": "demo"},
            "scope": {
                "kind": "selected_unit",
                "roots": ["a"],
                "instantiations": [{"path": census_p, "args": [region_arg]}],
            },
        }))
        .unwrap();
        assert_eq!(parsed_q.roots, ["a", census_p]);
        assert!(parsed_q.instantiated.is_empty());

        // Exercise both `Request::from_json` and direct struct construction.
        let direct_q = Request {
            crate_name: Some("demo".into()),
            scope_kind: ScopeKind::SelectedUnit,
            request_sha256: Some(SHA_1.into()),
            roots: vec!["a".into()],
            instantiated: vec![(census_p.into(), vec![region_arg.into()])],
        };
        let id = format!("rust-path-v1::{census_p}");
        for q_ok in [Request { request_sha256: Some(SHA_1.into()), ..parsed_q }, direct_q] {
            let ok = build(
                &[
                    input("r.json", Input::Receipt(parsed_rec.clone())),
                    input("q.json", Input::Request(q_ok.clone())),
                ],
                None,
                false,
            )
            .unwrap();
            assert_eq!(ok.items[&id].tier, Tier::ProvenConditional, "{census_p}");
            assert!(ok.items[&id].contracts.contains("request:q.json"));

            let wrong = build(
                &[
                    input("r.json", Input::Receipt(make_rec(SHA_2))),
                    input("q.json", Input::Request(q_ok)),
                ],
                None,
                false,
            )
            .unwrap();
            assert_eq!(wrong.items[&id].tier, Tier::Deferred, "{census_p}");
        }
    }

    // A region-only instantiation cannot accept a type-substituted `selected`
    // entry.
    let mut bad = receipt_json(&["a"]);
    bad["census"].as_array_mut().unwrap().push(json!({
        "def_id": 8,
        "path": "_::<impl KnownLayout for Wrapper<T>>::f",
        "kind": "AssocFn",
        "has_body": true,
        "selected": false,
        "required": true,
    }));
    bad["scope"]["instantiations"] =
        json!([{"path": "_::<impl KnownLayout for Wrapper<T>>::f", "args": ["'static"]}]);
    bad["selected"]
        .as_array_mut()
        .unwrap()
        .push(json!({"def_id": 8, "path": "_::<impl KnownLayout for Wrapper<u8>>::f"}));
    let err = Receipt::from_json(&bad).unwrap_err();
    assert!(err.contains("neither a selected census function nor an instantiation"), "{err}");
}
