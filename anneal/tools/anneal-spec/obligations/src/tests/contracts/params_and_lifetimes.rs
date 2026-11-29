// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::super::*;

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
