// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Instantiated items and their binding to requests.

mod path_matching;
mod request_binding;

use super::*;

/// A zero-argument `scope.instantiations` entry names a non-generic function,
/// which capture selects under its census path, `<impl ...>` and all. The
/// request covers it as it covers a root, bound to its `request_sha256`.
#[test]
fn zero_argument_instantiations_are_concrete_contracts() {
    let path = "m::_::<impl K for X<u8>>::f";
    let q = Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {},
        "scope": {
            "kind": "selected_unit",
            "roots": ["a"],
            "instantiations": [
                {"path": path, "args": []},
                {"path": "a", "args": []},
                {"path": "g", "args": ["u8"]},
            ],
        },
    }))
    .unwrap();
    assert_eq!(q.roots, ["a", path]);
    assert_eq!(q.instantiated, [("g".to_owned(), vec!["u8".to_owned()])]);

    let receipt = |sha: &str| {
        let mut r = receipt_json(&["a"]);
        r["request_sha256"] = json!(sha);
        r["census"].as_array_mut().unwrap().push(json!({
            "def_id": 8, "path": path, "kind": "AssocFn", "has_body": true,
            "selected": false, "required": true,
        }));
        r["scope"]["instantiations"] = json!([{"path": path, "args": []}]);
        r["selected"].as_array_mut().unwrap().push(json!({"def_id": 8, "path": path}));
        parse(&r)
    };
    let r = receipt(SHA_1);
    assert!(r.selected.contains(path));
    assert!(r.instances.is_empty());

    let id = format!("rust-path-v1::{path}");
    let q = Request { request_sha256: Some(SHA_1.into()), ..q };
    let ledger = |r: Receipt| {
        build(
            &[input("r.json", Input::Receipt(r)), input("q.json", Input::Request(q.clone()))],
            None,
            false,
        )
        .unwrap()
    };
    let ok = ledger(receipt(SHA_1));
    assert_eq!(ok.items[&id].tier, Tier::ProvenConditional);
    assert_eq!(ok.items["rust-path-v1::a"].tier, Tier::ProvenConditional);
    assert!(ok.items[&id].contracts.contains("request:q.json"));
    // The generic function `g` stays deferred: the request covers only its
    // `u8` instance, which this receipt does not select.
    assert_eq!(ok.items["rust-path-v1::g"].tier, Tier::Deferred);
    // A receipt for another request does not discharge this one.
    let other = ledger(receipt(SHA_2));
    assert_eq!(other.items[&id].tier, Tier::Deferred);

    // The census path must match `ip` and share the monomorphic skeleton of
    // `selected[].path`.
    let mut r = receipt_json(&["a"]);
    r["census"].as_array_mut().unwrap().push(json!({
        "def_id": 8, "path": path, "kind": "AssocFn", "has_body": true,
        "selected": false, "required": true,
    }));
    r["scope"]["instantiations"] = json!([{"path": "m::_::<impl K for X<u16>>::f", "args": []}]);
    r["selected"].as_array_mut().unwrap().push(json!({"def_id": 8, "path": path}));
    let err = Receipt::from_json(&r).unwrap_err();
    assert!(err.contains("neither a selected census function nor an instantiation"), "{err}");

    // Real `rustc-capture` zero-argument instantiations expand re-exported type
    // and trait modules under `with_no_visible_paths!` (e.g., `NonZero<u8>` ->
    // `nonzero::NonZero<u8>`, `Deref` -> `deref::Deref`) and erase regions.
    // They must be accepted and normalized back to `census_path` so the census
    // item and request contract are not split from the proof.
    for (census_nz, selected_nz) in [
        (
            "_::<impl KnownLayout for core::num::NonZero<u8>>::only_derive",
            "_::<impl KnownLayout for core::num::nonzero::NonZero<u8>>::only_derive",
        ),
        (
            "<&'a [u8] as byte_slice::IntoByteSlice<'a>>::into_byte_slice",
            "<&[u8] as IntoByteSlice>::into_byte_slice",
        ),
        (
            "<core::num::NonZero<u8> as core::ops::Deref>::deref",
            "<core::num::nonzero::NonZero<u8> as core::ops::deref::Deref>::deref",
        ),
    ] {
        let mut r = receipt_json(&["a"]);
        r["request_sha256"] = json!(SHA_1);
        r["census"].as_array_mut().unwrap().push(json!({
            "def_id": 8, "path": census_nz, "kind": "AssocFn", "has_body": true,
            "selected": false, "required": true,
        }));
        r["scope"]["instantiations"] = json!([{"path": census_nz, "args": []}]);
        r["selected"].as_array_mut().unwrap().push(json!({"def_id": 8, "path": selected_nz}));
        let parsed_r = parse(&r);
        assert!(parsed_r.selected.contains(census_nz), "{census_nz}");
        assert!(!parsed_r.selected.contains(selected_nz), "{selected_nz}");

        let q_nz = Request {
            crate_name: None,
            scope_kind: ScopeKind::SelectedUnit,
            request_sha256: Some(SHA_1.into()),
            roots: vec!["a".into(), census_nz.into()],
            instantiated: vec![],
        };
        let built = build(
            &[input("r.json", Input::Receipt(parsed_r)), input("q.json", Input::Request(q_nz))],
            None,
            false,
        )
        .unwrap();
        let nz_id = format!("rust-path-v1::{census_nz}");
        assert_eq!(built.items[&nz_id].tier, Tier::ProvenConditional, "{census_nz}");
        assert!(!built.items.contains_key(&format!("rust-path-v1::{selected_nz}")));
    }

    // Conversely, a malformed receipt claiming `args: []` on a generic `impl`
    // (`Wrapper<T>` -> `Wrapper<u8>`) must still be rejected.
    let mut bad_gen = receipt_json(&["a"]);
    bad_gen["census"].as_array_mut().unwrap().push(json!({
        "def_id": 8,
        "path": "_::<impl KnownLayout for Wrapper<T>>::f",
        "kind": "AssocFn",
        "has_body": true,
        "selected": false,
        "required": true,
    }));
    bad_gen["scope"]["instantiations"] =
        json!([{"path": "_::<impl KnownLayout for Wrapper<T>>::f", "args": []}]);
    bad_gen["selected"]
        .as_array_mut()
        .unwrap()
        .push(json!({"def_id": 8, "path": "_::<impl KnownLayout for Wrapper<u8>>::f"}));
    let err = Receipt::from_json(&bad_gen).unwrap_err();
    assert!(err.contains("neither a selected census function nor an instantiation"), "{err}");
}

#[test]
fn non_empty_instantiation_rejects_uninstantiated_selected_entry_and_accepts_trait_dispatch() {
    // Malformed receipt: `g` (`selected: false`) cannot be accepted as proven
    // under its bare census path when `scope.instantiations` has non-empty
    // generic arguments.
    let mut bad = receipt_json(&["a"]);
    bad["census"].as_array_mut().unwrap().push(json!({
        "def_id": 7, "path": "g", "kind": "Fn", "has_body": true,
        "selected": false, "required": true,
    }));
    bad["scope"]["instantiations"] = json!([{"path": "g", "args": ["u8"]}]);
    bad["selected"].as_array_mut().unwrap().push(json!({"def_id": 7, "path": "g"}));
    let err = Receipt::from_json(&bad).unwrap_err();
    assert!(err.contains("neither a selected census function nor an instantiation"), "{err}");

    // Valid receipt: `StaticOnly::v` with `["&'static u8"]` dispatches through
    // `Instance::try_resolve` to concrete non-generic
    // `<&'static u8 as StaticOnly>::v`, whose `selected_path == census_path`.
    for impl_path in ["<&'static u8 as StaticOnly>::v", "_::<impl StaticOnly for &'static u8>::v"] {
        let make_rec = |sha: &str| {
            let mut r = receipt_json(&["a"]);
            r["request_sha256"] = json!(sha);
            r["census"].as_array_mut().unwrap().push(json!({
                "def_id": 8, "path": impl_path, "kind": "AssocFn", "has_body": true,
                "selected": false, "required": true,
            }));
            r["scope"]["instantiations"] =
                json!([{"path": "StaticOnly::v", "args": ["&'static u8"]}]);
            r["selected"].as_array_mut().unwrap().push(json!({"def_id": 8, "path": impl_path}));
            parse(&r)
        };
        let q = Request {
            crate_name: None,
            scope_kind: ScopeKind::SelectedUnit,
            request_sha256: Some(SHA_1.into()),
            roots: vec!["a".into()],
            instantiated: vec![("StaticOnly::v".into(), vec!["&'static u8".into()])],
        };
        let id = format!("rust-path-v1::{impl_path}");
        let ok = build(
            &[
                input("r.json", Input::Receipt(make_rec(SHA_1))),
                input("q.json", Input::Request(q.clone())),
            ],
            None,
            false,
        )
        .unwrap();
        assert_eq!(ok.items[&id].tier, Tier::ProvenConditional, "{impl_path}");
        assert!(ok.items[&id].contracts.contains("request:q.json"), "{impl_path}");
        let wrong_sha = build(
            &[input("r.json", Input::Receipt(make_rec(SHA_2))), input("q.json", Input::Request(q))],
            None,
            false,
        )
        .unwrap();
        assert_eq!(wrong_sha.items[&id].tier, Tier::Deferred, "{impl_path}");
    }
}
