// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Instantiated items and their binding to requests.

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

/// Generic arguments that contain `::` do not hide the callable's name.
#[test]
fn instance_paths_with_qualified_generic_arguments_match() {
    let census = "m::<impl Foo for T>::bar";
    for (selected, arg) in [
        ("m::<impl Foo for T>::bar::<core::cmp::Ordering>", "core::cmp::Ordering"),
        ("m::<impl Foo for T>::bar::<core::option::Option<u32>>", "core::option::Option<u32>"),
        ("m::<impl Foo for core::cmp::Ordering>::bar", "core::cmp::Ordering"),
    ] {
        let insts = [(census.to_owned(), vec![arg.to_owned()])];
        assert!(matches_instantiation(census, selected, &insts), "{selected}");
        // An entry for another callable does not produce it.
        let other = [("m::<impl Foo for T>::baz".to_owned(), vec![arg.to_owned()])];
        assert!(!matches_instantiation(census, selected, &other), "{selected}");
    }
    let insts = [(census.to_owned(), vec!["u8".to_owned()])];
    assert!(!matches_instantiation(census, "m::<impl Foo for T>", &insts));
    assert!(!matches_instantiation(census, "m::<impl Foo for T>::bar::<u8", &insts));
    // Non-empty generic arguments never match an uninstantiated selected path
    // (`selected_path == census_path`) on the same `def_id`.
    assert!(!matches_instantiation("g", "g", &[("g".into(), vec!["u8".into()])]));
    assert!(!matches_instantiation(census, census, &insts));
    // Cross-trait and cross-module `impl` paths sharing a method leaf never
    // match one another or an unrelated free function.
    assert!(!matches_instantiation(
        "mod_b::<impl TraitB for u8>::bar",
        "mod_b::<impl TraitB for u8>::bar",
        &[("other_mod::bar".into(), vec!["u8".into()])],
    ));
    assert!(!matches_instantiation(
        "mod_b::<impl TraitB for u8>::bar",
        "mod_b::<impl TraitB for u8>::bar::<u8>",
        &[("mod_a::<impl TraitA for T>::bar".into(), vec!["u8".into()])],
    ));
    assert!(!matches_instantiation(
        "m::<impl TraitA for T>::bar",
        "m::<impl TraitB for u8>::bar",
        &[("m::<impl TraitA for T>::bar".into(), vec!["u8".into()])],
    ));
    assert!(!matches_instantiation(
        "TraitB::<impl Foo>::bar",
        "TraitB::<impl Foo>::bar",
        &[("TraitB::bar".into(), vec!["Foo".into()])],
    ));
    assert!(!matches_instantiation(
        "mod_b::<impl mod_c::TraitA for u8>::bar",
        "mod_b::<impl mod_c::TraitA for u8>::bar",
        &[("mod_a::TraitA::bar".into(), vec!["u8".into()])],
    ));
    // Const `char` angle brackets, function-pointer arrows (both inside nested
    // `<...>` and at depth 0 of `<fn() -> ... as Trait>`), and re-exported
    // traits (`core::ops::Deref` -> `core::ops::deref::Deref`,
    // `core::iter::Iterator` -> `core::iter::traits::iterator::Iterator`) keep
    // segment parsing and matching aligned with `rustc`.
    assert!(matches_instantiation("ch", "ch::<'<'>", &[("ch".into(), vec!["'<'".into()])]));
    assert!(matches_instantiation("ch", "ch::<'>'>", &[("ch".into(), vec!["'>'".into()])]));
    assert!(!matches_instantiation("ch", "ch::<'<'>", &[("ch".into(), vec!["'>'".into()])]));
    assert!(matches_instantiation(
        "m::<impl KnownLayout for fn() -> T>::f",
        "m::<impl KnownLayout for fn() -> u8>::f",
        &[("m::<impl KnownLayout for fn() -> T>::f".into(), vec!["u8".into()])],
    ));
    for (cen_fn, sel_fn, impl_arg, self_arg) in [
        ("<fn() -> T as Trait>::f", "<fn() -> () as Trait>::f", "()", "fn() -> ()"),
        (
            "<for<'a> fn(&'a T) -> &'a T as Trait>::f",
            "<for<'a> fn(&'a u8) -> &'a u8 as Trait>::f",
            "u8",
            "for<'a> fn(&'a u8) -> &'a u8",
        ),
        ("m::<fn() -> T as Trait>::f", "m::<fn() -> u8 as Trait>::f", "u8", "fn() -> u8"),
    ] {
        assert!(
            matches_instantiation(cen_fn, sel_fn, &[(cen_fn.into(), vec![impl_arg.into()])]),
            "{cen_fn}"
        );
        assert!(
            matches_instantiation(cen_fn, sel_fn, &[("Trait::f".into(), vec![self_arg.into()])]),
            "{cen_fn}"
        );
        assert!(
            !matches_instantiation(cen_fn, sel_fn, &[("Trait::f".into(), vec![impl_arg.into()])]),
            "{cen_fn}"
        );
    }
    for (cen_tr, sel_tr) in [
        (
            "m::<impl core::ops::Deref for Wrap<T>>::deref",
            "m::<impl core::ops::deref::Deref for Wrap<u8>>::deref",
        ),
        (
            "m::<impl core::ops::Index<usize> for Wrap<T>>::index",
            "m::<impl core::ops::index::Index<usize> for Wrap<u8>>::index",
        ),
        (
            "m::<impl core::iter::Iterator for Wrap<T>>::next",
            "m::<impl core::iter::traits::iterator::Iterator for Wrap<u8>>::next",
        ),
        ("<Wrap<T> as std::ops::Deref>::deref", "<Wrap<u8> as core::ops::deref::Deref>::deref"),
        (
            "m::<impl dep::api::MyTrait for Wrap<T>>::run",
            "m::<impl dep::imp::MyTrait for Wrap<u8>>::run",
        ),
    ] {
        assert!(
            matches_instantiation(cen_tr, sel_tr, &[(cen_tr.into(), vec!["u8".into()])]),
            "{cen_tr} vs {sel_tr}"
        );
    }
    // Default trait methods (`mod_a::Trait::m` -> `<u8 as mod_a::Trait>::m`).
    assert!(matches_instantiation(
        "mod_a::Trait::m",
        "<u8 as mod_a::Trait>::m",
        &[("mod_a::Trait::m".into(), vec!["u8".into()])],
    ));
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

/// A request that lists an instantiation entry states a specification for the
/// instances it produces, so they are bound to its `request_sha256` just as
/// roots are, and losing the receipt for one of two requests that list the
/// same instance is a regression.
#[test]
fn instances_are_bound_to_the_requests_that_list_them() {
    let receipt = |sha: &str| {
        let mut r = instantiated_receipt_json();
        r["request_sha256"] = json!(sha);
        parse(&r)
    };
    let request = |sha: &str, args: &[&str]| Request {
        crate_name: None,
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(sha.into()),
        roots: vec!["a".into()],
        instantiated: args.iter().map(|a| ("g".to_owned(), vec![(*a).to_owned()])).collect(),
    };
    let r1 = receipt(SHA_1);
    assert_eq!(
        r1.instances["g::<u8>"].iter().cloned().collect::<Vec<_>>(),
        [("g".to_owned(), vec!["u8".to_owned()])]
    );
    let tier = |inputs: &[LabeledInput], id: &str| {
        build(inputs, None, false).unwrap().items[&format!("rust-path-v1::{id}")].tier
    };
    let q1 = input("q1.json", Input::Request(request(SHA_1, &["u8", "u16"])));
    let q2 = input("q2.json", Input::Request(request(SHA_2, &["u8", "u16"])));
    let rec1 = input("r1.json", Input::Receipt(r1.clone()));
    let rec2 = input("r2.json", Input::Receipt(receipt(SHA_2)));

    let both = [rec1.clone(), q1.clone()];
    assert_eq!(tier(&both, "g::<u8>"), Tier::ProvenConditional);
    assert_eq!(tier(&both, "g"), Tier::Deferred);
    let ledger = build(&both, None, false).unwrap();
    assert!(ledger.items["rust-path-v1::g::<u8>"].contracts.contains("request:q1.json"));

    // A receipt produced from another request does not discharge `q1`.
    assert_eq!(tier(&[rec2.clone(), q1.clone()], "g::<u8>"), Tier::Deferred);

    // Two requests listing the same instance each need their own receipt.
    let full = build(&[rec1.clone(), rec2.clone(), q1.clone(), q2.clone()], None, false).unwrap();
    assert_eq!(full.items["rust-path-v1::g::<u8>"].tier, Tier::ProvenConditional);
    let lost = build(&[rec2.clone(), q1.clone(), q2.clone()], None, false).unwrap();
    assert_eq!(lost.items["rust-path-v1::g::<u8>"].tier, Tier::Deferred);
    let baseline = Baseline::from_json(&full.to_json()).unwrap();
    assert!(ratchet(&baseline, &lost)
        .unwrap()
        .contains(&"regressed: rust-path-v1::g::<u8>: proven_conditional -> deferred".to_owned()));

    // A request listing other instances states nothing about these.
    let q3 = input("q3.json", Input::Request(request(SHA_2, &["u32"])));
    assert_eq!(tier(&[rec1, q3], "g::<u8>"), Tier::ProvenConditional);

    // A second request naming the same generic instance with whitespace or
    // literal formatting differences (`Cell< u8 >` vs `Cell<u8>`,
    // `[ u8 ; 0x04 ]` vs `[u8; 4usize]`) or via `Trait::m` dispatch still
    // binds its contract and keeps the instance `deferred` until its own
    // receipt is supplied.
    let make_cell_rec = |sha: &str| {
        let mut r = receipt_json(&["a"]);
        r["request_sha256"] = json!(sha);
        r["census"].as_array_mut().unwrap().extend([
            json!({
                "def_id": 7, "path": "g", "kind": "Fn", "has_body": true,
                "selected": false, "required": true,
            }),
            json!({
                "def_id": 8, "path": "arr", "kind": "Fn", "has_body": true,
                "selected": false, "required": true,
            }),
        ]);
        r["scope"]["instantiations"] = json!([
            {"path": "g", "args": ["core::cell::Cell<u8>"]},
            {"path": "arr", "args": ["[u8; 4usize]"]},
        ]);
        r["selected"].as_array_mut().unwrap().extend([
            json!({"def_id": 7, "path": "g::<core::cell::Cell<u8>>"}),
            json!({"def_id": 8, "path": "arr::<[u8; 4]>"}),
        ]);
        parse(&r)
    };
    let q_cell_a = Request {
        crate_name: None,
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(SHA_1.into()),
        roots: vec!["a".into()],
        instantiated: vec![
            ("g".into(), vec!["core::cell::Cell<u8>".into()]),
            ("arr".into(), vec!["[u8; 4usize]".into()]),
        ],
    };
    let q_cell_b = Request {
        crate_name: None,
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(SHA_2.into()),
        roots: vec!["a".into()],
        instantiated: vec![
            ("g".into(), vec!["core::cell::Cell< u8 >".into()]),
            ("arr".into(), vec!["[ u8 ; 0x04 ]".into()]),
        ],
    };
    let only_a = build(
        &[
            input("r1.json", Input::Receipt(make_cell_rec(SHA_1))),
            input("qa.json", Input::Request(q_cell_a.clone())),
            input("qb.json", Input::Request(q_cell_b.clone())),
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(only_a.items["rust-path-v1::g::<core::cell::Cell<u8>>"].tier, Tier::Deferred);
    assert_eq!(only_a.items["rust-path-v1::arr::<[u8; 4]>"].tier, Tier::Deferred);
    let both_ab = build(
        &[
            input("r1.json", Input::Receipt(make_cell_rec(SHA_1))),
            input("r2.json", Input::Receipt(make_cell_rec(SHA_2))),
            input("qa.json", Input::Request(q_cell_a)),
            input("qb.json", Input::Request(q_cell_b)),
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(
        both_ab.items["rust-path-v1::g::<core::cell::Cell<u8>>"].tier,
        Tier::ProvenConditional
    );
    assert_eq!(both_ab.items["rust-path-v1::arr::<[u8; 4]>"].tier, Tier::ProvenConditional);

    // A concrete `impl` method selected via a zero-argument instantiation (or
    // deduplicated `scope.roots` entry) in one receipt still binds a second
    // request that names it via `Trait::m` dispatch (`StaticOnly::v`).
    let impl_u8 = "<&'static u8 as StaticOnly>::v";
    let impl_u16 = "<&'static u16 as StaticOnly>::v";
    let mut dedup_rec = receipt_json(&["a"]);
    dedup_rec["request_sha256"] = json!(SHA_1);
    dedup_rec["census"].as_array_mut().unwrap().extend([
        json!({
            "def_id": 8, "path": impl_u8, "kind": "AssocFn", "has_body": true,
            "selected": true, "required": true,
        }),
        json!({
            "def_id": 9, "path": impl_u16, "kind": "AssocFn", "has_body": true,
            "selected": false, "required": true,
        }),
    ]);
    dedup_rec["scope"] = json!({
        "kind": "selected_unit",
        "roots": ["a", impl_u8],
        "instantiations": [
            {"path": "StaticOnly::v", "args": ["&'static u8"]},
            {"path": impl_u16, "args": []},
        ],
    });
    dedup_rec["selected"]
        .as_array_mut()
        .unwrap()
        .extend([json!({"def_id": 8, "path": impl_u8}), json!({"def_id": 9, "path": impl_u16})]);
    let parsed_dedup = parse(&dedup_rec);
    let q_zero = Request {
        crate_name: None,
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(SHA_1.into()),
        roots: vec!["a".into(), impl_u8.into(), impl_u16.into()],
        instantiated: vec![],
    };
    let q_dispatch_u16 = Request {
        crate_name: None,
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(SHA_2.into()),
        roots: vec!["a".into()],
        instantiated: vec![("StaticOnly::v".into(), vec!["&'static u16".into()])],
    };
    let mixed = build(
        &[
            input("r1.json", Input::Receipt(parsed_dedup)),
            input("qa.json", Input::Request(q_zero)),
            input("qb.json", Input::Request(q_dispatch_u16)),
        ],
        None,
        false,
    )
    .unwrap();
    // `impl_u16` has `qb`'s undischarged trait-dispatch contract so it stays
    // `Deferred`, while `impl_u8` is untouched by `qb`'s `&'static u16` arg.
    assert_eq!(mixed.items[&format!("rust-path-v1::{impl_u16}")].tier, Tier::Deferred);
    assert_eq!(mixed.items[&format!("rust-path-v1::{impl_u8}")].tier, Tier::ProvenConditional);
}
