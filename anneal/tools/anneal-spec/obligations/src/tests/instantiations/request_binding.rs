// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Binding instantiated items to the requests that list them.

use super::*;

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
