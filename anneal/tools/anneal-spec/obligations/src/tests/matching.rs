// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Matching receipt paths to requested items: impls, nested functions,
//! function pointers, ADT suffixes, and crate-scoped requests.

use super::*;

mod adt_and_crate_scope;
mod fn_ptrs;

#[test]
fn blanket_impl_in_submodule_matches_qualified_as_on_module_local_type() {
    let cen = "m::<impl BlanketRoot for T>::bf";
    let sel = "<m::Foo as BlanketRoot>::bf";
    assert!(matches_instantiation(cen, sel, &[(cen.into(), vec!["m::Foo".into()])]));
    assert!(matches_instantiation(cen, sel, &[("BlanketRoot::bf".into(), vec!["m::Foo".into()])]));
    assert!(!matches_instantiation(cen, sel, &[(cen.into(), vec!["u8".into()])]));
    // A type from a sibling module (`mod_b::Foo`) or an anonymous `const _`
    // block (`_::<impl ...>`) cannot drop `m::` or `_::`.
    assert!(!matches_instantiation(
        cen,
        "<mod_b::Foo as BlanketRoot>::bf",
        &[(cen.into(), vec!["mod_b::Foo".into()])],
    ));
    assert!(!matches_instantiation(
        "_::<impl BlanketRoot for T>::bf",
        "<Foo as BlanketRoot>::bf",
        &[("_::<impl BlanketRoot for T>::bf".into(), vec!["Foo".into()])],
    ));
}

#[test]
fn high_arity_impl_matching_runs_in_polynomial_time() {
    // 13-parameter `Option<fn(A..L) -> M>` impl from `zerocopy/src/impls.rs`:
    // 12 identical `u8` arguments plus `()` vs a mismatching 13th `u16`
    // previously explored `12! = 479,001,600` permutations; Kuhn matching
    // decides it in O(k^3).
    let cen = "impls::_::<impl FromZeros for Option<\
        fn(A, B, C, D, E, F, G, H, I, J, K, L) -> M>>::only_derive";
    let sel = "impls::_::<impl FromZeros for core::option::Option<\
        fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8)>>::only_derive";

    let mut match_args: Vec<String> = vec!["u8".into(); 12];
    match_args.push("()".into());
    assert!(matches_instantiation(cen, sel, &[(cen.into(), match_args)]));

    let mut permuted_args = vec!["()".into()];
    permuted_args.extend(std::iter::repeat_n("u8".to_owned(), 12));
    assert!(matches_instantiation(cen, sel, &[(cen.into(), permuted_args)]));

    let start = std::time::Instant::now();
    let mut mismatch_last: Vec<String> = vec!["u8".into(); 12];
    mismatch_last.push("u16".into());
    assert!(!matches_instantiation(cen, sel, &[(cen.into(), mismatch_last)]));
    let all_u8: Vec<String> = vec!["u8".into(); 13];
    assert!(!matches_instantiation(cen, sel, &[(cen.into(), all_u8)]));
    assert!(
        start.elapsed() < std::time::Duration::from_secs(1),
        "high-arity mismatch took {:?}",
        start.elapsed()
    );

    // Augmenting-path coverage across mandatory and optional unit-ADT slots:
    // `UnitA` is unchanged (`optional`), `T` is `u8` (`mandatory`), and a
    // `TyAlias` request argument compatible with both must re-route off `T` so
    // a concrete `"UnitA"` request argument covers `UnitA` only when `T` is
    // also covered.
    let cen_opt = "m::<impl Tr<UnitA> for Wrap<T>>::f";
    let sel_opt = "m::<impl Tr<UnitA> for Wrap<u8>>::f";
    let aliases = BTreeSet::from(["AliasAny".to_owned()]);
    let ctx =
        MatchContext { crate_name: Some("demo"), ty_aliases: Some(&aliases), ..Default::default() };
    assert!(matches_instantiation_with_ctx(
        cen_opt,
        sel_opt,
        &[(cen_opt.into(), vec!["AliasAny".into(), "UnitA".into()])],
        &ctx,
    ));
    assert!(!matches_instantiation_with_ctx(
        cen_opt,
        sel_opt,
        &[(cen_opt.into(), vec!["UnitA".into()])],
        &ctx,
    ));
}

#[test]
fn nested_monomorphic_fn_inside_generic_fn_normalizes_without_collision() {
    let mut r = receipt_json(&["a"]);
    r["request_sha256"] = json!(SHA_1);
    r["census"].as_array_mut().unwrap().extend([
        json!({
            "def_id": 7, "path": "outer", "kind": "Fn", "has_body": true,
            "selected": false, "required": true,
        }),
        json!({
            "def_id": 8, "path": "outer::T", "kind": "TyParam", "has_body": false,
            "selected": false, "required": false,
        }),
        json!({
            "def_id": 9, "path": "outer::N", "kind": "ConstParam", "has_body": false,
            "selected": false, "required": false,
        }),
        json!({
            "def_id": 10, "path": "outer::inner", "kind": "Fn", "has_body": true,
            "selected": false, "required": true,
        }),
        json!({
            "def_id": 11, "path": "outer::life_inner", "kind": "Fn", "has_body": true,
            "selected": false, "required": true,
        }),
    ]);
    r["scope"]["instantiations"] = json!([
        {"path": "outer::inner", "args": []},
        {"path": "outer::life_inner", "args": ["'static"]},
    ]);
    r["selected"].as_array_mut().unwrap().extend([
        json!({"def_id": 10, "path": "outer::inner"}),
        json!({"def_id": 11, "path": "outer::life_inner::<'_>"}),
    ]);
    let parsed = parse(&r);
    assert!(parsed.selected.contains("outer::inner"));
    assert!(parsed.selected.contains("outer::life_inner"));
    assert!(parsed.instances.is_empty());

    let q = Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {"crate_name": "demo"},
        "scope": {
            "kind": "selected_unit",
            "roots": ["a"],
            "instantiations": [
                {"path": "outer::inner", "args": []},
                {"path": "outer::life_inner", "args": ["'static"]},
            ],
        },
    }))
    .unwrap();
    let q_ok = Request { request_sha256: Some(SHA_1.into()), ..q };
    let ledger = build(
        &[input("r.json", Input::Receipt(parsed)), input("q.json", Input::Request(q_ok))],
        None,
        false,
    )
    .unwrap();
    assert_eq!(ledger.items["rust-path-v1::outer::inner"].tier, Tier::ProvenConditional);
    assert_eq!(ledger.items["rust-path-v1::outer::life_inner"].tier, Tier::ProvenConditional);
    assert_eq!(ledger.items["rust-path-v1::outer"].tier, Tier::Uncontracted);

    // A nested function that declares its own `TyParam` (`outer::gen_inner::U`)
    // is genuinely generic and still rejects a verbatim path collision.
    let mut bad = r;
    bad["census"].as_array_mut().unwrap().extend([
        json!({
            "def_id": 12, "path": "outer::gen_inner", "kind": "Fn", "has_body": true,
            "selected": false, "required": true,
        }),
        json!({
            "def_id": 13, "path": "outer::gen_inner::U", "kind": "TyParam", "has_body": false,
            "selected": false, "required": false,
        }),
    ]);
    bad["scope"]["instantiations"] = json!([{"path": "outer::gen_inner", "args": []}]);
    bad["selected"] =
        json!([{"def_id": 1, "path": "a"}, {"def_id": 12, "path": "outer::gen_inner"}]);
    let err = Receipt::from_json(&bad).unwrap_err();
    assert!(err.contains("collides with generic census function"), "{err}");
}
