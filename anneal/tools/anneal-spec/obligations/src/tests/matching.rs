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

#[test]
fn fn_ptr_qualifiers_isolate_contracts_and_reject_mismatched_receipts() {
    let f = "util::macro_util::must_use";
    let variants = [
        "fn(u8) -> u16",
        "unsafe fn(u8) -> u16",
        "extern \"C\" fn(u8) -> u16",
        "unsafe extern \"C\" fn(u8) -> u16",
        "extern \"C-unwind\" fn(u8) -> u16",
        "extern \"system\" fn(u8) -> u16",
        "unsafe extern \"C\" fn(u8, ...) -> u16",
    ];
    for (i, a) in variants.iter().enumerate() {
        let sel_a = format!("{f}::<{a}>");
        assert!(matches_instantiation(f, &sel_a, &[(f.into(), vec![(*a).into()])]), "{a}");
        for (j, b) in variants.iter().enumerate() {
            if i != j {
                assert!(
                    !matches_instantiation(f, &sel_a, &[(f.into(), vec![(*b).into()])]),
                    "{sel_a} must not match {b}"
                );
            }
        }
    }
    // Rust ABI synonyms: `extern "Rust" fn` == `fn` and bare `extern fn` ==
    // `extern "C" fn`.
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<fn(u8) -> u16>",
        &[(f.into(), vec!["extern \"Rust\" fn(u8) -> u16".into()])],
    ));
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<extern \"C\" fn(u8) -> u16>",
        &[(f.into(), vec!["extern fn(u8) -> u16".into()])],
    ));
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<unsafe extern \"C\" fn(u8) -> u16>",
        &[(f.into(), vec!["unsafe extern fn(u8) -> u16".into()])],
    ));

    // Contract isolation: an unproven request for `unsafe fn()` or
    // `extern "C" fn()` must not downgrade a proven `fn()` instance.
    let mut r = receipt_json(&["a"]);
    r["request_sha256"] = json!(SHA_1);
    r["census"].as_array_mut().unwrap().push(json!({
        "def_id": 7, "path": f, "kind": "Fn", "has_body": true,
        "selected": false, "required": true,
    }));
    r["scope"]["instantiations"] = json!([{"path": f, "args": ["fn()"]}]);
    r["selected"]
        .as_array_mut()
        .unwrap()
        .push(json!({"def_id": 7, "path": "util::macro_util::must_use::<fn()>"}));
    let parsed_r = parse(&r);
    let q_safe = Request {
        crate_name: Some("demo".into()),
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(SHA_1.into()),
        roots: vec!["a".into()],
        instantiated: vec![(f.into(), vec!["fn()".into()])],
    };
    let q_unsafe_unproven = Request {
        crate_name: Some("demo".into()),
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(SHA_2.into()),
        roots: vec![],
        instantiated: vec![
            (f.into(), vec!["unsafe fn()".into()]),
            (f.into(), vec!["extern \"C\" fn()".into()]),
            (f.into(), vec!["unsafe extern \"C\" fn()".into()]),
        ],
    };
    let ledger = build(
        &[
            input("r.json", Input::Receipt(parsed_r)),
            input("q_safe.json", Input::Request(q_safe)),
            input("q_other.json", Input::Request(q_unsafe_unproven)),
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(
        ledger.items["rust-path-v1::util::macro_util::must_use::<fn()>"].tier,
        Tier::ProvenConditional
    );

    // Malformed receipts swapping `fn()` and `unsafe extern "C" fn()` are
    // rejected in both parameterized and zero-argument modes.
    let mut bad_param = r.clone();
    bad_param["selected"][1]["path"] =
        json!("util::macro_util::must_use::<unsafe extern \"C\" fn()>");
    let err = Receipt::from_json(&bad_param).unwrap_err();
    assert!(err.contains("neither a selected census function nor an instantiation"), "{err}");

    let mut bad_zero = receipt_json(&["a"]);
    bad_zero["census"].as_array_mut().unwrap().push(json!({
        "def_id": 8,
        "path": "_::<impl FromZeros for Option<fn()>>::only_derive",
        "kind": "AssocFn",
        "has_body": true,
        "selected": false,
        "required": true,
    }));
    bad_zero["scope"]["instantiations"] =
        json!([{"path": "_::<impl FromZeros for Option<fn()>>::only_derive", "args": []}]);
    bad_zero["selected"].as_array_mut().unwrap().push(json!({
        "def_id": 8,
        "path": "_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn()>>::only_derive",
    }));
    let err = Receipt::from_json(&bad_zero).unwrap_err();
    assert!(err.contains("neither a selected census function nor an instantiation"), "{err}");
}

#[test]
fn adt_suffix_matching_respects_distinct_concrete_types_and_aliases() {
    let concrete = BTreeSet::from([
        "Foo".to_owned(),
        "sub::Foo".to_owned(),
        "b::Bar".to_owned(),
        "a::b::Bar".to_owned(),
        "sub::Reexported".to_owned(),
    ]);
    let aliases = BTreeSet::from(["priv_mod::Foo".to_owned()]);
    let ctx = MatchContext {
        crate_name: Some("demo"),
        ty_aliases: Some(&aliases),
        concrete_types: Some(&concrete),
    };
    let f = "take";
    for root_spelling in ["Foo", "crate::Foo", "demo::Foo", "::demo::Foo"] {
        assert!(
            matches_instantiation_with_ctx(
                f,
                "take::<Foo>",
                &[(f.into(), vec![root_spelling.into()])],
                &ctx
            ),
            "{root_spelling} should match take::<Foo>"
        );
        assert!(
            !matches_instantiation_with_ctx(
                f,
                "take::<sub::Foo>",
                &[(f.into(), vec![root_spelling.into()])],
                &ctx,
            ),
            "{root_spelling} must not match take::<sub::Foo>"
        );
    }
    for bar_spelling in ["b::Bar", "crate::b::Bar", "demo::b::Bar"] {
        assert!(matches_instantiation_with_ctx(
            f,
            "take::<b::Bar>",
            &[(f.into(), vec![bar_spelling.into()])],
            &ctx,
        ));
        assert!(!matches_instantiation_with_ctx(
            f,
            "take::<a::b::Bar>",
            &[(f.into(), vec![bar_spelling.into()])],
            &ctx,
        ));
    }
    // When the crate root defines no `Reexported` ADT (re-exporting
    // `sub::Reexported` instead), crate-root spellings still match it.
    for reexport_spelling in
        ["Reexported", "crate::Reexported", "demo::Reexported", "::demo::Reexported"]
    {
        assert!(
            matches_instantiation_with_ctx(
                f,
                "take::<sub::Reexported>",
                &[(f.into(), vec![reexport_spelling.into()])],
                &ctx,
            ),
            "{reexport_spelling}"
        );
    }

    // End-to-end receipt + contract isolation: proving `take::<sub::Foo>` stays
    // `ProvenConditional` when an unproven request asks for `take` at `"Foo"`
    // or `"crate::Foo"`, and a receipt claiming `args: ["Foo"]` for
    // `take::<sub::Foo>` is rejected.
    let mut r = receipt_json(&["a"]);
    r["request_sha256"] = json!(SHA_1);
    r["census"].as_array_mut().unwrap().extend([
        json!({
            "def_id": 7, "path": f, "kind": "Fn", "has_body": true,
            "selected": false, "required": true,
        }),
        json!({
            "def_id": 8, "path": "Foo", "kind": "Struct", "has_body": false,
            "selected": false, "required": false,
        }),
        json!({
            "def_id": 9, "path": "sub::Foo", "kind": "Struct", "has_body": false,
            "selected": false, "required": false,
        }),
        json!({
            "def_id": 10, "path": "priv_mod::Foo", "kind": "TyAlias", "has_body": false,
            "selected": false, "required": false,
        }),
    ]);
    r["scope"]["instantiations"] = json!([{"path": f, "args": ["sub::Foo"]}]);
    r["selected"].as_array_mut().unwrap().push(json!({"def_id": 7, "path": "take::<sub::Foo>"}));
    let parsed_r = parse(&r);

    let q_sub = Request {
        crate_name: Some("demo".into()),
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(SHA_1.into()),
        roots: vec!["a".into()],
        instantiated: vec![(f.into(), vec!["sub::Foo".into()])],
    };
    let q_root_unproven = Request {
        crate_name: Some("demo".into()),
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(SHA_2.into()),
        roots: vec![],
        instantiated: vec![(f.into(), vec!["Foo".into()]), (f.into(), vec!["crate::Foo".into()])],
    };
    let ledger = build(
        &[
            input("r.json", Input::Receipt(parsed_r)),
            input("q_sub.json", Input::Request(q_sub)),
            input("q_root.json", Input::Request(q_root_unproven)),
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(ledger.items["rust-path-v1::take::<sub::Foo>"].tier, Tier::ProvenConditional);

    let mut bad = r;
    bad["scope"]["instantiations"] = json!([{"path": f, "args": ["Foo"]}]);
    let err = Receipt::from_json(&bad).unwrap_err();
    assert!(err.contains("neither a selected census function nor an instantiation"), "{err}");
}

#[test]
fn crate_scoped_requests_bind_request_sha256_and_ratchet_catches_stale_receipts() {
    let crate_req_json = |theorem: &str| {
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
                "specification": "Spec.specs",
                "theorem": theorem,
                "sources": [
                    {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                    {"module": "Proof", "path": "Proof.lean", "role": "proof"},
                ],
            },
        })
    };
    let q_old = Request::from_json(&crate_req_json("Proof.verify_v1")).unwrap();
    let q_new = Request::from_json(&crate_req_json("Proof.verify_v2")).unwrap();
    assert_eq!(q_old.scope_kind, ScopeKind::Crate);
    assert_eq!(q_new.scope_kind, ScopeKind::Crate);
    assert!(q_old.request_sha256.is_some());
    assert_ne!(q_old.request_sha256, q_new.request_sha256);

    let mut r_old = crate_receipt_json();
    r_old["request_sha256"] = json!(q_old.request_sha256.clone().unwrap());
    let proven = build(
        &[input("r.json", Input::Receipt(parse(&r_old))), input("q.json", Input::Request(q_old))],
        None,
        false,
    )
    .unwrap();
    for fn_id in ["rust-path-v1::a", "rust-path-v1::b", "rust-path-v1::c"] {
        assert_eq!(proven.items[fn_id].tier, Tier::ProvenClosed, "{fn_id}");
        assert!(proven.items[fn_id].contracts.contains("request:q.json"), "{fn_id}");
    }
    let baseline = Baseline::from_json(&proven.to_json()).unwrap();

    // Updating the crate request (`q_new`) invalidates `r_old`: every function
    // drops to `deferred` and `--ratchet` fails.
    let stale_crate = build(
        &[
            input("r.json", Input::Receipt(parse(&r_old))),
            input("q.json", Input::Request(q_new.clone())),
        ],
        None,
        false,
    )
    .unwrap();
    for fn_id in ["rust-path-v1::a", "rust-path-v1::b", "rust-path-v1::c"] {
        assert_eq!(stale_crate.items[fn_id].tier, Tier::Deferred, "{fn_id}");
    }
    let findings = ratchet(&baseline, &stale_crate).unwrap();
    assert!(
        findings.contains(&"regressed: rust-path-v1::a: proven_closed -> deferred".to_owned()),
        "{findings:?}"
    );
    assert!(findings.contains(&"unproven items increased: 0 -> 3".to_owned()), "{findings:?}");

    // A partial `selected_unit` receipt—even one carrying `q_new`'s
    // `request_sha256`—cannot satisfy a crate request, and unselected census
    // functions become `deferred` rather than `uncontracted`.
    let mut r_partial = receipt_json(&["a"]);
    r_partial["request_sha256"] = json!(q_new.request_sha256.clone().unwrap());
    let partial_ledger = build(
        &[
            input("unit.json", Input::Receipt(parse(&r_partial))),
            input("q.json", Input::Request(q_new)),
        ],
        None,
        false,
    )
    .unwrap();
    for fn_id in ["rust-path-v1::a", "rust-path-v1::b", "rust-path-v1::c"] {
        assert_eq!(partial_ledger.items[fn_id].tier, Tier::Deferred, "{fn_id}");
    }
    assert!(!ratchet(&baseline, &partial_ledger).unwrap().is_empty());
}
