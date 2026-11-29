// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! ADT suffix matching and crate-scoped request binding.

use super::super::*;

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
