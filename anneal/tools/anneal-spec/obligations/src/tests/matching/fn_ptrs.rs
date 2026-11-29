// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Function pointer qualifier isolation and ABI synonyms.

use super::super::*;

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
