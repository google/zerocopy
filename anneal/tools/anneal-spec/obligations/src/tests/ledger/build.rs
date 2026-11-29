// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tier selection, conditions, sources, and crate agreement in `build`.

use super::*;

#[test]
fn build_assigns_one_tier_per_function() {
    let inputs = [
        input("r.json", Input::Receipt(parse(&receipt_json(&["a"])))),
        input("q.json", Input::Request(request(&["b"]))),
        input("s.rs", spec(&["spec_only"])),
    ];
    let ledger = build(&inputs, None, false).unwrap();
    assert_eq!(ledger.crate_name.as_deref(), Some("demo"));
    assert_eq!(
        tiers(&ledger),
        [
            ("rust-path-v1::a".to_owned(), Tier::ProvenConditional),
            ("rust-path-v1::b".to_owned(), Tier::Deferred),
            ("rust-path-v1::c".to_owned(), Tier::Uncontracted),
            ("rust-path-v1::spec_only".to_owned(), Tier::Deferred),
        ]
    );
    let a = &ledger.items["rust-path-v1::a"];
    assert_eq!(a.evidence.as_deref(), Some("r.json"));
    assert!(a.contracts.is_empty());
    let b = &ledger.items["rust-path-v1::b"];
    assert_eq!(b.contracts.iter().map(String::as_str).collect::<Vec<_>>(), ["request:q.json"]);
    assert_eq!(ledger.unproven(), 3);
    assert_eq!(
        ledger.sources.iter().map(|s| (s.kind, s.path.as_str())).collect::<Vec<_>>(),
        [("receipt", "r.json"), ("request", "q.json"), ("spec", "s.rs")]
    );
}

#[test]
fn build_prefers_the_strongest_single_receipt() {
    let unit = parse(&receipt_json(&["a"]));
    let whole = parse(&crate_receipt_json());
    let mut sorry = crate_receipt_json();
    sorry["audit"]["sorryDeclarations"] = json!(["Proof.verify"]);
    let sorry = parse(&sorry);
    for order in [[0, 1, 2], [2, 1, 0], [1, 2, 0]] {
        let all = [
            input("unit.json", Input::Receipt(unit.clone())),
            input("whole.json", Input::Receipt(whole.clone())),
            input("sorry.json", Input::Receipt(sorry.clone())),
        ];
        let inputs: Vec<LabeledInput> = order.iter().map(|&i| all[i].clone()).collect();
        let ledger = build(&inputs, None, false).unwrap();
        let a = &ledger.items["rust-path-v1::a"];
        assert_eq!(a.tier, Tier::ProvenClosed);
        assert_eq!(a.evidence.as_deref(), Some("whole.json"));
    }

    // With only an incomplete proof, the function keeps its specification
    // and records why the proof does not count.
    let ledger = build(&[input("sorry.json", Input::Receipt(sorry))], None, false).unwrap();
    let a = &ledger.items["rust-path-v1::a"];
    assert_eq!(a.tier, Tier::Deferred);
    assert_eq!(a.conditions.iter().map(String::as_str).collect::<Vec<_>>(), ["sorry_in_proof"]);
}

#[test]
fn conditions_from_different_receipts_are_never_combined() {
    let mut v2 = crate_receipt_json();
    v2["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.CrateTheoremV2");
    let inputs = [
        input("unit.json", Input::Receipt(parse(&receipt_json(&["a"])))),
        input("v2.json", Input::Receipt(parse(&v2))),
    ];
    let a = &build(&inputs, None, false).unwrap().items["rust-path-v1::a"];
    assert_eq!(a.tier, Tier::ProvenConditional);
    assert_eq!(a.evidence.as_deref(), Some("unit.json"));
    assert_eq!(
        a.conditions.iter().map(String::as_str).collect::<Vec<_>>(),
        ["selected_unit_scope"]
    );
}

#[test]
fn audit_assumptions_reports_conditional_proofs_as_assumed() {
    let inputs = [
        input("unit.json", Input::Receipt(parse(&receipt_json(&["a"])))),
        input("q.json", Input::Request(request(&["b"]))),
    ];
    let ledger = build(&inputs, None, true).unwrap();
    assert_eq!(ledger.items["rust-path-v1::a"].tier, Tier::Assumed);
    assert_eq!(ledger.items["rust-path-v1::b"].tier, Tier::Deferred);
    assert_eq!(ledger.unproven(), 3);

    let closed = [input("whole.json", Input::Receipt(parse(&crate_receipt_json())))];
    let ledger = build(&closed, None, true).unwrap();
    assert_eq!(ledger.count(Tier::ProvenClosed), 3);
}

#[test]
fn build_reports_each_source_once() {
    let r = parse(&receipt_json(&["a"]));
    let inputs = [input("r.json", Input::Receipt(r.clone())), input("r.json", Input::Receipt(r))];
    assert_eq!(build(&inputs, None, false).unwrap().sources.len(), 1);
}

#[test]
fn build_rejects_mixed_crates() {
    let other = Request { crate_name: Some("other".into()), ..request(&["x"]) };
    let err = build(
        &[
            input("r.json", Input::Receipt(parse(&receipt_json(&["a"])))),
            input("q.json", Input::Request(other)),
        ],
        None,
        false,
    )
    .unwrap_err();
    assert!(err.contains("q.json is for crate `other`"), "{err}");

    let err =
        build(&[input("r.json", Input::Receipt(parse(&receipt_json(&["a"]))))], Some("x"), false)
            .unwrap_err();
    assert!(err.contains("r.json is for crate `demo`"), "{err}");
}
