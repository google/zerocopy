// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Building ledgers from receipts and requests, their text and JSON
//! forms, baselines, and the ratchet.
//!
//! This module holds the baseline, ratchet, and text tests. `inputs` and
//! `build` hold the tests of ledger inputs and of `build` itself.

use super::*;

mod build;
mod inputs;

#[test]
fn json_round_trips_through_baseline() {
    let inputs = [
        input("r.json", Input::Receipt(parse(&receipt_json(&["a"])))),
        input("q.json", Input::Request(request(&["b"]))),
    ];
    let ledger = build(&inputs, None, false).unwrap();
    let value = ledger.to_json();
    assert_eq!(value["summary"]["items"], json!(3));
    assert_eq!(value["summary"]["unproven"], json!(2));
    assert_eq!(value["summary"]["tiers"]["proven_conditional"], json!(1));
    assert_eq!(value["summary"]["tiers"]["checked_fuzz"], json!(0));
    let baseline = Baseline::from_json(&value).unwrap();
    assert_eq!(baseline.crate_name.as_deref(), Some("demo"));
    assert_eq!(baseline.items.len(), 3);
    assert_eq!(
        baseline.items["rust-path-v1::a"],
        (Tier::ProvenConditional, BTreeSet::from(["selected_unit_scope".to_owned()]))
    );
    assert_eq!(baseline.unproven(), 2);
    assert_eq!(ratchet(&baseline, &ledger).unwrap(), Vec::<String>::new());
}

#[test]
fn baseline_rejects_malformed_documents() {
    let ledger =
        build(&[input("r.json", Input::Receipt(parse(&receipt_json(&["a"]))))], None, false)
            .unwrap();
    let reject = |value: Value, needle: &str| {
        let err = Baseline::from_json(&value).unwrap_err();
        assert!(err.contains(needle), "{err}");
    };
    let mut v = ledger.to_json();
    v["schema"] = json!("anneal-obligations/0");
    reject(v, "schema");
    let mut v = ledger.to_json();
    v["items"][0]["tier"] = json!("proven");
    reject(v, "unrecognized tier");
    let mut v = ledger.to_json();
    let first = v["items"][0].clone();
    v["items"].as_array_mut().unwrap().push(first);
    reject(v, "twice");
}

#[test]
fn ratchet_reports_regressions_missing_items_and_growth() {
    let proven = build(
        &[
            input("whole.json", Input::Receipt(parse(&crate_receipt_json()))),
            input("s.rs", spec(&["extra"])),
        ],
        None,
        false,
    )
    .unwrap();
    let baseline = Baseline::from_json(&proven.to_json()).unwrap();
    let weaker = build(
        &[
            input("unit.json", Input::Receipt(parse(&receipt_json(&["a"])))),
            input("q.json", Input::Request(request(&["b"]))),
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(
        ratchet(&baseline, &weaker).unwrap(),
        [
            "regressed: rust-path-v1::a: proven_closed -> proven_conditional",
            "regressed: rust-path-v1::b: proven_closed -> deferred",
            "regressed: rust-path-v1::c: proven_closed -> uncontracted",
            "missing: rust-path-v1::extra (was deferred)",
            "unproven items increased: 1 -> 2",
        ]
    );

    // Growth alone fails too: a new uncontracted function is no regression
    // of an existing item but still adds an unproven obligation.
    let small = build(&[input("s.rs", spec(&["a"]))], None, false).unwrap();
    let baseline = Baseline::from_json(&small.to_json()).unwrap();
    let grown = build(&[input("s.rs", spec(&["a", "b"]))], None, false).unwrap();
    assert_eq!(ratchet(&baseline, &grown).unwrap(), ["unproven items increased: 1 -> 2"]);

    // A conditional proof that gains a condition is weaker evidence at the
    // same tier.
    let unit = [input("unit.json", Input::Receipt(parse(&receipt_json(&["a"]))))];
    let baseline = Baseline::from_json(&build(&unit, None, false).unwrap().to_json()).unwrap();
    let mut tainted = receipt_json(&["a"]);
    tainted["status"] = json!("tainted_selected_unit_verified");
    tainted["taint_reasons"] = json!(["unpinned_lean"]);
    let tainted = [input("tainted.json", Input::Receipt(parse(&tainted)))];
    assert_eq!(
        ratchet(&baseline, &build(&tainted, None, false).unwrap()).unwrap(),
        ["weakened: rust-path-v1::a: new conditions [taint:unpinned_lean]"]
    );
}

#[test]
fn ratchet_refuses_incomparable_ledgers() {
    let inputs = [input("r.json", Input::Receipt(parse(&receipt_json(&["a"]))))];
    let plain = build(&inputs, None, false).unwrap();
    let audit = build(&inputs, None, true).unwrap();
    let baseline = Baseline::from_json(&plain.to_json()).unwrap();
    let err = ratchet(&baseline, &audit).unwrap_err();
    assert!(err.contains("without --audit-assumptions"), "{err}");

    let spec_only = build(&[input("s.rs", spec(&["a"]))], None, false).unwrap();
    let err = ratchet(&baseline, &spec_only).unwrap_err();
    assert!(err.contains("crate `demo`"), "{err}");
}

#[test]
fn text_lists_items_then_summary() {
    let inputs = [input("r.json", Input::Receipt(parse(&receipt_json(&["a"]))))];
    let text = build(&inputs, None, true).unwrap().to_text();
    let expected = "\
assumed             rust-path-v1::a  [selected_unit_scope]
uncontracted        rust-path-v1::b
uncontracted        rust-path-v1::c

crate: demo
view: --audit-assumptions (conditional proofs count as assumed)
3 items, 3 unproven
  uncontracted        2
  deferred            0
  assumed             1
  runtime_checked     0
  checked_fuzz        0
  envelope_minted     0
  proven_conditional  0
  proven_closed       0
";
    assert_eq!(text, expected);
}
