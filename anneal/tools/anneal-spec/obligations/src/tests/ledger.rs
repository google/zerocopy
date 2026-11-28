// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Building ledgers from receipts and requests, their text and JSON
//! forms, baselines, and the ratchet.

use super::*;

/// Anti-vacuity warnings do not block verification, so they, and a receipt
/// on which the lint did not run, are conditions that the ratchet notices.
#[test]
fn spec_warnings_are_conditions() {
    let warning = |code: &str| json!({"code": code, "declaration": "Spec.f", "message": "m"});
    let mut r = crate_receipt_json();
    r["spec_warnings"] = json!([warning("trivial_property")]);
    r["audit"]["specWarnings"] = json!([warning("unsatisfiable_safety")]);
    assert_eq!(
        conditions(&parse(&r)),
        ["spec_warning:trivial_property", "spec_warning:unsatisfiable_safety"]
    );

    let mut r = crate_receipt_json();
    r.as_object_mut().unwrap().remove("spec_warnings");
    assert_eq!(conditions(&parse(&r)), ["spec_lint_not_run"]);

    // When top-level `spec_warnings` is absent, warnings recorded in
    // `audit.specWarnings` are still preserved alongside `spec_lint_not_run`
    // and caught by `--ratchet`.
    let no_top_base = build(&[input("r.json", Input::Receipt(parse(&r)))], None, false).unwrap();
    let no_top_baseline = Baseline::from_json(&no_top_base.to_json()).unwrap();
    r["audit"]["specWarnings"] = json!([warning("trivial_property")]);
    assert_eq!(conditions(&parse(&r)), ["spec_lint_not_run", "spec_warning:trivial_property"]);
    let no_top_warned = build(&[input("r.json", Input::Receipt(parse(&r)))], None, false).unwrap();
    assert!(ratchet(&no_top_baseline, &no_top_warned).unwrap().contains(
        &"weakened: rust-path-v1::a: new conditions [spec_warning:trivial_property]".to_owned()
    ));

    // A whole-crate proof that gains a warning falls from `proven_closed`.
    let closed =
        build(&[input("r.json", Input::Receipt(parse(&crate_receipt_json())))], None, false)
            .unwrap();
    assert_eq!(closed.items["rust-path-v1::a"].tier, Tier::ProvenClosed);
    let mut r = crate_receipt_json();
    r["spec_warnings"] = json!([warning("trivial_property")]);
    let warned = build(&[input("r.json", Input::Receipt(parse(&r)))], None, false).unwrap();
    assert_eq!(warned.items["rust-path-v1::a"].tier, Tier::ProvenConditional);
    let baseline = Baseline::from_json(&closed.to_json()).unwrap();
    assert!(!ratchet(&baseline, &warned).unwrap().is_empty());

    // A selected-unit proof that gains a warning gains a condition.
    let unit = build(&[input("r.json", Input::Receipt(parse(&receipt_json(&["a"]))))], None, false)
        .unwrap();
    let mut r = receipt_json(&["a"]);
    r["spec_warnings"] = json!([warning("trivial_property")]);
    let warned = build(&[input("r.json", Input::Receipt(parse(&r)))], None, false).unwrap();
    let baseline = Baseline::from_json(&unit.to_json()).unwrap();
    assert!(!ratchet(&baseline, &warned).unwrap().is_empty());

    for (field, bad, needle) in [
        ("spec_warnings", json!({}), "/spec_warnings must be an array"),
        ("spec_warnings", json!([1]), "/spec_warnings/0 must be an object"),
        ("spec_warnings", json!([{"code": ""}]), "/spec_warnings/0/code"),
        ("spec_warnings", json!([{}]), "/spec_warnings/0"),
    ] {
        let mut r = receipt_json(&["a"]);
        r[field] = bad;
        let err = Receipt::from_json(&r).unwrap_err();
        assert!(err.contains(needle), "{err}");
    }
    let mut r = receipt_json(&["a"]);
    r["audit"]["specWarnings"] = json!("x");
    let err = Receipt::from_json(&r).unwrap_err();
    assert!(err.contains("/audit/specWarnings must be an array"), "{err}");
}

#[test]
fn failure_receipt_contributes_no_functions() {
    let r = parse(&json!({
        "schema_version": 3,
        "status": "proof_failed",
        "taint_reasons": [],
        "phase": "proof",
    }));
    assert_eq!(r.discharge, None);
    assert!(r.functions.is_empty() && r.selected.is_empty());

    // A failed run records its relaxations in `taint_reasons`, but failure
    // statuses have no `tainted_` form.
    for (status, taint) in
        [("proof_failed", "unsandboxed_elaboration"), ("unsupported", "unpinned_lean")]
    {
        let r = parse(&json!({
            "schema_version": 3,
            "status": status,
            "taint_reasons": [taint],
        }));
        assert_eq!(r.status, status);
        assert_eq!(r.discharge, None);
        let ledger = build(&[input("f.json", Input::Receipt(r))], None, false).unwrap();
        assert!(ledger.items.is_empty());
    }
}

#[test]
fn inconsistent_receipts_are_rejected() {
    let reject = |r: Value, needle: &str| {
        let err = Receipt::from_json(&r).unwrap_err();
        assert!(err.contains(needle), "{err}");
    };
    let mut r = receipt_json(&["a"]);
    r["schema_version"] = json!(2);
    reject(r, "schema_version");

    let mut r = receipt_json(&["a"]);
    r["taint_reasons"] = json!(["unpinned_lean"]);
    reject(r, "disagrees with taint_reasons");

    let mut r = receipt_json(&["a"]);
    r["status"] = json!("tainted_selected_unit_verified");
    reject(r, "disagrees with taint_reasons");

    let mut r = receipt_json(&["a"]);
    r["status"] = json!("crate_verified");
    reject(r, "disagrees with scope kind");

    let mut r = receipt_json(&["a"]);
    r["selected"] = json!([{"def_id": 2, "path": "b"}]);
    reject(r, "neither a selected census function");

    let mut r = receipt_json(&["a"]);
    r["selected"] = json!([]);
    reject(r, "census `selected` flags");

    let mut r = receipt_json(&["a"]);
    r["audit"].as_object_mut().unwrap().remove("replay");
    reject(r, "replay");

    let mut r = receipt_json(&["a"]);
    r["status"] = json!("verified");
    reject(r, "unrecognized receipt status");

    let mut r = receipt_json(&["a"]);
    r["experimental"] = json!("no");
    reject(r, "experimental");

    let mut r = receipt_json(&["a"]);
    r["correspondence_provenance"] = json!({"applicable": "no"});
    reject(r, "applicable");

    let mut r = receipt_json(&["a"]);
    r.as_object_mut().unwrap().remove("correspondence_provenance");
    reject(r, "correspondence_provenance");

    let mut r = receipt_json(&["a"]);
    r["census"].as_array_mut().unwrap().push(json!({
        "def_id": 9, "path": "a", "kind": "Fn", "has_body": true,
        "selected": true, "required": true,
    }));
    reject(r, "twice");

    let mut r = receipt_json(&["a"]);
    r["census"].as_array_mut().unwrap().push(json!({
        "def_id": 1, "path": "d", "kind": "Fn", "has_body": true,
        "selected": false, "required": true,
    }));
    reject(r, "def_id 1 twice");

    // Selected-unit `scope.roots` and `scope.instantiations` must agree with
    // `census` and `selected`.
    let mut r = receipt_json(&["a", "b", "c"]);
    r["scope"] = json!({"kind": "selected_unit", "roots": ["a"]});
    reject(r, "/scope/roots");

    let mut r = receipt_json(&["a"]);
    r["scope"] = json!({"kind": "selected_unit"});
    reject(r, "/scope/roots");

    let r = receipt_json(&[]);
    reject(r, "at least one root or instantiation");

    let mut r = receipt_json(&["a"]);
    r["scope"]["instantiations"] = json!([1]);
    reject(r, "/scope/instantiations/0 must be an object");

    let mut r = instantiated_receipt_json();
    r["selected"].as_array_mut().unwrap().push(json!({"def_id": 2, "path": "b"}));
    reject(r, "neither a selected census function nor an instantiation");

    let mut r = instantiated_receipt_json();
    r["selected"][1] = json!({"def_id": 7, "path": "b"});
    reject(r, "neither a selected census function nor an instantiation");

    let mut r = instantiated_receipt_json();
    r["selected"][1] = json!({"def_id": 7, "path": "b::<u8>"});
    reject(r, "neither a selected census function nor an instantiation");

    let mut r = crate_receipt_json();
    r["scope"] = json!({"kind": "crate", "roots": ["a"]});
    reject(r, "not allowed on a crate receipt");

    let mut r = crate_receipt_json();
    r["census"][1]["selected"] = json!(false);
    reject(r, "leaves function `b` unselected");

    let mut r = receipt_json(&["a"]);
    r["request_sha256"] = json!("not-hex");
    reject(r, "request_sha256");
}

#[test]
fn unselected_duplicate_function_paths_are_merged() {
    let mut r = receipt_json(&["a"]);
    r["census"].as_array_mut().unwrap().push(json!({
        "def_id": 9, "path": "b", "kind": "Fn", "has_body": true,
        "selected": false, "required": true,
    }));
    assert_eq!(parse(&r).functions.len(), 3);
}

#[test]
fn request_roots_are_contracts() {
    let q = Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {"crate_name": "demo"},
        "scope": {"kind": "selected_unit", "roots": ["b"]},
    }))
    .unwrap();
    assert_eq!(
        q,
        Request {
            crate_name: Some("demo".into()),
            scope_kind: ScopeKind::SelectedUnit,
            request_sha256: None,
            roots: vec!["b".into()],
            instantiated: vec![],
        }
    );

    let q = Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {},
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": "g", "args": ["u8"]}],
        },
    }))
    .unwrap();
    assert_eq!(q.instantiated, [("g".to_owned(), vec!["u8".to_owned()])]);
    assert!(q.roots.is_empty());

    let err = Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {},
        "scope": {"kind": "crate", "instantiations": []},
    }))
    .unwrap_err();
    assert!(err.contains("not allowed on a crate request"), "{err}");

    let err = Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {},
        "scope": {"kind": "crate", "roots": ["a"]},
    }))
    .unwrap_err();
    assert!(err.contains("not allowed on a crate request"), "{err}");

    let q = Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {},
        "scope": {"kind": "crate"},
    }))
    .unwrap();
    assert_eq!(
        q,
        Request {
            crate_name: None,
            scope_kind: ScopeKind::Crate,
            request_sha256: None,
            roots: vec![],
            instantiated: vec![],
        }
    );

    let err = Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {},
        "scope": {"kind": "selected_unit", "roots": []},
    }))
    .unwrap_err();
    assert!(err.contains("at least one root or instantiation"), "{err}");
}

#[test]
fn spec_inputs_group_targets_by_file() {
    let sources = [
        Source {
            label: "lib.rs".into(),
            text: "#[cfg_attr(anneal, anneal::spec(ensures(|r| r == 0)))]\n\
                   pub fn zero() -> u8 { 0 }\n"
                .into(),
            module: vec![],
        },
        Source { label: "empty.rs".into(), text: "pub fn f() {}\n".into(), module: vec![] },
    ];
    let inputs = spec_inputs(&sources).unwrap();
    assert_eq!(inputs.len(), 2);
    assert_eq!(inputs[0].label, "lib.rs");
    assert_eq!(inputs[1].label, "empty.rs");
    let Input::Spec(s0) = &inputs[0].input else { panic!("expected spec") };
    let Input::Spec(s1) = &inputs[1].input else { panic!("expected spec") };
    assert_eq!(s0.target_paths(), ["zero"]);
    assert!(s1.target_paths().is_empty());
}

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
