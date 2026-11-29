// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Receipts, requests, and specification sources as ledger inputs.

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
