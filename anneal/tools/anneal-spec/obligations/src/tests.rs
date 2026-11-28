// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use serde_json::json;

use super::*;
use crate::binding::matches_instantiation;
/// A verified selected-unit Profile v1 receipt for crate `demo` whose census
/// has functions `a`, `b`, and `c`, a closure, a constant, and a bodiless
/// trait method, and which selects the functions in `selected`.
fn receipt_json(selected: &[&str]) -> Value {
    let census: Vec<Value> = [
        ("a", "Fn", true),
        ("b", "AssocFn", true),
        ("c", "Fn", true),
        ("a::{closure#0}", "Closure", true),
        ("K", "Const { is_type_const: false }", true),
        ("Tr::decl", "AssocFn", false),
    ]
    .iter()
    .enumerate()
    .map(|(i, (path, kind, has_body))| {
        json!({
            "def_id": i + 1,
            "path": path,
            "kind": kind,
            "has_body": has_body,
            "selected": selected.contains(path),
            "required": true,
        })
    })
    .collect();
    let roots_val: Vec<&str> = selected.to_vec();
    let selected: Vec<Value> =
        selected.iter().map(|p| json!({"def_id": def_id(p), "path": p, "body_index": 0})).collect();
    json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "experimental": false,
        "elaboration_sandbox": "linux_bwrap",
        "spec_warnings": [],
        "scope": {"kind": "selected_unit", "roots": roots_val},
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": census,
        "selected": selected,
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
        },
    })
}

/// The census `def_id` of function `a`, `b`, or `c` in `receipt_json`.
fn def_id(path: &str) -> u64 {
    match path {
        "a" => 1,
        "b" => 2,
        "c" => 3,
        _ => panic!("no function `{path}`"),
    }
}

/// Turns `receipt_json(&["a", "b", "c"])` into a verified whole-crate
/// receipt. As in real whole-crate captures, every census entry is flagged
/// selected, but `selected` lists only the functions with bodies.
fn crate_receipt_json() -> Value {
    let mut r = receipt_json(&["a", "b", "c"]);
    r["status"] = json!("crate_verified");
    r["scope"] = json!({"kind": "crate"});
    r["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.CrateTheorem");
    for entry in r["census"].as_array_mut().unwrap() {
        entry["selected"] = json!(true);
    }
    r
}

/// Adds a generic function `g` (census `def_id` 7) to `receipt_json(&["a"])`
/// and selects the instances `g::<u8>` and `g::<u16>` through
/// `scope.instantiations`.
fn instantiated_receipt_json() -> Value {
    let mut r = receipt_json(&["a"]);
    r["census"].as_array_mut().unwrap().push(json!({
        "def_id": 7, "path": "g", "kind": "Fn", "has_body": true,
        "selected": false, "required": true,
    }));
    r["scope"]["instantiations"] =
        json!([{"path": "g", "args": ["u8"]}, {"path": "g", "args": ["u16"]}]);
    for inst in ["g::<u8>", "g::<u16>"] {
        r["selected"].as_array_mut().unwrap().push(json!({"def_id": 7, "path": inst}));
    }
    r
}

fn parse(value: &Value) -> Receipt {
    Receipt::from_json(value).unwrap()
}

fn conditions(receipt: &Receipt) -> Vec<String> {
    match &receipt.discharge {
        Some(Discharge::Proven(c)) => c.iter().cloned().collect(),
        other => panic!("expected a proven discharge, got {other:?}"),
    }
}

fn request(roots: &[&str]) -> Request {
    Request {
        crate_name: None,
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: None,
        roots: roots.iter().map(|r| (*r).to_owned()).collect(),
        instantiated: vec![],
    }
}

fn spec(targets: &[&str]) -> Input {
    Input::Spec(SpecSource::targets(targets.iter().copied()))
}

fn input(label: &str, input: Input) -> LabeledInput {
    LabeledInput { label: label.into(), input }
}

fn tiers(ledger: &Ledger) -> Vec<(String, Tier)> {
    ledger.items.iter().map(|(id, e)| (id.clone(), e.tier)).collect()
}

const SHA_1: &str = "1111111111111111111111111111111111111111111111111111111111111111";
const SHA_2: &str = "2222222222222222222222222222222222222222222222222222222222222222";

mod contracts;
mod instantiations;
mod ledger;
mod matching;
mod receipts;
