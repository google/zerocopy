// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! C language policy, bundle schema, and global/local array tests.

use super::*;

// --------------------------- policy and schema ---------------------------

#[test]
fn rejects_fast_math() {
    let text = edit("clean_adler32", |v| v["lang_policy"]["fast_math"] = true.into());
    assert!(matches!(
        lower_bundle_json(&text, &Options::default()),
        Err(LowerError::UnsupportedLangPolicy { .. })
    ));
}

#[test]
fn rejects_trapping_overflow_and_accepts_wrapv() {
    let trap = edit("clean_adler32", |v| v["lang_policy"]["signed_overflow"] = "trapping".into());
    assert!(matches!(
        lower_bundle_json(&trap, &Options::default()),
        Err(LowerError::UnsupportedLangPolicy { .. })
    ));
    let wrapv = edit("clean_adler32", |v| v["lang_policy"]["signed_overflow"] = "wrapv".into());
    let p = lower_bundle_json(&wrapv, &Options::default()).unwrap();
    assert_eq!(p.policy.signed_overflow, SignedOverflowMode::Wrapv);
}

#[test]
fn rejects_cplusplus_policy() {
    let text = edit("clean_adler32", |v| v["lang_policy"]["is_cplusplus"] = true.into());
    assert!(matches!(
        lower_bundle_json(&text, &Options::default()),
        Err(LowerError::UnsupportedLangPolicy { .. })
    ));
}

#[test]
fn rejects_wrong_schema_version() {
    let text = edit("clean_adler32", |v| v["schema_version"] = 2.into());
    assert!(matches!(
        lower_bundle_json(&text, &Options::default()),
        Err(LowerError::Schema { .. })
    ));
}

#[test]
fn rejects_abi_witness_mismatch() {
    let text = edit("clean_adler32", |v| {
        v["functions"][0]["abi_witness"]["param_passing"][2]["bits"] = 32.into()
    });
    assert!(matches!(
        lower_bundle_json(&text, &Options::default()),
        Err(LowerError::AbiMismatch { .. })
    ));
}

#[test]
fn rejects_unsupported_nodes() {
    let text = edit("clean_adler32", |v| {
        v["functions"][0]["body_stmt"]["stmts"][0] =
            serde_json::json!({"kind": "unsupported_stmt", "desc": "GCCAsmStmt"});
    });
    assert!(matches!(
        lower_bundle_json(&text, &Options::default()),
        Err(LowerError::UnsupportedConstruct { .. })
    ));
}

// ------------------------------ determinism ------------------------------

#[test]
fn clean_adler32_lean_matches_golden() {
    let lean =
        lower_bundle_json_to_lean(&fixture("clean_adler32"), &EmitOptions::default()).unwrap();
    let again =
        lower_bundle_json_to_lean(&fixture("clean_adler32"), &EmitOptions::default()).unwrap();
    assert_eq!(lean, again, "emission must be deterministic");
    let golden = fixture_path("clean_adler32.CapturedCpp.golden");
    if std::env::var_os("ANNEAL_BLESS").is_some() {
        std::fs::write(&golden, &lean).unwrap();
    }
    let want = std::fs::read_to_string(&golden).expect("golden file (bless with ANNEAL_BLESS=1)");
    assert_eq!(lean, want, "CapturedCpp.lean drifted; re-bless with ANNEAL_BLESS=1 if intended");
}

// -------------------------------- globals --------------------------------

#[test]
fn rejects_unsequenced_write_through_alias_of_local() {
    // x + (*q = 1) where q == &x
    assert_unsequenced("neg_escaped_alias");
}

#[test]
fn global_reads_become_disclosed_external_stubs() {
    let p = lower("pos_global_load").expect("pos_global_load must lower");
    assert!(p.is_partial, "a program with a global-load stub must be partial");
    let stub = p.bodies.last().unwrap();
    assert_eq!(stub.identity, "anneal.global_load.pos_global_flag");
    assert!(stub.is_external && stub.blocks.is_empty() && stub.sig.params.is_empty());
    assert_eq!(stub.sig.ret, Ty::I32);
}

#[test]
fn rejects_global_stores() {
    match lower("neg_global_store") {
        Err(LowerError::UnsupportedConstruct { .. }) => {}
        other => panic!("expected UnsupportedConstruct, got {other:?}"),
    }
}

#[test]
fn rejects_volatile_accesses() {
    match lower("neg_volatile") {
        Err(LowerError::UnsupportedConstruct { .. }) => {}
        other => panic!("expected UnsupportedConstruct, got {other:?}"),
    }
}

#[test]
fn local_arrays_in_nested_scopes_lower() {
    let p = lower("pos_local_array").expect("pos_local_array must lower");
    let dbg = format!("{:?}", p.bodies[0].blocks);
    assert!(dbg.contains("Index("), "local array accesses use index projections");
}
