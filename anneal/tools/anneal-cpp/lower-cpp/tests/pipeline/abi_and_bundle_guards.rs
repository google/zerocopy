// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! ABI-witness and bundle-parser regression guards for `anneal-lower-cpp`.

use super::*;

#[test]
fn global_load_stub_uses_c_abi() {
    let p = lower("pos_global_load").expect("pos_global_load must lower");
    let stub = p
        .bodies
        .iter()
        .find(|b| b.identity == "anneal.global_load.pos_global_flag")
        .expect("synthesized global_load external stub");
    assert!(stub.is_external);
    assert!(!stub.sig.abi_cxx, "synthesized global_load stub must have abi_cxx == false");
}

#[test]
fn rejects_extend_int_on_32_bit_integer_parameter() {
    let text = edit("clean_adler32", |v| {
        v["functions"][0]["abi_witness"]["param_passing"][0] =
            serde_json::json!({"kind": "extend_int", "bits": 32});
    });
    match lower_bundle_json(&text, &Options::default()) {
        Err(LowerError::AbiMismatch { .. }) => {}
        other => panic!("expected AbiMismatch for 32-bit extend_int, got {other:?}"),
    }
}

#[test]
fn rejects_by_value_parameter_with_non_trivial_dtor() {
    let text = edit("cxx_guard", |v| {
        v["functions"][0]["params"][0]["dtor_symbol"] = "SomeDtor".into();
    });
    match lower_bundle_json(&text, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(
                detail.contains("by-value parameter") && detail.contains("non-trivial destructor"),
                "unexpected detail: {detail}"
            );
        }
        other => panic!("expected UnsupportedConstruct for parameter dtor_symbol, got {other:?}"),
    }
}

#[test]
fn dtor_lowers_zero_offset_base_dtor_and_rejects_nonzero_offset() {
    let ok_text = edit("cxx_guard", |v| {
        v["functions"][1]["base_dtors"] = serde_json::json!([{
            "record_id": "struct.Base",
            "offset_bytes": 0,
            "dtor_symbol": "_ZN4BaseD1Ev"
        }]);
    });
    let prog = lower_bundle_json(&ok_text, &Options::default())
        .expect("zero-offset base_dtors entry must lower cleanly");
    let dtor = prog
        .bodies
        .iter()
        .find(|b| b.identity == "_ZN5GuardD1Ev")
        .expect("destructor body _ZN5GuardD1Ev");
    let has_base_call = dtor.blocks.iter().any(|blk| {
        matches!(
            &blk.term,
            Terminator::Call(sym, args, None, _)
                if sym == "_ZN4BaseD1Ev"
                    && matches!(args.as_slice(), [Expr::PtrCast(..)])
        )
    });
    assert!(has_base_call, "expected PtrCast call to _ZN4BaseD1Ev in {dtor:?}");

    let bad_text = edit("cxx_guard", |v| {
        v["functions"][1]["base_dtors"] = serde_json::json!([{
            "record_id": "struct.Base",
            "offset_bytes": 8,
            "dtor_symbol": "_ZN4BaseD1Ev"
        }]);
    });
    match lower_bundle_json(&bad_text, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("non-zero or virtual offset"), "unexpected detail: {detail}");
        }
        other => {
            panic!("expected UnsupportedConstruct for non-zero base_dtors offset, got {other:?}")
        }
    }
}
