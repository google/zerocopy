// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Class-array temporary destructors and union destructor rejection.

use super::*;

#[test]
fn rejects_array_of_class_with_dtor_temporary_and_compound_literal() {
    let guard_rec = serde_json::json!({
        "id": "struct.Guard",
        "is_union": false,
        "size_bytes": 4,
        "align_bytes": 4,
        "is_trivially_copyable": false,
        "dtor_symbol": "_ZN5GuardD1Ev",
        "fields": [{"name": "x", "offset_bits": 0, "bit_width": null, "ty": i32_ty()}]
    });
    let dtor_decl = serde_json::json!({
        "symbol": "_ZN5GuardD1Ev",
        "unmangled_name": "~Guard",
        "is_definition": false,
        "method_kind": "dtor",
        "return_ty": {"kind": "void"},
        "params": [{
            "name": "this",
            "is_this": true,
            "ty": {"kind": "ptr", "pointee": {"kind": "record", "id": "struct.Guard"}, "is_const": false, "is_restrict": false, "may_alias": false}
        }],
        "abi_witness": {
            "cc": "c",
            "param_passing": [{"kind": "direct_ptr"}],
            "return_passing": {"kind": "ignore"}
        }
    });
    let guard_ty = serde_json::json!({"kind": "record", "id": "struct.Guard"});
    let arr_ty = serde_json::json!({"kind": "array", "elem": guard_ty, "len": 2});
    let nested_arr_ty = serde_json::json!({"kind": "array", "elem": arr_ty, "len": 1});
    let init_guard = serde_json::json!({
        "kind": "init_list",
        "ty": guard_ty,
        "value_category": "prvalue",
        "inits": [int_lit(1)]
    });
    let init_arr = serde_json::json!({
        "kind": "init_list",
        "ty": arr_ty,
        "value_category": "prvalue",
        "inits": [init_guard.clone(), init_guard]
    });
    for sub_expr in [
        // 1. MaterializeTemporary without dtor_symbol (old schema fallback).
        serde_json::json!({
            "kind": "materialize_temporary",
            "ty": arr_ty,
            "value_category": "xvalue",
            "lifetime_extended": false,
            "sub": init_arr
        }),
        // 2. CompoundLiteral of nested array-of-Guard.
        serde_json::json!({
            "kind": "compound_literal",
            "ty": nested_arr_ty,
            "value_category": "lvalue",
            "is_file_scope": false,
            "init": {
                "kind": "init_list",
                "ty": nested_arr_ty,
                "value_category": "prvalue",
                "inits": [init_arr]
            }
        }),
    ] {
        let bundle = cxx20_bundle(
            serde_json::json!([guard_rec]),
            serde_json::json!([
                dtor_decl,
                {
                    "symbol": "_Z1fv",
                    "unmangled_name": "f",
                    "is_definition": true,
                    "return_ty": i32_ty(),
                    "params": [],
                    "abi_witness": {
                        "cc": "c",
                        "param_passing": [],
                        "return_passing": {"kind": "direct_int", "bits": 32}
                    },
                    "body_stmt": {
                        "kind": "compound",
                        "stmts": [
                            {"kind": "expr_stmt", "expr": sub_expr},
                            {"kind": "return", "expr": int_lit(0)}
                        ]
                    }
                }
            ]),
        );
        let err = lower_bundle_json(&bundle, &Options { entry: Some("_Z1fv".into()) }).unwrap_err();
        assert!(
            matches!(err, LowerError::UnsupportedConstruct { .. }),
            "expected array-of-dtor-class rejection, got {err:?}"
        );
    }
}

#[test]
fn rejects_union_dtor_member_dtors() {
    let u_ty = serde_json::json!({"kind": "record", "id": "union.U"});
    let u_ptr = serde_json::json!({
        "kind": "ptr",
        "pointee": u_ty,
        "is_const": false,
        "is_restrict": false,
        "may_alias": false
    });
    let bundle = cxx20_bundle(
        serde_json::json!([
            {
                "id": "struct.Guard",
                "is_union": false,
                "is_cxx_record": true,
                "is_trivially_copyable": false,
                "has_non_trivial_dtor": true,
                "dtor_symbol": "_ZN5GuardD1Ev",
                "size_bytes": 4,
                "align_bytes": 4,
                "fields": [{"name": "x", "ty": i32_ty(), "offset_bits": 0}]
            },
            {
                "id": "union.U",
                "is_union": true,
                "is_cxx_record": true,
                "is_trivially_copyable": false,
                "has_non_trivial_dtor": true,
                "dtor_symbol": "_ZN1UD1Ev",
                "size_bytes": 4,
                "align_bytes": 4,
                "fields": [
                    {
                        "name": "g",
                        "ty": {"kind": "record", "id": "struct.Guard"},
                        "offset_bits": 0
                    },
                    {"name": "n", "ty": i32_ty(), "offset_bits": 0}
                ]
            }
        ]),
        serde_json::json!([
            {
                "symbol": "_ZN5GuardD1Ev",
                "unmangled_name": "~Guard",
                "method_kind": "dtor",
                "is_definition": false,
                "return_ty": {"kind": "void"},
                "params": [{"name": "this", "ty": {
                    "kind": "ptr",
                    "pointee": {"kind": "record", "id": "struct.Guard"},
                    "is_const": false,
                    "is_restrict": false,
                    "may_alias": false
                }, "is_this": true}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "ignore"}
                }
            },
            {
                "symbol": "_ZN1UD1Ev",
                "unmangled_name": "~U",
                "method_kind": "dtor",
                "is_definition": true,
                "return_ty": {"kind": "void"},
                "params": [{"name": "this", "ty": u_ptr, "is_this": true}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "ignore"}
                },
                "member_dtors": [{
                    "record_id": "union.U",
                    "field_idx": 0,
                    "dtor_symbol": "_ZN5GuardD1Ev"
                }],
                "body_stmt": {"kind": "compound", "stmts": []}
            }
        ]),
    );
    let err = lower_bundle_json(&bundle, &Options { entry: Some("_ZN1UD1Ev".into()) }).unwrap_err();
    assert!(
        matches!(err, LowerError::Malformed { .. }),
        "expected union destructor with implicit member_dtors to fail closed, got {err:?}"
    );
}
