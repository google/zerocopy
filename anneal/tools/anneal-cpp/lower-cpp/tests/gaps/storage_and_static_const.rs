// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Static-const mutable-field rejection and conditional temporary lifetimes.

use super::*;

#[test]
fn rejects_static_const_with_mutable_field() {
    // Direct `has_mutable` record on a hoisted `static const` local.
    let rec_s = serde_json::json!({
        "id": "struct.MutBox",
        "is_union": false,
        "size_bytes": 4,
        "align_bytes": 4,
        "has_mutable": true,
        "is_trivially_copyable": true,
        "fields": [{"name": "n", "offset_bits": 0, "bit_width": null, "ty": i32_ty()}]
    });
    let rec_outer = serde_json::json!({
        "id": "struct.Outer",
        "is_union": false,
        "size_bytes": 4,
        "align_bytes": 4,
        "has_mutable": false,
        "is_trivially_copyable": true,
        "fields": [{
            "name": "inner",
            "offset_bits": 0,
            "bit_width": null,
            "ty": {"kind": "record", "id": "struct.MutBox"}
        }]
    });
    let make_fn = |rec_id: &str, write_field: bool, has_mutable_flag: bool| {
        let mut s_rec = rec_s.clone();
        s_rec["has_mutable"] = has_mutable_flag.into();
        let rec_ty = serde_json::json!({"kind": "record", "id": rec_id});
        let init = if rec_id == "struct.Outer" {
            serde_json::json!({
                "kind": "init_list",
                "ty": rec_ty,
                "value_category": "prvalue",
                "inits": [{
                    "kind": "init_list",
                    "ty": {"kind": "record", "id": "struct.MutBox"},
                    "value_category": "prvalue",
                    "inits": [int_lit(0)]
                }]
            })
        } else {
            serde_json::json!({
                "kind": "init_list",
                "ty": rec_ty,
                "value_category": "prvalue",
                "inits": [int_lit(0)]
            })
        };
        let member_n = serde_json::json!({
            "kind": "member",
            "ty": i32_ty(),
            "value_category": "lvalue",
            "base": {
                "kind": "var_ref",
                "ty": {"kind": "record", "id": "struct.MutBox"},
                "value_category": "lvalue",
                "var_id": 0,
                "is_param": false,
                "param_idx": null,
                "is_ref_binding": false
            },
            "is_arrow": false,
            "field_name": "n",
            "record_id": "struct.MutBox",
            "field_idx": 0,
            "is_bitfield": false
        });
        let ret_expr = if write_field {
            serde_json::json!({
                "kind": "cast",
                "cast_kind": "lvalue_to_rvalue",
                "ty": i32_ty(),
                "value_category": "prvalue",
                "sub": {
                    "kind": "unary_op",
                    "op": "pre_inc",
                    "ty": i32_ty(),
                    "value_category": "lvalue",
                    "sub": member_n
                }
            })
        } else {
            int_lit(1)
        };
        cxx20_bundle(
            serde_json::json!([s_rec, rec_outer]),
            serde_json::json!([{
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
                        {
                            "kind": "decl_stmt",
                            "var_id": 0,
                            "name": "s",
                            "ty": rec_ty,
                            "is_static_const": true,
                            "init": init
                        },
                        {"kind": "return", "expr": ret_expr}
                    ]
                }
            }]),
        )
    };
    assert_unsupported(
        lower_bundle_json(&make_fn("struct.MutBox", false, true), &Options::default()),
        "mutable",
    );
    // Transitive `has_mutable` through an enclosing record.
    assert_unsupported(
        lower_bundle_json(&make_fn("struct.Outer", false, true), &Options::default()),
        "mutable",
    );
    // Even without `has_mutable`, writing to a hoisted static fails closed.
    assert_unsupported(
        lower_bundle_json(&make_fn("struct.MutBox", true, false), &Options::default()),
        "modified",
    );
}

#[test]
fn cxx_conditional_trivial_temp_balances_storage_live_and_dead() {
    // `return c ? S{1}.get() : 0;` where `S` has a trivial destructor.
    let s_ty = serde_json::json!({"kind": "record", "id": "struct.S"});
    let s_ptr_ty = serde_json::json!({
        "kind": "ptr",
        "pointee": s_ty,
        "is_const": true,
        "is_restrict": false,
        "may_alias": false
    });
    let bundle = cxx20_bundle(
        serde_json::json!([{
            "id": "struct.S",
            "is_union": false,
            "size_bytes": 4,
            "align_bytes": 4,
            "is_trivially_copyable": true,
            "fields": [{"name": "x", "offset_bits": 0, "bit_width": null, "ty": i32_ty()}]
        }]),
        serde_json::json!([
            {
                "symbol": "_Z1fb",
                "unmangled_name": "f",
                "is_definition": true,
                "return_ty": i32_ty(),
                "params": [{"name": "c", "ty": {"kind": "bool"}}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "extend_int", "bits": 1}],
                    "return_passing": {"kind": "direct_int", "bits": 32}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": {
                            "kind": "expr_with_cleanups",
                            "ty": i32_ty(),
                            "value_category": "prvalue",
                            "sub": {
                                "kind": "conditional",
                                "ty": i32_ty(),
                                "value_category": "prvalue",
                                "cond": {
                                    "kind": "cast",
                                    "cast_kind": "lvalue_to_rvalue",
                                    "ty": {"kind": "bool"},
                                    "value_category": "prvalue",
                                    "sub": {
                                        "kind": "var_ref",
                                        "ty": {"kind": "bool"},
                                        "value_category": "lvalue",
                                        "var_id": 0,
                                        "is_param": true,
                                        "param_idx": 0
                                    }
                                },
                                "then_expr": {
                                    "kind": "call",
                                    "ty": i32_ty(),
                                    "value_category": "prvalue",
                                    "callee_symbol": "_ZNK1S3getEv",
                                    "is_indirect": false,
                                    "implicit_object": {
                                        "kind": "materialize_temporary",
                                        "ty": s_ty,
                                        "value_category": "xvalue",
                                        "lifetime_extended": false,
                                        "sub": {
                                            "kind": "init_list",
                                            "ty": s_ty,
                                            "value_category": "prvalue",
                                            "inits": [int_lit(1)]
                                        }
                                    },
                                    "implicit_object_is_ptr": false,
                                    "args": [],
                                    "param_is_ref": []
                                },
                                "else_expr": int_lit(0)
                            }
                        }
                    }]
                }
            },
            {
                "symbol": "_ZNK1S3getEv",
                "unmangled_name": "get",
                "method_kind": "method",
                "is_definition": true,
                "return_ty": i32_ty(),
                "params": [{"name": "this", "ty": s_ptr_ty, "is_this": true}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_int", "bits": 32}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{"kind": "return", "expr": int_lit(1)}]
                }
            }
        ]),
    );
    let p = lower_bundle_json(&bundle, &Options::default()).expect("must lower");
    let b = body(&p, "_Z1fb");
    let s_temp = b
        .locals
        .iter()
        .position(|l| l.ty == Ty::Record("struct.S".into()))
        .expect("materialized S temporary");
    assert_balanced_storage_on_all_paths(b, s_temp);
}
