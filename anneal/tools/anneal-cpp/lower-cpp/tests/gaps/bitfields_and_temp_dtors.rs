// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bit-field store/inc-dec width rules and temporary destructor sequencing.

use super::*;

#[test]
fn c11_bitfield_store_truncates_value_and_incdec_promotes_narrow_bitfield() {
    use anneal_lower_cpp::ir::Proj;
    let bf_rec = serde_json::json!({
        "id": "struct.BF",
        "is_union": false,
        "size_bytes": 8,
        "align_bytes": 4,
        "fields": [
            {"name": "b3", "offset_bits": 0, "bit_width": 3, "ty": u32_ty()},
            {"name": "b31", "offset_bits": 32, "bit_width": 31, "ty": u32_ty()}
        ]
    });
    let s_ptr_ty = serde_json::json!({
        "kind": "ptr",
        "pointee": {"kind": "record", "id": "struct.BF"},
        "is_const": false,
        "is_restrict": false,
        "may_alias": false
    });
    let s_ref = serde_json::json!({
        "kind": "cast",
        "cast_kind": "lvalue_to_rvalue",
        "ty": s_ptr_ty,
        "value_category": "prvalue",
        "sub": {
            "kind": "var_ref",
            "ty": s_ptr_ty,
            "value_category": "lvalue",
            "var_id": 0,
            "is_param": true,
            "param_idx": 0
        }
    });
    let bf_member = |name: &str, idx: u32, off: u64, width: u64| {
        serde_json::json!({
            "kind": "member",
            "ty": u32_ty(),
            "value_category": "lvalue",
            "base": s_ref,
            "is_arrow": true,
            "field_name": name,
            "record_id": "struct.BF",
            "field_idx": idx,
            "is_bitfield": true,
            "bit_offset": off,
            "bit_width": width,
            "field_is_signed": false
        })
    };
    let bundle = c11_bundle(
        serde_json::json!([bf_rec]),
        serde_json::json!([{
            "symbol": "bf_ops",
            "unmangled_name": "bf_ops",
            "is_definition": true,
            "return_ty": u32_ty(),
            "params": [{"name": "s", "ty": s_ptr_ty}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_int", "bits": 32}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [
                    {
                        "kind": "expr_stmt",
                        "expr": {
                            "kind": "unary_op",
                            "op": "pre_inc",
                            "ty": u32_ty(),
                            "value_category": "prvalue",
                            "sub": bf_member("b31", 1, 32, 31)
                        }
                    },
                    {
                        "kind": "return",
                        "expr": {
                            "kind": "binary_op",
                            "op": "assign",
                            "ty": u32_ty(),
                            "value_category": "prvalue",
                            "lhs": bf_member("b3", 0, 0, 3),
                            "rhs": {
                                "kind": "int_lit",
                                "ty": u32_ty(),
                                "value_category": "prvalue",
                                "value_str": "10",
                                "bits": 32,
                                "signed": false
                            }
                        }
                    }
                ]
            }
        }]),
    );
    let p = lower_bundle_json(&bundle, &Options::default()).expect("bf_ops must lower");
    let b = body(&p, "bf_ops");
    // 1. `++s->b31` (`uint32_t b31 : 31`) must promote to signed `Ty::I32`!
    assert!(
        exprs(b).iter().any(|e| matches!(e, Expr::Binary(BinOp::Add, Ty::I32, ..))),
        "31-bit unsigned bit-field increment must promote to signed int32: {b:?}"
    );
    // 2. `return (s->b3 = 10);` must write the bit-field FIRST and then read
    // back the truncated bit-field place (not return the untruncated `10`)!
    let stmts_vec: Vec<_> = stmts(b).collect();
    let store_pos = stmts_vec
        .iter()
        .position(|s| {
            matches!(s, Stmt::Assign(pl, _, Expr::ConstInt(_, _, _, 10))
                if matches!(pl.projs.last(), Some(Proj::Bitfield(_, 0, 0, 3, false))))
        })
        .expect("bit-field store of 10");
    let readback_pos = stmts_vec
        .iter()
        .position(|s| {
            matches!(s, Stmt::Assign(dst, _, Expr::ReadPlace(src, _))
                if dst.projs.is_empty()
                    && matches!(src.projs.last(), Some(Proj::Bitfield(_, 0, 0, 3, false))))
        })
        .expect("truncated bit-field readback");
    assert!(store_pos < readback_pos, "{stmts_vec:?}");
}

#[test]
fn rejects_unsequenced_nontrivial_temp_dtors() {
    let log_ty = serde_json::json!({"kind": "record", "id": "struct.Log"});
    let log_temp = |tag: i64| {
        serde_json::json!({
            "kind": "cast",
            "cast_kind": "lvalue_to_rvalue",
            "ty": i32_ty(),
            "value_category": "prvalue",
            "sub": {
                "kind": "member",
                "ty": i32_ty(),
                "value_category": "lvalue",
                "base": {
                    "kind": "materialize_temporary",
                    "ty": log_ty,
                    "value_category": "xvalue",
                    "lifetime_extended": false,
                    "sub": {
                        "kind": "bind_temporary",
                        "ty": log_ty,
                        "value_category": "prvalue",
                        "dtor_symbol": "_ZN3LogD1Ev",
                        "sub": {
                            "kind": "init_list",
                            "ty": log_ty,
                            "value_category": "prvalue",
                            "inits": [int_lit(tag)]
                        }
                    }
                },
                "is_arrow": false,
                "field_name": "tag",
                "record_id": "struct.Log",
                "field_idx": 0,
                "is_bitfield": false
            }
        })
    };
    let make = |ret_expr: serde_json::Value| {
        cxx20_bundle(
            serde_json::json!([{
                "id": "struct.Log",
                "is_union": false,
                "size_bytes": 4,
                "align_bytes": 4,
                "is_trivially_copyable": false,
                "dtor_symbol": "_ZN3LogD1Ev",
                "fields": [{"name": "tag", "offset_bits": 0, "bit_width": null, "ty": i32_ty()}]
            }]),
            serde_json::json!([
                {
                    "symbol": "_Z4testv",
                    "unmangled_name": "test",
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
                        "stmts": [{
                            "kind": "return",
                            "expr": {
                                "kind": "expr_with_cleanups",
                                "ty": i32_ty(),
                                "value_category": "prvalue",
                                "sub": ret_expr
                            }
                        }]
                    }
                },
                {
                    "symbol": "_ZN3LogD1Ev",
                    "unmangled_name": "~Log",
                    "method_kind": "dtor",
                    "is_definition": false,
                    "return_ty": {"kind": "void"},
                    "params": [{
                        "name": "this",
                        "is_this": true,
                        "ty": {
                            "kind": "ptr",
                            "pointee": log_ty,
                            "is_const": false,
                            "is_restrict": false,
                            "may_alias": false
                        }
                    }],
                    "abi_witness": {
                        "cc": "c",
                        "param_passing": [{"kind": "direct_ptr"}],
                        "return_passing": {"kind": "ignore"}
                    },
                    "body_stmt": null
                },
                {
                    "symbol": "_Z4sinkii",
                    "unmangled_name": "sink",
                    "is_definition": false,
                    "return_ty": i32_ty(),
                    "params": [{"name": "a", "ty": i32_ty()}, {"name": "b", "ty": i32_ty()}],
                    "abi_witness": {
                        "cc": "c",
                        "param_passing": [
                            {"kind": "direct_int", "bits": 32},
                            {"kind": "direct_int", "bits": 32}
                        ],
                        "return_passing": {"kind": "direct_int", "bits": 32}
                    },
                    "body_stmt": null
                }
            ]),
        )
    };
    // 1. `Log{1}.tag + Log{2}.tag`
    let add_expr = serde_json::json!({
        "kind": "binary_op",
        "op": "add",
        "ty": i32_ty(),
        "value_category": "prvalue",
        "lhs": log_temp(1),
        "rhs": log_temp(2)
    });
    assert!(matches!(
        lower_bundle_json(&make(add_expr), &Options::default()),
        Err(LowerError::UnsequencedSideEffects { .. })
    ));
    // 2. `sink(Log{1}.tag, Log{2}.tag)`
    let call_expr = serde_json::json!({
        "kind": "call",
        "ty": i32_ty(),
        "value_category": "prvalue",
        "callee_symbol": "_Z4sinkii",
        "is_indirect": false,
        "args": [log_temp(1), log_temp(2)],
        "param_is_ref": [false, false]
    });
    assert!(matches!(
        lower_bundle_json(&make(call_expr), &Options::default()),
        Err(LowerError::UnsequencedSideEffects { .. })
    ));
}
