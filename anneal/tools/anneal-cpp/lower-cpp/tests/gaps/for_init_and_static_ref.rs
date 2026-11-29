// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `for`-init/label declaration scopes and static-const reference rejection.

use super::*;

#[test]
fn decl_group_in_for_init_and_label_keeps_locals_live_until_scope_exit() {
    // `for (int i = 0, j = 3; i < j; ) { lbl: int a = i, b = j; return a + b; }`
    let var_rval = |id: u32| {
        serde_json::json!({
            "kind": "cast",
            "cast_kind": "lvalue_to_rvalue",
            "ty": i32_ty(),
            "value_category": "prvalue",
            "sub": {
                "kind": "var_ref",
                "var_id": id,
                "is_param": false,
                "ty": i32_ty(),
                "value_category": "lvalue"
            }
        })
    };
    let bundle = c11_bundle(
        serde_json::json!([]),
        serde_json::json!([{
            "symbol": "sum_pair",
            "unmangled_name": "sum_pair",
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
                        "kind": "for",
                        "init": {
                            "kind": "decl_group",
                            "decls": [
                                {"kind": "decl_stmt", "var_id": 0, "name": "i", "ty": i32_ty(), "init": int_lit(1)},
                                {"kind": "decl_stmt", "var_id": 1, "name": "j", "ty": i32_ty(), "init": int_lit(4)}
                            ]
                        },
                        "cond": {
                            "kind": "binary_op",
                            "op": "lt",
                            "ty": i32_ty(),
                            "value_category": "prvalue",
                            "lhs": var_rval(0),
                            "rhs": var_rval(1)
                        },
                        "body": {
                            "kind": "compound",
                            "stmts": [
                                {
                                    "kind": "label",
                                    "label": "lbl",
                                    "sub": {
                                        "kind": "decl_group",
                                        "decls": [
                                            {"kind": "decl_stmt", "var_id": 2, "name": "a", "ty": i32_ty(), "init": var_rval(0)},
                                            {"kind": "decl_stmt", "var_id": 3, "name": "b", "ty": i32_ty(), "init": var_rval(1)}
                                        ]
                                    }
                                },
                                {
                                    "kind": "return",
                                    "expr": {
                                        "kind": "binary_op",
                                        "op": "add",
                                        "ty": i32_ty(),
                                        "value_category": "prvalue",
                                        "lhs": var_rval(2),
                                        "rhs": var_rval(3)
                                    }
                                }
                            ]
                        }
                    },
                    {"kind": "return", "expr": int_lit(0)}
                ]
            }
        }]),
    );
    let p = lower_bundle_json(&bundle, &Options::default())
        .expect("decl_group in for-init and label must lower cleanly");
    let b = body(&p, "sum_pair");
    // Entry block bb0 initializes `i` (local 1) and `j` (local 2) and must
    // NOT emit `StorageDead(1)` or `StorageDead(2)` before the loop header.
    for s in &b.blocks[0].stmts {
        assert!(
            !matches!(s, Stmt::StorageDead(1 | 2)),
            "for-init decl_group prematurely killed loop variable in bb0: {b:?}"
        );
    }
    // Likewise, inside the labeled block before `return a + b`, `a` (local 3)
    // and `b` (local 4) must remain live until `return` cleans up scopes.
    let ret_bb = b
        .blocks
        .iter()
        .find(|blk| matches!(blk.term, Terminator::Ret) && blk.stmts.len() >= 5)
        .expect("expected return block reading a and b");
    let assign_ret_pos = ret_bb
        .stmts
        .iter()
        .position(|s| matches!(s, Stmt::Assign(pl, ..) if pl.base == 0))
        .expect("assign to _0");
    for s in &ret_bb.stmts[..assign_ret_pos] {
        assert!(
            !matches!(s, Stmt::StorageDead(3 | 4)),
            "labeled decl_group prematurely killed local before return read: {ret_bb:?}"
        );
    }
}

#[test]
fn returned_reference_to_static_const_fails_closed() {
    // Returning a C++ reference (directly or via `?:`) to a function-local
    // `static const` variable escapes its address and must fail closed instead
    // of hoisting to a stack local.
    let ref_ty = serde_json::json!({
        "kind": "ref",
        "pointee": i32_ty(),
        "is_const": true,
        "is_rvalue": false,
        "may_alias": false
    });
    for ret_expr in [
        serde_json::json!({
            "kind": "var_ref",
            "var_id": 0,
            "is_param": false,
            "ty": i32_ty(),
            "value_category": "lvalue"
        }),
        serde_json::json!({
            "kind": "conditional",
            "ty": i32_ty(),
            "value_category": "lvalue",
            "cond": {"kind": "bool_lit", "value": true, "ty": {"kind": "bool"}, "value_category": "prvalue"},
            "then_expr": {
                "kind": "var_ref",
                "var_id": 0,
                "is_param": false,
                "ty": i32_ty(),
                "value_category": "lvalue"
            },
            "else_expr": {
                "kind": "var_ref",
                "var_id": 1,
                "is_param": true,
                "param_idx": 0,
                "is_ref_binding": true,
                "ty": i32_ty(),
                "value_category": "lvalue"
            }
        }),
    ] {
        let bundle = cxx20_bundle(
            serde_json::json!([]),
            serde_json::json!([{
                "symbol": "_Z5get_kRKi",
                "unmangled_name": "get_k",
                "is_definition": true,
                "return_ty": ref_ty,
                "params": [{"name": "other", "ty": ref_ty}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [
                        {
                            "kind": "decl_stmt",
                            "var_id": 0,
                            "name": "k",
                            "ty": i32_ty(),
                            "is_static_const": true,
                            "init": int_lit(42)
                        },
                        {"kind": "return", "expr": ret_expr}
                    ]
                }
            }]),
        );
        let err = lower_bundle_json(&bundle, &Options::default()).unwrap_err();
        assert!(
            matches!(err, LowerError::UnsupportedConstruct { .. }),
            "expected returned reference to static const local to fail closed, got {err:?}"
        );
    }
}
