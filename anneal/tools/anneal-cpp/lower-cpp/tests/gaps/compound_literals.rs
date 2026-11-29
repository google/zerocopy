// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! C11 compound literal substatement lifetimes and conditional rejection.

use super::*;

#[path = "compound_literals/switch_and_cond.rs"]
mod switch_and_cond;

#[test]
fn c11_compound_literals_respect_substatement_scopes_and_reject_conditionals() {
    let i32_ptr = serde_json::json!({
        "kind": "ptr",
        "pointee": i32_ty(),
        "is_const": false,
        "is_restrict": false,
        "may_alias": false
    });
    let compound_lit = serde_json::json!({
        "kind": "compound_literal",
        "ty": i32_ty(),
        "value_category": "lvalue",
        "is_file_scope": false,
        "init": int_lit(1)
    });
    let addr_of_lit = serde_json::json!({
        "kind": "unary_op",
        "op": "addr_of",
        "ty": i32_ptr,
        "value_category": "prvalue",
        "sub": compound_lit
    });
    // 1. `if (c) p = &(int){1}; return p != 0;`
    let if_bundle = c11_bundle(
        serde_json::json!([]),
        serde_json::json!([{
            "symbol": "if_subscope",
            "unmangled_name": "if_subscope",
            "is_definition": true,
            "return_ty": i32_ty(),
            "params": [{"name": "c", "ty": i32_ty()}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_int", "bits": 32}],
                "return_passing": {"kind": "direct_int", "bits": 32}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [
                    {
                        "kind": "decl_stmt",
                        "var_id": 1,
                        "name": "p",
                        "ty": i32_ptr,
                        "init": {
                            "kind": "cast",
                            "cast_kind": "null_to_pointer",
                            "ty": i32_ptr,
                            "value_category": "prvalue",
                            "sub": int_lit(0)
                        }
                    },
                    {
                        "kind": "if",
                        "cond": {
                            "kind": "cast",
                            "cast_kind": "lvalue_to_rvalue",
                            "ty": i32_ty(),
                            "value_category": "prvalue",
                            "sub": {
                                "kind": "var_ref",
                                "ty": i32_ty(),
                                "value_category": "lvalue",
                                "var_id": 0,
                                "is_param": true,
                                "param_idx": 0
                            }
                        },
                        "then_branch": {
                            "kind": "expr_stmt",
                            "expr": {
                                "kind": "binary_op",
                                "op": "assign",
                                "ty": i32_ptr,
                                "value_category": "prvalue",
                                "lhs": {
                                    "kind": "var_ref",
                                    "ty": i32_ptr,
                                    "value_category": "lvalue",
                                    "var_id": 1,
                                    "is_param": false,
                                    "param_idx": null
                                },
                                "rhs": addr_of_lit
                            }
                        }
                    },
                    {"kind": "return", "expr": int_lit(0)}
                ]
            }
        }]),
    );
    let p_if = lower_bundle_json(&if_bundle, &Options::default()).expect("if_subscope must lower");
    let b_if = body(&p_if, "if_subscope");
    let lit_local = (0..b_if.locals.len())
        .find(|&l| b_if.locals[l].debug_name.starts_with("tmp") && b_if.locals[l].ty == Ty::I32)
        .expect("compound literal temp");
    assert_balanced_storage_on_all_paths(b_if, lit_local);
    // `StorageDead` must run in the `then` block, not the final return block.
    let ret_bb = b_if.blocks.iter().find(|blk| blk.term == Terminator::Ret).unwrap();
    assert!(!ret_bb.stmts.contains(&Stmt::StorageDead(lit_local)), "{b_if:?}");

    // 2. `while (n--) sink(&(int){1});`
    let while_bundle = c11_bundle(
        serde_json::json!([]),
        serde_json::json!([
            {
                "symbol": "while_subscope",
                "unmangled_name": "while_subscope",
                "is_definition": true,
                "return_ty": {"kind": "void"},
                "params": [{"name": "n", "ty": i32_ty()}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_int", "bits": 32}],
                    "return_passing": {"kind": "ignore"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "while",
                        "cond": {
                            "kind": "unary_op",
                            "op": "post_dec",
                            "ty": i32_ty(),
                            "value_category": "prvalue",
                            "sub": {
                                "kind": "var_ref",
                                "ty": i32_ty(),
                                "value_category": "lvalue",
                                "var_id": 0,
                                "is_param": true,
                                "param_idx": 0
                            }
                        },
                        "body": {
                            "kind": "expr_stmt",
                            "expr": {
                                "kind": "call",
                                "ty": {"kind": "void"},
                                "value_category": "prvalue",
                                "callee_symbol": "sink",
                                "is_indirect": false,
                                "args": [addr_of_lit]
                            }
                        }
                    }]
                }
            },
            {
                "symbol": "sink",
                "unmangled_name": "sink",
                "is_definition": false,
                "return_ty": {"kind": "void"},
                "params": [{"name": "p", "ty": i32_ptr}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "ignore"}
                },
                "body_stmt": null
            }
        ]),
    );
    let p_w = lower_bundle_json(&while_bundle, &Options::default()).expect("while_subscope");
    let b_w = body(&p_w, "while_subscope");
    let w_lit = (0..b_w.locals.len())
        .find(|&l| b_w.blocks.iter().any(|blk| blk.stmts.contains(&Stmt::StorageLive(l))))
        .expect("while compound literal");
    assert_balanced_storage_on_all_paths(b_w, w_lit);
    switch_and_cond::check(&i32_ptr, &addr_of_lit);
}
