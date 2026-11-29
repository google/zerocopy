// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Braceless `switch` and conditional compound-literal checks.

use super::*;

pub(super) fn check(i32_ptr: &serde_json::Value, addr_of_lit: &serde_json::Value) {
    // 3. Braceless `switch (x) case 0: sink(&(int){1});`
    let switch_bundle = c11_bundle(
        serde_json::json!([]),
        serde_json::json!([
            {
                "symbol": "switch_subscope",
                "unmangled_name": "switch_subscope",
                "is_definition": true,
                "return_ty": i32_ty(),
                "params": [{"name": "x", "ty": i32_ty()}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_int", "bits": 32}],
                    "return_passing": {"kind": "direct_int", "bits": 32}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [
                        {
                            "kind": "switch",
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
                            "body": {
                                "kind": "case",
                                "value_str": "0",
                                "sub": {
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
                            }
                        },
                        {"kind": "return", "expr": int_lit(0)}
                    ]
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
    let p_sw =
        lower_bundle_json(&switch_bundle, &Options::default()).expect("switch_subscope must lower");
    let b_sw = body(&p_sw, "switch_subscope");
    let sw_lit = (0..b_sw.locals.len())
        .find(|&l| b_sw.blocks.iter().any(|blk| blk.stmts.contains(&Stmt::StorageLive(l))))
        .expect("switch compound literal");
    assert_balanced_storage_on_all_paths(b_sw, sw_lit);
    let sw_ret_bb = b_sw.blocks.iter().find(|blk| blk.term == Terminator::Ret).unwrap();
    assert!(!sw_ret_bb.stmts.contains(&Stmt::StorageDead(sw_lit)), "{b_sw:?}");

    // 4. `c ? &(int){1} : 0` must fail closed.
    let cond_lit_bundle = c11_bundle(
        serde_json::json!([]),
        serde_json::json!([{
            "symbol": "cond_lit",
            "unmangled_name": "cond_lit",
            "is_definition": true,
            "return_ty": i32_ptr,
            "params": [{"name": "c", "ty": i32_ty()}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_int", "bits": 32}],
                "return_passing": {"kind": "direct_ptr"}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": {
                        "kind": "conditional",
                        "ty": i32_ptr,
                        "value_category": "prvalue",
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
                        "then_expr": addr_of_lit,
                        "else_expr": {
                            "kind": "cast",
                            "cast_kind": "null_to_pointer",
                            "ty": i32_ptr,
                            "value_category": "prvalue",
                            "sub": int_lit(0)
                        }
                    }
                }]
            }
        }]),
    );
    assert_unsupported(
        lower_bundle_json(&cond_lit_bundle, &Options::default()),
        "conditionally evaluated compound literal",
    );
}
