// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Copy-elision for comma and conditional class initializers.

use super::*;

#[test]
fn elides_comma_and_conditional_class_initializers_and_rejects_value_copy() {
    let guard_ty = serde_json::json!({"kind": "record", "id": "struct.Guard"});
    let guard_ptr_ty = serde_json::json!({
        "kind": "ptr",
        "pointee": guard_ty,
        "is_const": false,
        "is_restrict": false,
        "may_alias": false
    });
    let records = serde_json::json!([{
        "id": "struct.Guard",
        "is_union": false,
        "size_bytes": 8,
        "align_bytes": 8,
        "is_trivially_copyable": false,
        "has_address_dependent_ctor": true,
        "dtor_symbol": "_ZN5GuardD1Ev",
        "fields": [{"name": "self_ptr", "offset_bits": 0, "bit_width": null, "ty": guard_ptr_ty}]
    }]);
    let ctor_decl = serde_json::json!({
        "symbol": "_ZN5GuardC1Ev",
        "unmangled_name": "Guard",
        "is_definition": false,
        "method_kind": "ctor",
        "return_ty": {"kind": "void"},
        "params": [{"name": "this", "is_this": true, "ty": guard_ptr_ty}],
        "abi_witness": {
            "cc": "c",
            "param_passing": [{"kind": "direct_ptr"}],
            "return_passing": {"kind": "ignore"}
        }
    });
    let dtor_decl = serde_json::json!({
        "symbol": "_ZN5GuardD1Ev",
        "unmangled_name": "~Guard",
        "is_definition": false,
        "method_kind": "dtor",
        "return_ty": {"kind": "void"},
        "params": [{"name": "this", "is_this": true, "ty": guard_ptr_ty}],
        "abi_witness": {
            "cc": "c",
            "param_passing": [{"kind": "direct_ptr"}],
            "return_passing": {"kind": "ignore"}
        }
    });
    let make_guard = serde_json::json!({
        "kind": "bind_temporary",
        "ty": guard_ty,
        "value_category": "prvalue",
        "dtor_symbol": "_ZN5GuardD1Ev",
        "sub": {
            "kind": "construct",
            "ty": guard_ty,
            "value_category": "prvalue",
            "ctor_symbol": "_ZN5GuardC1Ev",
            "record_id": "struct.Guard",
            "is_trivial": false,
            "is_copy_or_move": false,
            "is_default": true,
            "zero_init": false,
            "construction_kind": "complete",
            "param_is_ref": [],
            "args": []
        }
    });
    // 1. `Guard g = (0, Guard()); Guard h = c ? Guard() : Guard();` must elide
    // directly into `g` and `h` (zero record `Stmt::Assign`s, exactly 2 dtor
    // calls on exit for `h` then `g`).
    let ok_bundle = cxx20_bundle(
        records.clone(),
        serde_json::json!([
            ctor_decl,
            dtor_decl,
            {
                "symbol": "_Z4initb",
                "unmangled_name": "init",
                "is_definition": true,
                "return_ty": i32_ty(),
                "params": [{"name": "c", "ty": {"kind": "bool"}}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "extend_int", "bits": 1, "sign_ext": false}],
                    "return_passing": {"kind": "direct_int", "bits": 32}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [
                        {
                            "kind": "decl_stmt",
                            "var_id": 0,
                            "name": "g",
                            "ty": guard_ty,
                            "dtor_symbol": "_ZN5GuardD1Ev",
                            "init": {
                                "kind": "expr_with_cleanups",
                                "ty": guard_ty,
                                "value_category": "prvalue",
                                "sub": {
                                    "kind": "binary_op",
                                    "op": "comma",
                                    "ty": guard_ty,
                                    "value_category": "prvalue",
                                    "lhs": int_lit(0),
                                    "rhs": make_guard
                                }
                            }
                        },
                        {
                            "kind": "decl_stmt",
                            "var_id": 1,
                            "name": "h",
                            "ty": guard_ty,
                            "dtor_symbol": "_ZN5GuardD1Ev",
                            "init": {
                                "kind": "expr_with_cleanups",
                                "ty": guard_ty,
                                "value_category": "prvalue",
                                "sub": {
                                    "kind": "conditional",
                                    "ty": guard_ty,
                                    "value_category": "prvalue",
                                    "cond": {
                                        "kind": "cast",
                                        "cast_kind": "lvalue_to_rvalue",
                                        "ty": {"kind": "bool"},
                                        "value_category": "prvalue",
                                        "sub": {
                                            "kind": "var_ref",
                                            "var_id": 99,
                                            "is_param": true,
                                            "param_idx": 0,
                                            "ty": {"kind": "bool"},
                                            "value_category": "lvalue"
                                        }
                                    },
                                    "then_expr": make_guard,
                                    "else_expr": make_guard
                                }
                            }
                        },
                        {"kind": "return", "expr": int_lit(0)}
                    ]
                }
            }
        ]),
    );
    let p = lower_bundle_json(&ok_bundle, &Options { entry: Some("_Z4initb".into()) })
        .expect("comma and conditional guaranteed copy elision must lower in place");
    let b = body(&p, "_Z4initb");
    let record_assigns =
        stmts(b).filter(|s| matches!(s, Stmt::Assign(_, Ty::Record(_), _))).count();
    assert_eq!(record_assigns, 0, "no bitwise record copies may be emitted: {b:?}");
    let dtor_calls = b
        .blocks
        .iter()
        .filter(|blk| matches!(&blk.term, Terminator::Call(sym, ..) if sym == "_ZN5GuardD1Ev"))
        .count();
    assert_eq!(dtor_calls, 2, "expected exactly 2 scope-exit destructor calls (g and h): {b:?}");

    // 2. Attempting to copy `Guard` by value via `LvalueToRvalue` into an
    // initializer must fail closed (`not_copyable`).
    let copy_bundle = cxx20_bundle(
        records,
        serde_json::json!([
            ctor_decl,
            dtor_decl,
            {
                "symbol": "_Z8bad_copyv",
                "unmangled_name": "bad_copy",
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
                            "name": "g1",
                            "ty": guard_ty,
                            "dtor_symbol": "_ZN5GuardD1Ev",
                            "init": make_guard
                        },
                        {
                            "kind": "decl_stmt",
                            "var_id": 1,
                            "name": "g2",
                            "ty": guard_ty,
                            "dtor_symbol": "_ZN5GuardD1Ev",
                            "init": {
                                "kind": "cast",
                                "cast_kind": "lvalue_to_rvalue",
                                "ty": guard_ty,
                                "value_category": "prvalue",
                                "sub": {
                                    "kind": "var_ref",
                                    "var_id": 0,
                                    "is_param": false,
                                    "ty": guard_ty,
                                    "value_category": "lvalue"
                                }
                            }
                        },
                        {"kind": "return", "expr": int_lit(0)}
                    ]
                }
            }
        ]),
    );
    let err = lower_bundle_json(&copy_bundle, &Options { entry: Some("_Z8bad_copyv".into()) })
        .unwrap_err();
    assert!(
        matches!(err, LowerError::UnsupportedConstruct { .. }),
        "expected bitwise copy of non-copyable Guard to fail closed, got {err:?}"
    );
}
