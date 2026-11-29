// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Non-trivially-copyable `this` rejection and self-referential initializers.

use super::*;

#[test]
fn rejects_by_value_record_observing_this() {
    let sp_ty = serde_json::json!({"kind": "record", "id": "struct.SelfPtr"});
    let sp_ptr = serde_json::json!({
        "kind": "ptr",
        "pointee": sp_ty,
        "is_const": false,
        "is_restrict": false,
        "may_alias": false
    });
    let make_bundle = |has_flag: bool, include_ctor_body: bool| {
        let mut funcs = vec![serde_json::json!({
            "symbol": "_Z4makev",
            "unmangled_name": "make",
            "is_definition": true,
            "return_ty": sp_ty,
            "params": [],
            "abi_witness": {
                "cc": "c",
                "param_passing": [],
                "return_passing": {"kind": "direct_ptr"}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": {
                        "kind": "construct",
                        "ty": sp_ty,
                        "value_category": "prvalue",
                        "ctor_symbol": "_ZN7SelfPtrC1Ev",
                        "record_id": "struct.SelfPtr",
                        "is_trivial": false,
                        "is_default": true,
                        "construction_kind": "complete",
                        "args": [],
                        "param_is_ref": []
                    }
                }]
            }
        })];
        funcs.push(serde_json::json!({
            "symbol": "_ZN7SelfPtrC1Ev",
            "unmangled_name": "SelfPtr",
            "method_kind": "ctor",
            "is_trivial": false,
            "is_definition": include_ctor_body,
            "return_ty": {"kind": "void"},
            "params": [{"name": "this", "ty": sp_ptr, "is_this": true}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "ignore"}
            },
            "ctor_inits": if include_ctor_body {
                serde_json::json!([{
                    "kind": "field",
                    "record_id": "struct.SelfPtr",
                    "field_idx": 0,
                    "init": {
                        "kind": "cxx_this",
                        "ty": sp_ptr,
                        "value_category": "prvalue"
                    }
                }])
            } else {
                serde_json::json!([])
            },
            "body_stmt": if include_ctor_body {
                serde_json::json!({"kind": "compound", "stmts": []})
            } else {
                serde_json::Value::Null
            }
        }));
        cxx20_bundle(
            serde_json::json!([{
                "id": "struct.SelfPtr",
                "is_union": false,
                "size_bytes": 8,
                "align_bytes": 8,
                "is_trivially_copyable": true,
                "has_address_dependent_ctor": has_flag,
                "fields": [{"name": "self", "offset_bits": 0, "bit_width": null, "ty": sp_ptr}]
            }]),
            serde_json::Value::Array(funcs),
        )
    };
    // Caught by `ctor_observes_this` even when `has_address_dependent_ctor` is
    // false.
    assert_unsupported(
        lower_bundle_json(&make_bundle(false, true), &Options::default()),
        "address-dependent constructor",
    );
    // Caught when a non-trivial constructor is bodiless (external).
    assert_unsupported(
        lower_bundle_json(&make_bundle(false, false), &Options::default()),
        "address-dependent constructor",
    );
    // Caught by `has_address_dependent_ctor` from `anneal-clang-dump`.
    assert_unsupported(
        lower_bundle_json(&make_bundle(true, true), &Options::default()),
        "address-dependent constructor",
    );
}

#[test]
fn self_referential_partial_initializers_do_not_upfront_zero_init() {
    use anneal_lower_cpp::ir::Proj;
    let s_ty = serde_json::json!({"kind": "record", "id": "struct.Pair2"});
    let arr_ty = serde_json::json!({"kind": "array", "elem": i32_ty(), "len": 3});
    let bundle = c11_bundle(
        serde_json::json!([{
            "id": "struct.Pair2",
            "is_union": false,
            "size_bytes": 8,
            "align_bytes": 4,
            "fields": [
                {"name": "x", "offset_bits": 0, "bit_width": null, "ty": i32_ty()},
                {"name": "y", "offset_bits": 32, "bit_width": null, "ty": i32_ty()}
            ]
        }]),
        serde_json::json!([{
            "symbol": "self_init",
            "unmangled_name": "self_init",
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
                        "ty": s_ty,
                        "init": {
                            "kind": "init_list",
                            "ty": s_ty,
                            "value_category": "prvalue",
                            "inits": [
                                {
                                    "kind": "cast",
                                    "cast_kind": "lvalue_to_rvalue",
                                    "ty": i32_ty(),
                                    "value_category": "prvalue",
                                    "sub": {
                                        "kind": "member",
                                        "ty": i32_ty(),
                                        "value_category": "lvalue",
                                        "base": {
                                            "kind": "var_ref",
                                            "ty": s_ty,
                                            "value_category": "lvalue",
                                            "var_id": 0,
                                            "is_param": false,
                                            "param_idx": null
                                        },
                                        "is_arrow": false,
                                        "field_name": "y",
                                        "record_id": "struct.Pair2",
                                        "field_idx": 1,
                                        "is_bitfield": false
                                    }
                                },
                                {
                                    "kind": "implicit_value_init",
                                    "ty": i32_ty(),
                                    "value_category": "prvalue"
                                }
                            ]
                        }
                    },
                    {
                        "kind": "decl_stmt",
                        "var_id": 1,
                        "name": "a",
                        "ty": arr_ty,
                        "init": {
                            "kind": "init_list",
                            "ty": arr_ty,
                            "value_category": "prvalue",
                            "array_filler": {
                                "kind": "implicit_value_init",
                                "ty": i32_ty(),
                                "value_category": "prvalue"
                            },
                            "inits": [
                                int_lit(1),
                                {
                                    "kind": "cast",
                                    "cast_kind": "lvalue_to_rvalue",
                                    "ty": i32_ty(),
                                    "value_category": "prvalue",
                                    "sub": {
                                        "kind": "array_subscript",
                                        "ty": i32_ty(),
                                        "value_category": "lvalue",
                                        "base": {
                                            "kind": "cast",
                                            "cast_kind": "array_to_pointer_decay",
                                            "ty": {
                                                "kind": "ptr",
                                                "pointee": i32_ty(),
                                                "is_const": false,
                                                "is_restrict": false,
                                                "may_alias": false
                                            },
                                            "value_category": "prvalue",
                                            "sub": {
                                                "kind": "var_ref",
                                                "ty": arr_ty,
                                                "value_category": "lvalue",
                                                "var_id": 1,
                                                "is_param": false,
                                                "param_idx": null
                                            }
                                        },
                                        "idx": int_lit(2)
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
    let p = lower_bundle_json(&bundle, &Options::default()).expect("self_init must lower");
    let b = body(&p, "self_init");
    let s_loc = local(b, "s");
    let a_loc = local(b, "a");
    let stmts_vec: Vec<_> = stmts(b).collect();

    // No whole-object `ZeroInit(s)` or `ZeroInit(a)` may exist!
    assert!(
        !stmts_vec
            .iter()
            .any(|st| matches!(st, Stmt::ZeroInit(pl, _) if pl.projs.is_empty() && (pl.base == s_loc || pl.base == a_loc))),
        "whole-object ZeroInit would mask uninitialized self-read UB: {stmts_vec:?}"
    );
    // `s.x = s.y` must execute BEFORE `ZeroInit(s.y)`!
    let sx_assign = stmts_vec
        .iter()
        .position(|st| {
            matches!(st, Stmt::Assign(pl, _, Expr::ReadPlace(rp, _))
                if pl.base == s_loc
                    && matches!(pl.projs.as_slice(), [Proj::Field(_, 0, _)])
                    && rp.base == s_loc
                    && matches!(rp.projs.as_slice(), [Proj::Field(_, 1, _)]))
        })
        .expect("s.x = s.y");
    let sy_zero = stmts_vec
        .iter()
        .position(|st| {
            matches!(st, Stmt::ZeroInit(pl, _)
                if pl.base == s_loc && matches!(pl.projs.as_slice(), [Proj::Field(_, 1, _)]))
        })
        .expect("ZeroInit(s.y)");
    assert!(sx_assign < sy_zero, "{stmts_vec:?}");

    // `a[1] = a[2]` must execute BEFORE `ZeroInit(a[2])`!
    let a1_assign = stmts_vec
        .iter()
        .position(|st| {
            matches!(st, Stmt::Assign(pl, _, Expr::ReadPlace(rp, _))
                if pl.base == a_loc && rp.base == a_loc)
        })
        .expect("a[1] = a[2]");
    let a2_zero = stmts_vec
        .iter()
        .position(|st| matches!(st, Stmt::ZeroInit(pl, _) if pl.base == a_loc))
        .expect("ZeroInit(a[2])");
    assert!(a1_assign < a2_zero, "{stmts_vec:?}");
}
