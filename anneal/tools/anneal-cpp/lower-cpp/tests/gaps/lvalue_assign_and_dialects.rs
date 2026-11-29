// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Trivial lvalue assignment, C dialect allowlist, and volatile global reads.

use super::*;

#[test]
fn cxx_lvalue_trivial_assign_lowers_without_declared_operator_callee() {
    // `c = (a = b); return (a = b).x;` with `Pair::operator=` omitted from
    // `bundle.functions` (as `anneal-clang-dump` emits trivial assignments).
    let pair_ty = serde_json::json!({"kind": "record", "id": "struct.Pair"});
    let var = |id: u32| {
        serde_json::json!({
            "kind": "var_ref",
            "ty": pair_ty,
            "value_category": "lvalue",
            "var_id": id,
            "is_param": false,
            "param_idx": null,
            "is_ref_binding": false
        })
    };
    let triv_assign = |lhs: serde_json::Value, rhs: serde_json::Value| {
        serde_json::json!({
            "kind": "call",
            "ty": pair_ty,
            "value_category": "lvalue",
            "callee_symbol": "_ZN4PairaSERKS_",
            "is_indirect": false,
            "implicit_object": lhs,
            "implicit_object_is_ptr": false,
            "args": [rhs],
            "param_is_ref": [true],
            "returns_ref": true,
            "trivial_assign": true
        })
    };
    let init_pair = |x: i64| {
        serde_json::json!({
            "kind": "init_list",
            "ty": pair_ty,
            "value_category": "prvalue",
            "inits": [int_lit(x)]
        })
    };
    let bundle = cxx20_bundle(
        serde_json::json!([{
            "id": "struct.Pair",
            "is_union": false,
            "size_bytes": 4,
            "align_bytes": 4,
            "is_trivially_copyable": true,
            "fields": [{"name": "x", "offset_bits": 0, "bit_width": null, "ty": i32_ty()}]
        }]),
        serde_json::json!([{
            "symbol": "_Z12chain_assignv",
            "unmangled_name": "chain_assign",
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
                    {"kind": "decl_stmt", "var_id": 0, "name": "a", "ty": pair_ty, "init": init_pair(1)},
                    {"kind": "decl_stmt", "var_id": 1, "name": "b", "ty": pair_ty, "init": init_pair(2)},
                    {"kind": "decl_stmt", "var_id": 2, "name": "c", "ty": pair_ty, "init": init_pair(3)},
                    {
                        "kind": "expr_stmt",
                        "expr": triv_assign(var(2), triv_assign(var(0), var(1)))
                    },
                    {
                        "kind": "return",
                        "expr": {
                            "kind": "cast",
                            "cast_kind": "lvalue_to_rvalue",
                            "ty": i32_ty(),
                            "value_category": "prvalue",
                            "sub": {
                                "kind": "member",
                                "ty": i32_ty(),
                                "value_category": "lvalue",
                                "base": triv_assign(var(0), var(1)),
                                "is_arrow": false,
                                "field_name": "x",
                                "record_id": "struct.Pair",
                                "field_idx": 0,
                                "is_bitfield": false
                            }
                        }
                    }
                ]
            }
        }]),
    );
    let p = lower_bundle_json(&bundle, &Options::default())
        .expect("lvalue trivial operator= must lower without _ZN4PairaSERKS_ in bundle.functions");
    let b = body(&p, "_Z12chain_assignv");
    let record_copies = stmts(b)
        .filter(|s| matches!(s, Stmt::Assign(_, Ty::Record(r), _) if r == "struct.Pair"))
        .count();
    // `a = b` -> `c = a` -> `a = b` before `.x` = 3 record copies.
    assert_eq!(record_copies, 3, "{b:?}");
}

// --------------------- Gate-2 Round 2 regressions --------------------------

#[test]
fn rejects_non_c11_c_dialects_and_admits_c11_gnu11() {
    let fns = serde_json::json!([{
        "symbol": "f",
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
            "stmts": [{"kind": "return", "expr": int_lit(0)}]
        }
    }]);
    for ok_std in ["c11", "gnu11"] {
        let mut v: serde_json::Value =
            serde_json::from_str(&c11_bundle(serde_json::json!([]), fns.clone())).unwrap();
        v["lang_policy"]["lang_standard"] = ok_std.into();
        lower_bundle_json(&v.to_string(), &Options::default())
            .unwrap_or_else(|e| panic!("expected {ok_std} to lower, got {e}"));
    }
    for bad_std in ["c89", "c99", "gnu99", "c17", "gnu17", "c23", "objc:c11", "opencl:c11"] {
        let mut v: serde_json::Value =
            serde_json::from_str(&c11_bundle(serde_json::json!([]), fns.clone())).unwrap();
        v["lang_policy"]["lang_standard"] = bad_std.into();
        let err = lower_bundle_json(&v.to_string(), &Options::default()).unwrap_err();
        assert!(
            matches!(err, LowerError::UnsupportedLangPolicy { .. }),
            "expected UnsupportedLangPolicy for {bad_std}, got {err:?}"
        );
    }
}

#[test]
fn rejects_volatile_global_read_under_lvalue_to_rvalue() {
    let make_global_read = |global_ty: serde_json::Value| {
        c11_bundle(
            serde_json::json!([]),
            serde_json::json!([{
                "symbol": "read_g",
                "unmangled_name": "read_g",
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
                            "kind": "cast",
                            "cast_kind": "lvalue_to_rvalue",
                            "ty": i32_ty(),
                            "value_category": "prvalue",
                            "sub": {
                                "kind": "global_ref",
                                "symbol": "g",
                                "ty": global_ty,
                                "value_category": "lvalue"
                            }
                        }
                    }]
                }
            }]),
        )
    };
    let vol_err = lower_bundle_json(
        &make_global_read(serde_json::json!({"kind": "unsupported", "desc": "volatile int"})),
        &Options::default(),
    )
    .unwrap_err();
    assert!(
        matches!(&vol_err, LowerError::UnsupportedConstruct { detail } if detail.contains("volatile")),
        "expected volatile global read rejection, got {vol_err:?}"
    );
    let mismatch_err =
        lower_bundle_json(&make_global_read(u32_ty()), &Options::default()).unwrap_err();
    assert!(
        matches!(mismatch_err, LowerError::Malformed { .. }),
        "expected type mismatch rejection, got {mismatch_err:?}"
    );
}
