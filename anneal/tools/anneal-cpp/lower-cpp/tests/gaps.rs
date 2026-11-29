// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Constructs that real C11 and C++20 code needs beyond the first two rungs:
//! comparisons used as `int`, brace initializers and compound literals,
//! read-only static locals, externalized callees, block-scope lifetimes,
//! `std::nullptr_t`, and `--entry` reachability. Every fixture is captured
//! from `tests/fixtures/src/` as described in `README.md`.

#![recursion_limit = "256"]

use std::path::PathBuf;

use anneal_lower_cpp::{
    ir::{BinOp, Body, Expr, Program, Sign, Stmt, Terminator, Ty, Width},
    lower_bundle_json, LowerError, Options,
};

fn fixture(name: &str) -> String {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/fixtures/{name}.json"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("missing fixture {name}.json: {e}"))
}

fn lower_entry(name: &str, entry: Option<&str>) -> Result<Program, LowerError> {
    lower_bundle_json(&fixture(name), &Options { entry: entry.map(str::to_owned) })
}

fn lower_ok(name: &str) -> Program {
    lower_entry(name, None).unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn body<'p>(p: &'p Program, symbol: &str) -> &'p Body {
    p.bodies.iter().find(|b| b.identity == symbol).unwrap_or_else(|| panic!("no body `{symbol}`"))
}

fn local(b: &Body, name: &str) -> usize {
    b.locals
        .iter()
        .position(|l| l.debug_name == name)
        .unwrap_or_else(|| panic!("no local `{name}`"))
}

/// Every expression in `b`, including subexpressions.
fn exprs(b: &Body) -> Vec<&Expr> {
    fn walk<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
        out.push(e);
        match e {
            Expr::ConstInt(..)
            | Expr::ConstBool(_)
            | Expr::NullPtr(_)
            | Expr::ReadPlace(..)
            | Expr::AddrOf(..) => {}
            Expr::Unary(_, _, a)
            | Expr::IntCast(.., a)
            | Expr::IntToBool(a)
            | Expr::BoolToInt(_, _, a)
            | Expr::PtrCast(_, a)
            | Expr::BitCast(_, _, a) => walk(a, out),
            Expr::Binary(_, _, a, c) | Expr::PtrAdd(_, _, a, c) => {
                walk(a, out);
                walk(c, out);
            }
        }
    }
    let mut out = Vec::new();
    for blk in &b.blocks {
        for s in &blk.stmts {
            if let Stmt::Assign(_, _, e) = s {
                walk(e, &mut out);
            }
        }
        match &blk.term {
            Terminator::Branch(c, ..) => walk(c, &mut out),
            Terminator::Call(_, args, ..) => args.iter().for_each(|a| walk(a, &mut out)),
            _ => {}
        }
    }
    out
}

fn stmts(b: &Body) -> impl Iterator<Item = &Stmt> {
    b.blocks.iter().flat_map(|blk| blk.stmts.iter())
}

fn storage_dead_count(b: &Body, l: usize) -> usize {
    stmts(b).filter(|s| matches!(s, Stmt::StorageDead(x) if *x == l)).count()
}

fn is_cmp(op: &BinOp) -> bool {
    matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
}

#[track_caller]
fn assert_unsupported(r: Result<Program, LowerError>, needle: &str) {
    match r {
        Err(LowerError::UnsupportedConstruct { detail }) if detail.contains(needle) => {}
        other => panic!("expected UnsupportedConstruct mentioning `{needle}`, got {other:?}"),
    }
}

/// Edits the first `decl_stmt` named `name` in the fixture.
fn edit_decl(fixture_name: &str, name: &str, f: impl Fn(&mut serde_json::Value)) -> String {
    fn find<'v>(v: &'v mut serde_json::Value, name: &str) -> Option<&'v mut serde_json::Value> {
        let is_decl = v.get("kind").and_then(|k| k.as_str()) == Some("decl_stmt")
            && v.get("name").and_then(|n| n.as_str()) == Some(name);
        if is_decl {
            return Some(v);
        }
        match v {
            serde_json::Value::Object(m) => m.values_mut().find_map(|c| find(c, name)),
            serde_json::Value::Array(a) => a.iter_mut().find_map(|c| find(c, name)),
            _ => None,
        }
    }
    let mut v: serde_json::Value = serde_json::from_str(&fixture(fixture_name)).unwrap();
    f(find(&mut v, name).unwrap_or_else(|| panic!("no declaration `{name}`")));
    v.to_string()
}

// --------------------- Gate-2 Round 1 regressions --------------------------

fn c11_bundle(records: serde_json::Value, functions: serde_json::Value) -> String {
    serde_json::json!({
        "schema_version": 1,
        "tu_main_file": "synthetic.c",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": false,
            "lang_standard": "c11",
            "pointer_width_bits": 64,
            "char_is_signed": true,
            "strict_aliasing": false,
            "signed_overflow": "iso_ub",
            "exceptions_enabled": false,
            "fast_math": false
        },
        "records": records,
        "functions": functions
    })
    .to_string()
}

fn cxx20_bundle(records: serde_json::Value, functions: serde_json::Value) -> String {
    serde_json::json!({
        "schema_version": 1,
        "tu_main_file": "synthetic.cc",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "char_is_signed": true,
            "strict_aliasing": false,
            "signed_overflow": "iso_ub",
            "exceptions_enabled": false,
            "fast_math": false
        },
        "records": records,
        "functions": functions
    })
    .to_string()
}

fn i32_ty() -> serde_json::Value {
    serde_json::json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false})
}

fn u32_ty() -> serde_json::Value {
    serde_json::json!({"kind": "int", "bits": 32, "signed": false, "is_char_like": false})
}

fn int_lit(v: i64) -> serde_json::Value {
    serde_json::json!({
        "kind": "int_lit",
        "ty": i32_ty(),
        "value_category": "prvalue",
        "value_str": v.to_string(),
        "bits": 32,
        "signed": true
    })
}

/// Checks that every root-to-return path through `b` executes `StorageLive(l)`
/// and `StorageDead(l)` in strict 1-to-1 alternation (never live twice, never
/// dead without being live).
fn assert_balanced_storage_on_all_paths(b: &Body, l: usize) {
    fn dfs(b: &Body, bb: usize, mut live: bool, l: usize, path: &mut Vec<usize>) {
        for s in &b.blocks[bb].stmts {
            match s {
                Stmt::StorageLive(x) if *x == l => {
                    assert!(!live, "double StorageLive(_{l}) along {path:?} -> bb{bb}: {b:?}");
                    live = true;
                }
                Stmt::StorageDead(x) if *x == l => {
                    assert!(live, "unpaired StorageDead(_{l}) along {path:?} -> bb{bb}: {b:?}");
                    live = false;
                }
                _ => {}
            }
        }
        path.push(bb);
        let succs = match &b.blocks[bb].term {
            Terminator::Goto(t) => vec![*t],
            Terminator::Branch(_, t, f) => vec![*t, *f],
            Terminator::Call(_, _, _, n) => vec![*n],
            Terminator::Ret => {
                assert!(!live, "_{l} still live at Ret along {path:?}: {b:?}");
                path.pop();
                return;
            }
            Terminator::Unreachable => {
                path.pop();
                return;
            }
        };
        for nx in succs {
            // Unroll back-edges at most twice (0, 1, and 2 loop iterations).
            if path.iter().filter(|&&p| p == nx).count() <= 2 {
                dfs(b, nx, live, l, path);
            }
        }
        path.pop();
    }
    dfs(b, b.entry_block, false, l, &mut Vec::new());
}

#[path = "gaps/bitfields_and_temp_dtors.rs"]
mod bitfields_and_temp_dtors;
#[path = "gaps/c11_and_boundaries.rs"]
mod c11_and_boundaries;
#[path = "gaps/class_array_and_union_dtors.rs"]
mod class_array_and_union_dtors;
#[path = "gaps/comma_conditional_elision.rs"]
mod comma_conditional_elision;
#[path = "gaps/compound_literals.rs"]
mod compound_literals;
#[path = "gaps/for_init_and_static_ref.rs"]
mod for_init_and_static_ref;
#[path = "gaps/lvalue_assign_and_dialects.rs"]
mod lvalue_assign_and_dialects;
#[path = "gaps/records_and_initializers.rs"]
mod records_and_initializers;
#[path = "gaps/storage_and_static_const.rs"]
mod storage_and_static_const;
