// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rung 1 C++20 destructor ordering and rejection pipeline tests.

use super::*;

pub(super) fn cxx_constructor_initializers_and_member_calls() {
    let p = lower_ok("cxx_counter");
    let ctor = format!("{:?}", body(&p, "_ZN7CounterC1Ev"));
    assert!(ctor.contains("Field(\"struct.Counter\", 0"), "{ctor}");
    let caller = body(&p, "_Z11counter_sumii");
    let calls: Vec<&str> = caller
        .blocks
        .iter()
        .filter_map(|b| match &b.term {
            Terminator::Call(s, ..) => Some(s.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(
        calls,
        vec!["_ZN7CounterC1Ev", "_ZN7Counter3addEi", "_ZN7Counter3addEi", "_ZNK7Counter3getEv"]
    );
}

pub(super) fn cxx_full_expression_temporary_is_destroyed_after_the_return_value() {
    use anneal_lower_cpp::ir::Stmt;
    let p = lower_ok("cxx_temp_dtor");
    let b = body(&p, "_Z9temp_dtorPi");
    let dtor_block = b
        .blocks
        .iter()
        .find(|blk| matches!(&blk.term, Terminator::Call(s, ..) if s == "_ZN6LoggerD1Ev"))
        .expect("temporary destructor call");
    assert!(
        matches!(dtor_block.stmts.last(), Some(Stmt::Assign(pl, ..)) if pl.base == 0),
        "`_0` must be written before the temporary dies: {dtor_block:?}"
    );
}

pub(super) fn cxx_break_runs_the_loop_scope_destructor() {
    let p = lower_ok("cxx_loop_raii");
    let b = body(&p, "_Z9loop_raiiiPi");
    let dtor_calls = b
        .blocks
        .iter()
        .filter(|blk| matches!(&blk.term, Terminator::Call(s, ..) if s == "_ZN6Guard2D1Ev"))
        .count();
    // One on the `break` edge, one at the end of each iteration.
    assert_eq!(dtor_calls, 2);
}

pub(super) fn cxx_rejects_virtual_calls() {
    assert_unsupported_construct("cxx_neg_virtual");
}

pub(super) fn cxx_rejects_exceptions() {
    match lower("cxx_neg_exceptions") {
        Err(LowerError::UnsupportedLangPolicy { .. }) => {}
        other => panic!("expected UnsupportedLangPolicy, got {other:?}"),
    }
}

pub(super) fn cxx_rejects_unsequenced_constructor_arguments() {
    // Foo f(++x, ++x)
    assert_unsequenced("cxx_neg_unseq_ctor");
}

pub(super) fn cxx_rejects_dialects_outside_rung1() {
    let j = edit("cxx_howmany", |v| v["lang_policy"]["lang_standard"] = "c++14".into());
    match lower_bundle_json(&j, &Options::default()) {
        Err(LowerError::UnsupportedLangPolicy { .. }) => {}
        other => panic!("expected UnsupportedLangPolicy, got {other:?}"),
    }
}

pub(super) fn cxx_rejects_undeclared_destructors() {
    let j = edit("cxx_guard", |v| {
        let f = &mut v["functions"][0]["body_stmt"]["stmts"][1];
        f["dtor_symbol"] = "<undeclared>".into();
    });
    match lower_bundle_json(&j, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { .. }) => {}
        other => panic!("expected UnsupportedConstruct, got {other:?}"),
    }
}

pub(super) fn cxx_lean_rendering_uses_the_new_constructors() {
    let lean =
        lower_bundle_json_to_lean(&fixture("cxx_bitfield_pack"), &EmitOptions::default()).unwrap();
    assert!(lean.contains("CppAbiKind.cxxItanium"));
    assert!(lean.contains("CppStmt.zeroInit"));
    assert!(lean.contains("(CppProjElem.bitfield \"struct.PacketDesc\" 2 16 14 false)"));
    assert!(lean.contains("CppExpr.bitCast"));
    let lean = lower_bundle_json_to_lean(&fixture("cxx_ref"), &EmitOptions::default()).unwrap();
    assert!(lean.contains("paramNonNull := [true]"));
}

pub(super) fn cxx_clobbering_destructor_runs_after_the_return_value_is_captured() {
    use anneal_lower_cpp::ir::Stmt;
    let p = lower_ok("cxx_clobber");
    let b = body(&p, "_Z14clobber_returni");
    let entry = &b.blocks[0];
    // `_0 = x` is the last statement before the destructor call.
    assert!(
        matches!(entry.stmts.last(), Some(Stmt::Assign(pl, _, Expr::ReadPlace(src, _)))
            if pl.base == 0 && src.base == 2),
        "{entry:?}"
    );
    assert!(matches!(&entry.term, Terminator::Call(s, ..) if s == "_ZN7ClobberD1Ev"));
}
