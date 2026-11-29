// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rung 1 C++20 (`-fno-exceptions`) pipeline tests.

use super::*;

// ------------------- Rung 1: C++20 (-fno-exceptions) -------------------

fn body<'p>(p: &'p Program, symbol: &str) -> &'p anneal_lower_cpp::ir::Body {
    p.bodies.iter().find(|b| b.identity == symbol).unwrap_or_else(|| panic!("no body `{symbol}`"))
}

fn lower_ok(name: &str) -> Program {
    lower(name).unwrap_or_else(|e| panic!("{name}: {e}"))
}

#[track_caller]
fn assert_unsupported_construct(name: &str) {
    match lower(name) {
        Err(LowerError::UnsupportedConstruct { .. }) => {}
        other => panic!("{name}: expected UnsupportedConstruct, got {other:?}"),
    }
}

#[test]
fn cxx_instantiated_howmany_lowers_with_itanium_abi() {
    let p = lower_ok("cxx_howmany");
    let b = body(&p, "_Z7HowManyImET_S0_S0_");
    assert!(b.sig.abi_cxx);
    assert_eq!(b.sig.params.len(), 2);
    let text = format!("{b:?}");
    assert!(text.contains("Binary(Div"), "{text}");
    assert!(text.contains("Binary(Add"), "{text}");
}

#[test]
fn cxx_roundup_calls_the_howmany_specialization() {
    let p = lower_ok("cxx_roundup");
    let b = body(&p, "_Z7RoundUpImET_S0_S0_");
    assert!(b
        .blocks
        .iter()
        .any(|blk| matches!(&blk.term, Terminator::Call(s, ..) if s == "_Z7HowManyImET_S0_S0_")));
    body(&p, "_Z7HowManyImET_S0_S0_");
}

#[test]
fn cxx_bitmask_specialization_lowers() {
    let p = lower_ok("cxx_bitmask");
    let text = format!("{:?}", body(&p, "_Z7BitmaskImET_j"));
    assert!(text.contains("Binary(Shl"), "{text}");
    assert!(text.contains("Unary(BitNot"), "{text}");
}

#[test]
fn cxx_guard_return_slot_is_initialized_before_the_destructor_runs() {
    use anneal_lower_cpp::ir::Stmt;
    let p = lower_ok("cxx_guard");
    let b = body(&p, "_Z12guard_returniPi");
    // Locals: _0 return, _1 v, _2 log, _3 x, _4 g.
    let (x, g) = (3, 4);
    let entry = &b.blocks[0];
    let assigns: Vec<usize> = entry
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Assign(pl, ..) if pl.projs.is_empty() => Some(pl.base),
            _ => None,
        })
        .collect();
    // `x = v`, then `x = 42`, then `_0 = x` last, all while `g` is alive.
    assert_eq!(assigns, vec![x, x, 0], "{entry:?}");
    match &entry.stmts.last() {
        Some(Stmt::Assign(pl, _, Expr::ReadPlace(src, _))) => {
            assert_eq!((pl.base, src.base), (0, x));
        }
        other => panic!("last statement {other:?}"),
    }
    let next = match &entry.term {
        Terminator::Call(dtor, args, None, next) => {
            assert_eq!(dtor, "_ZN5GuardD1Ev");
            assert!(matches!(&args[..], [Expr::AddrOf(pl, _)] if pl.base == g));
            *next
        }
        other => panic!("expected the destructor call, got {other:?}"),
    };
    let tail = &b.blocks[next];
    assert_eq!(tail.stmts, vec![Stmt::StorageDead(g), Stmt::StorageDead(x)]);
    assert_eq!(tail.term, Terminator::Ret);
    body(&p, "_ZN5GuardD1Ev");
}

#[test]
fn cxx_std_bit_cast_style_template_binds_a_reference() {
    let p = lower_ok("cxx_bitcast_pod");
    let bc = body(&p, "_Z8bit_castIm3PodET_RKT0_");
    assert_eq!(bc.sig.param_non_null, vec![true]);
    let text = format!("{bc:?}");
    assert!(text.contains("BitCast(Record(\"struct.Pod\"), Int(W64, Unsigned, false)"), "{text}");
    let caller = format!("{:?}", body(&p, "_Z10pod_to_u643Pod"));
    assert!(caller.contains("AddrOf("), "{caller}");
}

#[test]
fn cxx_packed_bitfield_descriptor_round_trips_through_bit_cast() {
    let p = lower_ok("cxx_bitfield_pack");
    let text = format!("{:?}", body(&p, "_Z9pack_descttt"));
    assert!(text.contains("ZeroInit("), "{text}");
    for proj in [
        "Bitfield(\"struct.PacketDesc\", 0, 0, 11, false)",
        "Bitfield(\"struct.PacketDesc\", 2, 16, 14, false)",
        "Bitfield(\"struct.PacketDesc\", 3, 30, 1, false)",
    ] {
        assert!(text.contains(proj), "missing {proj}: {text}");
    }
    assert!(text.contains("BitCast(Record(\"struct.PacketDesc\")"), "{text}");
    let q = lower_ok("cxx_bitfield_unpack");
    let text = format!("{:?}", body(&q, "_Z8desc_lenm"));
    assert!(text.contains("BitCast(Int(W64, Unsigned, false), Record(\"struct.PacketDesc\")"));
    assert!(text.contains("Bitfield(\"struct.PacketDesc\", 2, 16, 14, false)"), "{text}");
}

#[test]
fn cxx_span_constructor_methods_and_subscript_operator() {
    let p = lower_ok("cxx_span_sum");
    let ctor = body(&p, "_ZN4SpanIKhEC1EPS0_m");
    assert_eq!(ctor.sig.param_non_null, vec![true, false, false]);
    let index = body(&p, "_ZNK4SpanIKhEixEm");
    assert!(index.sig.ret.pointee().is_some(), "operator[] returns a reference");
    let caller = body(&p, "_Z8span_sumPKhm");
    for callee in ["_ZN4SpanIKhEC1EPS0_m", "_ZNK4SpanIKhE4sizeEv", "_ZNK4SpanIKhEixEm"] {
        assert!(
            caller.blocks.iter().any(|b| matches!(&b.term, Terminator::Call(s, ..) if s == callee)),
            "no call to {callee}"
        );
    }
    let q = lower_ok("cxx_span_data");
    body(&q, "_ZNK4SpanIKhE4dataEv");
}

#[test]
fn cxx_requires_constrained_template_takes_a_slice_by_value() {
    let p = lower_ok("cxx_requires");
    let b = body(&p, "_Z9slice_lenIiQ5SmallIT_EEm8SliceRefIS0_E");
    assert_eq!(b.sig.params, vec![Ty::Record("struct.SliceRef<int>".into())]);
}

#[test]
fn cxx_references_lower_to_non_null_pointers() {
    let p = lower_ok("cxx_ref");
    assert_eq!(body(&p, "_Z4bumpRi").sig.param_non_null, vec![true]);
    let text = format!("{:?}", body(&p, "_Z7use_refi"));
    assert!(text.contains("AddrOf("), "{text}");
    assert!(text.contains("Deref"), "{text}");
}

#[test]
fn cxx_constructor_initializers_and_member_calls() {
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

#[test]
fn cxx_full_expression_temporary_is_destroyed_after_the_return_value() {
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

#[test]
fn cxx_break_runs_the_loop_scope_destructor() {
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

#[test]
fn cxx_rejects_virtual_calls() {
    assert_unsupported_construct("cxx_neg_virtual");
}

#[test]
fn cxx_rejects_exceptions() {
    match lower("cxx_neg_exceptions") {
        Err(LowerError::UnsupportedLangPolicy { .. }) => {}
        other => panic!("expected UnsupportedLangPolicy, got {other:?}"),
    }
}

#[test]
fn cxx_rejects_unsequenced_constructor_arguments() {
    // Foo f(++x, ++x)
    assert_unsequenced("cxx_neg_unseq_ctor");
}

#[test]
fn cxx_rejects_dialects_outside_rung1() {
    let j = edit("cxx_howmany", |v| v["lang_policy"]["lang_standard"] = "c++14".into());
    match lower_bundle_json(&j, &Options::default()) {
        Err(LowerError::UnsupportedLangPolicy { .. }) => {}
        other => panic!("expected UnsupportedLangPolicy, got {other:?}"),
    }
}

#[test]
fn cxx_rejects_undeclared_destructors() {
    let j = edit("cxx_guard", |v| {
        let f = &mut v["functions"][0]["body_stmt"]["stmts"][1];
        f["dtor_symbol"] = "<undeclared>".into();
    });
    match lower_bundle_json(&j, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { .. }) => {}
        other => panic!("expected UnsupportedConstruct, got {other:?}"),
    }
}

#[test]
fn cxx_lean_rendering_uses_the_new_constructors() {
    let lean =
        lower_bundle_json_to_lean(&fixture("cxx_bitfield_pack"), &EmitOptions::default()).unwrap();
    assert!(lean.contains("CppAbiKind.cxxItanium"));
    assert!(lean.contains("CppStmt.zeroInit"));
    assert!(lean.contains("(CppProjElem.bitfield \"struct.PacketDesc\" 2 16 14 false)"));
    assert!(lean.contains("CppExpr.bitCast"));
    let lean = lower_bundle_json_to_lean(&fixture("cxx_ref"), &EmitOptions::default()).unwrap();
    assert!(lean.contains("paramNonNull := [true]"));
}

#[test]
fn cxx_clobbering_destructor_runs_after_the_return_value_is_captured() {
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
