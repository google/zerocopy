// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rung 1 C++20 lowering and Itanium ABI pipeline tests.

use super::*;

pub(super) fn cxx_instantiated_howmany_lowers_with_itanium_abi() {
    let p = lower_ok("cxx_howmany");
    let b = body(&p, "_Z7HowManyImET_S0_S0_");
    assert!(b.sig.abi_cxx);
    assert_eq!(b.sig.params.len(), 2);
    let text = format!("{b:?}");
    assert!(text.contains("Binary(Div"), "{text}");
    assert!(text.contains("Binary(Add"), "{text}");
}

pub(super) fn cxx_roundup_calls_the_howmany_specialization() {
    let p = lower_ok("cxx_roundup");
    let b = body(&p, "_Z7RoundUpImET_S0_S0_");
    assert!(b
        .blocks
        .iter()
        .any(|blk| matches!(&blk.term, Terminator::Call(s, ..) if s == "_Z7HowManyImET_S0_S0_")));
    body(&p, "_Z7HowManyImET_S0_S0_");
}

pub(super) fn cxx_bitmask_specialization_lowers() {
    let p = lower_ok("cxx_bitmask");
    let text = format!("{:?}", body(&p, "_Z7BitmaskImET_j"));
    assert!(text.contains("Binary(Shl"), "{text}");
    assert!(text.contains("Unary(BitNot"), "{text}");
}

pub(super) fn cxx_guard_return_slot_is_initialized_before_the_destructor_runs() {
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

pub(super) fn cxx_std_bit_cast_style_template_binds_a_reference() {
    let p = lower_ok("cxx_bitcast_pod");
    let bc = body(&p, "_Z8bit_castIm3PodET_RKT0_");
    assert_eq!(bc.sig.param_non_null, vec![true]);
    let text = format!("{bc:?}");
    assert!(text.contains("BitCast(Record(\"struct.Pod\"), Int(W64, Unsigned, false)"), "{text}");
    let caller = format!("{:?}", body(&p, "_Z10pod_to_u643Pod"));
    assert!(caller.contains("AddrOf("), "{caller}");
}

pub(super) fn cxx_packed_bitfield_descriptor_round_trips_through_bit_cast() {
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

pub(super) fn cxx_span_constructor_methods_and_subscript_operator() {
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

pub(super) fn cxx_requires_constrained_template_takes_a_slice_by_value() {
    let p = lower_ok("cxx_requires");
    let b = body(&p, "_Z9slice_lenIiQ5SmallIT_EEm8SliceRefIS0_E");
    assert_eq!(b.sig.params, vec![Ty::Record("struct.SliceRef<int>".into())]);
}

pub(super) fn cxx_references_lower_to_non_null_pointers() {
    let p = lower_ok("cxx_ref");
    assert_eq!(body(&p, "_Z4bumpRi").sig.param_non_null, vec![true]);
    let text = format!("{:?}", body(&p, "_Z7use_refi"));
    assert!(text.contains("AddrOf("), "{text}");
    assert!(text.contains("Deref"), "{text}");
}
