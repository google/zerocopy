// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! C11 value-conversion, compound-literal, and static-local gap tests.

use super::*;

pub(super) fn c11_comparisons_are_bool_valued_and_converted_to_int() {
    let p = lower_ok("pos_cmp_int");
    let b = body(&p, "pos_cmp_int");
    let all = exprs(b);
    let cmps: Vec<_> =
        all.iter().filter(|e| matches!(e, Expr::Binary(op, ..) if is_cmp(op))).collect();
    // a < 0, b < 0, a <= b, p != q, a > b, a == b.
    assert_eq!(cmps.len(), 6, "{b:?}");
    for c in &cmps {
        assert!(matches!(c, Expr::Binary(_, Ty::Bool, ..)), "comparison not bool-valued: {c:?}");
    }
    // Every comparison used as a value is widened to `int`.
    let widened = all
        .iter()
        .filter(|e| {
            matches!(e, Expr::BoolToInt(Width::W32, Sign::Signed, a)
                if matches!(&**a, Expr::Binary(op, Ty::Bool, ..) if is_cmp(op)))
        })
        .count();
    assert_eq!(widened, 5, "{b:?}");
    // The branch condition `a > b` is used directly, not via `int`.
    assert!(b.blocks.iter().any(|blk| matches!(
        &blk.term,
        Terminator::Branch(Expr::Binary(BinOp::Gt, Ty::Bool, ..), ..)
    )));
    assert!(!all.iter().any(
        |e| matches!(e, Expr::IntToBool(a) if matches!(&**a, Expr::Binary(op, ..) if is_cmp(op)))
    ));
}

pub(super) fn c11_init_lists_and_compound_literals_initialize_fieldwise() {
    let p = lower_ok("pos_init_list");
    let b = body(&p, "pos_init_list");
    let u8_array = Ty::Array(Box::new(Ty::Int(Width::W8, Sign::Unsigned, true)), 8);
    let bytes = local(b, "bytes");
    // `{1, 2}` on a padding-free array: zero everything, then store two
    // elements.
    assert!(
        stmts(b).any(|s| matches!(s, Stmt::ZeroInit(pl, t) if pl.base == bytes && *t == u8_array))
    );
    let ratio = Ty::Record("struct.ratio".into());
    let field_stores = stmts(b)
        .filter(|s| {
            matches!(s, Stmt::Assign(pl, _, _)
            if matches!(b.locals[pl.base].ty, Ty::Record(_)) && !pl.projs.is_empty())
        })
        .count();
    // a = {0, 1}, b = {1, 0}, two compound literals: two fields each.
    assert_eq!(field_stores, 8, "{b:?}");
    // The loop body's compound literal dies with its block, like `next`.
    let next = local(b, "next");
    assert_eq!(storage_dead_count(b, next), 1);
    let literal_temps: Vec<usize> = (0..b.locals.len())
        .filter(|l| b.locals[*l].ty == ratio && b.locals[*l].debug_name.starts_with("tmp"))
        .collect();
    assert_eq!(literal_temps.len(), 2);
    for t in literal_temps {
        assert_eq!(storage_dead_count(b, t), 1, "compound literal _{t} must die once");
    }
}

pub(super) fn rejects_short_array_initializer_list_without_filler() {
    let j = edit_decl("pos_static_const", "kTable", |d| {
        d["init"].as_object_mut().unwrap().remove("array_filler");
    });
    match lower_bundle_json(&j, &Options::default()) {
        Err(LowerError::Malformed { detail }) if detail.contains("filler") => {}
        other => panic!("expected Malformed (filler), got {other:?}"),
    }
}

pub(super) fn c11_static_const_locals_are_initialized_on_entry() {
    let p = lower_ok("pos_static_const");
    let b = body(&p, "pos_static_const");
    let rounds = local(b, "kRounds");
    let table = local(b, "kTable");
    let u64_table = Ty::Array(Box::new(Ty::Int(Width::W64, Sign::Unsigned, false)), 4);
    let entry = &b.blocks[0].stmts;
    assert!(matches!(entry[0], Stmt::StorageLive(l) if l == rounds), "{entry:?}");
    assert!(
        matches!(&entry[1], Stmt::Assign(pl, _, Expr::ConstInt(_, _, _, 3)) if pl.base == rounds)
    );
    assert!(matches!(entry[2], Stmt::StorageLive(l) if l == table));
    // The omitted fourth entry is zero.
    assert!(matches!(&entry[3], Stmt::ZeroInit(pl, t) if pl.base == table && *t == u64_table));
    // Static objects live for the whole call.
    assert_eq!(storage_dead_count(b, rounds) + storage_dead_count(b, table), 0);
}

pub(super) fn rejects_static_local_whose_address_escapes() {
    assert_unsupported(lower_entry("neg_static_escape", None), "escapes");
}

pub(super) fn rejects_mutable_static_local() {
    assert_unsupported(lower_entry("neg_static_mutable", None), "static");
}

pub(super) fn rejects_static_local_without_constant_initializer() {
    let j = edit_decl("pos_cmp_int", "sign", |d| d["is_static_const"] = true.into());
    assert_unsupported(lower_bundle_json(&j, &Options::default()), "constant initializer");
}

pub(super) fn externalized_callee_is_declared_without_its_body() {
    let p = lower_ok("pos_externalize");
    assert!(body(&p, "get_ctx").is_external);
    assert!(p.is_partial);
    // `struct ctx` (with a variadic function-pointer field) is only named as
    // a pointee, so it is left out instead of blocking lowering.
    assert!(p.records.is_empty(), "{:?}", p.records);
    // Extracted without `--externalize-callee`, the helper's body needs the
    // record's layout and lowering fails closed.
    assert_unsupported(lower_entry("neg_externalize_off", None), "struct.ctx");
}

pub(super) fn c_block_locals_die_on_every_exit_of_their_scope() {
    let p = lower_ok("pos_scope_cleanup");
    let b = body(&p, "pos_scope_cleanup");
    // `c` dies at the end of the iteration, on `continue`, and on `break`.
    assert_eq!(storage_dead_count(b, local(b, "c")), 3, "{b:?}");
    assert_eq!(storage_dead_count(b, local(b, "x")), 1);
}
