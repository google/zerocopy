// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Baseline C11, C++20, and fail-closed boundary tests.

use super::*;

// ------------------------------ C11 -----------------------------------------

#[test]
fn c11_comparisons_are_bool_valued_and_converted_to_int() {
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

#[test]
fn c11_init_lists_and_compound_literals_initialize_fieldwise() {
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

#[test]
fn rejects_short_array_initializer_list_without_filler() {
    let j = edit_decl("pos_static_const", "kTable", |d| {
        d["init"].as_object_mut().unwrap().remove("array_filler");
    });
    match lower_bundle_json(&j, &Options::default()) {
        Err(LowerError::Malformed { detail }) if detail.contains("filler") => {}
        other => panic!("expected Malformed (filler), got {other:?}"),
    }
}

#[test]
fn c11_static_const_locals_are_initialized_on_entry() {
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

#[test]
fn rejects_static_local_whose_address_escapes() {
    assert_unsupported(lower_entry("neg_static_escape", None), "escapes");
}

#[test]
fn rejects_mutable_static_local() {
    assert_unsupported(lower_entry("neg_static_mutable", None), "static");
}

#[test]
fn rejects_static_local_without_constant_initializer() {
    let j = edit_decl("pos_cmp_int", "sign", |d| d["is_static_const"] = true.into());
    assert_unsupported(lower_bundle_json(&j, &Options::default()), "constant initializer");
}

#[test]
fn externalized_callee_is_declared_without_its_body() {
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

#[test]
fn c_block_locals_die_on_every_exit_of_their_scope() {
    let p = lower_ok("pos_scope_cleanup");
    let b = body(&p, "pos_scope_cleanup");
    // `c` dies at the end of the iteration, on `continue`, and on `break`.
    assert_eq!(storage_dead_count(b, local(b, "c")), 3, "{b:?}");
    assert_eq!(storage_dead_count(b, local(b, "x")), 1);
}

// ------------------------------ C++20 ---------------------------------------

#[test]
fn cxx_nullptr_t_values_are_null_pointers_that_are_never_read() {
    let p = lower_ok("cxx_nullptr");
    let void_ptr = Ty::Ptr(Box::new(Ty::Void), false, false, false);
    let ctor = body(&p, "_ZN1VC1EDn");
    assert_eq!(ctor.sig.params[1], void_ptr);
    for b in &p.bodies {
        for e in exprs(b) {
            assert!(
                !matches!(e, Expr::ReadPlace(_, t) if *t == void_ptr),
                "`std::nullptr_t` object read in `{}`",
                b.identity
            );
        }
    }
}

#[test]
fn cxx_deduction_guides_scoped_enums_and_void_statements_lower() {
    // The fixture exists only because the extractor skips the deduction
    // guide; its scoped-enum literal must agree with its type.
    let p = lower_ok("cxx_entry_reach");
    let b = body(&p, "_Z11entry_reachi");
    assert!(exprs(b).iter().any(|e| matches!(e, Expr::ConstInt(Width::W32, Sign::Signed, _, 3))));
    assert!(p.bodies.iter().any(|b| b.identity == "_Z5checki"));
}

#[test]
fn entry_lowers_only_functions_it_can_reach() {
    // Without an entry, every function is lowered, including the sibling
    // with an unsupported `while` condition variable.
    assert_unsupported(lower_entry("cxx_entry_reach_all", None), "condition variable");
    let p = lower_entry("cxx_entry_reach_all", Some("entry_reach")).unwrap();
    assert_eq!(p.bodies[p.entry_def_id].identity, "_Z11entry_reachi");
    assert!(!p.bodies.iter().any(|b| b.identity == "_Z19unreachable_siblingi"));
    assert!(p.bodies.iter().any(|b| b.identity == "_Z5checki"));
}

// ------------------------- fail-closed boundaries ---------------------------

#[test]
fn goto_leaving_blocks_ends_their_lifetimes() {
    let p = lower_ok("pos_goto_cleanup");
    let b = body(&p, "pos_goto_cleanup");
    // `buf` and `i` die at the end of their scopes and on the `goto` path.
    assert_eq!(storage_dead_count(b, local(b, "buf")), 2, "{b:?}");
    assert_eq!(storage_dead_count(b, local(b, "i")), 2, "{b:?}");
}

#[test]
fn rejects_jumps_past_declarations() {
    assert_unsupported(lower_entry("neg_goto_into_block", None), "past a declaration");
    assert_unsupported(lower_entry("neg_switch_skip_decl", None), "after a declaration");
}

#[test]
fn rejects_pointer_subtraction_of_unrepresentable_offsets() {
    assert_unsupported(lower_entry("neg_ptr_sub_u64", None), "pointer subtraction");
    assert_unsupported(lower_entry("neg_ptr_subassign_u64", None), "pointer subtraction");
}

#[test]
fn cxx_aliases_through_references_and_assignments_are_memory() {
    for entry in [
        "ref_elem_unseq",
        "assign_lvalue_order",
        "base_ref_alias",
        "addr_of_assign",
        "unseq_cleanup_ref",
        "cleanup_assign_ref",
        "ctor_conversion_escape",
        "aggregate_ctor_escape",
        "ref_array_call_escape",
    ] {
        match lower_entry("cxx_neg_misc", Some(entry)) {
            Err(LowerError::UnsequencedSideEffects { .. }) => {}
            other => panic!("{entry}: expected UnsequencedSideEffects, got {other:?}"),
        }
    }
    assert_unsupported(lower_entry("cxx_neg_misc", Some("static_ref_escape")), "escapes");
    assert_unsupported(lower_entry("cxx_neg_misc", Some("static_cleanup_escape")), "escapes");
}

#[test]
fn cxx_rejects_side_effects_in_null_pointer_constants() {
    assert_unsupported(lower_entry("cxx_neg_misc", Some("null_with_side_effect")), "side effects");
}

#[test]
fn cxx_rejects_by_value_records_that_are_not_trivially_copyable() {
    assert_unsupported(lower_entry("cxx_neg_misc", Some("make_pinned")), "trivially copyable");
}

#[test]
fn emitted_comments_and_strings_cannot_be_escaped() {
    let mut p = lower_ok("pos_cmp_int");
    let hostile = "x -/ #eval 1 /- y\n#eval 2\u{202e}";
    p.bodies[0].identity = hostile.to_owned();
    p.bodies[0].locals[1].debug_name = hostile.to_owned();
    let lean = p.lean(&anneal_lower_cpp::ir::EmitMeta {
        namespace: "CapturedCpp",
        tu_main_file: hostile,
        target_triple: "x86_64-unknown-linux-gnu",
        lang_standard: "c11",
    });
    assert!(lean.is_ascii(), "non-ASCII text in the output");
    assert!(!lean.lines().any(|l| l.starts_with("#eval")), "{lean}");
    for line in lean.lines().filter(|l| l.starts_with("/--")) {
        assert!(line.ends_with("-/") && line.matches("-/").count() == 1, "{line}");
    }
    // The identity string itself survives, escaped.
    assert!(lean.contains(r#"identity := "x -/ #eval 1 /- y\n#eval 2\u202e""#), "{lean}");
}
