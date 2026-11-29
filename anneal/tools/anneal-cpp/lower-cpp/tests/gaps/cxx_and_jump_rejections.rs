// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! C++20 `nullptr_t`, reachability, and jump/ABI rejection gap tests.

use super::*;

pub(super) fn cxx_nullptr_t_values_are_null_pointers_that_are_never_read() {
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

pub(super) fn cxx_deduction_guides_scoped_enums_and_void_statements_lower() {
    // The fixture exists only because the extractor skips the deduction
    // guide; its scoped-enum literal must agree with its type.
    let p = lower_ok("cxx_entry_reach");
    let b = body(&p, "_Z11entry_reachi");
    assert!(exprs(b).iter().any(|e| matches!(e, Expr::ConstInt(Width::W32, Sign::Signed, _, 3))));
    assert!(p.bodies.iter().any(|b| b.identity == "_Z5checki"));
}

pub(super) fn entry_lowers_only_functions_it_can_reach() {
    // Without an entry, every function is lowered, including the sibling
    // with an unsupported `while` condition variable.
    assert_unsupported(lower_entry("cxx_entry_reach_all", None), "condition variable");
    let p = lower_entry("cxx_entry_reach_all", Some("entry_reach")).unwrap();
    assert_eq!(p.bodies[p.entry_def_id].identity, "_Z11entry_reachi");
    assert!(!p.bodies.iter().any(|b| b.identity == "_Z19unreachable_siblingi"));
    assert!(p.bodies.iter().any(|b| b.identity == "_Z5checki"));
}

// ------------------------- fail-closed boundaries ---------------------------

pub(super) fn goto_leaving_blocks_ends_their_lifetimes() {
    let p = lower_ok("pos_goto_cleanup");
    let b = body(&p, "pos_goto_cleanup");
    // `buf` and `i` die at the end of their scopes and on the `goto` path.
    assert_eq!(storage_dead_count(b, local(b, "buf")), 2, "{b:?}");
    assert_eq!(storage_dead_count(b, local(b, "i")), 2, "{b:?}");
}

pub(super) fn rejects_jumps_past_declarations() {
    assert_unsupported(lower_entry("neg_goto_into_block", None), "past a declaration");
    assert_unsupported(lower_entry("neg_switch_skip_decl", None), "after a declaration");
}

pub(super) fn rejects_pointer_subtraction_of_unrepresentable_offsets() {
    assert_unsupported(lower_entry("neg_ptr_sub_u64", None), "pointer subtraction");
    assert_unsupported(lower_entry("neg_ptr_subassign_u64", None), "pointer subtraction");
}

pub(super) fn cxx_aliases_through_references_and_assignments_are_memory() {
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

pub(super) fn cxx_rejects_side_effects_in_null_pointer_constants() {
    assert_unsupported(lower_entry("cxx_neg_misc", Some("null_with_side_effect")), "side effects");
}

pub(super) fn cxx_rejects_by_value_records_that_are_not_trivially_copyable() {
    assert_unsupported(lower_entry("cxx_neg_misc", Some("make_pinned")), "trivially copyable");
}

pub(super) fn emitted_comments_and_strings_cannot_be_escaped() {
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
