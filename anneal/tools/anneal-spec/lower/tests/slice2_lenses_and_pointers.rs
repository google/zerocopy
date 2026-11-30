// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use anneal_spec_lower::{lower, Lowered, Source};

fn lower_one(text: &str) -> Result<Lowered, Vec<(String, String)>> {
    let sources = [Source { label: "spec.rs".into(), text: text.into(), module: Vec::new() }];
    lower(&sources).map_err(|errs| {
        errs.iter().map(|e| (e.diag.code.to_string(), e.render(&sources))).collect()
    })
}

fn expect_error(text: &str, code: &str) {
    match lower_one(text) {
        Ok(l) => panic!("expected {code}, but lowering succeeded:\n{}", l.spec_lean),
        Err(errs) => {
            assert!(errs.iter().any(|(c, _)| c == code), "expected {code}, got {errs:?}");
        }
    }
}

#[test]
fn pointer_projections_and_bidirectional_alignment_disclose_assumption() {
    let pos_only = r#"
anneal::external_spec! {
    #[anneal::spec(
        requires(p.is_aligned(4usize) && !p.is_null()),
        ensures(|r|
            r.alloc_id() == p.alloc_id()
            && r.offset_in_alloc() == p.offset_in_alloc()
            && r.is_aligned(4usize)
        ),
    )]
    unsafe fn check_ptr_pos(p: *const u32) -> *const u32;
}
"#;
    let out_pos = lower_one(pos_only).unwrap();
    assert!(out_pos.spec_lean.contains("specPtrOf"), "{}", out_pos.spec_lean);
    assert!(out_pos.spec_lean.contains("specAllocIdOf"), "{}", out_pos.spec_lean);
    assert!(out_pos.spec_lean.contains("specOffsetOf"), "{}", out_pos.spec_lean);
    assert!(out_pos.spec_lean.contains("specPtrIsNull"), "{}", out_pos.spec_lean);
    assert!(out_pos.spec_lean.contains("specPtrIsAligned"), "{}", out_pos.spec_lean);
    let closure_pos: serde_json::Value = serde_json::from_str(&out_pos.spec_closure).unwrap();
    assert!(closure_pos["non_normative_context"].get("assumptions").is_none());

    let bidir = r#"
anneal::external_spec! {
    #[anneal::spec(
        ensures(|ok| ok <==> s.is_aligned(8usize)),
    )]
    fn is_eight_byte_aligned(s: &[u8]) -> bool;
}
"#;
    let out_bidir = lower_one(bidir).unwrap();
    let closure_bidir: serde_json::Value = serde_json::from_str(&out_bidir.spec_closure).unwrap();
    let assumptions = closure_bidir["non_normative_context"]["assumptions"].as_array().unwrap();
    assert_eq!(assumptions, &[serde_json::json!("provenance_alignment_assumption")]);
    assert!(closure_bidir["envelope_summary"]["gaps"]
        .as_array()
        .unwrap()
        .contains(&serde_json::json!("configuredReferenceScope(provenance_alignment_assumption)")));

    for (label, case) in [
        (
            "if_prop_cond",
            r#"
anneal::external_spec! {
    #[anneal::spec(
        ensures(|r| if p.is_aligned(4usize) { r == 1u32 } else { r == 0u32 }),
    )]
    fn align_flag_if(p: *const u32) -> u32;
}
"#,
        ),
        (
            "if_value_cond",
            r#"
anneal::external_spec! {
    #[anneal::spec(
        ensures(|r| r == (if p.is_aligned(4usize) { 1u32 } else { 0u32 })),
    )]
    fn align_flag_ite(p: *const u32) -> u32;
}
"#,
        ),
        (
            "let_binding_negated",
            r#"
anneal::external_spec! {
    #[anneal::spec(
        ensures(|r| let a = p.is_aligned(4usize); !a && r == 0u32),
    )]
    fn align_let_neg(p: *const u32) -> u32;
}
"#,
        ),
        (
            "match_scrutinee_if",
            r#"
anneal::external_spec! {
    #[anneal::model]
    pub enum Flag { Yes, No }

    #[anneal::spec(
        ensures(|r| match (if p.is_aligned(4usize) { Flag::Yes } else { Flag::No }) {
            Flag::Yes => r == 1u32,
            Flag::No => r == 0u32,
        }),
    )]
    fn align_match(p: *const u32) -> u32;
}
"#,
        ),
        (
            "eq_bool",
            r#"
anneal::external_spec! {
    #[anneal::spec(
        ensures(|r| (p.is_aligned(4usize) == false) && r == 0u32),
    )]
    fn align_eq_false(p: *const u32) -> u32;
}
"#,
        ),
        (
            "pure_bool_helper_arg",
            r#"
anneal::external_spec! {
    #[anneal::pure]
    fn not_(b: bool) -> bool { !b }

    #[anneal::spec(
        ensures(|r| not_(p.is_aligned(4usize)) && r == 0u32),
    )]
    fn align_helper_arg(p: *const u32) -> u32;
}
"#,
        ),
    ] {
        let out = lower_one(case).unwrap_or_else(|e| panic!("{label}: {e:?}"));
        let closure: serde_json::Value = serde_json::from_str(&out.spec_closure).unwrap();
        let assump = closure["non_normative_context"]["assumptions"]
            .as_array()
            .unwrap_or_else(|| panic!("{label}: missing assumptions in {closure}"));
        assert_eq!(
            assump,
            &[serde_json::json!("provenance_alignment_assumption")],
            "{label}: {closure}"
        );
    }
}

#[test]
fn tuple_destructuring_modifies_and_after_expiry_lens_lowering() {
    let spec = r#"
anneal::external_spec! {
    impl<'a> byte_slice::IntoByteSlice<'a> for &'a [u8] {
        #[anneal::spec(
            total,
            ensures(|r|
                r@ == self@
                && r.alloc_id() == self.alloc_id()
                && r.offset_in_alloc() == self.offset_in_alloc()
                && r.len() == self.len()
            ),
        )]
        fn into_byte_slice(self) -> &'a [u8];
    }

    impl<'a> byte_slice::IntoByteSliceMut<'a> for &'a mut [u8] {
        #[anneal::spec(
            total,
            modifies(self),
            ensures(|r|
                r@ == old(self)@
                && r.alloc_id() == old(self).alloc_id()
                && r.offset_in_alloc() == old(self).offset_in_alloc()
            ),
            after_expiry(|r| self@ == r@),
        )]
        fn into_byte_slice_mut(self) -> &'a mut [u8];
    }

    unsafe impl<'a> byte_slice::SplitByteSlice for &'a mut [u8] {
        #[anneal::spec(
            safety_requires(mid <= self.len()),
            modifies(*self),
            ensures(|(l, r)|
                l@ == old(self)@[0..mid]
                && r@ == old(self)@[mid..old(self).len()]
                && l@.concat(r@) == old(self)@
            ),
            after_expiry(|(l, r)| self@ == l@ ++ r@),
        )]
        unsafe fn split_at_unchecked(self, mid: usize) -> (&'a mut [u8], &'a mut [u8]);
    }
}
"#;
    let out = lower_one(spec).unwrap();
    assert!(
        out.spec_lean.contains(
            "\"rust-path-v1::<&'a [u8] as byte_slice::IntoByteSlice<'a>>::into_byte_slice\""
        ),
        "{}",
        out.spec_lean
    );
    assert!(
        out.spec_lean.contains("\"rust-path-v1::<&'a mut [u8] as byte_slice::IntoByteSliceMut<'a>>::into_byte_slice_mut\""),
        "{}",
        out.spec_lean
    );
    assert!(
        out.spec_lean.contains(
            "\"rust-path-v1::<&'a mut [u8] as byte_slice::SplitByteSlice>::split_at_unchecked\""
        ),
        "{}",
        out.spec_lean
    );
    assert!(out.spec_lean.contains("specCallerFrameOutside"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("specSpansContained"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("specSpansDiff"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("specAgreeOn"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("specTupleElem"), "{}", out.spec_lean);
    assert!(!out.spec_lean.contains("Classical.choice"), "{}", out.spec_lean);
    assert!(!out.spec_lean.contains("._unsafe_rec"), "{}", out.spec_lean);

    let closure: serde_json::Value = serde_json::from_str(&out.spec_closure).unwrap();
    let assumptions = closure["non_normative_context"]["assumptions"].as_array().unwrap();
    assert_eq!(assumptions, &[serde_json::json!("mut_ref_uniqueness_frame_assumption")]);
    assert!(closure["envelope_summary"]["gaps"].as_array().unwrap().contains(&serde_json::json!(
        "configuredReferenceScope(mut_ref_uniqueness_frame_assumption)"
    )));
}

#[test]
fn after_expiry_and_modifies_reject_invalid_targets_fail_closed() {
    let drop_guard = r#"
anneal::external_spec! {
    #[anneal::model]
    pub struct CustomGuard { pub tag: u32 }

    #[anneal::spec(
        after_expiry(|_g| *x == 1u32),
    )]
    fn lock_cell(x: &mut u32) -> CustomGuard;
}
"#;
    expect_error(drop_guard, "E_ANNEAL_AFTER_EXPIRY_GUARD_UNSUPPORTED");

    let shared_ret = r#"
anneal::external_spec! {
    #[anneal::spec(
        after_expiry(|_r| *x == 1u32),
    )]
    fn borrow_shared(x: &mut u32) -> &u32;
}
"#;
    expect_error(shared_ret, "E_ANNEAL_AFTER_EXPIRY_GUARD_UNSUPPORTED");

    let non_mut_mod = r#"
anneal::external_spec! {
    #[anneal::spec(modifies(x))]
    fn read_only(x: &[u8]);
}
"#;
    expect_error(non_mut_mod, "E_ANNEAL_MODIFIES_NON_MUT_REF");
}
