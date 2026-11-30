// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use anneal_spec_lower::{
    closure::parse_capture_json, lower, lower_with, module_path, Format, Lowered, Options, Scope,
    Source,
};

fn src(label: &str, text: &str) -> Source {
    Source { label: label.into(), text: text.into(), module: module_path(label) }
}

fn lower_one(text: &str) -> Result<Lowered, Vec<(String, String)>> {
    let sources = [Source { label: "spec.rs".into(), text: text.into(), module: Vec::new() }];
    lower(&sources).map_err(|errs| {
        errs.iter().map(|e| (e.diag.code.to_string(), e.render(&sources))).collect()
    })
}

fn expect_error(text: &str, code: &str) -> String {
    match lower_one(text) {
        Ok(l) => panic!("expected {code}, but lowering succeeded:\n{}", l.spec_lean),
        Err(errs) => {
            let found = errs.iter().find(|(c, _)| c == code);
            found.unwrap_or_else(|| panic!("expected {code}, got {errs:?}")).1.clone()
        }
    }
}

#[test]
fn zerocopy_models_synthesize_multi_singleton_and_empty_laws() {
    let spec = r#"
anneal::external_spec! {
    mod layout {
        #[anneal::model]
        pub enum CastType {
            Prefix,
            Suffix,
        }
    }

    mod error {
        #[anneal::model]
        pub struct AllocError;
    }

    mod byteorder {
        #[anneal::model]
        pub enum Order {
            BigEndian,
            LittleEndian,
        }

        #[anneal::model]
        pub enum BigEndian {}
    }

    #[anneal::spec(total, ensures(|r| r@ == c@))]
    fn id_cast(c: layout::CastType) -> layout::CastType;

    #[anneal::spec(total, ensures(|r| r@ == e@))]
    fn id_alloc(e: error::AllocError) -> error::AllocError;

    #[anneal::spec(total, ensures(|r| r@ == o@))]
    fn id_order(o: byteorder::Order) -> byteorder::Order;

    #[anneal::vacuous_ok(reason = "BigEndian has zero variants")]
    #[anneal::spec(may_panic)]
    fn take_empty(b: byteorder::BigEndian) -> !;
}
"#;
    let out = lower_one(spec).unwrap();
    // Exact `rustc-capture` SHA-256 enum IDs for `layout::CastType` and
    // `byteorder::Order`.
    assert!(out.spec_lean.contains("id := 939859399"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("id := 3703498689"), "{}", out.spec_lean);
    assert!(
        out.spec_lean.contains("Trusted.Framework.ModelLawMulti view_layout_C_CastType"),
        "{}",
        out.spec_lean
    );
    assert!(
        out.spec_lean.contains("Trusted.Framework.ModelLawSingleton view_error_C_AllocError"),
        "{}",
        out.spec_lean
    );
    assert!(
        out.spec_lean.contains("Trusted.Framework.ModelLawEmpty view_byteorder_C_BigEndian"),
        "{}",
        out.spec_lean
    );
    assert!(!out.spec_lean.contains("Classical.choice"), "{}", out.spec_lean);
    assert!(!out.spec_lean.contains("specUnwrapView"), "{}", out.spec_lean);

    let closure: serde_json::Value = serde_json::from_str(&out.spec_closure).unwrap();
    let law_heads = closure["envelope_summary"]["law_heads"].as_array().unwrap();
    assert_eq!(law_heads.len(), 4);
    assert!(law_heads.contains(&serde_json::json!({
        "head": "Trusted.Framework.ModelLawMulti",
        "target_const": "Spec.view_layout_C_CastType",
    })));
    assert!(law_heads.contains(&serde_json::json!({
        "head": "Trusted.Framework.ModelLawSingleton",
        "target_const": "Spec.view_error_C_AllocError",
    })));
    assert!(law_heads.contains(&serde_json::json!({
        "head": "Trusted.Framework.ModelLawEmpty",
        "target_const": "Spec.view_byteorder_C_BigEndian",
    })));
}

#[test]
fn polarity_witness_hoisting_and_auto_invariants_avoid_classical_choice() {
    let src_text = r#"
#[cfg_attr(anneal, anneal::model)]
#[cfg_attr(anneal, anneal::invariant(self.len <= self.cap))]
pub struct BoundedBuf {
    pub len: usize,
    pub cap: usize,
}

#[cfg_attr(anneal, anneal::spec(
    requires(buf@.len < buf@.cap),
    ensures(|_| old(buf)@.len == 0usize ==> buf@.len == 1usize),
))]
pub fn push_one(buf: &mut BoundedBuf) {
    buf.len += 1;
}

#[cfg_attr(anneal, anneal::spec(
    no_auto_invariant,
    ensures(|r| r@.len == 0usize && r@.cap == cap),
))]
pub fn raw_empty(cap: usize) -> BoundedBuf {
    BoundedBuf { len: 0, cap }
}
"#;
    let sources = [src("lib.rs", src_text)];
    let out = lower(&sources).unwrap_or_else(|e| panic!("{}", e[0].render(&sources)));
    // Entry `requires(buf@.len < buf@.cap)` uses existential witness (`∃`),
    // while `old(buf)@.len == 0usize ==> buf@.len == 1usize` uses universal
    // (`∀`) on the antecedent and existential (`∃`) on the consequent!
    assert!(out.spec_lean.contains("∃ (_d"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("∀ (_d"), "{}", out.spec_lean);
    // `push_one` injects `view_BoundedBuf.inv` on both entry and `&mut` exit,
    // whereas `raw_empty` with `no_auto_invariant` skips automatic injection.
    let fn0_pre = out.spec_lean.split("def fn0_pre").nth(1).unwrap().split("\n\n").next().unwrap();
    let fn0_post =
        out.spec_lean.split("def fn0_post").nth(1).unwrap().split("\n\n").next().unwrap();
    assert!(fn0_pre.contains("Spec.view_BoundedBuf.inv"), "{fn0_pre}");
    assert!(fn0_post.contains("Spec.view_BoundedBuf.inv"), "{fn0_post}");
    assert!(!out.spec_lean.contains("def fn1_pre"), "{}", out.spec_lean);
    let fn1_post =
        out.spec_lean.split("def fn1_post").nth(1).unwrap().split("\n\n").next().unwrap();
    assert!(!fn1_post.contains("Spec.view_BoundedBuf.inv"), "{fn1_post}");

    // `&mut` invariant-carrying parameter with `may_unwind` / `may_panic` must
    // fail closed (`--panic abort` requirement).
    let unwind_bad = r#"
#[cfg_attr(anneal, anneal::model)]
#[cfg_attr(anneal, anneal::invariant(self.x > 0u32))]
pub struct NonZeroBox { pub x: u32 }

#[cfg_attr(anneal, anneal::spec(may_panic))]
pub fn mutate_bad(b: &mut NonZeroBox) { b.x = 1; }
"#;
    let errs = lower(&[src("lib.rs", unwind_bad)]).err().unwrap();
    assert_eq!(errs[0].diag.code, "E_ANNEAL_UNWIND_INVARIANT_UNSUPPORTED");
}

#[test]
fn nested_references_require_explicit_deref_disambiguation() {
    let bad = "anneal::external_spec! {
        #[anneal::spec(requires(r@.len() > 0usize))]
        fn nested(r: &&[u8]);
    }";
    expect_error(bad, "E_ANNEAL_AMBIGUOUS_NESTED_REF_VIEW");

    let good = "anneal::external_spec! {
        #[anneal::spec(requires((*r)@.len() > 0usize && (*r)@[0] == 42u8))]
        fn nested(r: &&[u8]);
    }";
    let out = lower_one(good).unwrap();
    assert!(out.spec_lean.contains("specDerefV2"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("specDecodeSlice"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("specSeqGet"), "{}", out.spec_lean);
}

#[test]
fn mode_a_inline_pure_lifts_checked_arith_asserts_and_synthesizes_entry() {
    let crate_src = r#"
#[cfg_attr(anneal, anneal::model)]
#[cfg_attr(anneal, anneal::invariant(self.used <= self.cap))]
pub struct Slot {
    pub used: u32,
    pub cap: u32,
}

#[cfg_attr(anneal, anneal::pure)]
pub fn remaining(s: Slot) -> u32 {
    assert!(s.used <= s.cap);
    let diff = s.cap - s.used;
    if diff == 0u32 {
        0u32
    } else {
        diff
    }
}

#[cfg_attr(anneal, anneal::spec(
    requires(s@.used < s@.cap),
    ensures(|r| r == remaining(s@) && r > 0u32),
))]
pub fn check_rem(s: &Slot) -> u32 {
    s.cap - s.used
}
"#;
    let cap_json = serde_json::json!({
        "program": {
            "scope": "crate",
            "mir_profile_version": 2,
            "bodies": [
                {
                    "identity": "rust-path-v1::remaining",
                    "is_unsafe": false,
                    "arg_count": 1,
                    "local_tys": [
                        {"kind": "int", "width": "i32", "signed": false},
                        {"kind": "tuple", "fields": [
                            {"kind": "int", "width": "i32", "signed": false},
                            {"kind": "int", "width": "i32", "signed": false}
                        ]}
                    ]
                },
                {
                    "identity": "rust-path-v1::check_rem",
                    "is_unsafe": false,
                    "arg_count": 1,
                    "local_tys": [
                        {"kind": "int", "width": "i32", "signed": false},
                        {"kind": "ref", "mutability": "shared", "pointee": {
                            "kind": "tuple", "fields": [
                                {"kind": "int", "width": "i32", "signed": false},
                                {"kind": "int", "width": "i32", "signed": false}
                            ]
                        }}
                    ]
                }
            ]
        }
    })
    .to_string();
    let cap = parse_capture_json(&cap_json).unwrap();
    let sources = [src("lib.rs", crate_src)];
    let out = lower_with(
        &sources,
        &Options { scope: Scope::Crate, capture: Some(cap), ..Options::default() },
    )
    .unwrap_or_else(|e| panic!("{}", e[0].render(&sources)));
    assert!(out.spec_lean.contains("def pure_pre_remaining"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("def pure_remaining"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("(cond "), "{}", out.spec_lean);
    // Both `check_rem` AND Mode-A `remaining` receive full `MirVerifiedEntry`
    // contracts (zero unannotated fallback callees!).
    assert!(out.spec_lean.contains("\"rust-path-v1::remaining\""), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("\"rust-path-v1::check_rem\""), "{}", out.spec_lean);
    assert!(!out.spec_lean.contains("callee0_id"), "{}", out.spec_lean);
}

#[test]
fn bijective_canon_mangling_and_partial_singleton_waiver_are_enforced() {
    let distinct = r#"
anneal::external_spec! {
    mod a {
        #[anneal::model]
        pub struct b_c { pub x: u8 }
    }
    mod a_b {
        #[anneal::model]
        pub struct c { pub x: u8 }
    }
    #[anneal::spec(total, ensures(|r| r@.x == p@.x + 0u8 || true))]
    fn f(p: a::b_c, q: a_b::c) -> a::b_c;
}
"#;
    // Note: `p@.x + 0u8` without `math` is rejected; verify
    // `math(p@.x) == math(q@.x)`.
    expect_error(distinct, "E_ANNEAL_AMBIGUOUS_SPEC_ARITH");

    let distinct_ok = r#"
anneal::external_spec! {
    mod a {
        #[anneal::model]
        pub struct b_c { pub x: u8 }
    }
    mod a_b {
        #[anneal::model]
        pub struct c { pub x: u8 }
    }
    #[anneal::spec(
        requires(forall(|Option: u8| Option <= u8::MAX)),
        ensures(|r| r@.x == p@.x || r@.x == q@.x),
    )]
    fn f(p: a::b_c, q: a_b::c) -> a::b_c;
}
"#;
    let out = lower_one(distinct_ok).unwrap();
    assert!(out.spec_lean.contains("structure Model_a_C_b__c"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("structure Model_a__b_C_c"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("«u_Option»"), "{}", out.spec_lean);

    // Partial `decode_opt` on `card = singleton` requires `vacuous_ok` and
    // emits `.waivedInhabitation "Spec.view_<canon>"`.
    let bad_singleton = r#"
anneal::external_spec! {
    #[anneal::model(card = singleton, ty = (), decode_opt(|_v, _cm| None))]
    pub struct PartialTok(u8);
    #[anneal::spec(total)]
    fn use_tok(t: PartialTok);
}
"#;
    expect_error(bad_singleton, "E_ANNEAL_SPEC_SYNTAX");

    let waived_singleton = r#"
anneal::external_spec! {
    #[anneal::vacuous_ok(reason = "token valid only for magic byte")]
    #[anneal::model(card = singleton, ty = (), decode_opt(|_v, _cm| None))]
    pub struct PartialTok(u8);
    #[anneal::spec(total)]
    fn use_tok(t: PartialTok);
}
"#;
    let waived = lower_one(waived_singleton).unwrap();
    assert!(
        waived.spec_lean.contains(".waivedInhabitation \"Spec.view_PartialTok\""),
        "{}",
        waived.spec_lean
    );
}

#[test]
fn v2_module_claim_selection_emits_only_reached_models_and_laws() {
    let spec = r#"
anneal::external_spec! {
    #[anneal::model]
    pub enum Mode { Fast, Safe }

    #[anneal::model]
    pub struct UnusedModel { pub k: u32 }

    #[anneal::spec(
        claim = "mode_claim",
        ensures(|r| match m@ { Mode::Fast => r == 1u8, Mode::Safe => r == 2u8 }),
    )]
    fn mode_code(m: Mode) -> u8;

    #[anneal::spec(claim = "scalar_only", ensures(|r| r == (x & 0x0fu8)))]
    fn low_nibble(x: u8) -> u8;
}
"#;
    let sources = [Source { label: "spec.rs".into(), text: spec.into(), module: Vec::new() }];
    let mode_out = lower_with(
        &sources,
        &Options {
            claim: Some("mode_claim".into()),
            format: Format::V2Module,
            crate_slug: Some("demo".into()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|e| panic!("{}", e[0].render(&sources)));
    assert!(mode_out.spec_lean.contains("inductive Model_Mode"), "{}", mode_out.spec_lean);
    assert!(!mode_out.spec_lean.contains("UnusedModel"), "{}", mode_out.spec_lean);

    let scalar_out = lower_with(
        &sources,
        &Options {
            claim: Some("scalar_only".into()),
            format: Format::V2Module,
            crate_slug: Some("demo".into()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|e| panic!("{}", e[0].render(&sources)));
    assert!(scalar_out.spec_lean.contains("laws := []"), "{}", scalar_out.spec_lean);
    assert!(!scalar_out.spec_lean.contains("Model_Mode"), "{}", scalar_out.spec_lean);
}
