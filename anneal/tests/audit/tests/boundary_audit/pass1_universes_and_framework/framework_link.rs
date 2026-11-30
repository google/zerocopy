// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass 1 replay, reachability, and tier isolation of
//! `Trusted.Framework.Link`.

use super::*;

/// Verifies that `Trusted.Framework.Link` (`candidate:refinement`) compiles,
/// passes `"preflight"` and Pass-1 kernel replay onto `foundation-lock.json`
/// together with its untrusted `Anneal.Framework.Link` proofs, emits no
/// `partial` / `._unsafe_rec` constants, keeps every declaration mechanically
/// reachable from the planned linking root
/// `Trusted.Framework.CrossLangLinkedTheorem`, and remains isolated from
/// `vetted` modules.
#[test]
fn trusted_framework_link_pass1_replay_reachability_and_vetted_isolation() {
    let checkout = repo_root();
    let mut fix = TempFixture::new(Some(HEADER));
    fs::create_dir_all(fix.root.join("trusted/lean/Trusted/Framework")).unwrap();
    fs::create_dir_all(fix.root.join("theory/Anneal/Framework")).unwrap();
    for rel in [
        "trusted/lean/Trusted/Framework.lean",
        "trusted/lean/Trusted/Framework/Link.lean",
        "theory/Anneal/Framework/Link.lean",
        "theory/Anneal/Framework/LinkCanaries.lean",
    ] {
        fs::copy(checkout.join(rel), fix.root.join(rel)).unwrap();
    }
    let mut checker = Checker::new(&fix.root, None).unwrap();
    checker.set_require_mir_wp(false);
    let report = checker.run().unwrap();
    assert_eq!(report["replay"], json!(true), "{report}");
    for ax in report["axioms"].as_array().unwrap() {
        let ax = ax.as_str().unwrap();
        assert!(
            ax != "sorryAx" && !ax.starts_with("Trusted.") && !ax.starts_with("Anneal."),
            "unexpected axiom {ax} in Trusted.Framework.Link closure: {report}"
        );
    }

    let decls = report["declarations"].as_array().unwrap();
    let link_decls: BTreeSet<&str> = decls
        .iter()
        .filter(|d| d["module"] == json!("Trusted.Framework.Link"))
        .map(|d| {
            assert_eq!(d["trustStatus"], json!("candidate:refinement"), "{d}");
            d["name"].as_str().unwrap()
        })
        .collect();
    let expected_handwritten = BTreeSet::from([
        "Trusted.Framework.EffectMask.le",
        "Trusted.Framework.SimConv",
        "Trusted.Framework.SimConv.disclosedGaps",
        "Trusted.Framework.StubDischargedByVerifiedCallee",
        "Trusted.Framework.eraseDischargedStubGap",
        "Trusted.Framework.CrossLangLinkedTheorem",
    ]);
    for &expected in &expected_handwritten {
        assert!(link_decls.contains(expected), "missing {expected} in {link_decls:?}");
    }

    // Parse every hand-written declaration in `Trusted/Framework/Link.lean`
    // (stripping line comments, nested `/- ... -/` block/doc comments, string
    // literals, and balanced `@[ ... ]` attributes, and tracking `namespace` /
    // `section` / `end` scopes) so a hand-written helper named with a
    // compiler-generated suffix (such as
    // `@[reducible, inline] public def SimConv.inj` or
    // `/-- doc -/ instance CrossLangLinkedTheorem.eq_def`) cannot masquerade as
    // a Lean-generated auxiliary.
    fn parse_handwritten_link_decls(src: &str) -> BTreeSet<String> {
        let bytes = src.as_bytes();
        let mut cleaned = String::with_capacity(src.len());
        let mut i = 0;
        let mut block_comment_depth = 0usize;
        let mut attr_bracket_depth = 0usize;
        while i < bytes.len() {
            if block_comment_depth > 0 {
                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    block_comment_depth += 1;
                    cleaned.push_str("  ");
                    i += 2;
                } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    block_comment_depth -= 1;
                    cleaned.push_str("  ");
                    i += 2;
                } else {
                    cleaned.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                    i += 1;
                }
                continue;
            }
            if attr_bracket_depth > 0 {
                if bytes[i] == b'[' {
                    attr_bracket_depth += 1;
                } else if bytes[i] == b']' {
                    attr_bracket_depth -= 1;
                }
                cleaned.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                i += 1;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                while i < bytes.len() && bytes[i] != b'\n' {
                    cleaned.push(' ');
                    i += 1;
                }
                continue;
            }
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_comment_depth = 1;
                cleaned.push_str("  ");
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                cleaned.push(' ');
                i += 1;
                while i < bytes.len() {
                    let b = bytes[i];
                    cleaned.push(if b == b'\n' { '\n' } else { ' ' });
                    i += 1;
                    if b == b'\\' && i < bytes.len() {
                        cleaned.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                        i += 1;
                    } else if b == b'"' {
                        break;
                    }
                }
                continue;
            }
            if i + 1 < bytes.len() && bytes[i] == b'@' && bytes[i + 1] == b'[' {
                attr_bracket_depth = 1;
                cleaned.push_str("  ");
                i += 2;
                continue;
            }
            let ch = src[i..].chars().next().unwrap();
            cleaned.push(ch);
            i += ch.len_utf8();
        }

        let mut out = BTreeSet::new();
        let mut scopes: Vec<String> = Vec::new();
        let mut toks = cleaned.split_whitespace().peekable();
        while let Some(tok) = toks.next() {
            match tok {
                "namespace" => {
                    if let Some(ns) = toks.next() {
                        scopes.push(ns.to_string());
                    }
                }
                "section" | "mutual" => {
                    scopes.push(String::new());
                }
                "end" => {
                    if let Some(last) = scopes.pop()
                        && !last.is_empty()
                        && toks.peek() == Some(&last.as_str())
                    {
                        toks.next();
                    }
                }
                "def" | "abbrev" | "theorem" | "lemma" | "structure" | "inductive" | "class"
                | "instance" | "opaque" | "axiom" => {
                    let prefix: Vec<&str> =
                        scopes.iter().filter(|s| !s.is_empty()).map(String::as_str).collect();
                    let raw_name = toks.next().unwrap_or("");
                    let name = raw_name.split(['(', '{', '[', ':']).next().unwrap_or("");
                    let leaf = if name.is_empty() {
                        format!("<unnamed_{tok}>")
                    } else {
                        name.to_string()
                    };
                    if prefix.is_empty() {
                        out.insert(leaf);
                    } else {
                        out.insert(format!("{}.{leaf}", prefix.join(".")));
                    }
                }
                _ => {}
            }
        }
        out
    }
    let link_src =
        fs::read_to_string(checkout.join("trusted/lean/Trusted/Framework/Link.lean")).unwrap();
    let handwritten = parse_handwritten_link_decls(&link_src);
    assert_eq!(
        handwritten.iter().map(String::as_str).collect::<BTreeSet<_>>(),
        expected_handwritten,
        "hand-written declarations in Trusted/Framework/Link.lean drifted from expected set"
    );
    let injected = link_src.replace(
        "end Trusted.Framework",
        "@[reducible, inline] public def SimConv.inj : Nat := 0\n\
         /-- same-line doc -/ instance CrossLangLinkedTheorem.eq_def : Inhabited Nat := ⟨0⟩\n\
         instance : Nonempty Nat := ⟨0⟩\n\
         end Trusted.Framework\n\
         private def RootHelper.rec : Nat := 0",
    );
    let synthetic_dead = parse_handwritten_link_decls(&injected);
    for expected_synthetic in [
        "Trusted.Framework.SimConv.inj",
        "Trusted.Framework.CrossLangLinkedTheorem.eq_def",
        "Trusted.Framework.<unnamed_instance>",
        "RootHelper.rec",
    ] {
        assert!(
            synthetic_dead.contains(expected_synthetic),
            "source scanner missed {expected_synthetic} in {synthetic_dead:?}"
        );
    }

    // Zero dead code: every `Trusted.Framework.Link` declaration must be
    // reachable over `anneal-audit` inventory `dependencies` from the planned
    // linking root. Every hand-written declaration must be directly in
    // `reachable`; only non-hand-written Lean-generated auxiliaries
    // (constructors or closed compiler-generated suffixes) may resolve via
    // their parent.
    let deps: BTreeMap<&str, Vec<&str>> = decls
        .iter()
        .map(|d| {
            let ds = d["dependencies"].as_array().unwrap();
            (d["name"].as_str().unwrap(), ds.iter().map(|x| x.as_str().unwrap()).collect())
        })
        .collect();
    let kinds: BTreeMap<&str, &str> =
        decls.iter().map(|d| (d["name"].as_str().unwrap(), d["kind"].as_str().unwrap())).collect();
    let mut reachable = BTreeSet::new();
    let mut queue = VecDeque::from(["Trusted.Framework.CrossLangLinkedTheorem"]);
    while let Some(n) = queue.pop_front() {
        if reachable.insert(n) {
            queue.extend(deps.get(n).into_iter().flatten().copied());
        }
    }
    for hw in &handwritten {
        assert!(
            reachable.contains(hw.as_str()),
            "hand-written declaration {hw} must be directly reachable from CrossLangLinkedTheorem"
        );
    }
    let has_numeric_suffix = |s: &str, prefix: &str| {
        s.strip_prefix(prefix)
            .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
    };
    let is_generated_suffix = |last: &str| {
        has_numeric_suffix(last, "match_")
            || has_numeric_suffix(last, "proof_")
            || has_numeric_suffix(last, "eq_")
            || has_numeric_suffix(last, "_cstage")
            || has_numeric_suffix(last, "_sizeOf_")
            || [
                "eq_def",
                "eq_unfold",
                "splitter",
                "_sunfold",
                "_unary",
                "_mutual",
                "_sizeOf_inst",
                "_flat_ctor",
                "rec",
                "recOn",
                "casesOn",
                "below",
                "brecOn",
                "binductionOn",
                "ibelow",
                "noConfusion",
                "noConfusionType",
                "ctorIdx",
                "inj",
                "injEq",
                "sizeOf_spec",
            ]
            .contains(&last)
    };
    assert!(
        !is_generated_suffix("_dead_helper")
            && !is_generated_suffix("match_helper")
            && !is_generated_suffix("eq_helper"),
        "hand-written names must not be classified as compiler-generated suffixes"
    );
    let unreachable: Vec<&&str> = link_decls
        .iter()
        .filter(|n| {
            let mut cur: &str = n;
            loop {
                if reachable.contains(cur) {
                    return false;
                }
                if handwritten.contains(cur) {
                    return true;
                }
                let Some((parent, last)) = cur.rsplit_once('.') else { return true };
                if !(is_generated_suffix(last) || kinds.get(cur) == Some(&"constructor")) {
                    return true;
                }
                cur = parent;
            }
        })
        .collect();
    assert!(
        unreachable.is_empty(),
        "Trusted.Framework.Link declarations unreachable from \
         Trusted.Framework.CrossLangLinkedTheorem: {unreachable:?}"
    );

    // Non-vacuously inspect the compiled `.olean` files: the trusted module
    // emits no `partial` / `._unsafe_rec` constants (including for
    // `eraseDischargedStubGap` and `SimConv.disclosedGaps`), and the theory
    // module contains the linking soundness theorems, negative refutations,
    // and constructive positive canary.
    let stage = checker.stage().to_path_buf();
    let link_olean = stage.join("lib/Trusted/Framework/Link.olean");
    let theory_olean = stage.join("theory-lib/Anneal/Framework/Link.olean");
    let canaries_olean = stage.join("theory-lib/Anneal/Framework/LinkCanaries.olean");
    let check_script = stage.join("CheckLinkOleans.lean");
    run_lean_script(
        &mut checker,
        "check-link-oleans",
        &check_script,
        &format!(
            r#"import Lean
open Lean in
def main : IO Unit := do
  for (path, required) in [
      ({:?}, [`Trusted.Framework.SimConv.disclosedGaps,
              `Trusted.Framework.eraseDischargedStubGap,
              `Trusted.Framework.CrossLangLinkedTheorem]),
      ({:?}, [`Anneal.Framework.Link.link_erases_assumedExternalCallee,
              `Anneal.Framework.Link.link_unbridged_simConv_discloses_gap,
              `Anneal.Framework.Link.link_transfers_postcondition,
              `Anneal.Framework.Link.stub_realizable_of_verified_callee,
              `Anneal.Framework.Link.stubDischarge_blocked_of_abiCompat_false,
              `Anneal.Framework.Link.stubDischarge_blocked_of_noUnwind_mismatch,
              `Anneal.Framework.Link.stubDischarge_blocked_of_terminates_mismatch,
              `Anneal.Framework.Link.stubDischarge_blocked_of_noAbort_mismatch,
              `Anneal.Framework.Link.stubDischarge_blocked_of_related_unsafe_query,
              `Anneal.Framework.Link.stubDischarge_blocked_of_related_callee_behaviorPre_false,
              `Anneal.Framework.Link.stubDischarge_blocked_of_safetyOnly_invalid_return,
              `Anneal.Framework.Link.stubDischarge_blocked_of_related_return_violation,
              `Anneal.Framework.Link.link_blocked_of_existsWitness,
              `Anneal.Framework.Link.link_blocked_of_nonempty_refsA,
              `Anneal.Framework.Link.link_blocked_of_missing_unbridged_simConv_gap,
              `Anneal.Framework.Link.link_blocked_of_unlicensed_callee_claimShape,
              `Anneal.Framework.Link.link_blocked_of_missing_callee_claimShapeGap]),
      ({:?}, [`Anneal.Framework.LinkCanaries.canary_cross_lang_link_inhabited,
              `Anneal.Framework.LinkCanaries.canary_subsetHyper_claimShapeGap_blocked])] do
    let (data, _) ← readModuleData (System.FilePath.mk path)
    for n in required do
      unless data.constants.any (fun ci => ci.name == n) do
        throw (IO.userError s!"missing {{n}} in {{path}}")
    for ci in data.constants do
      if ci.isPartial || ci.name.toString.endsWith "._unsafe_rec" then
        throw (IO.userError s!"unexpected partial/_unsafe_rec constant: {{ci.name}}")
    for n in data.extraConstNames do
      if n.toString.endsWith "._unsafe_rec" then
        throw (IO.userError s!"unexpected extra _unsafe_rec constant: {{n}}")
"#,
            link_olean.to_string_lossy(),
            theory_olean.to_string_lossy(),
            canaries_olean.to_string_lossy()
        ),
    );

    // Negative: a `vetted` module attempting to import
    // `Trusted.Framework.Link` (`candidate:refinement`) fails closed in
    // `"preflight"`.
    fs::write(
        fix.root.join("trusted/lean/Trusted/VettedImportsLink.lean"),
        "-- anneal-trust-tier: vetted\n\
         module\n\
         prelude\n\
         public import Init.NotationExtra\n\
         public import Trusted.Framework.Link\n",
    )
    .unwrap();
    let err = fix.check_expected(Some(1), Some("preflight"), Some(false)).unwrap_err();
    assert!(
        err.message.contains(
            "vetted module Trusted.VettedImportsLink cannot import candidate:refinement module Trusted.Framework.Link"
        ),
        "{err}"
    );
}
