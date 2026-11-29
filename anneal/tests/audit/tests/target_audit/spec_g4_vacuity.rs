// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Specification `userDeclarations` scoping and anti-vacuity binder checks for
//! `inspectSpecVacuity` (`unused_spec_binding`).

use super::*;

fn unused_spec_binding_map(report: &Json) -> BTreeMap<String, String> {
    report["specWarnings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|w| w["code"] == "unused_spec_binding")
        .map(|w| {
            (
                w["declaration"].as_str().unwrap().to_owned(),
                w["message"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

/// Auxiliary inductive, structure, deriving, and recursive declarations in
/// `TargetRole::Specification` (across `prelude` and `module` modes, plus
/// unreached definitions in imported shared specification modules) must emit
/// zero false-positive `unused_spec_binding` warnings.
#[test]
fn preflight_user_decls_ignore_compiler_auxiliaries_and_unreached_shared_defs() {
    let rich_aux_body = "namespace SpecRich\n\
        inductive Color where | red | green | blue\n  \
          deriving BEq, DecidableEq, Repr, Inhabited, Ord, Hashable\n\
        structure PolyBase.{u} (α : Type u) where\n  tag : Nat := 7\n  item : α\n\
        structure PolyChild.{u} (α : Type u) extends PolyBase (Option α) where\n  \
          extra : Nat := tag + 1\n\
        abbrev IdxFam (_phantomIdx : Nat) : Type := Nat\n\
        inductive IndexedViaAlias : IdxFam 0 → Type where\n  \
          | zero : IndexedViaAlias 0\n  \
          | step (k : Nat) (prev : IndexedViaAlias k) : IndexedViaAlias (k + 1)\n\
        def listSum (xs : List Nat) : Nat :=\n  \
          match xs with | [] => 0 | x :: rest => x + listSum rest\n\
        def wfCountdown (n : Nat) : Nat :=\n  \
          if h : 0 < n then wfCountdown (n - 1) + 1 else 0\n\
        termination_by n\n\
        decreasing_by exact Nat.sub_lt h (by decide)\n\
        mutual\n  \
          def isEven (n : Nat) : Bool := match n with | 0 => true | k + 1 => isOdd k\n  \
          def isOdd (n : Nat) : Bool := match n with | 0 => false | k + 1 => isEven k\n\
        end\n\
        end SpecRich";

    let mut f_prelude = Fixture::new(
        "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := ⟨rfl, rfl, rfl⟩\n",
    );
    f_prelude.set(
        "SpecShared",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         def SpecShared.unreachedHelper (unusedSharedParam : Nat) (x : Nat) : Nat := x + 1\n\
         def SpecShared.reachedId (x : Nat) : Nat := x\n",
    );
    f_prelude.set(
        "Spec",
        TargetRole::Specification,
        &format!(
            "prelude\nimport Model\nimport SpecShared\nimport Init.Data.List.Basic\n\
             import Init.Data.Ord.Basic\nimport Init.WF\n{rich_aux_body}\n\
             def Spec.specs (p : BitVec 8) : Prop :=\n  \
               (if h : SpecRich.listSum [SpecShared.reachedId p.toNat] > 0 then\n     \
                  have _ := h\n     p &&& p = p\n   \
                else p &&& p = p) ∧\n  \
               ((if h2 : p.toNat = 0 then (fun x : BitVec 8 => have _ := h2; x = x)\n    \
                 else (fun x : BitVec 8 => x = x)) p)\n"
        ),
    );
    let rep_prelude = f_prelude.run().unwrap();
    assert_eq!(rep_prelude["specWarnings"], serde_json::json!([]));

    let mut f_mod = Fixture::new(
        "module\nprelude\npublic import Expected\n@[expose] public section\n\
         theorem Proof.verify : Expected.claim := ⟨rfl, ⟨rfl, rfl⟩⟩\nend\n",
    );
    f_mod.set(
        "Model",
        TargetRole::Model,
        "module\nprelude\npublic import Init.Data.BitVec.Basic\n@[expose] public section\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\nend\n",
    );
    f_mod.set(
        "Captured",
        TargetRole::Capture,
        "module\nprelude\npublic import Model\n@[expose] public section\n\
         def Captured.program : BitVec 8 := 7#8\nend\n",
    );
    f_mod.set(
        "Spec",
        TargetRole::Specification,
        &format!(
            "module\nprelude\npublic import Model\npublic import Init.Data.List.Basic\n\
             public import Init.Data.Ord.Basic\npublic import Init.WF\nimport Init.WFTactics\n\
             set_option linter.unusedVariables false\n\
             def implicitModulePriv (unusedModPriv : Nat) (x : Nat) : Nat := x\n\
             @[expose] public section\n{rich_aux_body}\n\
             def Spec.specs (p : BitVec 8) : Prop :=\n  \
               p.toNat = p.toNat ∧ p &&& p = p\nend\n"
        ),
    );
    f_mod.set(
        "Expected",
        TargetRole::Expected,
        "module\nprelude\npublic import Model\npublic import Captured\npublic import Spec\n\
         @[expose] public section\n\
         def Expected.claim : Prop :=\n  \
           Trusted.MirSemantics.UnitTheorem\n    \
             (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n\
         end\n",
    );
    let map_mod = unused_spec_binding_map(&f_mod.run().unwrap());
    assert_eq!(map_mod.len(), 1, "{map_mod:?}");
    assert!(
        map_mod["implicitModulePriv"].contains("unusedModPriv"),
        "{map_mod:?}"
    );
}

/// Unused user-named bindings across author-written `def`/`abbrev` declarations
/// must be caught across compiler-suffix spoofs, `let`-DAGs, non-atomic struct
/// updates, beta-redex wrappers, and arbitrary control-flow (`if`, `match`,
/// `Or`, `Exists`, implication, literal-argument calls) with zero false
/// `vacuity_check_truncated` warnings.
#[test]
fn authored_defs_catch_unused_binders_spoofs_and_control_flow_without_truncation() {
    let setup_mock = |extra_sem_decls: &str, spec_src: &str| {
        let mut f = Fixture::new(
            "prelude\nimport Expected\n\
             theorem Proof.verify : Expected.claim := ⟨rfl, .inr True.intro, .inr True.intro⟩\n",
        );
        f.set(
            "Model",
            TargetRole::Model,
            &format!(
                "prelude\nimport Init.Data.List.Basic\nnamespace Trusted.MirAst\n\
                 structure Program where\n  bodies : List Nat\n  pointerWidthBits : Nat\n  \
                   mirProfileVersion : Nat\n  entryDefId : Nat\n  scope : Nat\n  \
                   overflowChecks : Bool\n  panicStrategy : Nat\n  hasLocalPanicHandler : Bool\n\
                 end Trusted.MirAst\nnamespace Trusted.MirSemantics\n\
                 structure Val where\n  raw : Nat\n\
                 structure Specs where\n  \
                   safety : String → List Val → Prop\n  \
                   property : Trusted.MirAst.Program → Prop\n\
                 {extra_sem_decls}\
                 structure Crate where\n  program : Trusted.MirAst.Program\n  specs : Specs\n\
                 def UnitTheorem (c : Crate) : Prop :=\n  \
                   c.program.bodies = [] ∧ (c.specs.safety \"\" [] ∨ True) ∧\n  \
                   (c.specs.property c.program ∨ True)\n\
                 end Trusted.MirSemantics\n"
            ),
        );
        f.set(
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Model\n\
             def Captured.program : Trusted.MirAst.Program :=\n  \
               ⟨[], 64, 1, 0, 0, false, 0, false⟩\n",
        );
        f.set("Spec", TargetRole::Specification, spec_src);
        f.set(
            "Expected",
            TargetRole::Expected,
            "prelude\nimport Model\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop :=\n  \
               Trusted.MirSemantics.UnitTheorem\n    \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
        );
        f
    };

    let map_specs = unused_spec_binding_map(
        &setup_mock(
            "",
            "prelude\nimport Model\nnamespace Spec\n\
             def Spoof.noConfusion (unusedId : String)\n    \
                 (args : List Trusted.MirSemantics.Val) : Prop :=\n  \
               match args with\n  \
               | [] => if unusedDite : (0 : Nat) = 0 then True else True\n  \
               | [unusedElem] => True\n  | _ :: _ :: _ => True\n\
             private def Spoof.splitter (p : Trusted.MirAst.Program) : Prop :=\n  \
               let unusedLet : Nat := 0\n  (∀ unusedForall : Nat, p.pointerWidthBits = 64) ∨ True\n\
             def specsAlias : Trusted.MirSemantics.Specs :=\n  \
               { safety := Spoof.noConfusion, property := Spoof.splitter }\n\
             def specs : Trusted.MirSemantics.Specs := specsAlias\nend Spec\n",
        )
        .run()
        .unwrap(),
    );
    let safety_msg = &map_specs["Spec.Spoof.noConfusion"];
    for b in ["unusedId", "unusedDite", "unusedElem"] {
        assert!(safety_msg.contains(b), "expected `{b}` in `{safety_msg}`");
    }
    let prop_msg = &map_specs["Spec.Spoof.splitter"];
    for b in ["unusedLet", "unusedForall"] {
        assert!(prop_msg.contains(b), "expected `{b}` in `{prop_msg}`");
    }

    let rep_contracts = setup_mock(
        "structure CallerMemory where\n  tag : Nat := 0\n\
         structure Query where\n  args : List Val\n\
         structure Out where\n  ret : Val\n\
         structure EffectMask where\n  terminates : Bool\n  noUnwind : Bool\n\
         structure FnContract where\n  \
           safetyPre : Query → Prop := fun _ => True\n  \
           behaviorPre : Query → Prop := fun _ => True\n  \
           postReturn : Query → Out → Prop := fun _ _ => True\n  \
           postUnwind : Query → CallerMemory → Prop := fun _ _ => True\n  \
           effects : EffectMask\n\
         structure ContractSignature where\n  arity : Nat\n\
         structure ContractEntry where\n  \
           identity : String\n  contract : FnContract\n  signature : ContractSignature\n  \
           requireInhabited : Bool := true\n\
         def ContractSpecs (_entries : List ContractEntry) : Specs :=\n  \
           { safety := fun _ _ => True, property := fun p => p.pointerWidthBits = 64 }\n",
        "prelude\nimport Model\nimport Init.WF\nimport Init.WFTactics\n\
         set_option linter.unusedVariables false\nnamespace Spec\n\
         open Trusted.MirAst Trusted.MirSemantics\n\
         private def entrySatisfiesStepBound (p : Program) (_id : String)\n    \
             (_sig : ContractSignature) (_c : FnContract) (bound : Query → Nat) : Prop :=\n  \
           p.pointerWidthBits + bound ⟨[]⟩ ≥ 64\n\
         def fn0_pre (unusedPreQ : Query) : Prop := True\n\
         def fn0_poly_eta_safety {α : Type} (unusedPolyEtaQ : Query) : Prop := True\n\
         def fn0_tc_safety [DecidableEq String] (unusedTcSafetyQ : Query) : Prop := True\n\
         def fn0_explicit_app_helper (k : Nat) (unusedExplicitHelperQ : Query) : Prop :=\n  \
           k = 0\n\
         abbrev abbrevUnusedPred : Query → Prop := fun unusedAbbrevQ => True\n\
         noncomputable def pure_unused_helper (unusedPureArg : Nat) : Prop := True\n\
         noncomputable def pure_used_helper (x : Nat) : Nat := if x > 0 then x else 0\n\
         def pure_rec_len (xs : List Nat) : Nat :=\n  \
           match xs with | [] => 0 | _ :: rest => 1 + pure_rec_len rest\n\
         def pure_wf1 (a b : Nat) : Nat :=\n  \
           if h : 0 < a then pure_wf1 (a - 1) b else b\n\
         termination_by a\n\
         decreasing_by exact Nat.sub_lt h (by decide)\n\
         structure HasPureField (h : ∀ (unusedProjP : Nat), True) where\n  \
           pure_field : Nat\n\
         def HasPureField.pure_spoof_proj (unusedExtraProj : Nat)\n    \
             (h : ∀ _ : Nat, True) (s : HasPureField h) : Nat := s.1\n\
         def HasPureField.pure_spoof_arity (unusedArityProj : Nat)\n    \
             (s : HasPureField (fun _ => True.intro)) : Nat := s.1\n\
         def depMatchUsed (p : Program) : Prop :=\n  \
           match hMatchUsed : p.bodies with\n  \
           | [] => let _ := hMatchUsed; p.pointerWidthBits = 64\n  \
           | _ :: _ => p.pointerWidthBits = 64\n\
         def depMatchUnused (p : Program) : Prop :=\n  \
           match hMatchUnused : p.bodies with\n  \
           | [] => p.pointerWidthBits = 64\n  \
           | _ :: _ => p.pointerWidthBits = 64\n\
         def sharedLetCleanPost : Query → Out → Prop :=\n  \
           let ok := fun x : Nat => x < 10\n  \
           fun q out => ok q.args.length ∧ ok out.ret.raw\n\
         def betaLeaf (unusedBetaLeafQ : Query) : Prop := True\n\
         def orBranchLeaf (unusedOrLeafP : Program) : Prop := True\n\
         def iteBranchLeaf (unusedIteLeafP : Program) : Prop := True\n\
         def existsLeaf (n : Nat) (unusedExistsLeafP : Program) : Prop := n = 0\n\
         def fn0_post (_q : Query) (unusedOut : Out) : Prop :=\n  \
           let f1 := fun (arg1 : Nat) => arg1 + 1\n  \
           let f2 (arg2 : Nat) : Nat := arg2 + 1\n  \
           let f3 (arg3 : Nat) (arg4 : Bool) : Nat := if arg4 then arg3 else 0\n  \
           let p5 (arg5 : Nat) : Prop := arg5 = 0\n  \
           let pureProj := (⟨0⟩ : HasPureField (fun _ => True.intro)).pure_field\n  \
           let _ := f1 0 + f2 0 + f3 0 true + pure_used_helper 1 + pure_rec_len [] +\n    \
             pure_wf1 1 2 + pureProj\n  \
           p5 0 ∧\n  \
           (∀ (g : (x1 : Nat) → (x2 : Bool) → (x3 : String) → Val),\n    \
             (g 0 true \"\").raw = 0) ∧\n  \
           (if hElse : _q.args.isEmpty = true then True else have _ := hElse; True)\n\
         def fn0_max_steps (unusedStepQ : Query) : Nat := 10\n\
         def fn1_max_steps (_q : Query) : Nat := 5\n\
         def base_safety (unusedSubBaseQ : Query) : Prop := True\n\
         def polyBaseContract {α : Type} : FnContract :=\n  \
           { safetyPre := base_safety, effects := { terminates := true, noUnwind := true } }\n\
         def baseEntry : ContractEntry :=\n  \
           { identity := \"demo::sub0\", contract := polyBaseContract (α := Nat),\n    \
             signature := ⟨0⟩ }\n\
         def fn0_contract : FnContract :=\n  \
           let wrap := fun q => betaLeaf q\n  \
           { (baseEntry.contract) with\n    \
             behaviorPre := fun q => wrap q ∧ fn0_pre q,\n    \
             postReturn := fn0_post }\n\
         def mkEntry (e : ContractEntry) : ContractEntry := e\n\
         def mkEntries : Nat → List ContractEntry\n  \
           | 0 => []\n  \
           | n + 1 =>\n    \
             mkEntry {\n      \
               identity := \"demo::f\",\n      \
               signature := ⟨0⟩,\n      \
               contract := {\n        \
                 postReturn := sharedLetCleanPost,\n        \
                 effects := { terminates := true, noUnwind := true } } } :: mkEntries n\n\
         def contractList : List ContractEntry :=\n  \
           mkEntry { identity := \"demo::main\", contract := fn0_contract, signature := ⟨0⟩ } ::\n  \
           mkEntry {\n    \
             identity := \"demo::poly\",\n    \
             signature := ⟨0⟩,\n    \
             contract := {\n      \
               safetyPre := fun q => fn0_poly_eta_safety (α := Nat) q,\n      \
               behaviorPre := fun q => fn0_explicit_app_helper 0 q ∧ fn0_tc_safety q ∧\n        \
                 abbrevUnusedPred q,\n      \
               effects := { terminates := true, noUnwind := true } } } ::\n  \
           mkEntries 260\n\
         def dagLeaf (unusedDagLeafP : Program) : Prop := True\n\
         def okProp (p : Program) : Prop := p.pointerWidthBits = 64\n\
         def dagSharedProp : Program → Prop :=\n  \
           let s0 := fun p : Program => okProp p ∧ okProp p\n  \
           fun p => s0 p ∧ s0 p ∧ dagLeaf p\n\
         def namedProp (p : Program) : Prop :=\n  \
           (let cs := ContractSpecs contractList; cs.2 p) ∧\n  \
           depMatchUsed p ∧\n  \
           depMatchUnused p ∧\n  \
           entrySatisfiesStepBound p \"demo::f\" ⟨0⟩ fn0_contract fn0_max_steps ∧\n  \
           entrySatisfiesStepBound p \"demo::g\" ⟨0⟩ fn0_contract fn1_max_steps ∧\n  \
           dagSharedProp p ∧\n  \
           (if p.pointerWidthBits = 64 then iteBranchLeaf p else True) ∧\n  \
           (orBranchLeaf p ∨ okProp p) ∧\n  \
           Exists (fun (k : Nat) => existsLeaf k p)\n\
         def specs : Specs :=\n  \
           let c := ContractSpecs contractList\n  \
           { safety := c.safety, property := namedProp }\n\
         end Spec\n",
    )
    .run()
    .unwrap();

    let trunc_warnings: Vec<_> = rep_contracts["specWarnings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|w| w["code"] == "vacuity_check_truncated")
        .collect();
    assert!(
        trunc_warnings.is_empty(),
        "unexpected truncation warnings: {trunc_warnings:?}"
    );

    let map_contracts = unused_spec_binding_map(&rep_contracts);
    for (k, sub) in [
        ("Spec.fn0_pre", "unusedPreQ"),
        ("Spec.fn0_poly_eta_safety", "unusedPolyEtaQ"),
        ("Spec.fn0_tc_safety", "unusedTcSafetyQ"),
        ("Spec.fn0_explicit_app_helper", "unusedExplicitHelperQ"),
        ("Spec.abbrevUnusedPred", "unusedAbbrevQ"),
        ("Spec.pure_unused_helper", "unusedPureArg"),
        ("Spec.HasPureField.pure_spoof_proj", "unusedExtraProj"),
        ("Spec.HasPureField.pure_spoof_arity", "unusedArityProj"),
        ("Spec.depMatchUnused", "hMatchUnused"),
        ("Spec.betaLeaf", "unusedBetaLeafQ"),
        ("Spec.orBranchLeaf", "unusedOrLeafP"),
        ("Spec.iteBranchLeaf", "unusedIteLeafP"),
        ("Spec.existsLeaf", "unusedExistsLeafP"),
        ("Spec.fn0_post", "unusedOut"),
        ("Spec.fn0_max_steps", "unusedStepQ"),
        ("Spec.base_safety", "unusedSubBaseQ"),
        ("Spec.dagLeaf", "unusedDagLeafP"),
    ] {
        assert!(
            map_contracts[k].contains(sub),
            "missing `{sub}` for `{k}` in {map_contracts:?}"
        );
    }
    assert!(
        !map_contracts["Spec.fn0_poly_eta_safety"].contains('α'),
        "unexpected type parameter warning in {}",
        map_contracts["Spec.fn0_poly_eta_safety"]
    );
    for clean_binder in [
        "hElse", "arg1", "arg2", "arg3", "arg4", "arg5", "x1", "x2", "x3",
    ] {
        assert!(
            !map_contracts["Spec.fn0_post"].contains(clean_binder),
            "unexpected `{clean_binder}` in {map_contracts:?}"
        );
    }
    for clean_decl in [
        "Spec.entrySatisfiesStepBound",
        "Spec.pure_used_helper",
        "Spec.pure_rec_len",
        "Spec.pure_wf1",
        "Spec.HasPureField.pure_field",
        "Spec.depMatchUsed",
        "Spec.sharedLetCleanPost",
        "Spec.fn1_max_steps",
        "Spec.polyBaseContract",
        "Spec.mkEntries",
        "Spec.okProp",
        "Spec.dagSharedProp",
        "Spec.namedProp",
        "Spec.specs",
    ] {
        assert!(
            !map_contracts.contains_key(clean_decl),
            "unexpected {clean_decl} in {map_contracts:?}"
        );
    }
}

/// Nested `where` / `let rec` bindings, multi-arg dependent match motives, and
/// escaped Lean identifiers (`#`, `?`, `.`, `✝`) must round-trip losslessly
/// through `"spec-preflight"` `encodeCanonName` -> `decodeCanonName?` across
/// both `prelude` and `module` modes without false positives, while catching
/// vacuous `where`, `let rec`, and escaped-name binders.
#[test]
fn preflight_user_decls_where_letrec_multi_motive_and_escaped_names() {
    let prelude_spec = "prelude\nimport Model\nimport Init.WF\n\
        abbrev MotivePair := (a b : Nat) → Prop\n\
        def Spec.multiMotiveClean (x y : Nat) : Prop :=\n  \
          match (motive := (a b : Nat) → Prop) x, y with\n  \
          | 0, 0 => True\n  \
          | _, _ => False\n\
        def Spec.aliasMotiveClean (x y : Nat) : Prop :=\n  \
          match (motive := MotivePair) x, y with\n  \
          | 0, 0 => True\n  \
          | _, _ => False\n\
        def Spec.withWhereClean (n : Nat) : Nat := helper n\n\
        where\n  \
          helper (k : Nat) : Nat :=\n    \
            let rec inner : Nat → Nat\n      \
              | 0 => 1\n      \
              | m + 1 => inner m\n    \
            inner k\n\
        def Spec.withWhereProof (n : Nat) : Nat := n\n\
        where\n  \
          lem (k : Nat) : k = k := rfl\n\
        def Spec.withLetRecClean (n : Nat) : Nat :=\n  \
          let rec loop : Nat → Nat\n    \
            | 0 => 0\n    \
            | k + 1 => loop k\n  \
          loop n\n\
        private def Spec.privWhereClean (n : Nat) : Nat := phelp n\n\
        where\n  \
          phelp (k : Nat) : Nat := k\n\
        def Spec.«#hashClean» (n : Nat) : Nat := n\n\
        def Spec.«?qClean» (n : Nat) : Nat := n\n\
        def Spec.«dotted.clean✝» (n : Nat) : Nat := n\n\
        def Spec.withWhereVacuous (n : Nat) : Bool := helper n\n\
        where\n  \
          helper (unusedWhereArg : Nat) : Bool :=\n    \
            let rec inner (unusedNestedArg : Nat) : Bool := true\n    \
            inner 0\n\
        def Spec.withLetRecVacuous (n : Nat) : Nat :=\n  \
          let rec go (unusedGoArg : Nat) : Nat := n\n  \
          go n\n\
        def Spec.«dotted.vacuous✝» (unusedDotArg : Nat) : Bool := true\n\
        theorem Spec.thmWhereClean (n : Nat) : n = n := lem n\n\
        where\n  \
          lem (k : Nat) : k = k := rfl\n\
        def Spec.outerWithInType (n : Nat) : Nat :=\n  \
          let rec outer\n    \
            (_h : (let rec inType (k : Nat) : Nat := k; inType 0) = 0 → True)\n    \
            : Nat := n\n  \
          outer (fun _ => trivial)\n\
        def Spec.outerWithInTypeVac (n : Nat) : Nat :=\n  \
          let rec outer\n    \
            (_h : (let rec inTypeVac (unusedHdr : Nat) : Nat := 0;\n      \
              inTypeVac 0) = 0 → True)\n    \
            : Nat := n\n  \
          outer (fun _ => trivial)\n\
        def Spec.outerEqnsInType (n : Nat) : Nat :=\n  \
          let rec eqns\n    \
            (h : (let rec inEqnTy (k : Nat) : Nat := k; inEqnTy 0) = 0 → True)\n    \
            : Nat → Nat\n    \
            | 0 => 0\n    \
            | m + 1 => eqns h m\n  \
          eqns (fun _ => trivial) n\n\
        def Spec.inWhereHeader (n : Nat) : Nat := go (fun _ => trivial)\n\
        where\n  \
          go (_h : (let rec inWTy (k : Nat) : Nat := k; inWTy 0) = 0 → True)\n    \
            : Nat := n\n\
        def Spec.letRecRetTy (n : Nat) : Nat :=\n  \
          let rec outer : ((let rec inRet (k : Nat) : Nat := k;\n    \
            inRet 0) = 0 → True) → Nat := fun _ => n\n  \
          outer (fun _ => trivial)\n\
        theorem Spec.deadFirst : True := by\n  \
          first | exact trivial | exact (let rec dead1 : True := trivial; dead1)\n\
        theorem Spec.showDeadFirst : True :=\n  \
          show True by\n    \
            first | exact trivial | exact (let rec deadShow : True := trivial; deadShow)\n\
        theorem Spec.sufficesDeadFirst : True :=\n  \
          suffices h : True by\n    \
            first | exact h | exact (let rec deadSuff : True := h; deadSuff)\n  \
          trivial\n\
        def Spec.showLiveTacVac : Nat :=\n  \
          show Nat by\n    \
            exact (let rec liveShow (unusedShowArg : Nat) : Nat := 0; liveShow 1)\n\
        def Spec.whereDeadFirst : True := h\n\
        where\n  \
          h : True := by\n    \
            first | exact trivial | exact (let rec dead2 : True := trivial; dead2)\n\
        def Spec.wfDeadDecr (n : Nat) : Nat :=\n  \
          if h : 0 < n then Spec.wfDeadDecr (n - 1) + 1 else 0\n\
        termination_by n\n\
        decreasing_by\n  \
          first\n  \
          | exact Nat.sub_lt h (by decide)\n  \
          | exact (let rec deadDecr : n - 1 < n := Nat.sub_lt h (by decide);\n      \
              deadDecr)\n\
        def Spec.nonRecDefTermBy (n : Nat) : Nat := n\n\
        termination_by\n  \
          (let rec deadTermHelper (k : Nat) : Nat := k; deadTermHelper n)\n\
        def Spec.nonRecLetRecTermBy (n : Nat) : Nat :=\n  \
          let rec inner (m : Nat) : Nat := m\n  \
          termination_by\n    \
            (let rec deadInnerTerm (k : Nat) : Nat := k; deadInnerTerm m)\n  \
          inner n\n\
        def Spec.nonRecWhereTermBy (n : Nat) : Nat := g n\n\
        where\n  \
          g (m : Nat) : Nat := m\n  \
          termination_by\n    \
            (let rec deadWhereTerm (k : Nat) : Nat := k; deadWhereTerm m)\n\
        private def Spec.privNonRecTermBy (n : Nat) : Nat := n\n\
        termination_by\n  \
          (let rec deadPrivTerm (k : Nat) : Nat := k; deadPrivTerm n)\n\
        def Spec.liveTacticVac : Nat := by\n  \
          exact (let rec live1 (unusedTacArg : Nat) : Nat := 0; live1 1)\n\
        def Spec.whereLiveTacVac (n : Nat) : Nat := go n\n\
        where\n  \
          go (k : Nat) : Nat := by\n    \
            exact (let rec liveW (unusedWTacArg : Nat) : Nat := k; liveW 0)\n\
        def Spec.propMotiveVac (x y : Nat) (h : x = y)\n    \
            (p : ∀ _ : Nat, x = 0) : ∀ _ : Nat, y = 0 :=\n  \
          Eq.rec (motive := fun z _ => ∀ (unusedMotiveQ : Nat), z = 0) p h\n\
        def Spec.typeMotiveVac (x y : Nat) (h : x = y)\n    \
            (v : { a : Nat // ∀ _ : Nat, a = x }) :\n    \
            { a : Nat // ∀ _ : Nat, a = y } :=\n  \
          Eq.rec\n    \
            (motive := fun z _ =>\n      \
              { a : Nat // ∀ (unusedTypeMotiveQ : Nat), a = z })\n    \
            v h\n\
        def Spec.polyIdPropVac (x : Nat) (h : ∀ _ : Nat, x = x) :\n    \
            ∀ _ : Nat, x = x :=\n  \
          @id (∀ (unusedIdQ : Nat), x = x) h\n\
        def Spec.typeMotiveClean (x y : Nat) (h : x = y) (v : Fin x) : Fin y :=\n  \
          Eq.rec (motive := fun z _ => Fin z) v h\n\
        def Spec.constPropMatchClean (x : Nat) (p : Prop) (hp : p) : p :=\n  \
          match x with\n  \
          | 0 => hp\n  \
          | _ + 1 => hp\n\
        def Spec.specs (p : BitVec 8) : Prop :=\n  \
          Spec.multiMotiveClean p.toNat p.toNat ∧\n  \
          Spec.aliasMotiveClean p.toNat 0 ∧\n  \
          Spec.withWhereClean (Spec.withWhereProof p.toNat) ≥ 0 ∧\n  \
          Spec.withLetRecClean p.toNat ≥ 0 ∧\n  \
          Spec.privWhereClean p.toNat ≥ 0 ∧\n  \
          Spec.«#hashClean» (Spec.«?qClean» (Spec.«dotted.clean✝» p.toNat)) ≥ 0 ∧\n  \
          Spec.withWhereVacuous p.toNat = true ∧\n  \
          Spec.withLetRecVacuous p.toNat ≥ 0 ∧\n  \
          Spec.«dotted.vacuous✝» p.toNat = true ∧\n  \
          Spec.outerWithInType p.toNat ≥ 0 ∧\n  \
          Spec.outerWithInTypeVac p.toNat ≥ 0 ∧\n  \
          Spec.outerEqnsInType p.toNat ≥ 0 ∧\n  \
          Spec.inWhereHeader p.toNat ≥ 0 ∧\n  \
          Spec.letRecRetTy p.toNat ≥ 0 ∧\n  \
          Spec.whereDeadFirst = Spec.deadFirst ∧\n  \
          Spec.showDeadFirst = Spec.sufficesDeadFirst ∧\n  \
          Spec.showLiveTacVac ≥ 0 ∧\n  \
          Spec.wfDeadDecr p.toNat ≥ 0 ∧\n  \
          Spec.nonRecDefTermBy p.toNat ≥ 0 ∧\n  \
          Spec.nonRecLetRecTermBy p.toNat ≥ 0 ∧\n  \
          Spec.nonRecWhereTermBy p.toNat ≥ 0 ∧\n  \
          Spec.privNonRecTermBy p.toNat ≥ 0 ∧\n  \
          Spec.liveTacticVac ≥ 0 ∧\n  \
          Spec.whereLiveTacVac p.toNat ≥ 0 ∧\n  \
          Spec.constPropMatchClean p.toNat True trivial = trivial\n";
    let mut f = Fixture::new(
        "prelude\nimport Expected\nimport Spec\n\
         theorem Proof.verify : Expected.claim := by\n  \
           sorry\n",
    );
    f.request.allow_sorry_in_proof = true;
    f.set("Spec", TargetRole::Specification, prelude_spec);
    let mut checker = f.checker();
    let report = checker.run_target(&f.request).unwrap();
    let map = unused_spec_binding_map(&report);
    for (decl, arg) in [
        ("Spec.withWhereVacuous.helper", "unusedWhereArg"),
        ("Spec.withWhereVacuous.helper.inner", "unusedNestedArg"),
        ("Spec.withLetRecVacuous.go", "unusedGoArg"),
        ("Spec.dotted.vacuous✝", "unusedDotArg"),
        ("Spec.outerWithInTypeVac.inTypeVac", "unusedHdr"),
        ("Spec.liveTacticVac.live1", "unusedTacArg"),
        ("Spec.showLiveTacVac.liveShow", "unusedShowArg"),
        ("Spec.whereLiveTacVac.go.liveW", "unusedWTacArg"),
        ("Spec.propMotiveVac", "unusedMotiveQ"),
        ("Spec.typeMotiveVac", "unusedTypeMotiveQ"),
        ("Spec.polyIdPropVac", "unusedIdQ"),
    ] {
        assert!(
            map.get(decl).is_some_and(|m| m.contains(arg)),
            "missing `{arg}` warning for `{decl}` in {map:?}"
        );
    }
    for clean_decl in [
        "Spec.multiMotiveClean",
        "Spec.aliasMotiveClean",
        "Spec.withWhereClean",
        "Spec.withWhereClean.helper",
        "Spec.withWhereClean.helper.inner",
        "Spec.withWhereProof",
        "Spec.withWhereProof.lem",
        "Spec.withLetRecClean",
        "Spec.withLetRecClean.loop",
        "Spec.privWhereClean",
        "Spec.privWhereClean.phelp",
        "Spec.#hashClean",
        "Spec.?qClean",
        "Spec.dotted.clean✝",
        "Spec.thmWhereClean",
        "Spec.thmWhereClean.lem",
        "Spec.outerWithInType",
        "Spec.outerWithInType.outer",
        "Spec.outerWithInType.inType",
        "Spec.outerEqnsInType",
        "Spec.outerEqnsInType.eqns",
        "Spec.outerEqnsInType.inEqnTy",
        "Spec.inWhereHeader",
        "Spec.inWhereHeader.go",
        "Spec.inWhereHeader.inWTy",
        "Spec.letRecRetTy",
        "Spec.letRecRetTy.outer",
        "Spec.letRecRetTy.inRet",
        "Spec.deadFirst",
        "Spec.showDeadFirst",
        "Spec.sufficesDeadFirst",
        "Spec.whereDeadFirst",
        "Spec.whereDeadFirst.h",
        "Spec.wfDeadDecr",
        "Spec.nonRecDefTermBy",
        "Spec.nonRecLetRecTermBy",
        "Spec.nonRecLetRecTermBy.inner",
        "Spec.nonRecWhereTermBy",
        "Spec.nonRecWhereTermBy.g",
        "Spec.privNonRecTermBy",
        "Spec.typeMotiveClean",
        "Spec.constPropMatchClean",
        "Spec.specs",
    ] {
        assert!(
            !map.contains_key(clean_decl),
            "unexpected false positive for `{clean_decl}` in {map:?}"
        );
    }

    let module_spec = "module\nprelude\npublic import Model\n\
        @[expose] public section\n\
        def Spec.modWhereClean (n : Nat) : Nat := helper n\n\
        where\n  \
          helper (k : Nat) : Nat := k + 1\n\
        def Spec.modWhereVacuous (n : Nat) : Bool := helper n\n\
        where\n  \
          helper (unusedModArg : Nat) : Bool := true\n\
        def Spec.modNonRecTermBy (n : Nat) : Nat := n\n\
        termination_by\n  \
          (let rec deadModTerm (k : Nat) : Nat := k; deadModTerm n)\n\
        def Spec.specs (p : BitVec 8) : Prop :=\n  \
          Spec.modWhereClean p.toNat ≥ 0 ∧\n  \
          Spec.modWhereVacuous p.toNat = true ∧\n  \
          Spec.modNonRecTermBy p.toNat ≥ 0\n\
        end\n";
    let mut f_mod = Fixture::new(
        "module\nprelude\npublic import Expected\n\
         public theorem Proof.verify : Expected.claim := by\n  \
           sorry\n",
    );
    f_mod.set(
        "Model",
        TargetRole::Model,
        "module\nprelude\npublic import Init.Data.BitVec.Basic\n\
         @[expose] public section\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\nend\n",
    );
    f_mod.set(
        "Captured",
        TargetRole::Capture,
        "module\nprelude\npublic import Model\n\
         @[expose] public section\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\nend\n",
    );
    f_mod.set("Spec", TargetRole::Specification, module_spec);
    f_mod.set(
        "Expected",
        TargetRole::Expected,
        "module\nprelude\npublic import Model\npublic import Captured\npublic import Spec\n\
         @[expose] public section\n\
         def Expected.claim : Prop :=\n  \
           Trusted.MirSemantics.UnitTheorem \
             (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n\
         end\n",
    );
    f_mod.request.allow_sorry_in_proof = true;
    let mut mod_checker = f_mod.checker();
    let mod_report = mod_checker.run_target(&f_mod.request).unwrap();
    let mod_map = unused_spec_binding_map(&mod_report);
    assert!(
        mod_map.get("Spec.modWhereVacuous.helper").is_some_and(|m| m.contains("unusedModArg")),
        "missing module where vacuity warning in {mod_map:?}"
    );
    assert!(
        !mod_map.contains_key("Spec.modWhereClean.helper"),
        "unexpected warning for module clean where helper in {mod_map:?}"
    );
}

/// Fail-closed negative coverage for `resolveAuthoredSpecDefs`
/// (`"target-audit"`) and `inspect_target_with_modes` cache-miss checks
/// (digest tampering, per-closure preflight isolation, missing or partial
/// preflight inventories, missing public/private declarations, and malformed
/// canonical names).
#[test]
fn target_audit_spec_preflight_inventory_and_digest_gates_fail_closed() {
    let mut f = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim :=\n  \
           And.intro rfl (And.intro rfl BitVec.and_self)\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         private def Spec.privHelper (n : Nat) : Nat := n\n\
         def Spec.specs (p : BitVec 8) : Prop :=\n  \
           Spec.privHelper p.toNat = Spec.privHelper p.toNat ∧ BitVec.and p p = p\n",
    );
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    checker.run_target(&f.request).unwrap();
    let proof_export = checker.inspect_target_export(&f.request).unwrap();
    let export_path = checker.stage().join("direct-proof-export.json");
    fs::write(&export_path, serde_json::to_vec(&proof_export).unwrap()).unwrap();

    let adm = checker.admitted().unwrap().clone();
    let non_proof_arts: Vec<Json> = adm
        .artifacts
        .iter()
        .filter(|(k, _)| *k != "Proof")
        .map(|(k, parts)| serde_json::json!([k, parts.to_wire()]))
        .collect();
    let libraries: Vec<&str> = adm.library_modules.iter().map(String::as_str).collect();
    let target_modules: Vec<Json> = f
        .request
        .modules
        .iter()
        .map(|m| {
            serde_json::json!({
                "module": m.module,
                "expectedSha256": m.expected_sha256,
                "role": m.role,
                "isModule": false,
            })
        })
        .collect();
    let base_audit_req = serde_json::json!({
        "mode": "target-audit",
        "sysroot": adm.prefix.to_string_lossy(),
        "artifacts": non_proof_arts,
        "foundation": adm.foundation_modules(),
        "libraries": libraries,
        "graph": &adm.graph,
        "axioms": &adm.axioms,
        "proofExportPath": export_path.to_string_lossy(),
        "target": {
            "modules": target_modules,
            "theoremModule": f.request.theorem_module,
            "theoremName": f.request.theorem_name,
            "expectedModule": f.request.expected_module,
            "expectedDeclaration": f.request.expected_declaration,
            "canonicalRoot": f.request.canonical_root,
            "subjectDeclaration": f.request.subject_declaration,
            "specificationDeclaration": f.request.specification_declaration,
            "allowSorryInProof": f.request.allow_sorry_in_proof,
            "bindings": &f.request.bindings,
        },
    });

    // 1. Direct `"target-audit"` JSON inventory negative controls.
    let valid_decl = serde_json::json!({
        "module": "Spec",
        "name": "Spec.specs",
        "kind": "def",
        "isPrivate": false,
    });
    for (label, mods_val, decls_val, expected_sub) in [
        (
            "only-mods",
            Some(serde_json::json!(["Spec"])),
            None,
            "missing specPreflightDecls in target-audit request",
        ),
        (
            "only-decls",
            None,
            Some(serde_json::json!([valid_decl])),
            "missing specPreflightMods in target-audit request",
        ),
        (
            "unpreflighted-mod",
            Some(serde_json::json!([])),
            Some(serde_json::json!([])),
            "unpreflighted specification module Spec",
        ),
        (
            "missing-public-decl",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec.ghostPublic",
                "kind": "def",
                "isPrivate": false,
            }])),
            "missing specification declaration Spec.ghostPublic in Spec",
        ),
        (
            "missing-private-decl",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec.ghostPriv",
                "kind": "def",
                "isPrivate": true,
            }])),
            "missing private specification declaration Spec.ghostPriv in Spec",
        ),
        (
            "invalid-encoded-name",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec..bad",
                "kind": "def",
                "isPrivate": false,
            }])),
            "invalid encoded specification declaration name Spec..bad",
        ),
        (
            "unescaped-hash-name",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec.#bad",
                "kind": "def",
                "isPrivate": false,
            }])),
            "invalid encoded specification declaration name Spec.#bad",
        ),
        (
            "unknown-decl-kind",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec.specs",
                "kind": "bogusKind",
                "isPrivate": false,
            }])),
            "unknown specification declaration kind bogusKind",
        ),
        (
            "optional-non-def",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec.optThm",
                "kind": "theorem",
                "isPrivate": false,
                "isOptional": true,
            }])),
            "optional specification declaration Spec.optThm must have kind def",
        ),
    ] {
        let mut req = base_audit_req.clone();
        if let Some(m) = mods_val {
            req["specPreflightMods"] = m;
        }
        if let Some(d) = decls_val {
            req["specPreflightDecls"] = d;
        }
        let err = checker.invoke_inspector("target-audit", &req).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{label}: {err}");
        assert!(err.message.contains(expected_sub), "{label}: {err}");
    }

    // 2. E2E `inspect_target` negative control when `Spec.lean` violates
    //    `spec-preflight` (invalid source falls through `err.code == 1` to
    //    `resolveAuthoredSpecDefs`, which fails closed) AND when `Spec.lean`
    //    declares an extra item omitted from compiled `Spec.olean`.
    let spec_with_source = |path: PathBuf, sha: String| -> TargetAuditRequest {
        let mut req = f.request.clone();
        let m = req.modules.iter_mut().find(|m| m.module == "Spec").unwrap();
        m.source = path;
        m.expected_sha256 = sha;
        req
    };

    let spec_orig_src = fs::read_to_string(
        &f.request.modules.iter().find(|m| m.module == "Spec").unwrap().source,
    )
    .unwrap();
    let (bad_path, bad_sha) = f
        .inner
        .write_input_lean(
            "SpecBadPreflight",
            "prelude\nimport Model\n#eval 1\n\
             def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        )
        .unwrap();
    let err_pf = checker.inspect_target(&spec_with_source(bad_path, bad_sha)).unwrap_err();
    assert_eq!((err_pf.code, err_pf.phase.as_str()), (1, "target-audit"), "{err_pf}");
    assert!(
        err_pf.message.contains("unpreflighted specification module Spec"),
        "{err_pf}"
    );

    let (extra_path, extra_sha) = f
        .inner
        .write_input_lean(
            "SpecExtraDecl",
            &format!("{spec_orig_src}\ndef Spec.uncompiledGhost : Nat := 0\n"),
        )
        .unwrap();
    let err_extra = checker.inspect_target(&spec_with_source(extra_path, extra_sha)).unwrap_err();
    assert_eq!((err_extra.code, err_extra.phase.as_str()), (1, "target-audit"), "{err_extra}");
    assert!(
        err_extra.message.contains("missing specification declaration Spec.uncompiledGhost in Spec"),
        "{err_extra}"
    );

    // 3. `inspect_target` cache-miss per-closure preflight isolation: `Model`
    //    admits `Init.Data.BitVec.Basic` into `adm.library_modules`, so `(0#8)`
    //    parses only when `Spec` imports `Init.Data.BitVec.Basic`. Omitting
    //    that import from `Spec.lean` must fail `"spec-preflight"` and reach
    //    `"unpreflighted specification module Spec"` rather than inheriting
    //    `Model`/`Proof`'s library closure.
    let (unclosed_path, unclosed_sha) = f
        .inner
        .write_input_lean(
            "SpecUnclosedBv",
            "prelude\nimport Init.Prelude\ndef Spec.badBv : Nat := (0#8).toNat\n",
        )
        .unwrap();
    let err_closure =
        checker.inspect_target(&spec_with_source(unclosed_path, unclosed_sha)).unwrap_err();
    assert_eq!((err_closure.code, err_closure.phase.as_str()), (1, "target-audit"), "{err_closure}");
    assert!(
        err_closure.message.contains("unpreflighted specification module Spec"),
        "{err_closure}"
    );

    // 4. `inspect_target` cache-miss invalid module name (path-escape guard):
    //    a leading dot would turn `m.module.replace('.', "/")` into an
    //    absolute path outside `pf_dir`.
    let mut bad_mod_req = f.request.clone();
    bad_mod_req
        .modules
        .iter_mut()
        .find(|m| m.module == "Spec")
        .unwrap()
        .module = ".Spec".into();
    let err_bad_mod = checker.inspect_target(&bad_mod_req).unwrap_err();
    assert_eq!(
        (err_bad_mod.code, err_bad_mod.phase.as_str()),
        (1, "target-input"),
        "{err_bad_mod}"
    );
    assert!(
        err_bad_mod.message.contains("invalid target module name .Spec"),
        "{err_bad_mod}"
    );

    // 5. `inspect_target` cache-miss source digest tamper: mutating `Spec.lean`
    //    on disk without updating `expected_sha256` fails closed.
    let orig_spec_path =
        f.request.modules.iter().find(|m| m.module == "Spec").unwrap().source.clone();
    fs::write(
        &orig_spec_path,
        "prelude\nimport Model\ndef Spec.specs (p : BitVec 8) : Prop := True\n",
    )
    .unwrap();
    let err_tamper = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!((err_tamper.code, err_tamper.phase.as_str()), (1, "target-input"), "{err_tamper}");
    assert!(err_tamper.message.contains("source digest differs for Spec"), "{err_tamper}");
}
