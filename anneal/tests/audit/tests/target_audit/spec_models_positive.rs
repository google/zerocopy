// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Positive `ModelView` and `TraitSpecBundle` envelope law audit tests,
//! disclosed partial-singleton and polymorphic combinator positive controls,
//! and kernel-level refutations of invalid model and trait laws.

use anneal_audit::Checker;
use serde_json::json;

use super::spec_envelope_positive::{ENVELOPE_PROOF_BODY, EnvelopeAuditCase};

const RUST_SPEC_PRELUDE: &str = include_str!("../../../../specs/Specs/Rust/Prelude.lean");

#[test]
fn model_view_and_trait_bundle_laws_pass_and_ignore_unreached_shared_views() {
    let spec_shared = "\
prelude
import Trusted.Framework.Bridge
namespace SpecShared
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def unreachedView : ModelView Bool := {
  ty := .bool
  dec := fun v _ => match v with | .bool b => some b | _ => none
  inv := fun _ => True
  totalDec := true
}
end SpecShared
";
    let spec_main = "\
prelude
import Init.NotationExtra
import SpecShared
import Specs.Rust.Prelude
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Specs.Rust.Prelude
def castEnumTy : EnumTy := {
  id := 42
  discrWidth := .i8
  discrSigned := false
  tagRepr := .scalar .i8 false
  discriminants := [0, 1]
}
noncomputable def decCast (v : Val) (_cm__anneal : CallerMemory) : Option Bool :=
  match v with
  | .enumVal _ 0 => some false
  | .enumVal _ 1 => some true
  | _ => none
noncomputable def viewCast : ModelView Bool := {
  ty := .enum castEnumTy
  dec := decCast
  inv := fun _ => True
  totalDec := true
}
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewUnit : ModelView Unit := {
  ty := .unit
  dec := decUnit
  inv := fun _ => True
  totalDec := true
}
noncomputable def decEmpty (_v__anneal : Val) (_cm__anneal : CallerMemory) : Option Empty :=
  none
noncomputable def viewEmpty : ModelView Empty := {
  ty := .never
  dec := decEmpty
  inv := fun m => Empty.elim m
  totalDec := true
}
noncomputable def bundleZero : TraitSpecBundle Unit Unit := {
  witnessTy := viewUnit.ty
  witnessDecode := viewUnit.decodeAt
  witnessInv := viewUnit.inv
  laws := fun _ => (1 : Nat) = 1
  methods := fun _ => [({
    isUnsafe := false
    abi := .rust
    params := [.enum castEnumTy]
    ret := .unit
  }, {
    postReturn := fun q r m =>
      (∀ b : Bool,
        viewCast.decodeAt (match q.args with | v :: _ => v | [] => .unit)
          q.callerMem = some b → True) ∧
      viewUnit.decodeAt r m = some ()
    effects := { terminates := true, noUnwind := true, noAbort := true }
  })]
}
noncomputable def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"demo::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := {
      postReturn := fun _ r m => viewUnit.decodeAt r m = some ()
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := .selectedUnitScope ::
          .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          defaultMirDownstreamGaps
  laws := [
    ModelLawMulti viewCast,
    Trusted.Framework.ModelLawSingleton viewUnit,
    ModelLawEmpty viewEmpty,
    TraitSpecLaw bundleZero
  ]
}
end Spec
";
    let proof_v2 = format!(
        "{ENVELOPE_PROOF_BODY}\
private theorem cast_total_dec (v : Val) (cm : CallerMemory)
    (hV : SpecValidValV2 (.enum Spec.castEnumTy) v cm) :
    ∃ m, Spec.viewCast.decodeAt v cm = some m := by
  have hChk : checkValV2 v (.enum Spec.castEnumTy) = true := hV.1
  dsimp only [ModelView.decodeAt, Spec.viewCast]
  rw [hChk]
  dsimp only [Spec.decCast]
  cases v with
  | enumVal ety idx =>
    cases idx with
    | zero => exact ⟨false, rfl⟩
    | succ idx1 =>
      cases idx1 with
      | zero => exact ⟨true, rfl⟩
      | succ idx2 =>
        dsimp only [checkValV2, checkVal, Val.ty?] at hChk
        cases hAdm : enumAdmitted ety with
        | false =>
          rw [hAdm] at hChk
          exact Bool.noConfusion hChk
        | true =>
          cases hLt : Nat.blt (idx2 + 2) ety.discriminants.length with
          | false =>
            rw [hAdm, hLt] at hChk
            exact Bool.noConfusion hChk
          | true =>
            rw [hAdm, hLt] at hChk
            change EnumTy.beq ety Spec.castEnumTy = true at hChk
            dsimp only [EnumTy.beq, Spec.castEnumTy] at hChk
            cases ds : ety.discriminants with
            | nil =>
              rw [ds] at hLt
              exact Bool.noConfusion hLt
            | cons d0 ds1 =>
              cases ds1 with
              | nil =>
                rw [ds] at hLt
                exact Bool.noConfusion hLt
              | cons d1 ds2 =>
                cases ds2 with
                | nil =>
                  rw [ds] at hLt
                  exact Bool.noConfusion hLt
                | cons d2 ds3 =>
                  have hAndFalse (b : Bool) : (b && false) = false := by
                    cases b <;> rfl
                  rw [ds] at hChk
                  dsimp only [natListBeq] at hChk
                  rw [hAndFalse, hAndFalse, hAndFalse] at hChk
                  exact Bool.noConfusion hChk
  | optionVal ov => cases ov <;> exact Bool.noConfusion hChk
  | boxPtr _ bl => cases bl <;> exact Bool.noConfusion hChk
  | _ => exact Bool.noConfusion hChk

theorem verify : Expected.claim := by
  dsimp only [Expected.claim, UnitMirEnvelopeTheorem, MirEnvelopeHolds, mirEnvelopeModel,
    Captured.program, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings, List.map,
    List.append]
  refine ⟨rfl, fun _ => List.Mem.head _,
      ⟨⟨nonEmpty_profile_v2_id, rfl, ?_, rfl,
          fun _ => List.Mem.head _, ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩, ?_,
          fun g hg => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hg))⟩,
        ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩,
      ⟨?_, ?_, ?_, ?_, True.intro⟩, True.intro⟩
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      rfl
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, absurd_mem_nil⟩
      | tail _ hNil => cases hNil
  · intro _ _
    exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
  · exact ⟨ne_string_of_len_beq_false rfl, absurd_mem_nil, True.intro⟩
  · intro e hMem
    cases hMem with
    | head =>
      refine ⟨0, Captured.body0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro g hg
        have hEq : g = .callerMemoryThreadIsolation \"mir_profile_v2\" := by
          cases hg with
          | head => rfl
          | tail _ hNil => cases hNil
        subst hEq
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      · intro q hDom _
        cases q with
        | mk args callerMem =>
          have hValCm : validCallerMemory callerMem = true := hDom.1
          cases args with
          | nil => exact (spec_and_behaviorV2_of_exec_eq (exec_zero callerMem hValCm)).1
          | cons _ _ => exact Bool.noConfusion hDom.2.1
      · intro q hDom _
        cases q with
        | mk args callerMem =>
          have hValCm : validCallerMemory callerMem = true := hDom.1
          cases args with
          | nil =>
            have hSpec := spec_and_behaviorV2_of_exec_eq (exec_zero callerMem hValCm)
            refine ⟨fun _ => hSpec.2.2.1, ?_, ?_, ?_⟩
            · intro r m ⟨out, hBeh, hMap⟩
              have hSat := hSpec.2.2.2 _ rfl
              have hEq := hSat.2 out hBeh
              subst hEq
              injection hMap with hR hM
              subst hR hM
              exact ⟨⟨rfl, hValCm, rfl, rfl, rfl⟩, rfl⟩
            · intro m ⟨out, hBeh, hMap⟩
              have hSat := hSpec.2.2.2 _ rfl
              have hEq := hSat.2 out hBeh
              subst hEq
              cases hMap
            · intro m ⟨out, hBeh, hMap⟩
              have hSat := hSpec.2.2.2 _ rfl
              have hEq := hSat.2 out hBeh
              subst hEq
              cases hMap
          | cons _ _ => exact Bool.noConfusion hDom.2.1
      · exact Or.inl ⟨rfl, Or.inl ⟨{{ args := [], callerMem := ⟨[]⟩ }},
          ⟨rfl, rfl, rfl, rfl⟩, ⟨fun h => Bool.noConfusion h, True.intro⟩⟩⟩
    | tail _ hNil => cases hNil
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      exact List.Mem.head _
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
  · refine ⟨⟨⟨[]⟩, .enumVal Spec.castEnumTy 0, false, .enumVal Spec.castEnumTy 1, true,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro, fun h => Bool.noConfusion h⟩,
      fun _ _ _ _ => rfl, fun _ => cast_total_dec⟩
  · refine ⟨⟨⟨[]⟩, .unit, (), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro⟩,
      fun _ _ m1 _ _ m2 _ _ _ _ _ _ =>
        ⟨by cases m1; cases m2; rfl, Or.inl ⟨⟨0, 0⟩, rfl, rfl⟩⟩,
      fun _ v _ hV => ?_⟩
    have hChk : checkValV2 v .unit = true := hV.1
    cases v with
    | unit => exact ⟨(), rfl⟩
    | optionVal ov => cases ov <;> exact Bool.noConfusion hChk
    | boxPtr _ bl => cases bl <;> exact Bool.noConfusion hChk
    | _ => exact Bool.noConfusion hChk
  · refine ⟨fun v _ hV => ?_, fun m => Empty.elim m⟩
    have hChk : checkValV2 v .never = true := hV.1
    cases v with
    | optionVal ov => cases ov <;> exact Bool.noConfusion hChk
    | boxPtr _ bl => cases bl <;> exact Bool.noConfusion hChk
    | _ => exact Bool.noConfusion hChk
  · refine ⟨⟨⟨[]⟩, .unit, (), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro⟩,
      ⟨(), rfl, fun m hm => ?_⟩⟩
    cases hm with
    | head =>
      exact fun _ _ _ =>
        Or.inr (Or.inl ⟨.unit, ⟨[]⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
          ⟨fun _ _ => True.intro, rfl⟩⟩)
    | tail _ hNil => cases hNil
end Proof
"
    );

    let case = EnvelopeAuditCase::new(
        "Trusted.Framework.UnitMirEnvelopeTheorem",
        ".unit",
        spec_main,
        &proof_v2,
    )
    .with_spec_module("SpecShared", spec_shared)
    .with_spec_module("Specs.Rust.Prelude", RUST_SPEC_PRELUDE);

    let rep = case.run().expect("ModelView + TraitSpecBundle envelope audit succeeds");
    assert_eq!(rep["specWarnings"], json!([]), "unexpected specWarnings: {}", rep["specWarnings"]);
    assert_eq!(
        rep["specificationEnvelope"]["law_heads"],
        json!([
            { "head": "Trusted.Framework.ModelLawMulti", "target_const": "Spec.viewCast" },
            { "head": "Trusted.Framework.ModelLawSingleton", "target_const": "Spec.viewUnit" },
            { "head": "Trusted.Framework.ModelLawEmpty", "target_const": "Spec.viewEmpty" },
            { "head": "And", "target_const": "" },
        ])
    );
    let user_decls = rep["specificationUserDecls"].as_array().unwrap();
    assert!(
        user_decls
            .iter()
            .any(|d| d["module"] == "SpecShared" && d["name"] == "SpecShared.unreachedView"),
        "expected unreached shared view in specificationUserDecls: {user_decls:?}"
    );
}

#[test]
fn disclosed_partial_singleton_and_poly_combinator_pass() {
    let sorry_proof = "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := sorry\n";
    let disclosed_and_poly_spec = "\
prelude
import Init.NotationExtra
import Specs.Rust.Prelude
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Specs.Rust.Prelude
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def partialSing : ModelView Unit :=
  { ty := .unit, dec := decUnit, inv := fun _ => True, totalDec := false }
noncomputable def specDerefV2 (_cm__anneal : CallerMemory) (_ty__anneal : MirTy)
    (v : Val) : Option Val :=
  some v
noncomputable def combArr {α : Type}
    (dec : Val → CallerMemory → Option α) (v : Val) (cm : CallerMemory) :
    Option (List α) :=
  match dec v cm with
  | some x => some [x]
  | none => none
noncomputable def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"demo::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := {
      postReturn := fun _ r m =>
        specDerefV2 m .unit r = some r ∧
        combArr partialSing.decodeAt r m = some [()] ∧
        combArr (specDecodeOption (specDecodeInt .i8 false)) r m = none
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := .selectedUnitScope ::
          .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          .waivedInhabitation \"Spec.partialSing\" ::
          defaultMirDownstreamGaps
  laws := [ModelLawSingleton partialSing]
}
end Spec
";
    let ok_case = EnvelopeAuditCase::new(
        "Trusted.Framework.UnitMirEnvelopeTheorem",
        ".unit",
        disclosed_and_poly_spec,
        sorry_proof,
    )
    .with_spec_module("Specs.Rust.Prelude", RUST_SPEC_PRELUDE);
    let mut ok_req = ok_case.request();
    ok_req.allow_sorry_in_proof = true;
    let ok_env = ok_case.fix.checker_env().unwrap();
    let mut ok_checker = Checker::new_with_env(ok_case.fix.root(), None, ok_env).unwrap();
    let ok_rep = ok_checker.run_target(&ok_req).expect("disclosed partial singleton + poly comb");
    assert_eq!(
        ok_rep["specWarnings"],
        json!([]),
        "unexpected warnings on disclosed partial singleton + poly combinator: {}",
        ok_rep["specWarnings"]
    );
}

#[test]
fn negative_kernel_model_and_trait_laws_refuted() {
    let base_gaps = concat!(
        "  claimShapes := [.forallSafety, .termination]\n",
        "  gaps := .selectedUnitScope ::\n",
        "          .unbridgedSemantics \"mir_profile_v2\" ::\n",
        "          .callerMemoryThreadIsolation \"mir_profile_v2\" ::\n",
        "          defaultMirDownstreamGaps",
    );

    let cases: Vec<(&str, String, &str)> = vec![
        (
            "spoof_singleton_two_inhabitants",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decBool (v : Val) (_cm__anneal : CallerMemory) : Option Bool :=
  match v with
  | .bool b => some b
  | _ => none
noncomputable def spoofSingleton : ModelView Bool :=
  {{ ty := .bool, dec := decBool, inv := fun _ => True, totalDec := true }}
noncomputable def specs : MirEnvelopeSpec := {{
  entries := []
{base_gaps}
  laws := [ModelLawSingleton spoofSingleton]
}}
end Spec
"
            ),
            "\
prelude
import Init.NotationExtra
import Expected
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
theorem verify : ¬ Expected.claim := fun h => by
  have hSing := h.2.2.2.1.1
  have hUniq := hSing.2.1 ⟨[]⟩ (.bool false) false ⟨[]⟩ (.bool true) true
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl True.intro
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl True.intro
  exact Bool.noConfusion hUniq.1
end Proof
",
        ),
        (
            "false_total_dec",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decNone (_v__anneal : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  none
noncomputable def badTotalView : ModelView Unit :=
  {{ ty := .unit, dec := decNone, inv := fun _ => True, totalDec := true }}
noncomputable def specs : MirEnvelopeSpec := {{
  entries := []
{base_gaps}
  laws := [ModelLawSingleton badTotalView]
}}
end Spec
"
            ),
            "\
prelude
import Init.NotationExtra
import Expected
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
theorem verify : ¬ Expected.claim := fun h => by
  have hTot := h.2.2.2.1.1.2.2 rfl .unit ⟨[]⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases hTot with
  | intro _ hSome => cases hSome
end Proof
",
        ),
        (
            "uninhabited_trait_method_post",
            format!(
                "\
prelude
import Init.NotationExtra
import Specs.Rust.Prelude
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Specs.Rust.Prelude
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewUnit : ModelView Unit :=
  {{ ty := .unit, dec := decUnit, inv := fun _ => True, totalDec := true }}
noncomputable def badBundle : TraitSpecBundle Unit Unit := {{
  witnessTy := viewUnit.ty
  witnessDecode := viewUnit.decodeAt
  witnessInv := viewUnit.inv
  laws := fun _ => True
  methods := fun _ => [({{
    isUnsafe := false, abi := .rust, params := [], ret := .unit
  }}, {{
    postReturn := fun _ _ _ => False
    effects := {{ terminates := true, noUnwind := true, noAbort := true }}
  }})]
}}
noncomputable def specs : MirEnvelopeSpec := {{
  entries := []
{base_gaps}
  laws := [ModelLawSingleton viewUnit, TraitSpecLaw badBundle]
}}
end Spec
"
            ),
            "\
prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Expected
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
theorem verify : ¬ Expected.claim := fun h => by
  have hTrait := h.2.2.2.1.2.1
  cases hTrait.2 with
  | intro inst hInst =>
    have hReal := hInst.2 _ (List.Mem.head _)
      { args := [], callerMem := ⟨[]⟩ }
      ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      ⟨fun hU => Bool.noConfusion hU, True.intro⟩
    cases hReal with
    | inl hTerm => exact Bool.noConfusion hTerm
    | inr hRest =>
      cases hRest with
      | inl hRet =>
        cases hRet with
        | intro _ hM =>
          cases hM with
          | intro _ hPost => exact hPost.2
      | inr hUnwOrAb =>
        cases hUnwOrAb with
        | inl hUnw => exact Bool.noConfusion hUnw.1
        | inr hAb => exact Bool.noConfusion hAb.1
end Proof
",
        ),
    ];

    let sorry_proof = "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := sorry\n";
    for (label, spec, refute_proof) in cases {
        assert!(!refute_proof.contains("sorry"), "{label}: refutation must be sorry-free");
        let refute = EnvelopeAuditCase::new(
            "Trusted.Framework.UnitMirEnvelopeTheorem",
            ".unit",
            &spec,
            refute_proof,
        )
        .with_spec_module("Specs.Rust.Prelude", RUST_SPEC_PRELUDE);
        let refute_err =
            refute.run().expect_err(&format!("case {label} refutation must reject type"));
        assert_eq!(refute_err.code, 1, "{label}: {refute_err}");
        assert!(
            refute_err.message.contains("target theorem type differs from Expected"),
            "{label}: expected kernel refutation type mismatch, got: {refute_err}"
        );

        let sorry_case = EnvelopeAuditCase::new(
            "Trusted.Framework.UnitMirEnvelopeTheorem",
            ".unit",
            &spec,
            sorry_proof,
        )
        .with_spec_module("Specs.Rust.Prelude", RUST_SPEC_PRELUDE);
        let sorry_err =
            sorry_case.run().expect_err(&format!("case {label} sorry must fail target-audit"));
        assert_eq!(sorry_err.code, 1, "{label}: {sorry_err}");
        assert_eq!(sorry_err.phase, "target-audit", "{label}: {sorry_err}");
    }
}
