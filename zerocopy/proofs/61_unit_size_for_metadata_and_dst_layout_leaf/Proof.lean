-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.SimpLemmas
import Init.Data.List.Basic
import Expected
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Shared Plumbing -/

private theorem forall_getElem?_cons {α : Type} {P : Nat → α → Prop}
    {x : α} {xs : List α}
    (hHead : P 0 x)
    (hTail : ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? xs n = some y → P (n + 1) y) :
    ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? (x :: xs) n = some y → P n y
  | 0, y, h => by cases h; exact hHead
  | n + 1, y, h => hTail n y h

private theorem forall_getElem?_nil {α : Type} {P : Nat → α → Prop} :
    ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? ([] : List α) n = some y → P n y
  | _, _, h => by cases h

private theorem returnsExactly_of_exec {defId : DefId} {q : Query}
    {fuel : Nat} {out : TerminalOut}
    (hExec : execProgV2 (entryProgForBody Captured.program defId) fuel q
      (fun o => o = out)) :
    WellFormedV2 (entryProgForBody Captured.program defId) q ∧
    Spec.returnsExactly Captured.program defId q out := by
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2 _ rfl⟩

private theorem bool_and_true_inv {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem checkValV2_scalar_inv {v : Val} {w : IntWidth} {s : Bool}
    (h : checkValV2 v (.int w s) = true) :
    ∃ sv : ScalarVal, v = .scalar sv ∧ checkValV2 (.scalar sv) (.int w s) = true := by
  cases v with
  | scalar sv => exact ⟨sv, rfl, h⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem checkValV2_nonZero_inv {v : Val} {w : IntWidth} {s : Bool}
    (h : checkValV2 v (.nonZero w s) = true) :
    ∃ sv : ScalarVal, v = .scalar sv ∧ checkValV2 (.scalar sv) (.nonZero w s) = true := by
  cases v with
  | scalar sv => exact ⟨sv, rfl, h⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem checkValV2_bool_inv {v : Val} (h : checkValV2 v .bool = true) :
    ∃ b : Bool, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem checkValV2_unit_inv {v : Val} (h : checkValV2 v .unit = true) :
    v = .unit := by
  cases v with
  | unit => rfl
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem checkValV2_struct_inv {v : Val} {l : StructLayout} {ts : List MirTy}
    (h : checkValV2 v (.struct_ l ts) = true) :
    ∃ fs : List Val, v = .tuple fs ∧ checkValV2List fs ts = true := by
  cases v with
  | tuple fs => exact ⟨fs, rfl, h⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem checkValV2_adtEnum_inv {v : Val} {l : AdtEnumLayout} {vs : List MirTy}
    (h : checkValV2 v (.adtEnum l vs) = true) :
    ∃ (idx : Nat) (payload : Val),
      v = .adtVal idx payload ∧ checkValV2Nth payload idx vs = true := by
  cases v with
  | adtVal idx payload => exact ⟨idx, payload, rfl, h⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem checkValV2List_nil_inv {fs : List Val}
    (h : checkValV2List fs [] = true) : fs = [] := by
  cases fs with
  | nil => rfl
  | cons _ _ => cases h

private theorem checkValV2List_cons_inv {fs : List Val} {t : MirTy} {ts : List MirTy}
    (h : checkValV2List fs (t :: ts) = true) :
    ∃ (f : Val) (rest : List Val),
      fs = f :: rest ∧ checkValV2 f t = true ∧ checkValV2List rest ts = true := by
  cases fs with
  | nil => cases h
  | cons f rest =>
    dsimp only [checkValV2List] at h
    let ⟨hf, hr⟩ := bool_and_true_inv h
    exact ⟨f, rest, rfl, hf, hr⟩

/-! ## `DstLayout` and `SizeInfo` Value Inversion -/

private theorem checkValV2_dstLayout_inv {v : Val}
    (h : checkValV2 v Captured.ty_5 = true) :
    ∃ (alignSv : ScalarVal) (sizeInfo : Val) (unpadded : Bool),
      v = .tuple [.scalar alignSv, sizeInfo, .bool unpadded] ∧
      checkValV2 (.scalar alignSv) (.nonZero .isize false) = true ∧
      checkValV2 sizeInfo Captured.ty_4 = true := by
  let ⟨fs, hTup, hL0⟩ := checkValV2_struct_inv h
  let ⟨f0, r0, hF0, h0, hL1⟩ := checkValV2List_cons_inv hL0
  let ⟨f1, r1, hF1, h1, hL2⟩ := checkValV2List_cons_inv hL1
  let ⟨f2, r2, hF2, h2, hL3⟩ := checkValV2List_cons_inv hL2
  have hNil := checkValV2List_nil_inv hL3
  let ⟨alignSv, hA, hAlign⟩ := checkValV2_nonZero_inv h0
  let ⟨unpadded, hU⟩ := checkValV2_bool_inv h2
  subst hTup hF0 hF1 hF2 hNil hA hU
  exact ⟨alignSv, f1, unpadded, rfl, hAlign, h1⟩

private theorem checkValV2_sizeInfo_shape {v : Val}
    (h : checkValV2 v Captured.ty_4 = true) :
    (∃ sz : ScalarVal,
        v = .adtVal 0 (.tuple [.scalar sz]) ∧
        checkValV2 (.scalar sz) (.int .isize false) = true) ∨
    (∃ s0 s1 s2 s3 : ScalarVal,
        v = .adtVal 1 (.tuple [.tuple [.scalar s0, .scalar s1, .scalar s2, .tuple [.scalar s3]]])) := by
  let ⟨idx, payload, hAdt, hNth⟩ := checkValV2_adtEnum_inv h
  cases idx with
  | zero =>
    dsimp only [checkValV2Nth] at hNth
    let ⟨fs, hP, hL0⟩ := checkValV2_struct_inv hNth
    let ⟨f0, r0, hF0, h0, hL1⟩ := checkValV2List_cons_inv hL0
    have hNil := checkValV2List_nil_inv hL1
    let ⟨sz, hSz, hSzChk⟩ := checkValV2_scalar_inv h0
    subst hAdt hP hF0 hNil hSz
    exact Or.inl ⟨sz, rfl, hSzChk⟩
  | succ idx' =>
    cases idx' with
    | zero =>
      dsimp only [checkValV2Nth] at hNth
      let ⟨fs, hP, hL0⟩ := checkValV2_struct_inv hNth
      let ⟨t, r, hF0, hT, hL1⟩ := checkValV2List_cons_inv hL0
      have hNil := checkValV2List_nil_inv hL1
      let ⟨tfs, hTup, hTL0⟩ := checkValV2_struct_inv hT
      let ⟨tf0, tr0, hTF0, hT0, hTL1⟩ := checkValV2List_cons_inv hTL0
      let ⟨tf1, tr1, hTF1, hT1, hTL2⟩ := checkValV2List_cons_inv hTL1
      let ⟨tf2, tr2, hTF2, hT2, hTL3⟩ := checkValV2List_cons_inv hTL2
      let ⟨tf3, tr3, hTF3, hT3, hTL4⟩ := checkValV2List_cons_inv hTL3
      have hTNil := checkValV2List_nil_inv hTL4
      let ⟨s0, hS0, _⟩ := checkValV2_scalar_inv hT0
      let ⟨s1, hS1, _⟩ := checkValV2_scalar_inv hT1
      let ⟨s2, hS2, _⟩ := checkValV2_scalar_inv hT2
      let ⟨pfs, hPTup, hPL0⟩ := checkValV2_struct_inv hT3
      let ⟨pf0, pr0, hPF0, hP0, hPL1⟩ := checkValV2List_cons_inv hPL0
      have hPNil := checkValV2List_nil_inv hPL1
      let ⟨s3, hS3, _⟩ := checkValV2_nonZero_inv hP0
      subst hAdt hP hF0 hNil hTup hTF0 hTF1 hTF2 hTF3 hTNil hS0 hS1 hS2 hPTup hPF0 hPNil hS3
      exact Or.inr ⟨s0, s1, s2, s3, rfl⟩
    | succ _ =>
      dsimp only [checkValV2Nth] at hNth
      cases hNth

private theorem single_dstLayout_arg_inv {body : Body} {q : Query}
    (hParams : (body.locals.drop 1).take body.argumentCount = [Captured.ty_5])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ (alignSv : ScalarVal) (sizeInfo : Val) (unpadded : Bool),
      q.args = [.tuple [.scalar alignSv, sizeInfo, .bool unpadded]] ∧
      checkValV2 (.scalar alignSv) (.nonZero .isize false) = true ∧
      checkValV2 sizeInfo Captured.ty_4 = true := by
  have hMatch : checkArgsMatchV2 q.args [Captured.ty_5] = true := by
    have h := hValid.2.1
    rw [hParams] at h
    exact h
  let ⟨v, hArgs, hChk⟩ := checkArgsMatchV2_singleton_inv hMatch
  let ⟨alignSv, sizeInfo, unpadded, hV, hAlign, hSizeInfo⟩ := checkValV2_dstLayout_inv hChk
  rw [hV] at hArgs
  exact ⟨alignSv, sizeInfo, unpadded, hArgs, hAlign, hSizeInfo⟩

private theorem unit_dstLayout_args_inv {body : Body} {q : Query}
    (hParams : (body.locals.drop 1).take body.argumentCount = [.unit, Captured.ty_5])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ (alignSv : ScalarVal) (sizeInfo : Val) (unpadded : Bool),
      q.args = [.unit, .tuple [.scalar alignSv, sizeInfo, .bool unpadded]] ∧
      checkValV2 (.scalar alignSv) (.nonZero .isize false) = true ∧
      checkValV2 sizeInfo Captured.ty_4 = true := by
  have hMatch : checkArgsMatchV2 q.args [.unit, Captured.ty_5] = true := by
    have h := hValid.2.1
    rw [hParams] at h
    exact h
  cases hQ : q.args with
  | nil => rw [hQ] at hMatch; cases hMatch
  | cons a0 rest =>
    rw [hQ] at hMatch
    dsimp only [checkArgsMatchV2] at hMatch
    let ⟨h0, hRest⟩ := bool_and_true_inv hMatch
    have hU := checkValV2_unit_inv h0
    let ⟨a1, hR, h1⟩ := checkArgsMatchV2_singleton_inv hRest
    let ⟨alignSv, sizeInfo, unpadded, hA1, hAlign, hSizeInfo⟩ := checkValV2_dstLayout_inv h1
    subst hU hR hA1
    exact ⟨alignSv, sizeInfo, unpadded, rfl, hAlign, hSizeInfo⟩

/-! ## Body 0: `layout::DstLayout::assume_shallow_unpadded` -/

private theorem body0_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    match q.args with
    | [.tuple [.scalar align, sizeInfo, .bool _]] =>
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      Spec.returnsExactly Captured.program 0 q
        (TerminalOut.returned
          ⟨.tuple [.scalar align, sizeInfo, .bool true], q.callerMem⟩)
    | _ => False := by
  let ⟨alignSv, sizeInfo, unpadded, hArgs, hAlign, hSizeInfo⟩ :=
    single_dstLayout_arg_inv rfl hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  rw [hArgs]
  change WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    Spec.returnsExactly Captured.program 0 q
      (TerminalOut.returned
        ⟨.tuple [.scalar alignSv, sizeInfo, .bool true], q.callerMem⟩)
  let inVal : Val := .tuple [.scalar alignSv, sizeInfo, .bool unpadded]
  let outVal : Val := .tuple [.scalar alignSv, sizeInfo, .bool true]
  have hOutChk : checkValV2 outVal Captured.ty_5 = true := by
    change (checkValV2 (.scalar alignSv) (.nonZero .isize false) &&
      (checkValV2 sizeInfo Captured.ty_4 && true)) = true
    rw [hAlign, hSizeInfo]
    rfl
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  have hInit :
      initStateV2 (entryProgForBody Captured.program 0) q =
        .ok (stateV2
          (frameV2 0 0 0 [.immediate none, .immediate (some inVal)])
          q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
    rw [hArgs] at hI
    exact hI
  have hStay : refsStayInCallerMem q.callerMem Captured.ty_5 outVal = true := by
    cases checkValV2_sizeInfo_shape hSizeInfo with
    | inl h0 => let ⟨_, hV, _⟩ := h0; dsimp only [outVal]; rw [hV]; rfl
    | inr h1 => let ⟨_, _, _, _, hV⟩ := h1; dsimp only [outVal]; rw [hV]; rfl
  have hRefsV :
      refsValidInMem (entryMemoryWithCaller q.callerMem) Captured.ty_5 outVal = true := by
    cases checkValV2_sizeInfo_shape hSizeInfo with
    | inl h0 => let ⟨_, hV, _⟩ := h0; dsimp only [outVal]; rw [hV]; rfl
    | inr h1 => let ⟨_, _, _, _, hV⟩ := h1; dsimp only [outVal]; rw [hV]; rfl
  have hDisj :
      spansPairwiseDisjoint
        (valueAccessSpans (entryMemoryWithCaller q.callerMem) Captured.ty_5 outVal) = true := by
    cases checkValV2_sizeInfo_shape hSizeInfo with
    | inl h0 => let ⟨_, hV, _⟩ := h0; dsimp only [outVal]; rw [hV]; rfl
    | inr h1 => let ⟨_, _, _, _, hV⟩ := h1; dsimp only [outVal]; rw [hV]; rfl
  have hRv :
      evalRvalueV2 Captured.body_0.locals
        [.immediate none, .immediate (some inVal)]
        (entryMemoryWithCaller q.callerMem) Captured.ty_5
        (.aggregateStruct Captured.ty_5
          [.copy ⟨1, [.field 0 (.nonZero .isize false)]⟩,
           .copy ⟨1, [.field 1 Captured.ty_4]⟩,
           .constant ⟨.bool, .scalar (BitVec.ofNat 128 1)⟩])
        Captured.body_0.vtables =
      .ok (outVal, [.immediate none, .immediate (some inVal)],
        entryMemoryWithCaller q.callerMem) := by
    change (if (!true ||
        !(checkValV2 (.scalar alignSv) (.nonZero .isize false) &&
          (checkValV2 sizeInfo Captured.ty_4 && true))) = true then
        Except.error FaultKind.unsupported
      else _) = _
    rw [hAlign, hSizeInfo]
    rfl
  have hExec :
      execProgV2 (entryProgForBody Captured.program 0) 2 q
        (fun o => o = TerminalOut.returned ⟨outVal, q.callerMem⟩) := by
    unfold execProgV2
    rw [hInit]
    dsimp only
    -- bb0 stmt 0: _0 = DstLayout { align: _1.0, size_info: _1.1, statically_shallow_unpadded: true }
    apply execOutcomeStateV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl hRv
        (writePlaceDestV2_immediate_ok hOutChk rfl rfl))
    -- bb0 term: return_
    exact execOutcomeStateV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
        hStay hRefsV hDisj)
      rfl
  exact returnsExactly_of_exec hExec

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0
      (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.assumeShallowUnpaddedPost Captured.program := by
  refine ⟨⟨rfl, by decide, fun q hValid _ => ?_⟩, ?_⟩
  · have hCor := body0_correct q hValid
    let ⟨_, _, _, hArgs, _, _⟩ := single_dstLayout_arg_inv rfl hValid
    rw [hArgs] at hCor
    exact hCor.1
  · refine ⟨by decide, rfl, rfl, fun q hValid => ?_⟩
    have hCor := body0_correct q hValid
    let ⟨_, _, _, hArgs, _, _⟩ := single_dstLayout_arg_inv rfl hValid
    rw [hArgs] at hCor ⊢
    exact hCor.2

/-! ## Body 1: `layout::DstLayout::requires_static_padding` -/

private theorem body1_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    match q.args with
    | [.tuple [.scalar _, _, .bool unpadded]] =>
      WellFormedV2 (entryProgForBody Captured.program 1) q ∧
      Spec.returnsExactly Captured.program 1 q
        (TerminalOut.returned ⟨.bool (!unpadded), q.callerMem⟩)
    | _ => False := by
  let ⟨alignSv, sizeInfo, unpadded, hArgs, _, _⟩ :=
    single_dstLayout_arg_inv rfl hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  rw [hArgs]
  change WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    Spec.returnsExactly Captured.program 1 q
      (TerminalOut.returned ⟨.bool (!unpadded), q.callerMem⟩)
  let inVal : Val := .tuple [.scalar alignSv, sizeInfo, .bool unpadded]
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  have hInit :
      initStateV2 (entryProgForBody Captured.program 1) q =
        .ok (stateV2
          (frameV2 1 0 0 [.immediate none, .immediate (some inVal), .dead])
          q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
    rw [hArgs] at hI
    exact hI
  have hExec :
      execProgV2 (entryProgForBody Captured.program 1) 5 q
        (fun o => o = TerminalOut.returned ⟨.bool (!unpadded), q.callerMem⟩) := by
    unfold execProgV2
    rw [hInit]
    dsimp only
    cases unpadded
    · -- unpadded = false -> returns true
      apply execOutcomeStateV2_step rfl
      apply execOutcomeStateV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      apply execOutcomeStateV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      apply execOutcomeStateV2_step rfl
      exact execOutcomeStateV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        rfl
    · -- unpadded = true -> returns false
      apply execOutcomeStateV2_step rfl
      apply execOutcomeStateV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      apply execOutcomeStateV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      apply execOutcomeStateV2_step rfl
      exact execOutcomeStateV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        rfl
  exact returnsExactly_of_exec hExec

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1
      (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.requiresStaticPaddingPost Captured.program := by
  refine ⟨⟨rfl, by decide, fun q hValid _ => ?_⟩, ?_⟩
  · have hCor := body1_correct q hValid
    let ⟨_, _, _, hArgs, _, _⟩ := single_dstLayout_arg_inv rfl hValid
    rw [hArgs] at hCor
    exact hCor.1
  · refine ⟨by decide, rfl, rfl, fun q hValid => ?_⟩
    have hCor := body1_correct q hValid
    let ⟨_, _, _, hArgs, _, _⟩ := single_dstLayout_arg_inv rfl hValid
    rw [hArgs] at hCor ⊢
    exact hCor.2

/-! ## Body 2: `<() as PointerMetadata>::size_for_metadata` -/

private theorem body2_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    match q.args with
    | [.unit, .tuple [.scalar _, .adtVal 0 (.tuple [.scalar sz]), .bool _]] =>
      WellFormedV2 (entryProgForBody Captured.program 2) q ∧
      Spec.returnsExactly Captured.program 2 q
        (TerminalOut.returned ⟨.optionVal (some (.scalar sz)), q.callerMem⟩)
    | [.unit, .tuple [.scalar _, .adtVal 1 _, .bool _]] =>
      WellFormedV2 (entryProgForBody Captured.program 2) q ∧
      Spec.returnsExactly Captured.program 2 q
        (TerminalOut.returned ⟨.optionVal none, q.callerMem⟩)
    | _ => False := by
  let ⟨alignSv, sizeInfo, unpadded, hArgs, _, hSizeInfo⟩ :=
    unit_dstLayout_args_inv rfl hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  cases checkValV2_sizeInfo_shape hSizeInfo with
  | inl h0 =>
    let ⟨szSv, hSi, hSzChk⟩ := h0
    rw [hSi] at hArgs
    rw [hArgs]
    change WellFormedV2 (entryProgForBody Captured.program 2) q ∧
      Spec.returnsExactly Captured.program 2 q
        (TerminalOut.returned ⟨.optionVal (some (.scalar szSv)), q.callerMem⟩)
    let inLayout : Val := .tuple [.scalar alignSv, .adtVal 0 (.tuple [.scalar szSv]), .bool unpadded]
    have hInit :
        initStateV2 (entryProgForBody Captured.program 2) q =
          .ok (stateV2
            (frameV2 2 0 0
              [.immediate none, .immediate (some .unit), .immediate (some inLayout),
               .immediate none, .dead, .dead])
            q.callerMem (entryMemoryWithCaller q.callerMem)) := by
      have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
      rw [hArgs] at hI
      exact hI
    have hSomeRv :
        evalRvalueV2 Captured.body_2.locals
          [.immediate none, .immediate (some .unit), .immediate (some inLayout),
           .immediate none, .immediate (some (.scalar szSv)), .immediate (some (.scalar szSv))]
          (entryMemoryWithCaller q.callerMem) (.option (.int .isize false))
          (.aggregateOption 1 (.int .isize false) (some (.move ⟨5, []⟩)))
          Captured.body_2.vtables =
        .ok (.optionVal (some (.scalar szSv)),
          [.immediate none, .immediate (some .unit), .immediate (some inLayout),
           .immediate none, .immediate (some (.scalar szSv)), .immediate none],
          entryMemoryWithCaller q.callerMem) := by
      change (if (!true || !checkValV2 (.scalar szSv) (.int .isize false)) = true then
          Except.error FaultKind.unsupported
        else _) = _
      rw [hSzChk]
      rfl
    have hExec :
        execProgV2 (entryProgForBody Captured.program 2) 12 q
          (fun o => o = TerminalOut.returned ⟨.optionVal (some (.scalar szSv)), q.callerMem⟩) := by
      unfold execProgV2
      rw [hInit]
      dsimp only
      -- bb0 stmt 0: placeMention _2.1
      apply execOutcomeStateV2_step rfl
      -- bb0 stmt 1: _3 = discriminant _2.1 (= 0isize)
      apply execOutcomeStateV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      -- bb0 term: switchInt -> bb3
      apply execOutcomeStateV2_step rfl
      -- bb3 stmt 0: storageLive 4
      apply execOutcomeStateV2_step rfl
      -- bb3 stmt 1: _4 = copy _2.1.downcast(0).0
      apply execOutcomeStateV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hSzChk rfl rfl))
      -- bb3 stmt 2: storageLive 5
      apply execOutcomeStateV2_step rfl
      -- bb3 stmt 3: _5 = copy _4
      apply execOutcomeStateV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hSzChk rfl rfl))
      -- bb3 stmt 4: _0 = Some(move _5)
      apply execOutcomeStateV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl hSomeRv
          (writePlaceDestV2_immediate_ok
            (by dsimp only [checkValV2]; exact hSzChk) rfl rfl))
      -- bb3 stmt 5: storageDead 5
      apply execOutcomeStateV2_step rfl
      -- bb3 stmt 6: storageDead 4
      apply execOutcomeStateV2_step rfl
      -- bb3 term: goto 4
      apply execOutcomeStateV2_step rfl
      -- bb4 term: return_
      exact execOutcomeStateV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl)
        rfl
    exact returnsExactly_of_exec hExec
  | inr h1 =>
    let ⟨s0, s1, s2, s3, hSi⟩ := h1
    rw [hSi] at hArgs
    rw [hArgs]
    change WellFormedV2 (entryProgForBody Captured.program 2) q ∧
      Spec.returnsExactly Captured.program 2 q
        (TerminalOut.returned ⟨.optionVal none, q.callerMem⟩)
    let inLayout : Val :=
      .tuple [.scalar alignSv,
              .adtVal 1 (.tuple [.tuple [.scalar s0, .scalar s1, .scalar s2, .tuple [.scalar s3]]]),
              .bool unpadded]
    have hInit :
        initStateV2 (entryProgForBody Captured.program 2) q =
          .ok (stateV2
            (frameV2 2 0 0
              [.immediate none, .immediate (some .unit), .immediate (some inLayout),
               .immediate none, .dead, .dead])
            q.callerMem (entryMemoryWithCaller q.callerMem)) := by
      have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
      rw [hArgs] at hI
      exact hI
    have hExec :
        execProgV2 (entryProgForBody Captured.program 2) 6 q
          (fun o => o = TerminalOut.returned ⟨.optionVal none, q.callerMem⟩) := by
      unfold execProgV2
      rw [hInit]
      dsimp only
      -- bb0 stmt 0: placeMention _2.1
      apply execOutcomeStateV2_step rfl
      -- bb0 stmt 1: _3 = discriminant _2.1 (= 1isize)
      apply execOutcomeStateV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      -- bb0 term: switchInt -> bb2
      apply execOutcomeStateV2_step rfl
      -- bb2 stmt 0: _0 = None
      apply execOutcomeStateV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      -- bb2 term: goto 4
      apply execOutcomeStateV2_step rfl
      -- bb4 term: return_
      exact execOutcomeStateV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl)
        rfl
    exact returnsExactly_of_exec hExec

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2
      (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.unitSizeForMetadataPost Captured.program := by
  refine ⟨⟨rfl, by decide, fun q hValid _ => ?_⟩, ?_⟩
  · have hCor := body2_correct q hValid
    let ⟨_, _, _, hArgs, _, hSizeInfo⟩ := unit_dstLayout_args_inv rfl hValid
    cases checkValV2_sizeInfo_shape hSizeInfo with
    | inl h0 =>
      let ⟨_, hSi, _⟩ := h0
      rw [hSi] at hArgs
      rw [hArgs] at hCor
      exact hCor.1
    | inr h1 =>
      let ⟨_, _, _, _, hSi⟩ := h1
      rw [hSi] at hArgs
      rw [hArgs] at hCor
      exact hCor.1
  · refine ⟨by decide, rfl, rfl, fun q hValid => ?_⟩
    have hCor := body2_correct q hValid
    let ⟨_, _, _, hArgs, _, hSizeInfo⟩ := unit_dstLayout_args_inv rfl hValid
    cases checkValV2_sizeInfo_shape hSizeInfo with
    | inl h0 =>
      let ⟨_, hSi, _⟩ := h0
      rw [hSi] at hArgs
      rw [hArgs] at hCor ⊢
      exact hCor.2
    | inr h1 =>
      let ⟨_, _, _, _, hSi⟩ := h1
      rw [hSi] at hArgs
      rw [hArgs] at hCor ⊢
      exact hCor.2

/-! ## Top-Level Claim -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · exact
      forall_getElem?_cons body0_verified.1 (
      forall_getElem?_cons body1_verified.1 (
      forall_getElem?_cons body2_verified.1 (
      forall_getElem?_nil)))
  · exact ⟨body0_verified.2, body1_verified.2, body2_verified.2⟩

end Proof
