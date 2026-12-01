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
import Anneal.MirWp.Scalars
import Anneal.MirWp.V2Memory

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem natNotElem_false_of_mem {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : natNotElem x xs = false := by
  induction h with
  | head _ => unfold natNotElem; rw [Nat.beq_refl]; rfl
  | tail _ _ ih => unfold natNotElem; rw [ih, Bool.and_false]

private theorem mem_allocIdsOf {a : Allocation} {l : List Allocation}
    (h : a ∈ l) : a.allocId ∈ allocIdsOf l := by
  induction h with
  | head _ => unfold allocIdsOf; exact .head _
  | tail _ _ ih => unfold allocIdsOf; exact .tail _ ih

private theorem calleeLive_nil_of_sub {ids f : List AllocId} :
    ∀ {l : List Allocation}, (∀ a, a ∈ l → a.allocId ∈ ids) →
      calleeLiveAllocations ids f l = []
  | [], _ => rfl
  | a :: _, h => by
    unfold calleeLiveAllocations
    rw [natNotElem_false_of_mem (h a (.head _)), Bool.and_false, Bool.false_and]
    exact calleeLive_nil_of_sub (fun b hb => h b (.tail _ hb))

private theorem extractReturnMemoryV2_entry (cm : CallerMemory)
    (locals : List LocalSlot) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals =
      extractCallerMemory cm (entryMemoryWithCaller cm) := by
  unfold extractReturnMemoryV2
  dsimp only [entryMemoryWithCaller]
  rw [calleeLive_nil_of_sub (fun _ ha => mem_allocIdsOf ha), List.append_nil]

private theorem initLocalsLoop_body0 (ptrAid : Option AllocId) (ptrOff : UInt64)
    (len : UInt64) :
    initLocalsLoop Captured.body_0
      [.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len]
      0 Captured.body_0.locals =
    [.immediate none,
     .immediate (some (.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len)),
     .dead] := rfl

private theorem initLocalsLoop_body1 (ptrAid : Option AllocId)
    (ptrOff : UInt64) :
    initLocalsLoop Captured.body_1
      [.ptr ⟨ptrAid, ptrOff, .isize⟩]
      0 Captured.body_1.locals =
    [.immediate none,
     .immediate (some (.ptr ⟨ptrAid, ptrOff, .isize⟩))] := rfl

private theorem checkArgsMatchV2_slice_inv {args : List Val}
    (h : checkArgsMatchV2 args [.ref .mut (.slice (.int .i8 false))] = true) :
    ∃ ptr len, args = [.slicePtr ptr len] ∧ ptr.width = .isize := by
  cases args with
  | nil => cases h
  | cons a rest =>
    cases rest with
    | cons _ _ =>
      change (checkValV2 a (.ref .mut (.slice (.int .i8 false))) && false) =
        true at h
      rw [Bool.and_false] at h; cases h
    | nil =>
      change (checkValV2 a (.ref .mut (.slice (.int .i8 false))) && true) =
        true at h
      rw [Bool.and_true] at h
      let ⟨ptr, len, hEq, hW⟩ := checkValV2_slice_u8_inv h
      exact ⟨ptr, len, by rw [hEq], hW⟩

private theorem checkArgsMatchV2_unit_ref_inv {args : List Val}
    (h : checkArgsMatchV2 args [.ref .mut .unit] = true) :
    ∃ ptr, args = [.ptr ptr] ∧ ptr.width = .isize := by
  cases args with
  | nil => cases h
  | cons a rest =>
    cases rest with
    | cons _ _ =>
      change (checkValV2 a (.ref .mut .unit) && false) = true at h
      rw [Bool.and_false] at h; cases h
    | nil =>
      change (checkValV2 a (.ref .mut .unit) && true) = true at h
      rw [Bool.and_true] at h
      cases a with
      | ptr ptr =>
        change IntWidth.beq ptr.width .isize = true at h
        cases hW : ptr.width with
        | i8 | i16 | i32 | i64 | i128 => rw [hW] at h; cases h
        | isize => exact ⟨ptr, rfl, hW⟩
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
      | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _ | bytes _
      | range _ _ | vec _ _ _ => cases h
      | boxPtr _ o => cases o <;> cases h
      | optionVal o => cases o <;> cases h

private theorem execCoreCallOpWithMem_sliceLen_u8 {m : MemoryState}
    {p : PtrVal} {len : UInt64}
    (hRef : refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ()) :
    execCoreCallOpWithMemOutcome m .sliceLen
      [(.ref .shared (.slice (.int .i8 false)), .slicePtr p len)]
      (.int .isize false) =
      .ok (.scalar
        ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
        m := by
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible; dsimp only
  unfold execCoreCallWithMemOutcome; dsimp only
  unfold execCoreCallOp; dsimp only
  rw [ite_bool_false (rfl : (!MirTy.beq (.int .isize false) (.int .isize false)) = false)]
  rw [hRef]

private theorem body0_exec (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ ptr len,
      q.args = [.slicePtr ptr len] ∧
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      BehaviorV2 (entryProgForBody Captured.program 0) q
        (.returned ⟨.scalar
          ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩,
          q.callerMem⟩) := by
  let ⟨hCM, hArgs, hRefs, _⟩ := hValid
  let ⟨ptr0, len, hArgsEq, hPtrW⟩ := checkArgsMatchV2_slice_inv hArgs
  cases ptr0 with
  | mk ptrAid ptrOff ptrW =>
    dsimp only at hPtrW
    subst hPtrW
    let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
    let m : MemoryState := entryMemoryWithCaller q.callerMem
    have hQ : q = ⟨[.slicePtr ptr len], q.callerMem⟩ := by
      cases q; dsimp only at hArgsEq; rw [hArgsEq]
    have hRefMut :
        refValidInMem m .mut (.slice (.int .i8 false)) (.slicePtr ptr len) =
          .ok () := by
      have hRefs1 :
          refsValidInMemList m [.ref .mut (.slice (.int .i8 false))]
            [.slicePtr ptr len] = true := by
        rw [← hArgsEq]; exact hRefs
      dsimp only [refsValidInMemList, refsValidInMem] at hRefs1
      cases hR : refValidInMem m .mut (.slice (.int .i8 false))
          (.slicePtr ptr len) with
      | error _ => rw [hR] at hRefs1; cases hRefs1
      | ok u => cases u; rfl
    have hRefSh :
        refValidInMem m .shared (.slice (.int .i8 false)) (.slicePtr ptr len) =
          .ok () :=
      refValid_shared_of_mut hRefMut
    have hExt : extractCallerMemory q.callerMem m = q.callerMem :=
      extractCallerMemory_entry q.callerMem hCM
    let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
    have hValid1 : ValidEntryArgsV2 Captured.body_0
        ⟨[.slicePtr ptr len], q.callerMem⟩ := by
      rw [← hQ]; exact hValid
    have hInit :
        initStateV2 (entryProgForBody Captured.program 0)
          ⟨[.slicePtr ptr len], q.callerMem⟩ =
        .ok (State.mk [FrameState.mk 0 0 0
          [.immediate none, .immediate (some (.slicePtr ptr len)), .dead]
          none none none] q.callerMem m) := by
      have h0 := ctx.initStateV2_ok_of rfl (by decide) hValid1
      change initStateV2 ctx.entryProg _ = _
      rw [h0]
      change Except.ok (State.mk [FrameState.mk 0 0 0
        (initLocalsLoop Captured.body_0 [.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len]
          0 Captured.body_0.locals) none none none] q.callerMem m) = _
      rw [initLocalsLoop_body0]
    let sLenVal : Val :=
      .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩
    have hSLenWf : checkValV2 sLenVal (.int .isize false) = true := by
      unfold checkValV2 checkVal Val.ty?; dsimp only
      rw [scalarWf_truncateBits]; rfl
    have hExec :
        execProgV2 (entryProgForBody Captured.program 0) 8
          ⟨[.slicePtr ptr len], q.callerMem⟩
          (fun o => o = .returned ⟨sLenVal, q.callerMem⟩) := by
      unfold execProgV2
      rw [hInit]
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_step (by
        dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
          evalStatementV2, resolvePlaceDestV2, placeStaticTyV2, evalRvalueV2,
          evalRefRvalueV2, writePlaceDestV2, checkValV2,
          Trusted.MirSemantics.getElem?, Trusted.MirSemantics.setElem?]
        rw [hRefSh]
        rfl)
      apply execOutcomeStateV2_step (by
        dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
          evalTerminatorV2, evalArgOperandsV2, evalOperandToSlotV2,
          Trusted.MirSemantics.getElem?]
        rw [readPlaceV2_move_local rfl rfl rfl rfl]
        dsimp only
        rw [execCoreCallOpWithMem_sliceLen_u8 hRefSh]
        dsimp only
        rw [writePlaceV2_immediate_ok hSLenWf rfl rfl]
        rfl)
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_done (by
        dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
          Trusted.MirSemantics.getElem?]
        rw [evalTerminatorV2_return_ok rfl rfl rfl rfl rfl rfl rfl,
          extractReturnMemoryV2_entry, hExt]
        rfl)
      rfl
    have hRes := spec_and_behaviorV2_of_exec_eq hExec
    rw [← hQ] at hRes
    exact ⟨ptr, len, hArgsEq, hRes.1, hRes.2.1⟩

private theorem body1_exec (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    BehaviorV2 (entryProgForBody Captured.program 1) q
      (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩, q.callerMem⟩) := by
  let ⟨hCM, hArgs, _, _⟩ := hValid
  let ⟨ptr0, hArgsEq, hPtrW⟩ := checkArgsMatchV2_unit_ref_inv hArgs
  cases ptr0 with
  | mk ptrAid ptrOff ptrW =>
    dsimp only at hPtrW
    subst hPtrW
    let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
    let m : MemoryState := entryMemoryWithCaller q.callerMem
    have hQ : q = ⟨[.ptr ptr], q.callerMem⟩ := by
      cases q; dsimp only at hArgsEq; rw [hArgsEq]
    have hExt : extractCallerMemory q.callerMem m = q.callerMem :=
      extractCallerMemory_entry q.callerMem hCM
    let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
    have hValid1 : ValidEntryArgsV2 Captured.body_1
        ⟨[.ptr ptr], q.callerMem⟩ := by
      rw [← hQ]; exact hValid
    have hInit :
        initStateV2 (entryProgForBody Captured.program 1)
          ⟨[.ptr ptr], q.callerMem⟩ =
        .ok (State.mk [FrameState.mk 1 0 0
          [.immediate none, .immediate (some (.ptr ptr))]
          none none none] q.callerMem m) := by
      have h0 := ctx.initStateV2_ok_of rfl (by decide) hValid1
      change initStateV2 ctx.entryProg _ = _
      rw [h0]
      change Except.ok (State.mk [FrameState.mk 1 0 0
        (initLocalsLoop Captured.body_1 [.ptr ⟨ptrAid, ptrOff, .isize⟩]
          0 Captured.body_1.locals) none none none] q.callerMem m) = _
      rw [initLocalsLoop_body1]
    have hExec :
        execProgV2 (entryProgForBody Captured.program 1) 5
          ⟨[.ptr ptr], q.callerMem⟩
          (fun o => o = .returned
            ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩, q.callerMem⟩) := by
      unfold execProgV2
      rw [hInit]
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_done (by
        dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_1,
          Trusted.MirSemantics.getElem?]
        rw [evalTerminatorV2_return_ok rfl rfl rfl rfl rfl rfl rfl,
          extractReturnMemoryV2_entry, hExt]
        rfl)
      rfl
    have hRes := spec_and_behaviorV2_of_exec_eq hExec
    rw [← hQ] at hRes
    exact ⟨hRes.1, hRes.2.1⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      refine ⟨rfl, by decide, ?_⟩
      intro q hValid _
      let ⟨_, _, _, hWf, _⟩ := body0_exec q hValid
      exact hWf
    | succ d1 =>
      cases d1 with
      | zero =>
        change some Captured.body_1 = some body at hBody
        cases hBody
        refine ⟨rfl, by decide, ?_⟩
        intro q hValid _
        exact (body1_exec q hValid).1
      | succ _ =>
        change none = some body at hBody
        cases hBody
  · dsimp only [Spec.specs, Spec.property, Captured.program,
      Trusted.MirSemantics.getElem?]
    have hVal0 : ValidEntryArgsV2 Captured.body_0 Spec.qRoEmptySlice :=
      ⟨by decide, by decide, by decide, by decide⟩
    have hVal1 : ValidEntryArgsV2 Captured.body_1 Spec.qRoUnitRef :=
      ⟨by decide, by decide, by decide, by decide⟩
    have ⟨p0, l0, hEq0, _, hBeh0⟩ := body0_exec Spec.qRoEmptySlice hVal0
    have hL0 : l0 = 0 := by
      change [Val.slicePtr ⟨some 1, 0, .isize⟩ 0] = [Val.slicePtr p0 l0] at hEq0
      injection hEq0 with hHead
      injection hHead with _ hLenEq
      exact hLenEq.symm
    subst hL0
    exact ⟨hVal0, hBeh0, hVal1, (body1_exec Spec.qRoUnitRef hVal1).2, rfl, rfl⟩

end Proof
