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

private theorem natNotElem_false_of_mem {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : natNotElem x xs = false := by
  induction h with
  | head _ =>
    unfold natNotElem
    rw [Nat.beq_refl]
    rfl
  | tail _ _ ih =>
    unfold natNotElem
    rw [ih, Bool.and_false]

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
    rw [natNotElem_false_of_mem (h a (.head _)), Bool.and_false,
      Bool.false_and]
    exact calleeLive_nil_of_sub (fun b hb => h b (.tail _ hb))

private theorem extractCallerMemory_forArgs (cm : CallerMemory)
    (paramTys : List MirTy) (args : List Val)
    (hValid : validCallerMemory cm = true) :
    extractCallerMemory cm (entryMemoryForArgsV2 cm paramTys args) = cm := by
  cases cm with
  | mk allocs =>
    unfold extractCallerMemory
    have hAllocs :
        (entryMemoryForArgsV2 ⟨allocs⟩ paramTys args).allocations = allocs :=
      entryMemoryForArgsV2_allocations_eq ⟨allocs⟩ paramTys args
    have hEq := extractCallerAllocations_suffix
      (entryMemoryForArgsV2 ⟨allocs⟩ paramTys args) [] allocs hAllocs
      (by
        rw [hAllocs]
        exact findAllocation_in_allocIdsValid [] allocs []
          (fun _ hz => by cases hz) (fun _ hz => by cases hz) hValid)
    rw [hEq]

private theorem extractReturnMemoryV2_forArgs (cm : CallerMemory)
    (paramTys : List MirTy) (args : List Val) (locals : List LocalSlot)
    (hValid : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryForArgsV2 cm paramTys args) locals =
      cm := by
  unfold extractReturnMemoryV2
  rw [calleeLive_nil_of_sub (fun a ha => by
      rw [entryMemoryForArgsV2_allocations_eq] at ha
      exact mem_allocIdsOf ha),
    List.append_nil, extractCallerMemory_forArgs cm paramTys args hValid]

private theorem unitSafe_inv {q : Query}
    (hSafe : Spec.unitSizeForMetadataUncheckedSafety q) :
    ∃ (alignSv szSv : ScalarVal) (unpadded : Bool),
      q.args = [.unit, .tuple [.scalar alignSv, .adtVal 0 (.tuple [.scalar szSv]), .bool unpadded]] := by
  unfold Spec.unitSizeForMetadataUncheckedSafety at hSafe
  split at hSafe
  · rename_i alignSv szSv unpadded heq
    exact ⟨alignSv, szSv, unpadded, heq⟩
  · exact False.elim hSafe

private theorem body0_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q)
    (hSafe : Spec.unitSizeForMetadataUncheckedSafety q) :
    match q.args with
    | [.unit, .tuple [.scalar _, .adtVal 0 (.tuple [.scalar sz]), .bool _]] =>
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      Spec.returnsExactly Captured.program 0 q
        (TerminalOut.returned ⟨.scalar sz, q.callerMem⟩)
    | _ => False := by
  let ⟨hCM, hMatch, _, _⟩ := hValid
  let ⟨alignSv, szSv, unpadded, hArgs⟩ := unitSafe_inv hSafe
  rw [hArgs]
  change WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    Spec.returnsExactly Captured.program 0 q
      (TerminalOut.returned ⟨.scalar szSv, q.callerMem⟩)
  have hSzChk : checkValV2 (.scalar szSv) (.int .isize false) = true := by
    have hM : checkArgsMatchV2
        [.unit, .tuple [.scalar alignSv, .adtVal 0 (.tuple [.scalar szSv]), .bool unpadded]]
        [.unit, Captured.ty_5] = true := by
      rw [← hArgs]; exact hMatch
    dsimp only [checkArgsMatchV2, checkValV2, checkValV2List,
      checkValV2Nth, Captured.ty_5, Captured.ty_4, Captured.ty_0] at hM ⊢
    cases hS : checkVal (.scalar szSv) (.int .isize false) with
    | true => rfl
    | false =>
      rw [hS] at hM
      simp only [Bool.false_and, Bool.and_false] at hM
      cases hM
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  let argsList : List Val :=
    [.unit, .tuple [.scalar alignSv, .adtVal 0 (.tuple [.scalar szSv]), .bool unpadded]]
  let m : MemoryState := entryMemoryForArgsV2 q.callerMem [.unit, Captured.ty_5] argsList
  have hLoc :
      initLocalsLoop Captured.body_0 argsList 0 Captured.body_0.locals =
        [.immediate none,
         .immediate (some .unit),
         .immediate (some (.tuple [.scalar alignSv, .adtVal 0 (.tuple [.scalar szSv]), .bool unpadded])),
         .immediate none, .dead, .dead] := rfl
  have hInit :
      initStateV2 (entryProgForBody Captured.program 0) q =
        .ok (stateV2
          (frameV2 0 0 0
            [.immediate none,
             .immediate (some .unit),
             .immediate (some (.tuple [.scalar alignSv, .adtVal 0 (.tuple [.scalar szSv]), .bool unpadded])),
             .immediate none, .dead, .dead])
          q.callerMem m) := by
    have hI := ctx.initStateV2_ok_frameV2_forArgs rfl (by decide) hValid
    rw [hArgs] at hI
    change initStateV2 (entryProgForBody Captured.program 0) q =
      .ok (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 argsList 0 Captured.body_0.locals))
        q.callerMem m) at hI
    rw [hLoc] at hI
    exact hI
  have hExec :
      execProgV2 (entryProgForBody Captured.program 0) 10 q
        (fun o => o = TerminalOut.returned ⟨.scalar szSv, q.callerMem⟩) := by
    unfold execProgV2
    rw [hInit]
    dsimp only
    -- bb0 stmt 0: placeMention
    apply execOutcomeStateV2_step (by rfl)
    -- bb0 stmt 1: discriminant -> _3 = 0isize
    apply execOutcomeStateV2_step
      (evalStepV2_assign_local (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)))
    -- bb0 term: switchInt -> bb3
    apply execOutcomeStateV2_step (by rfl)
    -- bb3 stmt 0: storageLive 4
    apply execOutcomeStateV2_step (by rfl)
    -- bb3 stmt 1: copy _2.1.downcast(0).0 -> _4
    apply execOutcomeStateV2_step
      (evalStepV2_assign_local (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (writePlaceDestV2_immediate_ok hSzChk (by rfl) (by rfl)))
    -- bb3 stmt 2: copy _4 -> _0
    apply execOutcomeStateV2_step
      (evalStepV2_assign_local (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (writePlaceDestV2_immediate_ok hSzChk (by rfl) (by rfl)))
    -- bb3 stmt 3: storageDead 4
    apply execOutcomeStateV2_step (by rfl)
    -- bb3 term: return_
    exact execOutcomeStateV2_done
      (evalStepV2_return_ok (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl))
      (by
        rw [extractReturnMemoryV2_forArgs q.callerMem
          [.unit, Captured.ty_5] argsList _ hCM])
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2 (fun o => o = TerminalOut.returned ⟨.scalar szSv, q.callerMem⟩) rfl⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      refine ⟨rfl, by decide, ?_⟩
      intro q hValid hSafe
      have hId0 : Captured.body_0.identity = Spec.unitSizeForMetadataUncheckedIdentity := by decide
      have hPre : Spec.unitSizeForMetadataUncheckedSafety q := by
        have hS := hSafe rfl
        change Spec.safetyPre Captured.body_0.identity q at hS
        unfold Spec.safetyPre at hS
        rw [hId0] at hS
        split at hS
        · exact hS
        · exact absurd rfl (by assumption)
      have hCor := body0_correct q hValid hPre
      let ⟨_, _, _, hArgs⟩ := unitSafe_inv hPre
      rw [hArgs] at hCor
      exact hCor.1
    | succ _ =>
      change none = some body at hBody
      cases hBody
  · refine ⟨by decide, rfl, ?_⟩
    intro q hValid hSafe
    have hCor := body0_correct q hValid hSafe
    let ⟨_, _, _, hArgs⟩ := unitSafe_inv hSafe
    rw [hArgs] at hCor ⊢
    exact hCor.2

end Proof
