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
import Init.RCases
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

/-- An exact-outcome execution yields well-formedness and `returnsExactly`. -/
private theorem returnsExactly_of_exec {defId : DefId} {q : Query}
    {fuel : Nat} {out : TerminalOut}
    (hExec : execProgV2 (entryProgForBody Captured.program defId) fuel q
      (fun o => o = out)) :
    WellFormedV2 (entryProgForBody Captured.program defId) q ∧
    Spec.returnsExactly Captured.program defId q out := by
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2 _ rfl⟩

/-- A valid entry of a one-parameter body passes exactly one argument. -/
private theorem single_arg_of_valid {body : Body} {q : Query} {t : MirTy}
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ v : Val, q.args = [v] := by
  have hMatch : checkArgsMatchV2 q.args [t] = true := by
    have h : checkArgsMatchV2 q.args
        ((body.locals.drop 1).take body.argumentCount) = true := hValid.2.1
    rw [hParams] at h
    exact h
  let ⟨v, hArgs, _⟩ := checkArgsMatchV2_singleton_inv hMatch
  exact ⟨v, hArgs⟩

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

/-! ## `pointer_to_metadata` Bodies (`_0 = const (); return`) -/

private theorem unit_body_exec {defId : DefId} {body : Body} {t : MirTy}
    (hBody :
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hInit : ∀ v : Val, initLocalsLoop body [v] 0 body.locals =
      [.immediate (some .unit), .immediate (some v)])
    (hStep1 : ∀ (v : Val) (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0
          [.immediate (some .unit), .immediate (some v)]) cm m) =
      .step (stateV2 (frameV2 defId 0 1
        [.immediate (some .unit), .immediate (some v)]) cm m))
    (hStep2 : ∀ (v : Val) (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 1
          [.immediate (some .unit), .immediate (some v)]) cm m) =
      .done (.returned ⟨.unit, extractReturnMemoryV2 cm m
        [.immediate (some .unit), .immediate (some v)]⟩))
    (q : Query) (hValid : ValidEntryArgsV2 body q) :
    execProgV2 (entryProgForBody Captured.program defId) 2 q
      (fun o => o = .returned ⟨.unit, q.callerMem⟩) := by
  let ⟨v, hArgs⟩ := single_arg_of_valid hParams hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
  have hInitState :
      initStateV2 (entryProgForBody Captured.program defId) q =
      .ok (stateV2 (frameV2 defId 0 0
        [.immediate (some .unit), .immediate (some v)])
        q.callerMem (entryMemoryForArgsV2 q.callerMem
          ((body.locals.drop 1).take body.argumentCount) [v])) := by
    have h := ctx.initStateV2_ok_frameV2_forArgs hBody hAdm hValid
    rw [hArgs, hInit] at h
    exact h
  unfold execProgV2
  rw [hInitState]
  apply execOutcomeStateV2_step (hStep1 v _ _)
  exact execOutcomeStateV2_done (hStep2 v _ _)
    (by rw [extractReturnMemoryV2_forArgs q.callerMem _ _ _ hCM])

private theorem unit_body_verified {defId : DefId} {body : Body} {t : MirTy}
    {identity : String}
    (hBody :
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hArgc : body.argumentCount = 1)
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hInit : ∀ v : Val, initLocalsLoop body [v] 0 body.locals =
      [.immediate (some .unit), .immediate (some v)])
    (hStep1 : ∀ (v : Val) (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0
          [.immediate (some .unit), .immediate (some v)]) cm m) =
      .step (stateV2 (frameV2 defId 0 1
        [.immediate (some .unit), .immediate (some v)]) cm m))
    (hStep2 : ∀ (v : Val) (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 1
          [.immediate (some .unit), .immediate (some v)]) cm m) =
      .done (.returned ⟨.unit, extractReturnMemoryV2 cm m
        [.immediate (some .unit), .immediate (some v)]⟩)) :
    BodyVerifiedV2 Captured.program defId body
      (Spec.specs.safety body.identity) ∧
    Spec.unitBodyPost Captured.program defId identity := by
  have hExec := unit_body_exec hBody hAdm hParams hInit hStep1 hStep2
  refine ⟨⟨hBody, hAdm, fun q hValid _ =>
    (returnsExactly_of_exec (hExec q hValid)).1⟩, ?_⟩
  unfold Spec.unitBodyPost
  rw [hBody]
  exact ⟨hId, hSafe, hArgc, fun q hValid =>
    (returnsExactly_of_exec (hExec q hValid)).2⟩

/-! ## `maximum_trailing_slice_len` Bodies (`_0 = const n; return`) -/

private theorem const_body_exec {defId : DefId} {body : Body} {v : Val}
    (hBody :
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hParams : (body.locals.drop 1).take body.argumentCount = [])
    (hInit : initLocalsLoop body [] 0 body.locals = [.immediate none])
    (hStep1 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0 [.immediate none]) cm m) =
      .step (stateV2 (frameV2 defId 0 1 [.immediate (some v)]) cm m))
    (hStep2 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 1 [.immediate (some v)]) cm m) =
      .done (.returned ⟨v,
        extractReturnMemoryV2 cm m [.immediate (some v)]⟩))
    (q : Query) (hValid : ValidEntryArgsV2 body q) :
    execProgV2 (entryProgForBody Captured.program defId) 2 q
      (fun o => o = .returned ⟨v, q.callerMem⟩) := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgs : q.args = [] := by
    have h : checkArgsMatchV2 q.args
        ((body.locals.drop 1).take body.argumentCount) = true := hValid.2.1
    rw [hParams] at h
    revert h
    cases q.args with
    | nil => intro _; rfl
    | cons _ _ => intro h; cases h
  let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
  have hInitState :
      initStateV2 (entryProgForBody Captured.program defId) q =
      .ok (stateV2 (frameV2 defId 0 0 [.immediate none])
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    have h := ctx.initStateV2_ok_frameV2 hBody hAdm hValid
      (by rw [hParams]; rfl)
    rw [hArgs, hInit] at h
    exact h
  unfold execProgV2
  rw [hInitState]
  apply execOutcomeStateV2_step (hStep1 _ _)
  exact execOutcomeStateV2_done (hStep2 _ _)
    (by rw [extractReturnMemoryV2_entryMemory,
      extractCallerMemory_entry q.callerMem hCM])

private theorem const_body_verified {defId : DefId} {body : Body}
    {identity : String} {n : Nat}
    (hBody :
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hArgc : body.argumentCount = 0)
    (hParams : (body.locals.drop 1).take body.argumentCount = [])
    (hInit : initLocalsLoop body [] 0 body.locals = [.immediate none])
    (hStep1 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0 [.immediate none]) cm m) =
      .step (stateV2 (frameV2 defId 0 1
        [.immediate (some (Spec.usizeVal n))]) cm m))
    (hStep2 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 1
          [.immediate (some (Spec.usizeVal n))]) cm m) =
      .done (.returned ⟨Spec.usizeVal n,
        extractReturnMemoryV2 cm m [.immediate (some (Spec.usizeVal n))]⟩)) :
    BodyVerifiedV2 Captured.program defId body
      (Spec.specs.safety body.identity) ∧
    Spec.constBodyPost Captured.program defId identity n := by
  have hExec := const_body_exec hBody hAdm hParams hInit hStep1 hStep2
  refine ⟨⟨hBody, hAdm, fun q hValid _ =>
    (returnsExactly_of_exec (hExec q hValid)).1⟩, ?_⟩
  unfold Spec.constBodyPost
  rw [hBody]
  exact ⟨hId, hSafe, hArgc, fun q hValid =>
    (returnsExactly_of_exec (hExec q hValid)).2⟩

/-! ## Array `KnownLayout::pointer_to_metadata` Proofs (Bodies 0..11) -/

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0
      (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.unitBodyPost Captured.program 0 (Spec.ptrMetaId "[(); 3]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1
      (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.unitBodyPost Captured.program 1
      (Spec.ptrMetaId "[[error::AllocError; 2]; 3]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2
      (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.unitBodyPost Captured.program 2 (Spec.ptrMetaId "[[u8; 2]; 2]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body3_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3
      (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.unitBodyPost Captured.program 3 (Spec.ptrMetaId "[bool; 4]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body4_verified :
    BodyVerifiedV2 Captured.program 4 Captured.body_4
      (Spec.specs.safety Captured.body_4.identity) ∧
    Spec.unitBodyPost Captured.program 4
      (Spec.ptrMetaId "[byteorder::Order; 0]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body5_verified :
    BodyVerifiedV2 Captured.program 5 Captured.body_5
      (Spec.specs.safety Captured.body_5.identity) ∧
    Spec.unitBodyPost Captured.program 5
      (Spec.ptrMetaId "[byteorder::Order; 2]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body6_verified :
    BodyVerifiedV2 Captured.program 6 Captured.body_6
      (Spec.specs.safety Captured.body_6.identity) ∧
    Spec.unitBodyPost Captured.program 6 (Spec.ptrMetaId "[char; 2]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body7_verified :
    BodyVerifiedV2 Captured.program 7 Captured.body_7
      (Spec.specs.safety Captured.body_7.identity) ∧
    Spec.unitBodyPost Captured.program 7
      (Spec.ptrMetaId "[core::cmp::Ordering; 0]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body8_verified :
    BodyVerifiedV2 Captured.program 8 Captured.body_8
      (Spec.specs.safety Captured.body_8.identity) ∧
    Spec.unitBodyPost Captured.program 8
      (Spec.ptrMetaId "[core::cmp::Ordering; 3]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body9_verified :
    BodyVerifiedV2 Captured.program 9 Captured.body_9
      (Spec.specs.safety Captured.body_9.identity) ∧
    Spec.unitBodyPost Captured.program 9 (Spec.ptrMetaId "[i32; 2]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body10_verified :
    BodyVerifiedV2 Captured.program 10 Captured.body_10
      (Spec.specs.safety Captured.body_10.identity) ∧
    Spec.unitBodyPost Captured.program 10
      (Spec.ptrMetaId "[layout::CastType; 2]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body11_verified :
    BodyVerifiedV2 Captured.program 11 Captured.body_11
      (Spec.specs.safety Captured.body_11.identity) ∧
    Spec.unitBodyPost Captured.program 11 (Spec.ptrMetaId "[usize; 4]") :=
  unit_body_verified rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

/-! ## `maximum_trailing_slice_len` Proofs (Bodies 12..23) -/

private theorem body12_verified :
    BodyVerifiedV2 Captured.program 12 Captured.body_12
      (Spec.specs.safety Captured.body_12.identity) ∧
    Spec.constBodyPost Captured.program 12 (Spec.maxLenId "*const u8")
      (Spec.maxTrailingSliceLen none) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body13_verified :
    BodyVerifiedV2 Captured.program 13 Captured.body_13
      (Spec.specs.safety Captured.body_13.identity) ∧
    Spec.constBodyPost Captured.program 13
      (Spec.maxLenId "[(byteorder::Order, u32)]")
      (Spec.maxTrailingSliceLen (some 8)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body14_verified :
    BodyVerifiedV2 Captured.program 14 Captured.body_14
      (Spec.specs.safety Captured.body_14.identity) ∧
    Spec.constBodyPost Captured.program 14
      (Spec.maxLenId "[(error::AllocError, u8)]")
      (Spec.maxTrailingSliceLen (some 1)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body15_verified :
    BodyVerifiedV2 Captured.program 15 Captured.body_15
      (Spec.specs.safety Captured.body_15.identity) ∧
    Spec.constBodyPost Captured.program 15
      (Spec.maxLenId "[[byteorder::Order; 2]]")
      (Spec.maxTrailingSliceLen (some 2)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body16_verified :
    BodyVerifiedV2 Captured.program 16 Captured.body_16
      (Spec.specs.safety Captured.body_16.identity) ∧
    Spec.constBodyPost Captured.program 16
      (Spec.maxLenId "[byteorder::Order]")
      (Spec.maxTrailingSliceLen (some 1)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body17_verified :
    BodyVerifiedV2 Captured.program 17 Captured.body_17
      (Spec.specs.safety Captured.body_17.identity) ∧
    Spec.constBodyPost Captured.program 17
      (Spec.maxLenId "[core::cmp::Ordering]")
      (Spec.maxTrailingSliceLen (some 1)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body18_verified :
    BodyVerifiedV2 Captured.program 18 Captured.body_18
      (Spec.specs.safety Captured.body_18.identity) ∧
    Spec.constBodyPost Captured.program 18
      (Spec.maxLenId "[error::AllocError]")
      (Spec.maxTrailingSliceLen (some 0)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body19_verified :
    BodyVerifiedV2 Captured.program 19 Captured.body_19
      (Spec.specs.safety Captured.body_19.identity) ∧
    Spec.constBodyPost Captured.program 19 (Spec.maxLenId "[i32]")
      (Spec.maxTrailingSliceLen (some 4)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body20_verified :
    BodyVerifiedV2 Captured.program 20 Captured.body_20
      (Spec.specs.safety Captured.body_20.identity) ∧
    Spec.constBodyPost Captured.program 20 (Spec.maxLenId "[isize]")
      (Spec.maxTrailingSliceLen (some 8)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body21_verified :
    BodyVerifiedV2 Captured.program 21 Captured.body_21
      (Spec.specs.safety Captured.body_21.identity) ∧
    Spec.constBodyPost Captured.program 21
      (Spec.maxLenId "[layout::CastType]")
      (Spec.maxTrailingSliceLen (some 1)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body22_verified :
    BodyVerifiedV2 Captured.program 22 Captured.body_22
      (Spec.specs.safety Captured.body_22.identity) ∧
    Spec.constBodyPost Captured.program 22
      (Spec.maxLenId "[pointer::cast::IdCast]")
      (Spec.maxTrailingSliceLen (some 0)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

private theorem body23_verified :
    BodyVerifiedV2 Captured.program 23 Captured.body_23
      (Spec.specs.safety Captured.body_23.identity) ∧
    Spec.constBodyPost Captured.program 23 (Spec.maxLenId "[usize]")
      (Spec.maxTrailingSliceLen (some 8)) :=
  const_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl)

/-! ## Top-Level Claim -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · exact
      forall_getElem?_cons body0_verified.1 (
      forall_getElem?_cons body1_verified.1 (
      forall_getElem?_cons body2_verified.1 (
      forall_getElem?_cons body3_verified.1 (
      forall_getElem?_cons body4_verified.1 (
      forall_getElem?_cons body5_verified.1 (
      forall_getElem?_cons body6_verified.1 (
      forall_getElem?_cons body7_verified.1 (
      forall_getElem?_cons body8_verified.1 (
      forall_getElem?_cons body9_verified.1 (
      forall_getElem?_cons body10_verified.1 (
      forall_getElem?_cons body11_verified.1 (
      forall_getElem?_cons body12_verified.1 (
      forall_getElem?_cons body13_verified.1 (
      forall_getElem?_cons body14_verified.1 (
      forall_getElem?_cons body15_verified.1 (
      forall_getElem?_cons body16_verified.1 (
      forall_getElem?_cons body17_verified.1 (
      forall_getElem?_cons body18_verified.1 (
      forall_getElem?_cons body19_verified.1 (
      forall_getElem?_cons body20_verified.1 (
      forall_getElem?_cons body21_verified.1 (
      forall_getElem?_cons body22_verified.1 (
      forall_getElem?_cons body23_verified.1 (
      forall_getElem?_nil))))))))))))))))))))))))
  · exact
      ⟨⟨body0_verified.2, body1_verified.2, body2_verified.2, body3_verified.2,
        body4_verified.2, body5_verified.2, body6_verified.2, body7_verified.2,
        body8_verified.2, body9_verified.2, body10_verified.2,
        body11_verified.2, trivial⟩,
       ⟨body12_verified.2, body13_verified.2, body14_verified.2,
        body15_verified.2, body16_verified.2, body17_verified.2,
        body18_verified.2, body19_verified.2, body20_verified.2,
        body21_verified.2, body22_verified.2, body23_verified.2, trivial⟩⟩

end Proof
