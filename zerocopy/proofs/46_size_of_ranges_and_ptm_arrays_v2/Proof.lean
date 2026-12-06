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



private theorem single_arg_of_valid {body : Body} {q : Query} {t : MirTy}
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ v : Val, q.args = [v] := by
  have hMatch : checkArgsMatchV2 q.args [t] = true := by
    have h := hValid.2.1; rw [hParams] at h; exact h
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

private theorem extractReturnMemoryV2_forArgs (cm : CallerMemory)
    (paramTys : List MirTy) (args : List Val) (locals : List LocalSlot)
    (hValid : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryForArgsV2 cm paramTys args) locals = cm := by
  unfold extractReturnMemoryV2
  rw [calleeLive_nil_of_sub (fun a ha => by
      rw [entryMemoryForArgsV2_allocations_eq] at ha
      exact mem_allocIdsOf ha),
    List.append_nil, extractCallerMemory_forArgs cm paramTys args hValid]



private theorem unit_body_verified {defId : DefId} {body : Body}
    {identity : String} {t : MirTy}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hArgc : body.argumentCount = 1)
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hInit : ∀ v : Val, initLocalsLoop body [v] 0 body.locals =
      [.immediate (some .unit), .immediate (some v)])
    (hStep1 : ∀ (v : Val) (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0 [.immediate (some .unit), .immediate (some v)]) cm m) =
      .step (stateV2 (frameV2 defId 0 1 [.immediate (some .unit), .immediate (some v)]) cm m))
    (hStep2 : ∀ (v : Val) (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 1 [.immediate (some .unit), .immediate (some v)]) cm m) =
      .done (.returned ⟨.unit,
        extractReturnMemoryV2 cm m [.immediate (some .unit), .immediate (some v)]⟩)) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
    Spec.unitMetaBodyPost Captured.program defId identity := by
  have hExec : ∀ q : Query, ValidEntryArgsV2 body q →
      execProgV2 (entryProgForBody Captured.program defId) 2 q
        (fun o => o = .returned ⟨.unit, q.callerMem⟩) := by
    intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    let ⟨v, hArgs⟩ := single_arg_of_valid hParams hValid
    let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
    have hInitState :
        initStateV2 (entryProgForBody Captured.program defId) q =
        .ok (stateV2 (frameV2 defId 0 0 [.immediate (some .unit), .immediate (some v)])
          q.callerMem (entryMemoryForArgsV2 q.callerMem [t] [v])) := by
      have h := ctx.initStateV2_ok_frameV2_forArgs hBody hAdm hValid
      rw [hArgs, hParams, hInit] at h
      exact h
    unfold execProgV2
    rw [hInitState]
    apply execOutcomeStateV2_step (hStep1 v _ _)
    exact execOutcomeStateV2_done (hStep2 v _ _)
      (by rw [extractReturnMemoryV2_forArgs q.callerMem [t] [v] _ hCM])
  refine ⟨⟨hBody, hAdm, fun q hValid _ => (returnsExactly_of_exec (hExec q hValid)).1⟩, ?_⟩
  unfold Spec.unitMetaBodyPost
  rw [hBody]
  exact ⟨hId, hSafe, hArgc, fun q hValid => (returnsExactly_of_exec (hExec q hValid)).2⟩

private theorem evalStepV2_memSizeOf_ok {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {cm : CallerMemory} {m : MemoryState}
    {ty : MirTy} {unwind : UnwindAction} {n : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks 0 = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements 0 = none)
    (hEnd : Nat.beq 0 bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall (.memSizeOf ty) [] ⟨0, []⟩ (some 1) unwind)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals 0 = some (.int .isize false))
    (hExec : execCoreCallOp m (.memSizeOf ty) [] (.int .isize false) = .ok (Spec.usizeVal n))
    (hCheck : checkValV2 (Spec.usizeVal n) (.int .isize false) = true) :
    evalStepV2 p (stateV2 (frameV2 defId 0 0 [.immediate none]) cm m) =
      .step (stateV2 (frameV2 defId 1 0 [.immediate (some (Spec.usizeVal n))]) cm m) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]; dsimp only; rw [hDstTy]
  dsimp only [evalArgOperandsV2, execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome]
  rw [hExec]
  dsimp only [writePlaceV2, resolvePlaceDestV2, writePlaceDestV2]
  rw [hCheck]; rfl

private theorem usizeConst_body_verified {defId : DefId} {body : Body}
    {identity : String} {n : Nat}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hArgc : body.argumentCount = 0)
    (hParams : (body.locals.drop 1).take body.argumentCount = [])
    (hInit : initLocalsLoop body [] 0 body.locals = [.immediate none])
    (hStep1 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0 [.immediate none]) cm m) =
      .step (stateV2 (frameV2 defId 0 1 [.immediate (some (Spec.usizeVal n))]) cm m))
    (hStep2 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 1 [.immediate (some (Spec.usizeVal n))]) cm m) =
      .done (.returned ⟨Spec.usizeVal n,
        extractReturnMemoryV2 cm m [.immediate (some (Spec.usizeVal n))]⟩)) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
    Spec.usizeConstBodyPost Captured.program defId identity n := by
  have hExec : ∀ q : Query, ValidEntryArgsV2 body q →
      execProgV2 (entryProgForBody Captured.program defId) 2 q
        (fun o => o = .returned ⟨Spec.usizeVal n, q.callerMem⟩) := by
    intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    have hArgs : q.args = [] := by
      have h := hValid.2.1; rw [hParams] at h; revert h
      cases q.args with | nil => intro _; rfl | cons _ _ => intro h; cases h
    let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
    have hInitState :
        initStateV2 (entryProgForBody Captured.program defId) q =
        .ok (stateV2 (frameV2 defId 0 0 [.immediate none])
          q.callerMem (entryMemoryWithCaller q.callerMem)) := by
      have h := ctx.initStateV2_ok_frameV2 hBody hAdm hValid (by rw [hParams]; rfl)
      rw [hArgs, hInit] at h; exact h
    unfold execProgV2; rw [hInitState]
    apply execOutcomeStateV2_step (hStep1 _ _)
    exact execOutcomeStateV2_done (hStep2 _ _)
      (by rw [extractReturnMemoryV2_entryMemory, extractCallerMemory_entry q.callerMem hCM])
  refine ⟨⟨hBody, hAdm, fun q hValid _ => (returnsExactly_of_exec (hExec q hValid)).1⟩, ?_⟩
  unfold Spec.usizeConstBodyPost; rw [hBody]
  exact ⟨hId, hSafe, hArgc, fun q hValid => (returnsExactly_of_exec (hExec q hValid)).2⟩

private theorem sizeOf_body_verified {defId : DefId} {body : Body}
    {identity : String} {n : Nat}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hArgc : body.argumentCount = 0)
    (hParams : (body.locals.drop 1).take body.argumentCount = [])
    (hInit : initLocalsLoop body [] 0 body.locals = [.immediate none])
    (hStep1 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0 [.immediate none]) cm m) =
      .step (stateV2 (frameV2 defId 1 0 [.immediate (some (Spec.usizeVal n))]) cm m))
    (hStep2 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 1 0 [.immediate (some (Spec.usizeVal n))]) cm m) =
      .done (.returned ⟨Spec.usizeVal n,
        extractReturnMemoryV2 cm m [.immediate (some (Spec.usizeVal n))]⟩)) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
    Spec.usizeConstBodyPost Captured.program defId identity n := by
  have hExec : ∀ q : Query, ValidEntryArgsV2 body q →
      execProgV2 (entryProgForBody Captured.program defId) 2 q
        (fun o => o = .returned ⟨Spec.usizeVal n, q.callerMem⟩) := by
    intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    have hArgs : q.args = [] := by
      have h := hValid.2.1; rw [hParams] at h; revert h
      cases q.args with | nil => intro _; rfl | cons _ _ => intro h; cases h
    let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
    have hInitState :
        initStateV2 (entryProgForBody Captured.program defId) q =
        .ok (stateV2 (frameV2 defId 0 0 [.immediate none])
          q.callerMem (entryMemoryWithCaller q.callerMem)) := by
      have h := ctx.initStateV2_ok_frameV2 hBody hAdm hValid (by rw [hParams]; rfl)
      rw [hArgs, hInit] at h; exact h
    unfold execProgV2; rw [hInitState]
    apply execOutcomeStateV2_step (hStep1 _ _)
    exact execOutcomeStateV2_done (hStep2 _ _)
      (by rw [extractReturnMemoryV2_entryMemory, extractCallerMemory_entry q.callerMem hCM])
  refine ⟨⟨hBody, hAdm, fun q hValid _ => (returnsExactly_of_exec (hExec q hValid)).1⟩, ?_⟩
  unfold Spec.usizeConstBodyPost; rw [hBody]
  exact ⟨hId, hSafe, hArgc, fun q hValid => (returnsExactly_of_exec (hExec q hValid)).2⟩

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0 (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.unitMetaBodyPost Captured.program 0 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<byteorder::Order>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_0.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1 (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.unitMetaBodyPost Captured.program 1 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<u16>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_1.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2 (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.unitMetaBodyPost Captured.program 2 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<u32>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_2.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body3_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3 (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.unitMetaBodyPost Captured.program 3 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<u8>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_3.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body4_verified :
    BodyVerifiedV2 Captured.program 4 Captured.body_4 (Spec.specs.safety Captured.body_4.identity) ∧
    Spec.unitMetaBodyPost Captured.program 4 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeFrom<byteorder::Order>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_4.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body5_verified :
    BodyVerifiedV2 Captured.program 5 Captured.body_5 (Spec.specs.safety Captured.body_5.identity) ∧
    Spec.unitMetaBodyPost Captured.program 5 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeFrom<u16>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_5.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body6_verified :
    BodyVerifiedV2 Captured.program 6 Captured.body_6 (Spec.specs.safety Captured.body_6.identity) ∧
    Spec.unitMetaBodyPost Captured.program 6 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeFrom<u32>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_6.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body7_verified :
    BodyVerifiedV2 Captured.program 7 Captured.body_7 (Spec.specs.safety Captured.body_7.identity) ∧
    Spec.unitMetaBodyPost Captured.program 7 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeFrom<u8>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_7.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body8_verified :
    BodyVerifiedV2 Captured.program 8 Captured.body_8 (Spec.specs.safety Captured.body_8.identity) ∧
    Spec.unitMetaBodyPost Captured.program 8 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeTo<byteorder::Order>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_8.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body9_verified :
    BodyVerifiedV2 Captured.program 9 Captured.body_9 (Spec.specs.safety Captured.body_9.identity) ∧
    Spec.unitMetaBodyPost Captured.program 9 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeTo<u16>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_9.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body10_verified :
    BodyVerifiedV2 Captured.program 10 Captured.body_10 (Spec.specs.safety Captured.body_10.identity) ∧
    Spec.unitMetaBodyPost Captured.program 10 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeTo<u32>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_10.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body11_verified :
    BodyVerifiedV2 Captured.program 11 Captured.body_11 (Spec.specs.safety Captured.body_11.identity) ∧
    Spec.unitMetaBodyPost Captured.program 11 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeTo<u8>; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_11.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body12_verified :
    BodyVerifiedV2 Captured.program 12 Captured.body_12 (Spec.specs.safety Captured.body_12.identity) ∧
    Spec.usizeConstBodyPost Captured.program 12 "rust-path-v1::util::macro_util::__size_of::size_of::<&core::cmp::Ordering>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body13_verified :
    BodyVerifiedV2 Captured.program 13 Captured.body_13 (Spec.specs.safety Captured.body_13.identity) ∧
    Spec.usizeConstBodyPost Captured.program 13 "rust-path-v1::util::macro_util::__size_of::size_of::<&layout::CastType>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body14_verified :
    BodyVerifiedV2 Captured.program 14 Captured.body_14 (Spec.specs.safety Captured.body_14.identity) ∧
    Spec.usizeConstBodyPost Captured.program 14 "rust-path-v1::util::macro_util::__size_of::size_of::<&mut byteorder::Order>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body15_verified :
    BodyVerifiedV2 Captured.program 15 Captured.body_15 (Spec.specs.safety Captured.body_15.identity) ∧
    Spec.usizeConstBodyPost Captured.program 15 "rust-path-v1::util::macro_util::__size_of::size_of::<&mut core::cmp::Ordering>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body16_verified :
    BodyVerifiedV2 Captured.program 16 Captured.body_16 (Spec.specs.safety Captured.body_16.identity) ∧
    Spec.usizeConstBodyPost Captured.program 16 "rust-path-v1::util::macro_util::__size_of::size_of::<&mut error::AllocError>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body17_verified :
    BodyVerifiedV2 Captured.program 17 Captured.body_17 (Spec.specs.safety Captured.body_17.identity) ∧
    Spec.usizeConstBodyPost Captured.program 17 "rust-path-v1::util::macro_util::__size_of::size_of::<&mut pointer::cast::IdCast>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body18_verified :
    BodyVerifiedV2 Captured.program 18 Captured.body_18 (Spec.specs.safety Captured.body_18.identity) ∧
    Spec.usizeConstBodyPost Captured.program 18 "rust-path-v1::util::macro_util::__size_of::size_of::<&pointer::cast::IdCast>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body19_verified :
    BodyVerifiedV2 Captured.program 19 Captured.body_19 (Spec.specs.safety Captured.body_19.identity) ∧
    Spec.usizeConstBodyPost Captured.program 19 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut byteorder::Order>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body20_verified :
    BodyVerifiedV2 Captured.program 20 Captured.body_20 (Spec.specs.safety Captured.body_20.identity) ∧
    Spec.usizeConstBodyPost Captured.program 20 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut core::cmp::Ordering>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body21_verified :
    BodyVerifiedV2 Captured.program 21 Captured.body_21 (Spec.specs.safety Captured.body_21.identity) ∧
    Spec.usizeConstBodyPost Captured.program 21 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut error::AllocError>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body22_verified :
    BodyVerifiedV2 Captured.program 22 Captured.body_22 (Spec.specs.safety Captured.body_22.identity) ∧
    Spec.usizeConstBodyPost Captured.program 22 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut layout::CastType>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body23_verified :
    BodyVerifiedV2 Captured.program 23 Captured.body_23 (Spec.specs.safety Captured.body_23.identity) ∧
    Spec.usizeConstBodyPost Captured.program 23 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut pointer::cast::IdCast>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body24_verified :
    BodyVerifiedV2 Captured.program 24 Captured.body_24 (Spec.specs.safety Captured.body_24.identity) ∧
    Spec.usizeConstBodyPost Captured.program 24 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::Range<u16>; 2]>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body25_verified :
    BodyVerifiedV2 Captured.program 25 Captured.body_25 (Spec.specs.safety Captured.body_25.identity) ∧
    Spec.usizeConstBodyPost Captured.program 25 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::Range<u8>; 2]>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body26_verified :
    BodyVerifiedV2 Captured.program 26 Captured.body_26 (Spec.specs.safety Captured.body_26.identity) ∧
    Spec.usizeConstBodyPost Captured.program 26 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeFrom<u16>; 2]>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body27_verified :
    BodyVerifiedV2 Captured.program 27 Captured.body_27 (Spec.specs.safety Captured.body_27.identity) ∧
    Spec.usizeConstBodyPost Captured.program 27 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeFrom<u8>; 2]>" 2 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body28_verified :
    BodyVerifiedV2 Captured.program 28 Captured.body_28 (Spec.specs.safety Captured.body_28.identity) ∧
    Spec.usizeConstBodyPost Captured.program 28 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeTo<u16>; 2]>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body29_verified :
    BodyVerifiedV2 Captured.program 29 Captured.body_29 (Spec.specs.safety Captured.body_29.identity) ∧
    Spec.usizeConstBodyPost Captured.program 29 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeTo<u8>; 2]>" 2 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body30_verified :
    BodyVerifiedV2 Captured.program 30 Captured.body_30 (Spec.specs.safety Captured.body_30.identity) ∧
    Spec.usizeConstBodyPost Captured.program 30 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<byteorder::Order>>" 2 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body31_verified :
    BodyVerifiedV2 Captured.program 31 Captured.body_31 (Spec.specs.safety Captured.body_31.identity) ∧
    Spec.usizeConstBodyPost Captured.program 31 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<i16>>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body32_verified :
    BodyVerifiedV2 Captured.program 32 Captured.body_32 (Spec.specs.safety Captured.body_32.identity) ∧
    Spec.usizeConstBodyPost Captured.program 32 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<i32>>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body33_verified :
    BodyVerifiedV2 Captured.program 33 Captured.body_33 (Spec.specs.safety Captured.body_33.identity) ∧
    Spec.usizeConstBodyPost Captured.program 33 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<i8>>" 2 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body34_verified :
    BodyVerifiedV2 Captured.program 34 Captured.body_34 (Spec.specs.safety Captured.body_34.identity) ∧
    Spec.usizeConstBodyPost Captured.program 34 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<u16>>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body35_verified :
    BodyVerifiedV2 Captured.program 35 Captured.body_35 (Spec.specs.safety Captured.body_35.identity) ∧
    Spec.usizeConstBodyPost Captured.program 35 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<u32>>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body36_verified :
    BodyVerifiedV2 Captured.program 36 Captured.body_36 (Spec.specs.safety Captured.body_36.identity) ∧
    Spec.usizeConstBodyPost Captured.program 36 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<u64>>" 16 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body37_verified :
    BodyVerifiedV2 Captured.program 37 Captured.body_37 (Spec.specs.safety Captured.body_37.identity) ∧
    Spec.usizeConstBodyPost Captured.program 37 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<u8>>" 2 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body38_verified :
    BodyVerifiedV2 Captured.program 38 Captured.body_38 (Spec.specs.safety Captured.body_38.identity) ∧
    Spec.usizeConstBodyPost Captured.program 38 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<bool>>" 1 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body39_verified :
    BodyVerifiedV2 Captured.program 39 Captured.body_39 (Spec.specs.safety Captured.body_39.identity) ∧
    Spec.usizeConstBodyPost Captured.program 39 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<byteorder::Order>>" 1 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body40_verified :
    BodyVerifiedV2 Captured.program 40 Captured.body_40 (Spec.specs.safety Captured.body_40.identity) ∧
    Spec.usizeConstBodyPost Captured.program 40 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<char>>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body41_verified :
    BodyVerifiedV2 Captured.program 41 Captured.body_41 (Spec.specs.safety Captured.body_41.identity) ∧
    Spec.usizeConstBodyPost Captured.program 41 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<i16>>" 2 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body42_verified :
    BodyVerifiedV2 Captured.program 42 Captured.body_42 (Spec.specs.safety Captured.body_42.identity) ∧
    Spec.usizeConstBodyPost Captured.program 42 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<i32>>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body43_verified :
    BodyVerifiedV2 Captured.program 43 Captured.body_43 (Spec.specs.safety Captured.body_43.identity) ∧
    Spec.usizeConstBodyPost Captured.program 43 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<i64>>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body44_verified :
    BodyVerifiedV2 Captured.program 44 Captured.body_44 (Spec.specs.safety Captured.body_44.identity) ∧
    Spec.usizeConstBodyPost Captured.program 44 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<i8>>" 1 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body45_verified :
    BodyVerifiedV2 Captured.program 45 Captured.body_45 (Spec.specs.safety Captured.body_45.identity) ∧
    Spec.usizeConstBodyPost Captured.program 45 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<layout::CastType>>" 1 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body46_verified :
    BodyVerifiedV2 Captured.program 46 Captured.body_46 (Spec.specs.safety Captured.body_46.identity) ∧
    Spec.usizeConstBodyPost Captured.program 46 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<u128>>" 16 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body47_verified :
    BodyVerifiedV2 Captured.program 47 Captured.body_47 (Spec.specs.safety Captured.body_47.identity) ∧
    Spec.usizeConstBodyPost Captured.program 47 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<u32>>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body48_verified :
    BodyVerifiedV2 Captured.program 48 Captured.body_48 (Spec.specs.safety Captured.body_48.identity) ∧
    Spec.usizeConstBodyPost Captured.program 48 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<u64>>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body49_verified :
    BodyVerifiedV2 Captured.program 49 Captured.body_49 (Spec.specs.safety Captured.body_49.identity) ∧
    Spec.usizeConstBodyPost Captured.program 49 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<bool>>" 1 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body50_verified :
    BodyVerifiedV2 Captured.program 50 Captured.body_50 (Spec.specs.safety Captured.body_50.identity) ∧
    Spec.usizeConstBodyPost Captured.program 50 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<byteorder::Order>>" 1 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body51_verified :
    BodyVerifiedV2 Captured.program 51 Captured.body_51 (Spec.specs.safety Captured.body_51.identity) ∧
    Spec.usizeConstBodyPost Captured.program 51 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<char>>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body52_verified :
    BodyVerifiedV2 Captured.program 52 Captured.body_52 (Spec.specs.safety Captured.body_52.identity) ∧
    Spec.usizeConstBodyPost Captured.program 52 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<i16>>" 2 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body53_verified :
    BodyVerifiedV2 Captured.program 53 Captured.body_53 (Spec.specs.safety Captured.body_53.identity) ∧
    Spec.usizeConstBodyPost Captured.program 53 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<i32>>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body54_verified :
    BodyVerifiedV2 Captured.program 54 Captured.body_54 (Spec.specs.safety Captured.body_54.identity) ∧
    Spec.usizeConstBodyPost Captured.program 54 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<i64>>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body55_verified :
    BodyVerifiedV2 Captured.program 55 Captured.body_55 (Spec.specs.safety Captured.body_55.identity) ∧
    Spec.usizeConstBodyPost Captured.program 55 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<i8>>" 1 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body56_verified :
    BodyVerifiedV2 Captured.program 56 Captured.body_56 (Spec.specs.safety Captured.body_56.identity) ∧
    Spec.usizeConstBodyPost Captured.program 56 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<layout::CastType>>" 1 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body57_verified :
    BodyVerifiedV2 Captured.program 57 Captured.body_57 (Spec.specs.safety Captured.body_57.identity) ∧
    Spec.usizeConstBodyPost Captured.program 57 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<u128>>" 16 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body58_verified :
    BodyVerifiedV2 Captured.program 58 Captured.body_58 (Spec.specs.safety Captured.body_58.identity) ∧
    Spec.usizeConstBodyPost Captured.program 58 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<u32>>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body59_verified :
    BodyVerifiedV2 Captured.program 59 Captured.body_59 (Spec.specs.safety Captured.body_59.identity) ∧
    Spec.usizeConstBodyPost Captured.program 59 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<u64>>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body60_verified :
    BodyVerifiedV2 Captured.program 60 Captured.body_60 (Spec.specs.safety Captured.body_60.identity) ∧
    Spec.usizeConstBodyPost Captured.program 60 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<byteorder::Order>>>" 2 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body61_verified :
    BodyVerifiedV2 Captured.program 61 Captured.body_61 (Spec.specs.safety Captured.body_61.identity) ∧
    Spec.usizeConstBodyPost Captured.program 61 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<i16>>>" 6 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body62_verified :
    BodyVerifiedV2 Captured.program 62 Captured.body_62 (Spec.specs.safety Captured.body_62.identity) ∧
    Spec.usizeConstBodyPost Captured.program 62 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<i32>>>" 12 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body63_verified :
    BodyVerifiedV2 Captured.program 63 Captured.body_63 (Spec.specs.safety Captured.body_63.identity) ∧
    Spec.usizeConstBodyPost Captured.program 63 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<u16>>>" 6 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body64_verified :
    BodyVerifiedV2 Captured.program 64 Captured.body_64 (Spec.specs.safety Captured.body_64.identity) ∧
    Spec.usizeConstBodyPost Captured.program 64 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<u32>>>" 12 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body65_verified :
    BodyVerifiedV2 Captured.program 65 Captured.body_65 (Spec.specs.safety Captured.body_65.identity) ∧
    Spec.usizeConstBodyPost Captured.program 65 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<u8>>>" 3 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body66_verified :
    BodyVerifiedV2 Captured.program 66 Captured.body_66 (Spec.specs.safety Captured.body_66.identity) ∧
    Spec.usizeConstBodyPost Captured.program 66 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<u16>>>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body67_verified :
    BodyVerifiedV2 Captured.program 67 Captured.body_67 (Spec.specs.safety Captured.body_67.identity) ∧
    Spec.usizeConstBodyPost Captured.program 67 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<u32>>>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body68_verified :
    BodyVerifiedV2 Captured.program 68 Captured.body_68 (Spec.specs.safety Captured.body_68.identity) ∧
    Spec.usizeConstBodyPost Captured.program 68 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<u8>>>" 2 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body69_verified :
    BodyVerifiedV2 Captured.program 69 Captured.body_69 (Spec.specs.safety Captured.body_69.identity) ∧
    Spec.usizeConstBodyPost Captured.program 69 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<u16>>>" 4 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body70_verified :
    BodyVerifiedV2 Captured.program 70 Captured.body_70 (Spec.specs.safety Captured.body_70.identity) ∧
    Spec.usizeConstBodyPost Captured.program 70 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<u32>>>" 8 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body71_verified :
    BodyVerifiedV2 Captured.program 71 Captured.body_71 (Spec.specs.safety Captured.body_71.identity) ∧
    Spec.usizeConstBodyPost Captured.program 71 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<u8>>>" 2 :=
  sizeOf_body_verified
    rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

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
      forall_getElem?_cons body24_verified.1 (
      forall_getElem?_cons body25_verified.1 (
      forall_getElem?_cons body26_verified.1 (
      forall_getElem?_cons body27_verified.1 (
      forall_getElem?_cons body28_verified.1 (
      forall_getElem?_cons body29_verified.1 (
      forall_getElem?_cons body30_verified.1 (
      forall_getElem?_cons body31_verified.1 (
      forall_getElem?_cons body32_verified.1 (
      forall_getElem?_cons body33_verified.1 (
      forall_getElem?_cons body34_verified.1 (
      forall_getElem?_cons body35_verified.1 (
      forall_getElem?_cons body36_verified.1 (
      forall_getElem?_cons body37_verified.1 (
      forall_getElem?_cons body38_verified.1 (
      forall_getElem?_cons body39_verified.1 (
      forall_getElem?_cons body40_verified.1 (
      forall_getElem?_cons body41_verified.1 (
      forall_getElem?_cons body42_verified.1 (
      forall_getElem?_cons body43_verified.1 (
      forall_getElem?_cons body44_verified.1 (
      forall_getElem?_cons body45_verified.1 (
      forall_getElem?_cons body46_verified.1 (
      forall_getElem?_cons body47_verified.1 (
      forall_getElem?_cons body48_verified.1 (
      forall_getElem?_cons body49_verified.1 (
      forall_getElem?_cons body50_verified.1 (
      forall_getElem?_cons body51_verified.1 (
      forall_getElem?_cons body52_verified.1 (
      forall_getElem?_cons body53_verified.1 (
      forall_getElem?_cons body54_verified.1 (
      forall_getElem?_cons body55_verified.1 (
      forall_getElem?_cons body56_verified.1 (
      forall_getElem?_cons body57_verified.1 (
      forall_getElem?_cons body58_verified.1 (
      forall_getElem?_cons body59_verified.1 (
      forall_getElem?_cons body60_verified.1 (
      forall_getElem?_cons body61_verified.1 (
      forall_getElem?_cons body62_verified.1 (
      forall_getElem?_cons body63_verified.1 (
      forall_getElem?_cons body64_verified.1 (
      forall_getElem?_cons body65_verified.1 (
      forall_getElem?_cons body66_verified.1 (
      forall_getElem?_cons body67_verified.1 (
      forall_getElem?_cons body68_verified.1 (
      forall_getElem?_cons body69_verified.1 (
      forall_getElem?_cons body70_verified.1 (
      forall_getElem?_cons body71_verified.1 (
      forall_getElem?_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact ⟨body0_verified.2, body1_verified.2, body2_verified.2, body3_verified.2, body4_verified.2, body5_verified.2, body6_verified.2, body7_verified.2, body8_verified.2, body9_verified.2, body10_verified.2, body11_verified.2, body12_verified.2, body13_verified.2, body14_verified.2, body15_verified.2, body16_verified.2, body17_verified.2, body18_verified.2, body19_verified.2, body20_verified.2, body21_verified.2, body22_verified.2, body23_verified.2, body24_verified.2, body25_verified.2, body26_verified.2, body27_verified.2, body28_verified.2, body29_verified.2, body30_verified.2, body31_verified.2, body32_verified.2, body33_verified.2, body34_verified.2, body35_verified.2, body36_verified.2, body37_verified.2, body38_verified.2, body39_verified.2, body40_verified.2, body41_verified.2, body42_verified.2, body43_verified.2, body44_verified.2, body45_verified.2, body46_verified.2, body47_verified.2, body48_verified.2, body49_verified.2, body50_verified.2, body51_verified.2, body52_verified.2, body53_verified.2, body54_verified.2, body55_verified.2, body56_verified.2, body57_verified.2, body58_verified.2, body59_verified.2, body60_verified.2, body61_verified.2, body62_verified.2, body63_verified.2, body64_verified.2, body65_verified.2, body66_verified.2, body67_verified.2, body68_verified.2, body69_verified.2, body70_verified.2, body71_verified.2⟩

end Proof
