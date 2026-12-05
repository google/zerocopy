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

open Trusted.MirAst
open Trusted.MirSemantics
open Anneal.MirWp

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) :
    a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) :
    b = true := by
  cases a with
  | false => cases h
  | true => exact h

private theorem bool_or_left {a b : Bool} (h : (a || b) = false) :
    a = false := by
  cases a with
  | false => rfl
  | true => cases h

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

private theorem exec_to_wellFormed_and_returnsExactly {p : Program}
    {defId : DefId} {q : Query} {fuel : Nat} {retVal : Val}
    (hExec : execProgV2 (entryProgForBody p defId) fuel q
      (fun o => o = .returned ⟨retVal, q.callerMem⟩)) :
    WellFormedV2 (entryProgForBody p defId) q ∧
      Spec.returnsExactly p defId q retVal := by
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2 _ rfl⟩

private theorem checkArgsMatchV2_nil_inv {args : List Val}
    (h : checkArgsMatchV2 args [] = true) :
    args = [] := by
  cases args with
  | nil => rfl
  | cons _ _ => nomatch h

private theorem evalRvalueV2_use_move_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} (mem : MemoryState) {dstTy : MirTy}
    {lid : LocalId} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some dstTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy dstTy = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (liveUninitSlot dstTy) =
      some locals') :
    evalRvalueV2 bodyLocals locals mem dstTy (.use (.move ⟨lid, []⟩)) =
      .ok (v, locals', mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [readPlaceV2_move_local hTy hSlot hSup hSet]
  dsimp only
  rw [mirTy_beq_refl dstTy]
  rfl

private theorem evalRvalueV2_useRetag_move_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} (mem : MemoryState) {ty : MirTy}
    {lid : LocalId} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy ty = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (liveUninitSlot ty) =
      some locals')
    (hRV : refsValidInMem mem ty v = true) :
    evalRvalueV2 bodyLocals locals mem ty (.useRetag (.move ⟨lid, []⟩)) =
      .ok (v, locals', mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [readPlaceV2_move_local hTy hSlot hSup hSet]
  dsimp only
  rw [mirTy_beq_refl ty, hRV]
  rfl

private theorem checkValV2_tuple_pair_inv {v : Val} {t0 t1 : MirTy}
    (h : checkValV2 v (.tuple [t0, t1]) = true) :
    ∃ a b : Val,
      v = .tuple [a, b] ∧ checkValV2 a t0 = true ∧ checkValV2 b t1 = true := by
  cases v with
  | tuple vs =>
    cases vs with
    | nil => cases h
    | cons a rest =>
      cases rest with
      | nil =>
        dsimp only [checkValV2, checkValV2List] at h
        cases hVa : checkValV2 a t0 <;> rw [hVa] at h <;> cases h
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          dsimp only [checkValV2, checkValV2List] at h
          cases hVa : checkValV2 a t0 with
          | false => rw [hVa] at h; cases h
          | true =>
            rw [hVa] at h
            cases hVb : checkValV2 b t1 with
            | false => rw [hVb] at h; cases h
            | true => exact ⟨a, b, rfl, hVa, hVb⟩
        | cons _ _ =>
          dsimp only [checkValV2, checkValV2List] at h
          cases hVa : checkValV2 a t0 <;> rw [hVa] at h
          · cases h
          · cases hVb : checkValV2 b t1 <;> rw [hVb] at h <;> cases h
  | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | vec _ _ _ | rangeTo _ | rangeFrom _
  | array _ | range _ _ | bytes _ => cases h
  | boxPtr _ o => cases o <;> cases h
  | optionVal o => cases o <;> cases h

private theorem refsValidInMem_of_ref {m : MemoryState} {reqMut : Mutability}
    {pt : MirTy} {v : Val}
    (h : refsValidInMem m (.ref reqMut pt) v = true) :
    refValidInMem m reqMut pt v = .ok () := by
  unfold refsValidInMem at h
  cases hRes : refValidInMem m reqMut pt v with
  | ok _ => rfl
  | error _ => rw [hRes] at h; cases h

private theorem extractCallerAllocations_allocs_eq
    {m1 m2 : MemoryState} (h : m1.allocations = m2.allocations) :
    ∀ xs : List Allocation,
      extractCallerAllocations m1 xs = extractCallerAllocations m2 xs
  | [] => rfl
  | _ :: rest => by
    unfold extractCallerAllocations
    rw [h, extractCallerAllocations_allocs_eq h rest]

private theorem extractReturnMemoryV2_of_allocs_eq (cm : CallerMemory)
    {m1 m2 : MemoryState} (h : m1.allocations = m2.allocations)
    (locals : List LocalSlot) :
    extractReturnMemoryV2 cm m1 locals = extractReturnMemoryV2 cm m2 locals := by
  unfold extractReturnMemoryV2 extractCallerMemory
  rw [extractCallerAllocations_allocs_eq h cm.allocations, h]

private theorem extractReturnMemoryV2_entryMemoryForArgs (cm : CallerMemory)
    (paramTys : List MirTy) (args : List Val) (locals : List LocalSlot)
    (hValid : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryForArgsV2 cm paramTys args) locals =
      cm := by
  rw [extractReturnMemoryV2_of_allocs_eq cm
      (entryMemoryForArgsV2_allocations_eq cm paramTys args) locals,
    extractReturnMemoryV2_entryMemory cm locals,
    extractCallerMemory_entry cm hValid]

private theorem noRef_empty_struct (lay : StructLayout) (cm : CallerMemory)
    (v : Val) (h : checkValV2 v (.struct_ lay []) = true) :
    refAllocIds (.struct_ lay []) v = [] ∧
    refsValidInMem (entryMemoryWithCaller cm) (.struct_ lay []) v = true ∧
    refAccessSpans (.struct_ lay []) v = [] := by
  cases v with
  | tuple vs =>
    cases vs with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons _ _ => cases h
  | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | vec _ _ _ | rangeTo _ | rangeFrom _
  | array _ | range _ _ | bytes _ => cases h
  | boxPtr _ o => cases o <;> cases h
  | optionVal o => cases o <;> cases h

private theorem noRef_int (w : IntWidth) (s : Bool) (cm : CallerMemory)
    (v : Val) (_ : checkValV2 v (.int w s) = true) :
    refAllocIds (.int w s) v = [] ∧
    refsValidInMem (entryMemoryWithCaller cm) (.int w s) v = true ∧
    refAccessSpans (.int w s) v = [] := by
  cases v <;> exact ⟨rfl, rfl, rfl⟩

private theorem noRef_bool (cm : CallerMemory)
    (v : Val) (_ : checkValV2 v .bool = true) :
    refAllocIds .bool v = [] ∧
    refsValidInMem (entryMemoryWithCaller cm) .bool v = true ∧
    refAccessSpans .bool v = [] := by
  cases v <;> exact ⟨rfl, rfl, rfl⟩

private theorem noRef_enum (e : EnumTy) (cm : CallerMemory)
    (v : Val) (_ : checkValV2 v (.enum e) = true) :
    refAllocIds (.enum e) v = [] ∧
    refsValidInMem (entryMemoryWithCaller cm) (.enum e) v = true ∧
    refAccessSpans (.enum e) v = [] := by
  cases v <;> exact ⟨rfl, rfl, rfl⟩

private theorem noRef_tuple_pair {t0 t1 : MirTy}
    (h0 : ∀ cm v, checkValV2 v t0 = true →
      refAllocIds t0 v = [] ∧
      refsValidInMem (entryMemoryWithCaller cm) t0 v = true ∧
      refAccessSpans t0 v = [])
    (h1 : ∀ cm v, checkValV2 v t1 = true →
      refAllocIds t1 v = [] ∧
      refsValidInMem (entryMemoryWithCaller cm) t1 v = true ∧
      refAccessSpans t1 v = [])
    (cm : CallerMemory) (v : Val) (h : checkValV2 v (.tuple [t0, t1]) = true) :
    refAllocIds (.tuple [t0, t1]) v = [] ∧
    refsValidInMem (entryMemoryWithCaller cm) (.tuple [t0, t1]) v = true ∧
    refAccessSpans (.tuple [t0, t1]) v = [] := by
  let ⟨a, b, hv, ha, hb⟩ := checkValV2_tuple_pair_inv h
  subst hv
  let r0 := h0 cm a ha
  let r1 := h1 cm b hb
  refine ⟨?_, ?_, ?_⟩
  · unfold refAllocIds refAllocIdsList
    rw [r0.1]
    unfold refAllocIdsList
    rw [r1.1]
    rfl
  · unfold refsValidInMem refsValidInMemList
    rw [r0.2.1]
    unfold refsValidInMemList
    rw [r1.2.1]
    rfl
  · unfold refAccessSpans refAccessSpansList
    rw [r0.2.2]
    unfold refAccessSpansList
    rw [r1.2.2]
    rfl

private theorem noRef_array_list {elem : MirTy}
    (hElem : ∀ cm v, checkValV2 v elem = true →
      refAllocIds elem v = [] ∧
      refsValidInMem (entryMemoryWithCaller cm) elem v = true ∧
      refAccessSpans elem v = [])
    (cm : CallerMemory) :
    ∀ vs : List Val, checkValUniformV2 (fun v => checkValV2 v elem) vs = true →
      refAllocIdsArray elem vs = [] ∧
      refsValidInMemArray (entryMemoryWithCaller cm) elem vs = true ∧
      refAccessSpansArray elem vs = []
  | [], _ => ⟨rfl, rfl, rfl⟩
  | v :: vs, h => by
    unfold checkValUniformV2 at h
    have hv := bool_and_left h
    have hvs := bool_and_right h
    have r := hElem cm v hv
    have rs := noRef_array_list hElem cm vs hvs
    refine ⟨?_, ?_, ?_⟩
    · unfold refAllocIdsArray; rw [r.1, rs.1]; rfl
    · unfold refsValidInMemArray; rw [r.2.1, rs.2.1]; rfl
    · unfold refAccessSpansArray; rw [r.2.2, rs.2.2]; rfl

private theorem noRef_array {elem : MirTy} {len : Nat}
    (hElem : ∀ cm v, checkValV2 v elem = true →
      refAllocIds elem v = [] ∧
      refsValidInMem (entryMemoryWithCaller cm) elem v = true ∧
      refAccessSpans elem v = [])
    (cm : CallerMemory) (v : Val)
    (h : checkValV2 v (.array elem len) = true) :
    refAllocIds (.array elem len) v = [] ∧
    refsValidInMem (entryMemoryWithCaller cm) (.array elem len) v = true ∧
    refAccessSpans (.array elem len) v = [] := by
  cases v with
  | array vs =>
    change (Nat.beq vs.length len && checkValUniformV2 (fun x => checkValV2 x elem) vs) = true at h
    have hU := bool_and_right h
    have rs := noRef_array_list hElem cm vs hU
    exact ⟨rs.1, rs.2.1, rs.2.2⟩
  | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | vec _ _ _ | rangeTo _ | rangeFrom _
  | range _ _ | tuple _ | bytes _ => cases h
  | boxPtr _ o => cases o <;> cases h
  | optionVal o => cases o <;> cases h

private theorem evalRvalueV2_aggregateStruct_empty (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (l : StructLayout) :
    evalRvalueV2 bodyLocals locals mem (.struct_ l [])
      (.aggregateStruct (.struct_ l []) []) = .ok (.tuple [], locals, mem) := by
  change ((if !MirTy.beq (.struct_ l []) (.struct_ l []) then .error .unsupported
    else .ok (.tuple [], locals, mem)) : Except FaultKind (Val × List LocalSlot × MemoryState)) = _
  rw [mirTy_beq_refl (.struct_ l [])]
  rfl

private theorem evalArgOperandsV2_one (bodyLocals : List MirTy)
    (l0 l1 : List LocalSlot) (m0 : MemoryState)
    (t0 : MirTy) (op0 : Operand) (v0 : Val)
    (h0 : evalOperandToSlotV2 bodyLocals l0 m0 op0 = .ok (t0, some v0, l1, m0)) :
    evalArgOperandsV2 bodyLocals l0 m0 [op0] = .ok ([(t0, v0)], l1, m0) := by
  change ((match evalOperandToSlotV2 bodyLocals l0 m0 op0 with
    | .error k => .error k
    | .ok (_, none, _, _) => .error .undefined
    | .ok (ty0, some w0, la, ma) =>
      match evalArgOperandsV2 bodyLocals la ma [] with
      | .error k => .error k
      | .ok (vs, lb, mb) => .ok ((ty0, w0) :: vs, lb, mb)) :
      Except FaultKind (List (MirTy × Val) × List LocalSlot × MemoryState)) = _
  rw [h0]
  rfl

private theorem evalArgOperandsV2_two (bodyLocals : List MirTy)
    (l0 l1 l2 : List LocalSlot) (m0 : MemoryState)
    (t0 t1 : MirTy) (op0 op1 : Operand) (v0 v1 : Val)
    (h0 : evalOperandToSlotV2 bodyLocals l0 m0 op0 = .ok (t0, some v0, l1, m0))
    (h1 : evalOperandToSlotV2 bodyLocals l1 m0 op1 = .ok (t1, some v1, l2, m0)) :
    evalArgOperandsV2 bodyLocals l0 m0 [op0, op1] =
      .ok ([(t0, v0), (t1, v1)], l2, m0) := by
  change ((match evalOperandToSlotV2 bodyLocals l0 m0 op0 with
    | .error k => .error k
    | .ok (_, none, _, _) => .error .undefined
    | .ok (ty0, some w0, la, ma) =>
      match evalArgOperandsV2 bodyLocals la ma [op1] with
      | .error k => .error k
      | .ok (vs, lb, mb) => .ok ((ty0, w0) :: vs, lb, mb)) :
      Except FaultKind (List (MirTy × Val) × List LocalSlot × MemoryState)) = _
  rw [h0]
  dsimp only
  rw [evalArgOperandsV2_one bodyLocals l1 l2 m0 t1 op1 v1 h1]

private theorem evalRvalueV2_aggregateTuple_two (bodyLocals : List MirTy)
    (l0 l1 l2 : List LocalSlot) (m0 : MemoryState)
    (t0 t1 : MirTy) (op0 op1 : Operand) (v0 v1 : Val)
    (h0 : evalOperandToSlotV2 bodyLocals l0 m0 op0 = .ok (t0, some v0, l1, m0))
    (h1 : evalOperandToSlotV2 bodyLocals l1 m0 op1 = .ok (t1, some v1, l2, m0))
    (hV0 : checkValV2 v0 t0 = true)
    (hV1 : checkValV2 v1 t1 = true) :
    evalRvalueV2 bodyLocals l0 m0 (.tuple [t0, t1]) (.aggregateTuple [op0, op1]) =
      .ok (.tuple [v0, v1], l2, m0) := by
  change ((match evalArgOperandsV2 bodyLocals l0 m0 [op0, op1] with
    | .error k => .error k
    | .ok (typedVals, locals1, mem1) =>
      let vs := argValues typedVals
      if !checkValV2List vs [t0, t1] then .error .unsupported
      else .ok (.tuple vs, locals1, mem1)) :
      Except FaultKind (Val × List LocalSlot × MemoryState)) = _
  rw [evalArgOperandsV2_two bodyLocals l0 l1 l2 m0 t0 t1 op0 op1 v0 v1 h0 h1]
  dsimp only
  change ((if !(checkValV2 v0 t0 && (checkValV2 v1 t1 && true)) then .error .unsupported
    else .ok (.tuple [v0, v1], l2, m0)) :
      Except FaultKind (Val × List LocalSlot × MemoryState)) = _
  rw [hV0, hV1]
  rfl

private theorem prove_const_unit (ctx : BodyCtx) (h_body : ctx.HasBody)
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    {paramTy : MirTy}
    (hLocs : ctx.body.locals = [.unit, paramTy])
    (hAc : ctx.body.argumentCount = 1)
    (hBBs : ctx.body.basicBlocks =
      [⟨[.assign ⟨0, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))], .return_, false⟩])
    (hInitL : ∀ arg : Val,
      initLocalsLoop ctx.body [arg] 0 ctx.body.locals =
        [.immediate (some .unit), .immediate (some arg)])
    (q : Query) (hValid : ValidEntryArgsV2 ctx.body q) :
    ∃ fuel, execProgV2 ctx.entryProg fuel q
      (fun o => o = .returned ⟨.unit, q.callerMem⟩) := by
  let ⟨hCM, hArgs, _, _⟩ := hValid
  have hArgs' : checkArgsMatchV2 q.args [paramTy] = true := by
    change checkArgsMatchV2 q.args ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = true at hArgs
    rw [hLocs, hAc] at hArgs
    exact hArgs
  let ⟨arg, hArgEq, _⟩ := checkArgsMatchV2_singleton_inv hArgs'
  let bb0 : BasicBlock :=
    ⟨[.assign ⟨0, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))], .return_, false⟩
  let l0 : List LocalSlot := initLocalsLoop ctx.body q.args 0 ctx.body.locals
  have hl0 : l0 = [.immediate (some .unit), .immediate (some arg)] := by
    dsimp only [l0]
    rw [hArgEq]
    exact hInitL arg
  let l1 : List LocalSlot := [.immediate (some .unit), .immediate (some arg)]
  let m0 := entryMemoryForArgsV2 q.callerMem
    ((ctx.body.locals.drop 1).take ctx.body.argumentCount) q.args
  have hInit := ctx.initStateV2_ok_frameV2_forArgs h_body hAdm hValid
  change initStateV2 ctx.entryProg q =
    .ok (stateV2 (frameV2 ctx.defId 0 0 l0) q.callerMem m0) at hInit
  have hBB : Trusted.MirSemantics.getElem? ctx.body.basicBlocks 0 = some bb0 := by
    rw [hBBs]; rfl
  have hLoc0 : placeStaticTyV2 ctx.body.locals ⟨0, []⟩ = some .unit := by
    unfold placeStaticTyV2; rw [hLocs]; rfl
  have hRv : evalRvalueV2 ctx.body.locals l0 m0 .unit
      (.use (.constant ⟨.unit, .zeroSized⟩)) = .ok (.unit, l0, m0) := rfl
  have hW : writePlaceDestV2 l0 m0 (.local 0) .unit .unit = .ok (l1, m0) := by
    apply writePlaceDestV2_immediate_ok rfl
    · rw [hl0]; rfl
    · rw [hl0]; rfl
  have hStep1 := evalStepV2_assign_local (i := 0) (cm := q.callerMem) h_body hBB rfl hLoc0 hRv hW rfl
  have hRetTy : Trusted.MirSemantics.getElem? ctx.body.locals 0 = some .unit := by
    rw [hLocs]; rfl
  have hStep2 := evalStepV2_return_ok (i := 1) (l := l1) (cm := q.callerMem) (m := m0)
    h_body hBB rfl rfl rfl rfl hRetTy rfl rfl rfl rfl rfl
  have hRetMem : extractReturnMemoryV2 q.callerMem m0 l1 = q.callerMem :=
    extractReturnMemoryV2_entryMemoryForArgs q.callerMem _ q.args l1 hCM
  rw [hRetMem] at hStep2
  exact execProgV2_of_runsV2 hInit (runsV2_step hStep1 (runsV2_done hStep2 rfl))

private theorem prove_const_true (ctx : BodyCtx) (h_body : ctx.HasBody)
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    {t1 t2 : MirTy}
    (hLocs : ctx.body.locals = [.bool, t1, t2])
    (hAc : ctx.body.argumentCount = 2)
    (hBBs : ctx.body.basicBlocks =
      [⟨[.assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 1)⟩))], .return_, false⟩])
    (hNoRaw : tyListHasRawPtrV2 [t1, t2] = false)
    (hInitL : ∀ a0 a1 : Val,
      initLocalsLoop ctx.body [a0, a1] 0 ctx.body.locals =
        [.immediate none, .immediate (some a0), .immediate (some a1)])
    (q : Query) (hValid : ValidEntryArgsV2 ctx.body q) :
    ∃ fuel, execProgV2 ctx.entryProg fuel q
      (fun o => o = .returned ⟨.bool true, q.callerMem⟩) := by
  let ⟨hCM, hArgs, _, _⟩ := hValid
  have hArgs' : checkArgsMatchV2 q.args [t1, t2] = true := by
    change checkArgsMatchV2 q.args ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = true at hArgs
    rw [hLocs, hAc] at hArgs
    exact hArgs
  let ⟨a0, a1, hArgEq, _, _⟩ := checkArgsMatchV2_pair_inv hArgs'
  let bb0 : BasicBlock :=
    ⟨[.assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 1)⟩))], .return_, false⟩
  let l0 : List LocalSlot := initLocalsLoop ctx.body q.args 0 ctx.body.locals
  have hl0 : l0 = [.immediate none, .immediate (some a0), .immediate (some a1)] := by
    dsimp only [l0]
    rw [hArgEq]
    exact hInitL a0 a1
  let l1 : List LocalSlot :=
    [.immediate (some (.bool true)), .immediate (some a0), .immediate (some a1)]
  let m0 := entryMemoryWithCaller q.callerMem
  have hNoRawCtx : tyListHasRawPtrV2
      ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = false := by
    rw [hLocs, hAc]; exact hNoRaw
  have hInit := ctx.initStateV2_ok_frameV2 h_body hAdm hValid hNoRawCtx
  change initStateV2 ctx.entryProg q =
    .ok (stateV2 (frameV2 ctx.defId 0 0 l0) q.callerMem m0) at hInit
  have hBB : Trusted.MirSemantics.getElem? ctx.body.basicBlocks 0 = some bb0 := by
    rw [hBBs]; rfl
  have hLoc0 : placeStaticTyV2 ctx.body.locals ⟨0, []⟩ = some .bool := by
    unfold placeStaticTyV2; rw [hLocs]; rfl
  have hRv : evalRvalueV2 ctx.body.locals l0 m0 .bool
      (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 1)⟩)) =
      .ok (.bool true, l0, m0) := rfl
  have hW : writePlaceDestV2 l0 m0 (.local 0) .bool (.bool true) = .ok (l1, m0) := by
    apply writePlaceDestV2_immediate_ok rfl
    · rw [hl0]; rfl
    · rw [hl0]; rfl
  have hStep1 := evalStepV2_assign_local (i := 0) (cm := q.callerMem) h_body hBB rfl hLoc0 hRv hW rfl
  have hRetTy : Trusted.MirSemantics.getElem? ctx.body.locals 0 = some .bool := by
    rw [hLocs]; rfl
  have hStep2 := evalStepV2_return_ok (i := 1) (l := l1) (cm := q.callerMem) (m := m0)
    h_body hBB rfl rfl rfl rfl hRetTy rfl rfl rfl rfl rfl
  rw [extractReturnMemoryV2_entryMemory q.callerMem l1,
    extractCallerMemory_entry q.callerMem hCM] at hStep2
  exact execProgV2_of_runsV2 hInit (runsV2_step hStep1 (runsV2_done hStep2 rfl))

private theorem prove_default_zst (ctx : BodyCtx) (h_body : ctx.HasBody)
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    (l : StructLayout)
    (hLocs : ctx.body.locals = [.struct_ l []])
    (hAc : ctx.body.argumentCount = 0)
    (hBBs : ctx.body.basicBlocks =
      [⟨[.assign ⟨0, []⟩ (.aggregateStruct (.struct_ l []) [])], .return_, false⟩])
    (hInitL : initLocalsLoop ctx.body [] 0 ctx.body.locals = [.immediate none])
    (q : Query) (hValid : ValidEntryArgsV2 ctx.body q) :
    ∃ fuel, execProgV2 ctx.entryProg fuel q
      (fun o => o = .returned ⟨.tuple [], q.callerMem⟩) := by
  let ⟨hCM, hArgs, _, _⟩ := hValid
  have hArgs' : checkArgsMatchV2 q.args [] = true := by
    change checkArgsMatchV2 q.args ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = true at hArgs
    rw [hLocs, hAc] at hArgs
    exact hArgs
  have hArgEq : q.args = [] := checkArgsMatchV2_nil_inv hArgs'
  let stTy : MirTy := .struct_ l []
  let bb0 : BasicBlock :=
    ⟨[.assign ⟨0, []⟩ (.aggregateStruct stTy [])], .return_, false⟩
  let l0 : List LocalSlot := initLocalsLoop ctx.body q.args 0 ctx.body.locals
  have hl0 : l0 = [.immediate none] := by
    dsimp only [l0]
    rw [hArgEq]
    exact hInitL
  let l1 : List LocalSlot := [.immediate (some (.tuple []))]
  let m0 := entryMemoryWithCaller q.callerMem
  have hNoRawCtx : tyListHasRawPtrV2
      ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = false := by
    rw [hLocs, hAc]; rfl
  have hInit := ctx.initStateV2_ok_frameV2 h_body hAdm hValid hNoRawCtx
  change initStateV2 ctx.entryProg q =
    .ok (stateV2 (frameV2 ctx.defId 0 0 l0) q.callerMem m0) at hInit
  have hBB : Trusted.MirSemantics.getElem? ctx.body.basicBlocks 0 = some bb0 := by
    rw [hBBs]; rfl
  have hLoc0 : placeStaticTyV2 ctx.body.locals ⟨0, []⟩ = some stTy := by
    unfold placeStaticTyV2; rw [hLocs]; rfl
  have hRv : evalRvalueV2 ctx.body.locals l0 m0 stTy (.aggregateStruct stTy []) =
      .ok (.tuple [], l0, m0) :=
    evalRvalueV2_aggregateStruct_empty ctx.body.locals l0 m0 l
  have hW : writePlaceDestV2 l0 m0 (.local 0) stTy (.tuple []) = .ok (l1, m0) := by
    apply writePlaceDestV2_immediate_ok rfl
    · rw [hl0]; rfl
    · rw [hl0]; rfl
  have hHaz : checkAssignCopyHazardV2 ctx.body.locals l0 m0 (.local 0) stTy
      (.aggregateStruct stTy []) = .ok () := by
    rw [hl0]
    rfl
  have hStep1 := evalStepV2_assign_local (i := 0) (cm := q.callerMem) h_body hBB rfl hLoc0 hRv hW hHaz
  have hRetTy : Trusted.MirSemantics.getElem? ctx.body.locals 0 = some stTy := by
    rw [hLocs]; rfl
  have hStep2 := evalStepV2_return_ok (i := 1) (l := l1) (cm := q.callerMem) (m := m0)
    h_body hBB rfl rfl rfl rfl hRetTy rfl rfl rfl rfl rfl
  rw [extractReturnMemoryV2_entryMemory q.callerMem l1,
    extractCallerMemory_entry q.callerMem hCM] at hStep2
  exact execProgV2_of_runsV2 hInit (runsV2_step hStep1 (runsV2_done hStep2 rfl))

private theorem prove_must_use_use (ctx : BodyCtx) (h_body : ctx.HasBody)
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    (ty : MirTy)
    (hSup : isSupportedV2LocalTy ty = true)
    (hNoRaw : tyListHasRawPtrV2 [ty] = false)
    (hUninit : liveUninitSlot ty = .immediate none)
    (hHaz : ∀ (cm : CallerMemory) (v : Val),
      checkAssignCopyHazardV2 [ty, ty] [.immediate none, .immediate (some v)]
        (entryMemoryWithCaller cm) (.local 0) ty (.use (.move ⟨1, []⟩)) = .ok ())
    (hNoRef : ∀ (cm : CallerMemory) (v : Val),
      checkValV2 v ty = true →
      refAllocIds ty v = [] ∧
      refsValidInMem (entryMemoryWithCaller cm) ty v = true ∧
      refAccessSpans ty v = [])
    (hLocs : ctx.body.locals = [ty, ty])
    (hAc : ctx.body.argumentCount = 1)
    (hBBs : ctx.body.basicBlocks =
      [⟨[.assign ⟨0, []⟩ (.use (.move ⟨1, []⟩))], .return_, false⟩])
    (hInitL : ∀ arg : Val,
      initLocalsLoop ctx.body [arg] 0 ctx.body.locals =
        [.immediate none, .immediate (some arg)])
    (q : Query) (hValid : ValidEntryArgsV2 ctx.body q) :
    ∃ arg : Val,
      q.args = [arg] ∧
      ∃ fuel, execProgV2 ctx.entryProg fuel q
        (fun o => o = .returned ⟨arg, q.callerMem⟩) := by
  let ⟨hCM, hArgs, _, _⟩ := hValid
  have hArgs' : checkArgsMatchV2 q.args [ty] = true := by
    change checkArgsMatchV2 q.args ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = true at hArgs
    rw [hLocs, hAc] at hArgs
    exact hArgs
  let ⟨arg, hArgEq, hVal⟩ := checkArgsMatchV2_singleton_inv hArgs'
  let bb0 : BasicBlock := ⟨[.assign ⟨0, []⟩ (.use (.move ⟨1, []⟩))], .return_, false⟩
  let l0 : List LocalSlot := initLocalsLoop ctx.body q.args 0 ctx.body.locals
  have hl0 : l0 = [.immediate none, .immediate (some arg)] := by
    dsimp only [l0]
    rw [hArgEq]
    exact hInitL arg
  let lMid : List LocalSlot := [.immediate none, .immediate none]
  let l1 : List LocalSlot := [.immediate (some arg), .immediate none]
  let m0 := entryMemoryWithCaller q.callerMem
  have hNoRawCtx : tyListHasRawPtrV2
      ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = false := by
    rw [hLocs, hAc]; exact hNoRaw
  have hInit := ctx.initStateV2_ok_frameV2 h_body hAdm hValid hNoRawCtx
  change initStateV2 ctx.entryProg q =
    .ok (stateV2 (frameV2 ctx.defId 0 0 l0) q.callerMem m0) at hInit
  have hBB : Trusted.MirSemantics.getElem? ctx.body.basicBlocks 0 = some bb0 := by
    rw [hBBs]; rfl
  have hLoc0 : placeStaticTyV2 ctx.body.locals ⟨0, []⟩ = some ty := by
    unfold placeStaticTyV2; rw [hLocs]; rfl
  have hLoc1 : Trusted.MirSemantics.getElem? ctx.body.locals 1 = some ty := by
    rw [hLocs]; rfl
  have hSlot1 : Trusted.MirSemantics.getElem? l0 1 = some (.immediate (some arg)) := by
    rw [hl0]; rfl
  have hSet1 : Trusted.MirSemantics.setElem? l0 1 (liveUninitSlot ty) = some lMid := by
    rw [hl0, hUninit]; rfl
  have hRv := evalRvalueV2_use_move_ok m0 hLoc1 hSlot1 hSup hSet1
  have hW : writePlaceDestV2 lMid m0 (.local 0) ty arg = .ok (l1, m0) :=
    writePlaceDestV2_immediate_ok hVal rfl rfl
  have hHazStep : checkAssignCopyHazardV2 ctx.body.locals l0 m0 (.local 0) ty
      (.use (.move ⟨1, []⟩)) = .ok () := by
    rw [hLocs, hl0]; exact hHaz q.callerMem arg
  have hStep1 := evalStepV2_assign_local (i := 0) (cm := q.callerMem) h_body hBB rfl hLoc0 hRv hW hHazStep
  have hRetTy : Trusted.MirSemantics.getElem? ctx.body.locals 0 = some ty := by
    rw [hLocs]; rfl
  have hNR := hNoRef q.callerMem arg hVal
  have hStayRet : refsStayInCallerMem q.callerMem ty arg = true := by
    unfold refsStayInCallerMem; rw [hNR.1]; rfl
  have hDisjRet : spansPairwiseDisjoint (refAccessSpans ty arg) = true := by
    rw [hNR.2.2]; rfl
  have hNoRawRet : tyHasRawPtrV2 ty = false := by
    unfold tyListHasRawPtrV2 at hNoRaw
    exact bool_or_left hNoRaw
  have hStep2 := evalStepV2_return_ok (i := 1) (l := l1) (cm := q.callerMem) (m := m0)
    h_body hBB rfl rfl rfl rfl hRetTy rfl hStayRet hNR.2.1 hDisjRet hNoRawRet
  rw [extractReturnMemoryV2_entryMemory q.callerMem l1,
    extractCallerMemory_entry q.callerMem hCM] at hStep2
  exact ⟨arg, hArgEq,
    execProgV2_of_runsV2 hInit (runsV2_step hStep1 (runsV2_done hStep2 rfl))⟩

private theorem prove_must_use_retag_ref (ctx : BodyCtx) (h_body : ctx.HasBody)
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    (reqMut : Mutability) (pt : MirTy)
    (hSup : isSupportedV2LocalTy (.ref reqMut pt) = true)
    (hNotMem : isMemoryCopyReprTyV2 (.ref reqMut pt) = false := by
      cases isUnsizedTy pt <;> rfl)
    (hNoRawRet : tyHasRawPtrV2 (.ref reqMut pt) = false := by rfl)
    (hLocs : ctx.body.locals = [.ref reqMut pt, .ref reqMut pt])
    (hAc : ctx.body.argumentCount = 1)
    (hBBs : ctx.body.basicBlocks =
      [⟨[.assign ⟨0, []⟩ (.useRetag (.move ⟨1, []⟩))], .return_, false⟩])
    (hInitL : ∀ arg : Val,
      initLocalsLoop ctx.body [arg] 0 ctx.body.locals =
        [.immediate none, .immediate (some arg)])
    (q : Query) (hValid : ValidEntryArgsV2 ctx.body q) :
    ∃ arg : Val,
      q.args = [arg] ∧
      ∃ fuel, execProgV2 ctx.entryProg fuel q
        (fun o => o = .returned ⟨arg, q.callerMem⟩) := by
  let ty : MirTy := .ref reqMut pt
  let ⟨hCM, hArgs, hRefs, hDisj⟩ := hValid
  have hArgs' : checkArgsMatchV2 q.args [ty] = true := by
    change checkArgsMatchV2 q.args ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = true at hArgs
    rw [hLocs, hAc] at hArgs
    exact hArgs
  let ⟨arg, hArgEq, hVal⟩ := checkArgsMatchV2_singleton_inv hArgs'
  let m0 := entryMemoryWithCaller q.callerMem
  have hRefs' : refsValidInMemList m0 [ty] [arg] = true := by
    change refsValidInMemList (entryMemoryWithCaller q.callerMem)
      ((ctx.body.locals.drop 1).take ctx.body.argumentCount) q.args = true at hRefs
    rw [hLocs, hAc, hArgEq] at hRefs
    exact hRefs
  have hRefBool : refsValidInMem m0 ty arg = true := by
    unfold refsValidInMemList at hRefs'
    exact bool_and_left hRefs'
  have hRefOk : refValidInMem m0 reqMut pt arg = .ok () :=
    refsValidInMem_of_ref hRefBool
  have hDisj' : spansPairwiseDisjoint (refAccessSpansList [ty] [arg]) = true := by
    change spansPairwiseDisjoint (refAccessSpansList
      ((ctx.body.locals.drop 1).take ctx.body.argumentCount) q.args) = true at hDisj
    rw [hLocs, hAc, hArgEq] at hDisj
    exact hDisj
  have hDisjRet : spansPairwiseDisjoint (refAccessSpans ty arg) = true := by
    unfold refAccessSpansList at hDisj'
    have hNil : refAccessSpansList [] [] = [] := rfl
    rw [hNil, List.append_nil] at hDisj'
    exact hDisj'
  have hStay : refsStayInCallerMem q.callerMem ty arg = true :=
    refsStayInCallerMem_of_refValid hRefOk
  let bb0 : BasicBlock :=
    ⟨[.assign ⟨0, []⟩ (.useRetag (.move ⟨1, []⟩))], .return_, false⟩
  let l0 : List LocalSlot := initLocalsLoop ctx.body q.args 0 ctx.body.locals
  have hl0 : l0 = [.immediate none, .immediate (some arg)] := by
    dsimp only [l0]
    rw [hArgEq]
    exact hInitL arg
  let lMid : List LocalSlot := [.immediate none, .immediate none]
  let l1 : List LocalSlot := [.immediate (some arg), .immediate none]
  have hNoRawCtx : tyListHasRawPtrV2
      ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = false := by
    rw [hLocs, hAc]
    change (tyHasRawPtrV2 (.ref reqMut pt) || false) = false
    rw [hNoRawRet]
    rfl
  have hInit := ctx.initStateV2_ok_frameV2 h_body hAdm hValid hNoRawCtx
  change initStateV2 ctx.entryProg q =
    .ok (stateV2 (frameV2 ctx.defId 0 0 l0) q.callerMem m0) at hInit
  have hBB : Trusted.MirSemantics.getElem? ctx.body.basicBlocks 0 = some bb0 := by
    rw [hBBs]; rfl
  have hLoc0 : placeStaticTyV2 ctx.body.locals ⟨0, []⟩ = some ty := by
    unfold placeStaticTyV2; rw [hLocs]; rfl
  have hLoc1 : Trusted.MirSemantics.getElem? ctx.body.locals 1 = some ty := by
    rw [hLocs]; rfl
  have hSlot1 : Trusted.MirSemantics.getElem? l0 1 = some (.immediate (some arg)) := by
    rw [hl0]; rfl
  have hSet1 : Trusted.MirSemantics.setElem? l0 1 (liveUninitSlot ty) = some lMid := by
    rw [hl0]; rfl
  have hRv := evalRvalueV2_useRetag_move_ok m0 hLoc1 hSlot1 hSup hSet1 hRefBool
  have hW : writePlaceDestV2 lMid m0 (.local 0) ty arg = .ok (l1, m0) :=
    writePlaceDestV2_immediate_ok hVal rfl rfl
  have hHaz : checkAssignCopyHazardV2 ctx.body.locals l0 m0 (.local 0) ty
      (.useRetag (.move ⟨1, []⟩)) = .ok () := by
    unfold checkAssignCopyHazardV2
    rw [hNotMem]
    rfl
  have hStep1 := evalStepV2_assign_local (i := 0) (cm := q.callerMem) h_body hBB rfl hLoc0 hRv hW hHaz
  have hRetTy : Trusted.MirSemantics.getElem? ctx.body.locals 0 = some ty := by
    rw [hLocs]; rfl
  have hStep2 := evalStepV2_return_ok (i := 1) (l := l1) (cm := q.callerMem) (m := m0)
    h_body hBB rfl rfl rfl rfl hRetTy rfl hStay hRefBool hDisjRet hNoRawRet
  rw [extractReturnMemoryV2_entryMemory q.callerMem l1,
    extractCallerMemory_entry q.callerMem hCM] at hStep2
  exact ⟨arg, hArgEq,
    execProgV2_of_runsV2 hInit (runsV2_step hStep1 (runsV2_done hStep2 rfl))⟩

private theorem prove_swap (ctx : BodyCtx) (h_body : ctx.HasBody)
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    (t0 t1 : MirTy)
    (hSup0 : isSupportedV2LocalTy t0 = true)
    (hSup1 : isSupportedV2LocalTy t1 = true)
    (hBeq0 : MirTy.beq t0 t0 = true := by rfl)
    (hBeq1 : MirTy.beq t1 t1 = true := by rfl)
    (hNoRaw : tyListHasRawPtrV2 [.tuple [t0, t1]] = false)
    (hRetNoRaw : tyHasRawPtrV2 (.tuple [t1, t0]) = false := by rfl)
    (hUninit0 : liveUninitSlot t0 = .immediate none := by rfl)
    (hUninit1 : liveUninitSlot t1 = .immediate none := by rfl)
    (hHaz1 : ∀ (a b : Val) (cm : CallerMemory),
      checkAssignCopyHazardV2 [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0]
        [.immediate none, .immediate (some (.tuple [a, b])), .immediate none, .dead, .dead, .dead]
        (entryMemoryWithCaller cm) (.local 2) t0 (.use (.move ⟨1, [.field 0 t0]⟩)) = .ok ())
    (hHaz3 : ∀ (a b : Val) (cm : CallerMemory),
      checkAssignCopyHazardV2 [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0]
        [.immediate none, .partialTuple [none, some b], .immediate (some a), .immediate none, .dead, .dead]
        (entryMemoryWithCaller cm) (.local 3) t1 (.use (.move ⟨1, [.field 1 t1]⟩)) = .ok ())
    (hHaz5 : ∀ (a b : Val) (cm : CallerMemory),
      checkAssignCopyHazardV2 [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0]
        [.immediate none, .immediate none, .immediate (some a), .immediate (some b), .immediate none, .dead]
        (entryMemoryWithCaller cm) (.local 4) t1 (.use (.move ⟨3, []⟩)) = .ok ())
    (hHaz7 : ∀ (a b : Val) (cm : CallerMemory),
      checkAssignCopyHazardV2 [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0]
        [.immediate none, .immediate none, .immediate (some a), .immediate none, .immediate (some b), .immediate none]
        (entryMemoryWithCaller cm) (.local 5) t0 (.use (.move ⟨2, []⟩)) = .ok ())
    (hHaz8 : ∀ (a b : Val) (cm : CallerMemory),
      checkAssignCopyHazardV2 [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0]
        [.immediate none, .immediate none, .immediate none, .immediate none, .immediate (some b), .immediate (some a)]
        (entryMemoryWithCaller cm) (.local 0) (.tuple [t1, t0])
        (.aggregateTuple [.move ⟨4, []⟩, .move ⟨5, []⟩]) = .ok ())
    (hNoRef0 : ∀ (cm : CallerMemory) (v : Val),
      checkValV2 v t0 = true →
      refAllocIds t0 v = [] ∧ refsValidInMem (entryMemoryWithCaller cm) t0 v = true ∧
      refAccessSpans t0 v = [])
    (hNoRef1 : ∀ (cm : CallerMemory) (v : Val),
      checkValV2 v t1 = true →
      refAllocIds t1 v = [] ∧ refsValidInMem (entryMemoryWithCaller cm) t1 v = true ∧
      refAccessSpans t1 v = [])
    (hLocs : ctx.body.locals = [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0])
    (hAc : ctx.body.argumentCount = 1)
    (hBBs : ctx.body.basicBlocks =
      [⟨[ .storageLive 2
        , .assign ⟨2, []⟩ (.use (.move ⟨1, [.field 0 t0]⟩))
        , .storageLive 3
        , .assign ⟨3, []⟩ (.use (.move ⟨1, [.field 1 t1]⟩))
        , .storageLive 4
        , .assign ⟨4, []⟩ (.use (.move ⟨3, []⟩))
        , .storageLive 5
        , .assign ⟨5, []⟩ (.use (.move ⟨2, []⟩))
        , .assign ⟨0, []⟩ (.aggregateTuple [.move ⟨4, []⟩, .move ⟨5, []⟩])
        , .storageDead 5
        , .storageDead 4
        , .storageDead 3
        , .storageDead 2
        ], .return_, false⟩])
    (hInitL : ∀ a b : Val,
      initLocalsLoop ctx.body [.tuple [a, b]] 0 ctx.body.locals =
        [.immediate none, .immediate (some (.tuple [a, b])), .dead, .dead, .dead, .dead])
    (q : Query) (hValid : ValidEntryArgsV2 ctx.body q) :
    ∃ a b : Val,
      q.args = [.tuple [a, b]] ∧
      ∃ fuel, execProgV2 ctx.entryProg fuel q
        (fun o => o = .returned ⟨.tuple [b, a], q.callerMem⟩) := by
  let ⟨hCM, hArgs, _, _⟩ := hValid
  have hArgs' : checkArgsMatchV2 q.args [.tuple [t0, t1]] = true := by
    change checkArgsMatchV2 q.args ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = true at hArgs
    rw [hLocs, hAc] at hArgs
    exact hArgs
  let ⟨arg, hArgEq, hArgVal⟩ := checkArgsMatchV2_singleton_inv hArgs'
  let ⟨a, b, hPairEq, hVa, hVb⟩ := checkValV2_tuple_pair_inv hArgVal
  have hQArgs : q.args = [.tuple [a, b]] := by rw [hArgEq, hPairEq]
  let bb0 : BasicBlock :=
    ⟨[ .storageLive 2
     , .assign ⟨2, []⟩ (.use (.move ⟨1, [.field 0 t0]⟩))
     , .storageLive 3
     , .assign ⟨3, []⟩ (.use (.move ⟨1, [.field 1 t1]⟩))
     , .storageLive 4
     , .assign ⟨4, []⟩ (.use (.move ⟨3, []⟩))
     , .storageLive 5
     , .assign ⟨5, []⟩ (.use (.move ⟨2, []⟩))
     , .assign ⟨0, []⟩ (.aggregateTuple [.move ⟨4, []⟩, .move ⟨5, []⟩])
     , .storageDead 5
     , .storageDead 4
     , .storageDead 3
     , .storageDead 2
     ], .return_, false⟩
  let l0 : List LocalSlot := initLocalsLoop ctx.body q.args 0 ctx.body.locals
  have hl0 : l0 = [.immediate none, .immediate (some (.tuple [a, b])), .dead, .dead, .dead, .dead] := by
    dsimp only [l0]
    rw [hQArgs]
    exact hInitL a b
  let l1  : List LocalSlot := [.immediate none, .immediate (some (.tuple [a, b])), .immediate none, .dead, .dead, .dead]
  let l1' : List LocalSlot := [.immediate none, .partialTuple [none, some b], .immediate none, .dead, .dead, .dead]
  let l2  : List LocalSlot := [.immediate none, .partialTuple [none, some b], .immediate (some a), .dead, .dead, .dead]
  let l3  : List LocalSlot := [.immediate none, .partialTuple [none, some b], .immediate (some a), .immediate none, .dead, .dead]
  let l3' : List LocalSlot := [.immediate none, .immediate none, .immediate (some a), .immediate none, .dead, .dead]
  let l4  : List LocalSlot := [.immediate none, .immediate none, .immediate (some a), .immediate (some b), .dead, .dead]
  let l5  : List LocalSlot := [.immediate none, .immediate none, .immediate (some a), .immediate (some b), .immediate none, .dead]
  let l5' : List LocalSlot := [.immediate none, .immediate none, .immediate (some a), .immediate none, .immediate none, .dead]
  let l6  : List LocalSlot := [.immediate none, .immediate none, .immediate (some a), .immediate none, .immediate (some b), .dead]
  let l7  : List LocalSlot := [.immediate none, .immediate none, .immediate (some a), .immediate none, .immediate (some b), .immediate none]
  let l7' : List LocalSlot := [.immediate none, .immediate none, .immediate none, .immediate none, .immediate (some b), .immediate none]
  let l8  : List LocalSlot := [.immediate none, .immediate none, .immediate none, .immediate none, .immediate (some b), .immediate (some a)]
  let l8' : List LocalSlot := [.immediate none, .immediate none, .immediate none, .immediate none, .immediate none, .immediate none]
  let l9  : List LocalSlot := [.immediate (some (.tuple [b, a])), .immediate none, .immediate none, .immediate none, .immediate none, .immediate none]
  let l10 : List LocalSlot := [.immediate (some (.tuple [b, a])), .immediate none, .immediate none, .immediate none, .immediate none, .dead]
  let l11 : List LocalSlot := [.immediate (some (.tuple [b, a])), .immediate none, .immediate none, .immediate none, .dead, .dead]
  let l12 : List LocalSlot := [.immediate (some (.tuple [b, a])), .immediate none, .immediate none, .dead, .dead, .dead]
  let l13 : List LocalSlot := [.immediate (some (.tuple [b, a])), .immediate none, .dead, .dead, .dead, .dead]
  let m0 := entryMemoryWithCaller q.callerMem
  have hNoRawCtx : tyListHasRawPtrV2
      ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = false := by
    rw [hLocs, hAc]; exact hNoRaw
  have hInit := ctx.initStateV2_ok_frameV2 h_body hAdm hValid hNoRawCtx
  change initStateV2 ctx.entryProg q =
    .ok (stateV2 (frameV2 ctx.defId 0 0 l0) q.callerMem m0) at hInit
  have hBB : Trusted.MirSemantics.getElem? ctx.body.basicBlocks 0 = some bb0 := by
    rw [hBBs]; rfl
  -- Step 0: storageLive 2
  have hS0 := evalStepV2_storageLive (i := 0) (l := l0) (cm := q.callerMem) (m := m0) (m1 := m0)
    h_body hBB rfl (by rw [hLocs]; rfl) (by rw [hl0]; rfl)
    (by rw [hl0, hUninit0]; rfl) rfl
  -- Step 1: _2 = move _1.0
  have hRead1 : readPlaceV2 ctx.body.locals l1 m0 true ⟨1, [.field 0 t0]⟩ =
      .ok (t0, some a, l1', m0) := by
    unfold readPlaceV2
    rw [show Trusted.MirSemantics.getElem? ctx.body.locals 1 = some (.tuple [t0, t1]) by rw [hLocs]; rfl]
    dsimp only [l1, Trusted.MirSemantics.getElem?, tupleSlotFields?, List.map]
    rw [hBeq0, hUninit0]
    rfl
  have hRv1 : evalRvalueV2 ctx.body.locals l1 m0 t0 (.use (.move ⟨1, [.field 0 t0]⟩)) =
      .ok (a, l1', m0) := by
    unfold evalRvalueV2 evalOperandToSlotV2
    dsimp only; rw [hRead1]; dsimp only; rw [hBeq0]; rfl
  have hW1 : writePlaceDestV2 l1' m0 (.local 2) t0 a = .ok (l2, m0) :=
    writePlaceDestV2_immediate_ok hVa rfl rfl
  have hS1 := evalStepV2_assign_local (i := 1) (cm := q.callerMem) h_body hBB rfl
    (by unfold placeStaticTyV2; rw [hLocs]; rfl) hRv1 hW1
    (by rw [hLocs]; exact hHaz1 a b q.callerMem)
  -- Step 2: storageLive 3
  have hS2 := evalStepV2_storageLive (i := 2) (l := l2) (cm := q.callerMem) (m := m0) (m1 := m0)
    h_body hBB rfl (by rw [hLocs]; rfl) rfl
    (by change setElem? l2 3 (liveUninitSlot t1) = some l3; rw [hUninit1]; rfl) rfl
  -- Step 3: _3 = move _1.1
  have hRead3 : readPlaceV2 ctx.body.locals l3 m0 true ⟨1, [.field 1 t1]⟩ =
      .ok (t1, some b, l3', m0) := by
    unfold readPlaceV2
    rw [show Trusted.MirSemantics.getElem? ctx.body.locals 1 = some (.tuple [t0, t1]) by rw [hLocs]; rfl]
    dsimp only [l3, Trusted.MirSemantics.getElem?, tupleSlotFields?, List.map]
    rw [hBeq1, hUninit1]
    rfl
  have hRv3 : evalRvalueV2 ctx.body.locals l3 m0 t1 (.use (.move ⟨1, [.field 1 t1]⟩)) =
      .ok (b, l3', m0) := by
    unfold evalRvalueV2 evalOperandToSlotV2
    dsimp only; rw [hRead3]; dsimp only; rw [hBeq1]; rfl
  have hW3 : writePlaceDestV2 l3' m0 (.local 3) t1 b = .ok (l4, m0) :=
    writePlaceDestV2_immediate_ok hVb rfl rfl
  have hS3 := evalStepV2_assign_local (i := 3) (cm := q.callerMem) h_body hBB rfl
    (by unfold placeStaticTyV2; rw [hLocs]; rfl) hRv3 hW3
    (by rw [hLocs]; exact hHaz3 a b q.callerMem)
  -- Step 4: storageLive 4
  have hS4 := evalStepV2_storageLive (i := 4) (l := l4) (cm := q.callerMem) (m := m0) (m1 := m0)
    h_body hBB rfl (by rw [hLocs]; rfl) rfl
    (by change setElem? l4 4 (liveUninitSlot t1) = some l5; rw [hUninit1]; rfl) rfl
  -- Step 5: _4 = move _3
  have hRv5 : evalRvalueV2 ctx.body.locals l5 m0 t1 (.use (.move ⟨3, []⟩)) =
      .ok (b, l5', m0) := by
    apply evalRvalueV2_use_move_ok m0 (by rw [hLocs]; rfl) rfl hSup1
    change setElem? l5 3 (liveUninitSlot t1) = some l5'; rw [hUninit1]; rfl
  have hW5 : writePlaceDestV2 l5' m0 (.local 4) t1 b = .ok (l6, m0) :=
    writePlaceDestV2_immediate_ok hVb rfl rfl
  have hS5 := evalStepV2_assign_local (i := 5) (cm := q.callerMem) h_body hBB rfl
    (by unfold placeStaticTyV2; rw [hLocs]; rfl) hRv5 hW5
    (by rw [hLocs]; exact hHaz5 a b q.callerMem)
  -- Step 6: storageLive 5
  have hS6 := evalStepV2_storageLive (i := 6) (l := l6) (cm := q.callerMem) (m := m0) (m1 := m0)
    h_body hBB rfl (by rw [hLocs]; rfl) rfl
    (by change setElem? l6 5 (liveUninitSlot t0) = some l7; rw [hUninit0]; rfl) rfl
  -- Step 7: _5 = move _2
  have hRv7 : evalRvalueV2 ctx.body.locals l7 m0 t0 (.use (.move ⟨2, []⟩)) =
      .ok (a, l7', m0) := by
    apply evalRvalueV2_use_move_ok m0 (by rw [hLocs]; rfl) rfl hSup0
    change setElem? l7 2 (liveUninitSlot t0) = some l7'; rw [hUninit0]; rfl
  have hW7 : writePlaceDestV2 l7' m0 (.local 5) t0 a = .ok (l8, m0) :=
    writePlaceDestV2_immediate_ok hVa rfl rfl
  have hS7 := evalStepV2_assign_local (i := 7) (cm := q.callerMem) h_body hBB rfl
    (by unfold placeStaticTyV2; rw [hLocs]; rfl) hRv7 hW7
    (by rw [hLocs]; exact hHaz7 a b q.callerMem)
  -- Step 8: _0 = (.move 4, .move 5)
  have hRead4 : readPlaceV2 ctx.body.locals l8 m0 true ⟨4, []⟩ =
      .ok (t1, some b,
        [.immediate none, .immediate none, .immediate none, .immediate none, .immediate none, .immediate (some a)], m0) := by
    apply readPlaceV2_move_local (by rw [hLocs]; rfl) rfl hSup1
    rw [hUninit1]; rfl
  have hRead5 : readPlaceV2 ctx.body.locals
      [.immediate none, .immediate none, .immediate none, .immediate none, .immediate none, .immediate (some a)]
      m0 true ⟨5, []⟩ = .ok (t0, some a, l8', m0) := by
    apply readPlaceV2_move_local (by rw [hLocs]; rfl) rfl hSup0
    rw [hUninit0]; rfl
  have hRv8 : evalRvalueV2 ctx.body.locals l8 m0 (.tuple [t1, t0])
      (.aggregateTuple [.move ⟨4, []⟩, .move ⟨5, []⟩]) =
      .ok (.tuple [b, a], l8', m0) :=
    evalRvalueV2_aggregateTuple_two ctx.body.locals l8 _ l8' m0
      t1 t0 (.move ⟨4, []⟩) (.move ⟨5, []⟩) b a hRead4 hRead5 hVb hVa
  have hCheckPair : checkValV2 (.tuple [b, a]) (.tuple [t1, t0]) = true := by
    unfold checkValV2 checkValV2List
    rw [hVb]
    unfold checkValV2List
    rw [hVa]
    rfl
  have hW8 : writePlaceDestV2 l8' m0 (.local 0) (.tuple [t1, t0]) (.tuple [b, a]) = .ok (l9, m0) :=
    writePlaceDestV2_immediate_ok hCheckPair rfl rfl
  have hS8 := evalStepV2_assign_local (i := 8) (cm := q.callerMem) h_body hBB rfl
    (by unfold placeStaticTyV2; rw [hLocs]; rfl) hRv8 hW8
    (by rw [hLocs]; exact hHaz8 a b q.callerMem)
  -- Steps 9..12: storageDead 5, 4, 3, 2
  have hS9  := evalStepV2_storageDead (i := 9)  (l := l9)  (cm := q.callerMem) (m := m0) (m1 := m0) h_body hBB rfl rfl rfl rfl rfl
  have hS10 := evalStepV2_storageDead (i := 10) (l := l10) (cm := q.callerMem) (m := m0) (m1 := m0) h_body hBB rfl rfl rfl rfl rfl
  have hS11 := evalStepV2_storageDead (i := 11) (l := l11) (cm := q.callerMem) (m := m0) (m1 := m0) h_body hBB rfl rfl rfl rfl rfl
  have hS12 := evalStepV2_storageDead (i := 12) (l := l12) (cm := q.callerMem) (m := m0) (m1 := m0) h_body hBB rfl rfl rfl rfl rfl
  -- Step 13: return
  have hNR := noRef_tuple_pair hNoRef1 hNoRef0 q.callerMem (.tuple [b, a]) hCheckPair
  have hStayRet : refsStayInCallerMem q.callerMem (.tuple [t1, t0]) (.tuple [b, a]) = true := by
    unfold refsStayInCallerMem; rw [hNR.1]; rfl
  have hDisjRet : spansPairwiseDisjoint (refAccessSpans (.tuple [t1, t0]) (.tuple [b, a])) = true := by
    rw [hNR.2.2]; rfl
  have hS13 := evalStepV2_return_ok (i := 13) (l := l13) (cm := q.callerMem) (m := m0)
    h_body hBB rfl rfl rfl rfl (by rw [hLocs]; rfl) rfl hStayRet hNR.2.1 hDisjRet hRetNoRaw
  rw [extractReturnMemoryV2_entryMemory q.callerMem l13,
    extractCallerMemory_entry q.callerMem hCM] at hS13
  exact ⟨a, b, hQArgs,
    execProgV2_of_runsV2 hInit
      (runsV2_step hS0 (runsV2_step hS1 (runsV2_step hS2 (runsV2_step hS3
        (runsV2_step hS4 (runsV2_step hS5 (runsV2_step hS6 (runsV2_step hS7
          (runsV2_step hS8 (runsV2_step hS9 (runsV2_step hS10 (runsV2_step hS11
            (runsV2_step hS12 (runsV2_done hS13 rfl))))))))))))))⟩

private theorem bodyVerified_const_unit (defId : DefId) (body : Body)
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (ident : String) (hIdent : body.identity = ident)
    {paramTy : MirTy}
    (hLocs : body.locals = [.unit, paramTy])
    (hAc : body.argumentCount = 1)
    (hBBs : body.basicBlocks =
      [⟨[.assign ⟨0, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))], .return_, false⟩])
    (hInitL : ∀ arg : Val,
      initLocalsLoop body [arg] 0 body.locals =
        [.immediate (some .unit), .immediate (some arg)]) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
      Spec.unitBodyPost Captured.program defId ident := by
  have hExec : ∀ q : Query, ValidEntryArgsV2 body q →
      WellFormedV2 (entryProgForBody Captured.program defId) q ∧
      Spec.returnsExactly Captured.program defId q .unit := by
    intro q hValid
    let ⟨_, hE⟩ := prove_const_unit ⟨Captured.program, defId, body⟩ hBody hAdm
      hLocs hAc hBBs hInitL q hValid
    exact exec_to_wellFormed_and_returnsExactly hE
  refine ⟨⟨hBody, hAdm, fun q hValid _ => (hExec q hValid).1⟩,
    body, hBody, hIdent, ?_, fun q hValid => (hExec q hValid).2⟩
  rw [hLocs]; rfl

private theorem bodyVerified_const_true (defId : DefId) (body : Body)
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (ident : String) (hIdent : body.identity = ident)
    {t1 t2 : MirTy}
    (hLocs : body.locals = [.bool, t1, t2])
    (hAc : body.argumentCount = 2)
    (hBBs : body.basicBlocks =
      [⟨[.assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 1)⟩))], .return_, false⟩])
    (hNoRaw : tyListHasRawPtrV2 [t1, t2] = false)
    (hInitL : ∀ a0 a1 : Val,
      initLocalsLoop body [a0, a1] 0 body.locals =
        [.immediate none, .immediate (some a0), .immediate (some a1)]) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
      Spec.constBoolEqBodyPost Captured.program defId ident true := by
  have hExec : ∀ q : Query, ValidEntryArgsV2 body q →
      WellFormedV2 (entryProgForBody Captured.program defId) q ∧
      Spec.returnsExactly Captured.program defId q (.bool true) := by
    intro q hValid
    let ⟨_, hE⟩ := prove_const_true ⟨Captured.program, defId, body⟩ hBody hAdm
      hLocs hAc hBBs hNoRaw hInitL q hValid
    exact exec_to_wellFormed_and_returnsExactly hE
  refine ⟨⟨hBody, hAdm, fun q hValid _ => (hExec q hValid).1⟩,
    body, hBody, hIdent, hAc, ?_, fun q hValid => (hExec q hValid).2⟩
  rw [hLocs]; rfl

private theorem bodyVerified_default_zst (defId : DefId) (body : Body)
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (ident : String) (hIdent : body.identity = ident)
    (l : StructLayout)
    (hLocs : body.locals = [.struct_ l []])
    (hAc : body.argumentCount = 0)
    (hBBs : body.basicBlocks =
      [⟨[.assign ⟨0, []⟩ (.aggregateStruct (.struct_ l []) [])], .return_, false⟩])
    (hInitL : initLocalsLoop body [] 0 body.locals = [.immediate none]) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
      Spec.defaultZeroStructBodyPost Captured.program defId ident (.struct_ l []) := by
  have hExec : ∀ q : Query, ValidEntryArgsV2 body q →
      WellFormedV2 (entryProgForBody Captured.program defId) q ∧
      Spec.returnsExactly Captured.program defId q (.tuple []) := by
    intro q hValid
    let ⟨_, hE⟩ := prove_default_zst ⟨Captured.program, defId, body⟩ hBody hAdm
      l hLocs hAc hBBs hInitL q hValid
    exact exec_to_wellFormed_and_returnsExactly hE
  refine ⟨⟨hBody, hAdm, fun q hValid _ => (hExec q hValid).1⟩,
    body, hBody, hIdent, hAc, ?_, fun q hValid => (hExec q hValid).2⟩
  rw [hLocs]; rfl

private theorem bodyVerified_must_use_use (defId : DefId) (body : Body)
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (ident : String) (hIdent : body.identity = ident)
    (ty : MirTy)
    (hSup : isSupportedV2LocalTy ty = true)
    (hNoRaw : tyListHasRawPtrV2 [ty] = false)
    (hUninit : liveUninitSlot ty = .immediate none)
    (hHaz : ∀ (cm : CallerMemory) (v : Val),
      checkAssignCopyHazardV2 [ty, ty] [.immediate none, .immediate (some v)]
        (entryMemoryWithCaller cm) (.local 0) ty (.use (.move ⟨1, []⟩)) = .ok ())
    (hNoRef : ∀ (cm : CallerMemory) (v : Val),
      checkValV2 v ty = true →
      refAllocIds ty v = [] ∧
      refsValidInMem (entryMemoryWithCaller cm) ty v = true ∧
      refAccessSpans ty v = [])
    (hLocs : body.locals = [ty, ty])
    (hAc : body.argumentCount = 1)
    (hBBs : body.basicBlocks =
      [⟨[.assign ⟨0, []⟩ (.use (.move ⟨1, []⟩))], .return_, false⟩])
    (hInitL : ∀ arg : Val,
      initLocalsLoop body [arg] 0 body.locals =
        [.immediate none, .immediate (some arg)]) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
      Spec.identityBodyPost Captured.program defId ident := by
  refine ⟨⟨hBody, hAdm, fun q hValid _ => ?_⟩, body, hBody, hIdent, hAc, ?_⟩
  · let ⟨_, _, _, hE⟩ := prove_must_use_use ⟨Captured.program, defId, body⟩ hBody hAdm
      ty hSup hNoRaw hUninit hHaz hNoRef hLocs hAc hBBs hInitL q hValid
    exact (exec_to_wellFormed_and_returnsExactly hE).1
  · intro q hValid
    let ⟨arg, hArgs, _, hE⟩ := prove_must_use_use ⟨Captured.program, defId, body⟩ hBody hAdm
      ty hSup hNoRaw hUninit hHaz hNoRef hLocs hAc hBBs hInitL q hValid
    exact ⟨arg, hArgs, (exec_to_wellFormed_and_returnsExactly hE).2⟩

private theorem bodyVerified_must_use_retag_ref (defId : DefId) (body : Body)
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (ident : String) (hIdent : body.identity = ident)
    (reqMut : Mutability) (pt : MirTy)
    (hSup : isSupportedV2LocalTy (.ref reqMut pt) = true)
    (hNotMem : isMemoryCopyReprTyV2 (.ref reqMut pt) = false := by
      cases isUnsizedTy pt <;> rfl)
    (hNoRawRet : tyHasRawPtrV2 (.ref reqMut pt) = false := by rfl)
    (hLocs : body.locals = [.ref reqMut pt, .ref reqMut pt])
    (hAc : body.argumentCount = 1)
    (hBBs : body.basicBlocks =
      [⟨[.assign ⟨0, []⟩ (.useRetag (.move ⟨1, []⟩))], .return_, false⟩])
    (hInitL : ∀ arg : Val,
      initLocalsLoop body [arg] 0 body.locals =
        [.immediate none, .immediate (some arg)]) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
      Spec.identityBodyPost Captured.program defId ident := by
  refine ⟨⟨hBody, hAdm, fun q hValid _ => ?_⟩, body, hBody, hIdent, hAc, ?_⟩
  · let ⟨_, _, _, hE⟩ := prove_must_use_retag_ref ⟨Captured.program, defId, body⟩
      hBody hAdm reqMut pt hSup hNotMem hNoRawRet hLocs hAc hBBs hInitL q hValid
    exact (exec_to_wellFormed_and_returnsExactly hE).1
  · intro q hValid
    let ⟨arg, hArgs, _, hE⟩ := prove_must_use_retag_ref ⟨Captured.program, defId, body⟩
      hBody hAdm reqMut pt hSup hNotMem hNoRawRet hLocs hAc hBBs hInitL q hValid
    exact ⟨arg, hArgs, (exec_to_wellFormed_and_returnsExactly hE).2⟩

private theorem bodyVerified_swap (defId : DefId) (body : Body)
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (ident : String) (hIdent : body.identity = ident)
    (t0 t1 : MirTy)
    (hSup0 : isSupportedV2LocalTy t0 = true)
    (hSup1 : isSupportedV2LocalTy t1 = true)
    (hBeq0 : MirTy.beq t0 t0 = true := by rfl)
    (hBeq1 : MirTy.beq t1 t1 = true := by rfl)
    (hNoRaw : tyListHasRawPtrV2 [.tuple [t0, t1]] = false)
    (hRetNoRaw : tyHasRawPtrV2 (.tuple [t1, t0]) = false := by rfl)
    (hUninit0 : liveUninitSlot t0 = .immediate none := by rfl)
    (hUninit1 : liveUninitSlot t1 = .immediate none := by rfl)
    (hHaz1 : ∀ (a b : Val) (cm : CallerMemory),
      checkAssignCopyHazardV2 [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0]
        [.immediate none, .immediate (some (.tuple [a, b])), .immediate none, .dead, .dead, .dead]
        (entryMemoryWithCaller cm) (.local 2) t0 (.use (.move ⟨1, [.field 0 t0]⟩)) = .ok ())
    (hHaz3 : ∀ (a b : Val) (cm : CallerMemory),
      checkAssignCopyHazardV2 [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0]
        [.immediate none, .partialTuple [none, some b], .immediate (some a), .immediate none, .dead, .dead]
        (entryMemoryWithCaller cm) (.local 3) t1 (.use (.move ⟨1, [.field 1 t1]⟩)) = .ok ())
    (hHaz5 : ∀ (a b : Val) (cm : CallerMemory),
      checkAssignCopyHazardV2 [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0]
        [.immediate none, .immediate none, .immediate (some a), .immediate (some b), .immediate none, .dead]
        (entryMemoryWithCaller cm) (.local 4) t1 (.use (.move ⟨3, []⟩)) = .ok ())
    (hHaz7 : ∀ (a b : Val) (cm : CallerMemory),
      checkAssignCopyHazardV2 [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0]
        [.immediate none, .immediate none, .immediate (some a), .immediate none, .immediate (some b), .immediate none]
        (entryMemoryWithCaller cm) (.local 5) t0 (.use (.move ⟨2, []⟩)) = .ok ())
    (hHaz8 : ∀ (a b : Val) (cm : CallerMemory),
      checkAssignCopyHazardV2 [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0]
        [.immediate none, .immediate none, .immediate none, .immediate none, .immediate (some b), .immediate (some a)]
        (entryMemoryWithCaller cm) (.local 0) (.tuple [t1, t0])
        (.aggregateTuple [.move ⟨4, []⟩, .move ⟨5, []⟩]) = .ok ())
    (hNoRef0 : ∀ (cm : CallerMemory) (v : Val),
      checkValV2 v t0 = true →
      refAllocIds t0 v = [] ∧ refsValidInMem (entryMemoryWithCaller cm) t0 v = true ∧
      refAccessSpans t0 v = [])
    (hNoRef1 : ∀ (cm : CallerMemory) (v : Val),
      checkValV2 v t1 = true →
      refAllocIds t1 v = [] ∧ refsValidInMem (entryMemoryWithCaller cm) t1 v = true ∧
      refAccessSpans t1 v = [])
    (hLocs : body.locals = [.tuple [t1, t0], .tuple [t0, t1], t0, t1, t1, t0])
    (hAc : body.argumentCount = 1)
    (hBBs : body.basicBlocks =
      [⟨[ .storageLive 2
        , .assign ⟨2, []⟩ (.use (.move ⟨1, [.field 0 t0]⟩))
        , .storageLive 3
        , .assign ⟨3, []⟩ (.use (.move ⟨1, [.field 1 t1]⟩))
        , .storageLive 4
        , .assign ⟨4, []⟩ (.use (.move ⟨3, []⟩))
        , .storageLive 5
        , .assign ⟨5, []⟩ (.use (.move ⟨2, []⟩))
        , .assign ⟨0, []⟩ (.aggregateTuple [.move ⟨4, []⟩, .move ⟨5, []⟩])
        , .storageDead 5
        , .storageDead 4
        , .storageDead 3
        , .storageDead 2
        ], .return_, false⟩])
    (hInitL : ∀ a b : Val,
      initLocalsLoop body [.tuple [a, b]] 0 body.locals =
        [.immediate none, .immediate (some (.tuple [a, b])), .dead, .dead, .dead, .dead]) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
      Spec.swapBodyPost Captured.program defId ident := by
  refine ⟨⟨hBody, hAdm, fun q hValid _ => ?_⟩, body, hBody, hIdent, hAc, ?_⟩
  · let ⟨_, _, _, _, hE⟩ := prove_swap ⟨Captured.program, defId, body⟩
      hBody hAdm t0 t1 hSup0 hSup1 hBeq0 hBeq1 hNoRaw hRetNoRaw hUninit0 hUninit1
      hHaz1 hHaz3 hHaz5 hHaz7 hHaz8 hNoRef0 hNoRef1 hLocs hAc hBBs hInitL q hValid
    exact (exec_to_wellFormed_and_returnsExactly hE).1
  · intro q hValid
    let ⟨a, b, hArgs, _, hE⟩ := prove_swap ⟨Captured.program, defId, body⟩
      hBody hAdm t0 t1 hSup0 hSup1 hBeq0 hBeq1 hNoRaw hRetNoRaw hUninit0 hUninit1
      hHaz1 hHaz3 hHaz5 hHaz7 hHaz8 hNoRef0 hNoRef1 hLocs hAc hBBs hInitL q hValid
    exact ⟨a, b, hArgs, (exec_to_wellFormed_and_returnsExactly hE).2⟩

private def orderEnumTy : MirTy := .enum ⟨3703498689, .isize, true, .scalar .i8 false, [0, 1]⟩

theorem verify : Expected.claim := by
  have b0 := bodyVerified_const_unit 0 Captured.body_0 rfl (by decide)
    "rust-path-v1::<error::AllocError as core::cmp::Eq>::assert_fields_are_eq" (by decide)
    rfl rfl rfl (fun _ => rfl)
  have b1 := bodyVerified_const_true 1 Captured.body_1 rfl (by decide)
    "rust-path-v1::<error::AllocError as core::cmp::PartialEq>::eq" (by decide)
    rfl rfl rfl rfl (fun _ _ => rfl)
  have b2 := bodyVerified_default_zst 2 Captured.body_2 rfl (by decide)
    "rust-path-v1::<pointer::cast::IdCast as core::default::Default>::default" (by decide)
    ⟨1017051871, 0, 0, []⟩ rfl rfl rfl rfl
  have b3 := bodyVerified_const_unit 3 Captured.body_3 rfl (by decide)
    (Spec.ptrMetaId "[error::AllocError; 2]") (by decide) rfl rfl rfl (fun _ => rfl)
  have b4 := bodyVerified_const_unit 4 Captured.body_4 rfl (by decide)
    (Spec.ptrMetaId "[error::AllocError; 4]") (by decide) rfl rfl rfl (fun _ => rfl)
  have b5 := bodyVerified_const_unit 5 Captured.body_5 rfl (by decide)
    (Spec.ptrMetaId "[pointer::cast::AsBytesCast; 2]") (by decide) rfl rfl rfl (fun _ => rfl)
  have b6 := bodyVerified_const_unit 6 Captured.body_6 rfl (by decide)
    (Spec.ptrMetaId "[pointer::cast::AsBytesCast; 3]") (by decide) rfl rfl rfl (fun _ => rfl)
  have b7 := bodyVerified_const_unit 7 Captured.body_7 rfl (by decide)
    (Spec.ptrMetaId "[pointer::cast::CastToUnit; 2]") (by decide) rfl rfl rfl (fun _ => rfl)
  have b8 := bodyVerified_const_unit 8 Captured.body_8 rfl (by decide)
    (Spec.ptrMetaId "[pointer::cast::CastToUnit; 4]") (by decide) rfl rfl rfl (fun _ => rfl)
  have b9 := bodyVerified_const_unit 9 Captured.body_9 rfl (by decide)
    (Spec.ptrMetaId "[pointer::cast::IdCast; 3]") (by decide) rfl rfl rfl (fun _ => rfl)
  have b10 := bodyVerified_swap 10 Captured.body_10 rfl (by decide)
    "rust-path-v1::swap::<error::AllocError, pointer::cast::IdCast>" (by decide)
    Spec.allocErrorTy Spec.idCastTy rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (noRef_empty_struct ⟨2280454966, 0, 0, []⟩)
    (noRef_empty_struct ⟨1017051871, 0, 0, []⟩)
    rfl rfl rfl (fun _ _ => rfl)
  have b11 := bodyVerified_swap 11 Captured.body_11 rfl (by decide)
    "rust-path-v1::swap::<error::AllocError, u32>" (by decide)
    Spec.allocErrorTy (.int .i32 false) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (noRef_empty_struct ⟨2280454966, 0, 0, []⟩)
    (noRef_int .i32 false)
    rfl rfl rfl (fun _ _ => rfl)
  have b12 := bodyVerified_swap 12 Captured.body_12 rfl (by decide)
    "rust-path-v1::swap::<pointer::cast::IdCast, byteorder::Order>" (by decide)
    Spec.idCastTy orderEnumTy rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (noRef_empty_struct ⟨1017051871, 0, 0, []⟩)
    (noRef_enum ⟨3703498689, .isize, true, .scalar .i8 false, [0, 1]⟩)
    rfl rfl rfl (fun _ _ => rfl)
  have b13 := bodyVerified_must_use_retag_ref 13 Captured.body_13 rfl (by decide)
    (Spec.mustUseId "&error::AllocError") (by decide) .shared Spec.allocErrorTy rfl (by rfl) rfl rfl rfl rfl (fun _ => rfl)
  have b14 := bodyVerified_must_use_retag_ref 14 Captured.body_14 rfl (by decide)
    (Spec.mustUseId "&mut error::AllocError") (by decide) .mut Spec.allocErrorTy rfl (by rfl) rfl rfl rfl rfl (fun _ => rfl)
  have b15 := bodyVerified_must_use_retag_ref 15 Captured.body_15 rfl (by decide)
    (Spec.mustUseId "&mut pointer::cast::IdCast") (by decide) .mut Spec.idCastTy rfl (by rfl) rfl rfl rfl rfl (fun _ => rfl)
  have b16 := bodyVerified_must_use_retag_ref 16 Captured.body_16 rfl (by decide)
    (Spec.mustUseId "&pointer::cast::IdCast") (by decide) .shared Spec.idCastTy rfl (by rfl) rfl rfl rfl rfl (fun _ => rfl)
  have b17 := bodyVerified_must_use_use 17 Captured.body_17 rfl (by decide)
    (Spec.mustUseId "(error::AllocError, u8)") (by decide)
    (.tuple [Spec.allocErrorTy, .int .i8 false]) rfl rfl rfl
    (fun _ _ => rfl)
    (noRef_tuple_pair (noRef_empty_struct ⟨2280454966, 0, 0, []⟩) (noRef_int .i8 false))
    rfl rfl rfl (fun _ => rfl)
  have b18 := bodyVerified_must_use_use 18 Captured.body_18 rfl (by decide)
    (Spec.mustUseId "(pointer::cast::IdCast, bool)") (by decide)
    (.tuple [Spec.idCastTy, .bool]) rfl rfl rfl
    (fun _ _ => rfl)
    (noRef_tuple_pair (noRef_empty_struct ⟨1017051871, 0, 0, []⟩) noRef_bool)
    rfl rfl rfl (fun _ => rfl)
  have b19 := bodyVerified_must_use_use 19 Captured.body_19 rfl (by decide)
    (Spec.mustUseId "[error::AllocError; 2]") (by decide)
    (.array Spec.allocErrorTy 2) rfl rfl rfl
    (fun _ _ => rfl)
    (noRef_array (noRef_empty_struct ⟨2280454966, 0, 0, []⟩))
    rfl rfl rfl (fun _ => rfl)
  have b20 := bodyVerified_must_use_use 20 Captured.body_20 rfl (by decide)
    (Spec.mustUseId "[pointer::cast::IdCast; 3]") (by decide)
    (.array Spec.idCastTy 3) rfl rfl rfl
    (fun _ _ => rfl)
    (noRef_array (noRef_empty_struct ⟨1017051871, 0, 0, []⟩))
    rfl rfl rfl (fun _ => rfl)
  have b21 := bodyVerified_must_use_use 21 Captured.body_21 rfl (by decide)
    (Spec.mustUseId "error::AllocError") (by decide)
    Spec.allocErrorTy rfl rfl rfl
    (fun _ _ => rfl)
    (noRef_empty_struct ⟨2280454966, 0, 0, []⟩)
    rfl rfl rfl (fun _ => rfl)
  have b22 := bodyVerified_must_use_use 22 Captured.body_22 rfl (by decide)
    (Spec.mustUseId "pointer::cast::AsBytesCast") (by decide)
    (.struct_ ⟨1282025798, 0, 0, []⟩ []) rfl rfl rfl
    (fun _ _ => rfl)
    (noRef_empty_struct ⟨1282025798, 0, 0, []⟩)
    rfl rfl rfl (fun _ => rfl)
  have b23 := bodyVerified_must_use_use 23 Captured.body_23 rfl (by decide)
    (Spec.mustUseId "pointer::cast::CastToUnit") (by decide)
    (.struct_ ⟨4146636600, 0, 0, []⟩ []) rfl rfl rfl
    (fun _ _ => rfl)
    (noRef_empty_struct ⟨4146636600, 0, 0, []⟩)
    rfl rfl rfl (fun _ => rfl)
  have b24 := bodyVerified_must_use_use 24 Captured.body_24 rfl (by decide)
    (Spec.mustUseId "pointer::cast::IdCast") (by decide)
    Spec.idCastTy rfl rfl rfl
    (fun _ _ => rfl)
    (noRef_empty_struct ⟨1017051871, 0, 0, []⟩)
    rfl rfl rfl (fun _ => rfl)
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · have hAll : ∀ (n : Nat) (y : Body),
        Trusted.MirSemantics.getElem? Captured.program.bodies n = some y →
        BodyVerifiedV2 Captured.program n y (Spec.specs.safety y.identity) :=
      forall_getElem?_cons b0.1 (
      forall_getElem?_cons b1.1 (
      forall_getElem?_cons b2.1 (
      forall_getElem?_cons b3.1 (
      forall_getElem?_cons b4.1 (
      forall_getElem?_cons b5.1 (
      forall_getElem?_cons b6.1 (
      forall_getElem?_cons b7.1 (
      forall_getElem?_cons b8.1 (
      forall_getElem?_cons b9.1 (
      forall_getElem?_cons b10.1 (
      forall_getElem?_cons b11.1 (
      forall_getElem?_cons b12.1 (
      forall_getElem?_cons b13.1 (
      forall_getElem?_cons b14.1 (
      forall_getElem?_cons b15.1 (
      forall_getElem?_cons b16.1 (
      forall_getElem?_cons b17.1 (
      forall_getElem?_cons b18.1 (
      forall_getElem?_cons b19.1 (
      forall_getElem?_cons b20.1 (
      forall_getElem?_cons b21.1 (
      forall_getElem?_cons b22.1 (
      forall_getElem?_cons b23.1 (
      forall_getElem?_cons b24.1 (
      forall_getElem?_nil)))))))))))))))))))))))))
    exact hAll
  · refine ⟨b0.2, b1.2, b2.2,
      ⟨b3.2, b4.2, b5.2, b6.2, b7.2, b8.2, b9.2, trivial⟩,
      b10.2, b11.2, b12.2,
      ⟨b13.2, b14.2, b15.2, b16.2, b17.2, b18.2, b19.2, b20.2,
        b21.2, b22.2, b23.2, b24.2, trivial⟩⟩

end Proof
