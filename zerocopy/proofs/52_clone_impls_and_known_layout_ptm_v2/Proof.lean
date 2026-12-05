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
import Anneal.MirWp.LeBytesBridge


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

set_option maxRecDepth 4096 in
private theorem progRecTys_ok :
    programRecTysAdmittedV2 Captured.program = true := by
  decide

private theorem bodyStaticAdmittedV2_of_parts {body : Body}
    (hBody :
      (Nat.beq Captured.program.pointerWidthBits 64 &&
        Nat.beq Captured.program.mirProfileVersion 2 &&
        !stringIsEmpty body.identity &&
        !(body.isExternal || body.basicBlocks.isEmpty) &&
        Nat.blt body.argumentCount body.locals.length &&
        storageAnnotationsInBounds body &&
        discriminantTypesValidV2 body &&
        castTypesValid body &&
        assertConditionTypesValid body &&
        !bodyMixesRefsAndRawPtrsV2 body &&
        bodyFakeAddressOfValidV2 body &&
        !bodyHasNestedRefSignatureV2 body &&
        body.locals.all isSupportedV2LocalTy) = true) :
    BodyStaticAdmittedV2 Captured.program body = true := by
  unfold BodyStaticAdmittedV2
  simp only [progRecTys_ok, Bool.and_true]
  exact hBody

private theorem bool_and_left' {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> first | rfl | nomatch h

private theorem bool_and_right' {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | nomatch h

private theorem bool_or_false_elim' {a b : Bool} (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | nomatch h

private theorem refValid_of_single {m : MemoryState} {pt : MirTy} {v : Val}
    (h : refsValidInMemList m [.ref .shared pt] [v] = true) :
    refValidInMem m .shared pt v = .ok () := by
  dsimp only [refsValidInMemList] at h
  unfold refsValidInMem at h
  cases hR : refValidInMem m .shared pt v with
  | error _ => rw [hR] at h; nomatch h
  | ok u => cases u; rfl

private theorem evalRvalueV2_use_copy_of_read {bodyLocals : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {place : Place} {v0 : Val}
    (hRead : readPlaceV2 bodyLocals l m false place = .ok (ty, some v0, l, m))
    (hBeq : MirTy.beq ty ty = true) :
    evalRvalueV2 bodyLocals l m ty (.use (.copy place)) = .ok (v0, l, m) := by
  unfold evalRvalueV2; dsimp only
  rw [show evalOperandToSlotV2 bodyLocals l m (.copy place) =
    readPlaceV2 bodyLocals l m false place from rfl, hRead]
  dsimp only; rw [hBeq, ite_bool_false (b := !true) rfl]

private theorem findDiscrVariantAux_lt' :
    ∀ (ds : List Nat) (idx : Nat) (bits : BitVec 128) (v : Nat),
      findDiscrVariantAux idx bits ds = some v → v < idx + ds.length
  | [], _, _, _, h => by nomatch h
  | _ :: ds, idx, bits, v, h => by
    unfold findDiscrVariantAux at h
    cases hEq : (BitVec.ofNat 128 _ == bits) with
    | true =>
      rw [hEq] at h; injection h with hV; rw [← hV]
      have hAdd := Nat.add_lt_add_left (Nat.zero_lt_succ ds.length) idx
      rw [Nat.add_zero] at hAdd; exact hAdd
    | false =>
      rw [hEq] at h
      have hLt := findDiscrVariantAux_lt' ds (idx + 1) bits v h
      rw [show idx + 1 + ds.length = idx + (ds.length + 1) from by
        rw [Nat.add_assoc, Nat.add_comm 1 ds.length]] at hLt
      exact hLt

private theorem checkValV2_decodeVal_isize {bs : List AllocByte} {v : Val}
    (hD : decodeValV2 profileV2TargetEndian (.int .isize false) bs = .ok (some v)) :
    checkValV2 v (.int .isize false) = true := by
  have hDOrig : decodeVal profileV2TargetEndian (.int .isize false) bs = .ok (some v) := hD
  change decodeVal profileV2TargetEndian (.int .isize false) bs = .ok (some v) at hD
  unfold decodeVal at hD
  rw [show layoutOfTy (.int .isize false) = some ⟨8, 3⟩ from rfl] at hD
  dsimp only at hD
  cases hLen : (!Nat.beq bs.length 8) with
  | true => rw [hLen, ite_bool_true rfl] at hD; nomatch hD
  | false =>
    have hBeq : Nat.beq bs.length 8 = true := by
      cases hb : Nat.beq bs.length 8 with | true => rfl | false => rw [hb] at hLen; cases hLen
    have hbs : bs.length = IntWidth.isize.byteSize := Nat.eq_of_beq_eq_true hBeq
    rw [hLen, ite_bool_false rfl, show Nat.beq 8 0 = false from rfl, ite_bool_false rfl] at hD
    cases hInit : initBytes? bs with
    | none => rw [hInit] at hD; nomatch hD
    | some raw =>
      have ⟨hD2, hC2⟩ := Anneal.MirWp.LeBytesBridge.decodeVal_int_of_initBytes?
        profileV2TargetEndian .isize false hbs hInit
      rw [hDOrig] at hD2
      injection hD2 with hS; injection hS with hEq; rw [hEq]
      exact hC2

private theorem refAccessSpans_int (w : IntWidth) (s : Bool) (v : Val) :
    refAccessSpans (.int w s) v = [] := by
  cases v <;> rfl

private theorem refAllocIds_int (w : IntWidth) (s : Bool) (v : Val) :
    refAllocIds (.int w s) v = [] := by
  cases v <;> rfl

private theorem castParamsInner_adt_ref_load {m : MemoryState} {v : Val}
    (hLay : layoutOfTyV2 Spec.castParamsInnerTy = some ⟨24, 3⟩)
    (hSup : (!isSupportedV2PointeeTy Spec.castParamsInnerTy &&
      !isOwnedDataTyV2 Spec.castParamsInnerTy) = false)
    (hRef : refValidInMem m .shared Spec.castParamsInnerTy v = .ok ()) :
    ∃ (aid : AllocId) (off : UInt64) (w : IntWidth) (decVal : Val),
      v = .ptr ⟨some aid, off, w⟩ ∧
      loadIndirectV2 m Spec.castParamsInnerTy ⟨aid, off.toNat⟩ = .ok (some decVal) ∧
      checkValV2 decVal Spec.castParamsInnerTy = true ∧
      refsValidInMem m Spec.castParamsInnerTy decVal = true ∧
      (∀ cm : CallerMemory, refsStayInCallerMem cm Spec.castParamsInnerTy decVal = true) ∧
      spansPairwiseDisjoint (valueAccessSpans m Spec.castParamsInnerTy decVal) = true := by
  cases v
  case ptr p =>
    cases p with
    | mk pAid off w =>
      change refValidInMem m .shared
        (.adtEnum Spec.castParamsInnerLayout Spec.castParamsInnerVariants)
        (.ptr ⟨pAid, off, w⟩) = .ok () at hRef
      unfold refValidInMem at hRef; dsimp only at hRef
      have hSup' : (!isSupportedV2PointeeTy (.adtEnum Spec.castParamsInnerLayout Spec.castParamsInnerVariants) &&
          !isOwnedDataTyV2 (.adtEnum Spec.castParamsInnerLayout Spec.castParamsInnerVariants)) = false := hSup
      have hLay' : layoutOfTyV2 (.adtEnum Spec.castParamsInnerLayout Spec.castParamsInnerVariants) = some ⟨24, 3⟩ := hLay
      rw [ite_bool_false hSup', hLay'] at hRef
      cases pAid with
      | none =>
        dsimp only at hRef
        rw [show (Nat.beq off.toNat 0 || Nat.blt 0 24) = true by
          cases Nat.beq off.toNat 0 <;> rfl] at hRef
        nomatch hRef
      | some aid =>
        dsimp only at hRef
        cases hFind : findAllocation aid m.allocations with
        | none => rw [hFind] at hRef; nomatch hRef
        | some a =>
          rw [hFind] at hRef; dsimp only at hRef
          cases hG : (!a.live || !isInBounds a off.toNat 24 || !isAligned a off.toNat 3) with
          | true => rw [hG] at hRef; nomatch hRef
          | false =>
            rw [hG, ite_bool_false rfl,
              show (Mutability.beq Mutability.shared Mutability.mut && Nat.blt 0 24 &&
                !Mutability.beq a.mutability Mutability.mut) = false from rfl,
              ite_bool_false rfl] at hRef
            cases hD : decodeValV2 profileV2TargetEndian
                (.adtEnum Spec.castParamsInnerLayout Spec.castParamsInnerVariants)
                ((a.bytes.drop off.toNat).take 24) with
            | error _ => rw [hD] at hRef; nomatch hRef
            | ok r =>
              cases r with
              | none => rw [hD] at hRef; nomatch hRef
              | some decVal =>
                have hG1 := bool_or_false_elim' hG
                have hG2 := bool_or_false_elim' hG1.1
                have hLive : a.live = true := by
                  cases hl : a.live with | true => rfl | false => rw [hl] at hG2; nomatch hG2.1
                have hBnd : isInBounds a off.toNat 24 = true := by
                  cases hb : isInBounds a off.toNat 24 with | true => rfl | false => rw [hb] at hG2; nomatch hG2.2
                have hAln : isAligned a off.toNat 3 = true := by
                  cases ha : isAligned a off.toNat 3 with | true => rfl | false => rw [ha] at hG1; nomatch hG1.2
                have hLoad : loadIndirectV2 m Spec.castParamsInnerTy ⟨aid, off.toNat⟩ = .ok (some decVal) := by
                  unfold loadIndirectV2; rw [hLay]; dsimp only
                  rw [readBytes_ok_of_alloc hFind hLive hBnd hAln]; exact hD
                have hProps :
                    checkValV2 decVal Spec.castParamsInnerTy = true ∧
                    refsValidInMem m Spec.castParamsInnerTy decVal = true ∧
                    (∀ cm : CallerMemory, refsStayInCallerMem cm Spec.castParamsInnerTy decVal = true) ∧
                    spansPairwiseDisjoint (valueAccessSpans m Spec.castParamsInnerTy decVal) = true := by
                  let bs := (a.bytes.drop off.toNat).take 24
                  have hD' : decodeValV2 profileV2TargetEndian
                      (.adtEnum Spec.castParamsInnerLayout Spec.castParamsInnerVariants) bs = .ok (some decVal) := hD
                  unfold decodeValV2 at hD'
                  rw [show layoutOfTyV2 (.adtEnum Spec.castParamsInnerLayout Spec.castParamsInnerVariants) =
                    some ⟨24, 3⟩ from hLay] at hD'
                  dsimp only at hD'
                  cases hBLen : (!Nat.beq bs.length 24) with
                  | true => rw [hBLen, ite_bool_true rfl] at hD'; nomatch hD'
                  | false =>
                    rw [hBLen, ite_bool_false rfl] at hD'
                    cases hV : adtDecodeVariantV2 profileV2TargetEndian Spec.castParamsInnerLayout bs with
                    | error _ => rw [hV] at hD'; nomatch hD'
                    | ok optI =>
                      cases optI with
                      | none => rw [hV] at hD'; nomatch hD'
                      | some i =>
                        rw [hV] at hD'; dsimp only at hD'
                        cases hP : decodeValNthV2 profileV2TargetEndian bs i Spec.castParamsInnerVariants with
                        | error _ => rw [hP] at hD'; nomatch hD'
                        | ok optP =>
                          cases optP with
                          | none => rw [hP] at hD'; nomatch hD'
                          | some pv =>
                            rw [hP] at hD'; injection hD' with hS; injection hS with hDec; subst hDec
                            have hiLt : i < 3 := by
                              unfold adtDecodeVariantV2 at hV
                              rw [show Spec.castParamsInnerLayout.encoding = .direct from rfl] at hV
                              dsimp only at hV
                              cases hInit : initBytes? ((bs.drop Spec.castParamsInnerLayout.tagOffset).take
                                  Spec.castParamsInnerLayout.tagWidth.byteSize) with
                              | none => rw [hInit] at hV; nomatch hV
                              | some raw =>
                                rw [hInit] at hV; dsimp only at hV
                                cases hProv : anyByteHasProv ((bs.drop Spec.castParamsInnerLayout.tagOffset).take
                                    Spec.castParamsInnerLayout.tagWidth.byteSize) with
                                | true =>
                                  rw [hProv, ite_bool_true rfl] at hV
                                  cases hRP : readPtrProv? ((bs.drop Spec.castParamsInnerLayout.tagOffset).take
                                      Spec.castParamsInnerLayout.tagWidth.byteSize) with
                                  | none => rw [hRP] at hV; nomatch hV
                                  | some o =>
                                    rw [hRP] at hV
                                    cases o <;> nomatch hV
                                | false =>
                                  rw [hProv, ite_bool_false rfl] at hV
                                  cases hIR : (!inWrappingRangeV2 Spec.castParamsInnerLayout.tagValidStart
                                      Spec.castParamsInnerLayout.tagValidEnd (decodeUInt profileV2TargetEndian raw)) with
                                  | true => rw [hIR, ite_bool_true rfl] at hV; nomatch hV
                                  | false =>
                                    rw [hIR, ite_bool_false rfl] at hV
                                    injection hV with hF
                                    exact findDiscrVariantAux_lt' _ 0 _ i hF
                            cases i with
                            | zero =>
                              unfold decodeValNthV2 Spec.castParamsInnerVariants at hP
                              dsimp only at hP
                              unfold decodeValV2 at hP
                              rw [show layoutOfTyV2 _ = some ⟨24, 3⟩ from rfl] at hP
                              dsimp only at hP
                              rw [hBLen, ite_bool_false rfl] at hP
                              unfold decodeStructFieldsV2 at hP
                              rw [show layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ from rfl] at hP
                              dsimp only at hP
                              unfold decodeStructFieldsV2 at hP
                              rw [show layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ from rfl] at hP
                              dsimp only at hP
                              unfold decodeStructFieldsV2 at hP
                              cases h0 : decodeValV2 profileV2TargetEndian (.int .isize false) ((bs.drop 8).take 8) with
                              | error _ => rw [h0] at hP; nomatch hP
                              | ok r0 =>
                                cases h1 : decodeValV2 profileV2TargetEndian (.int .isize false) ((bs.drop 16).take 8) with
                                | error _ => rw [h0, h1] at hP; nomatch hP
                                | ok r1 =>
                                  cases r0 with
                                  | none =>
                                    cases r1 with
                                    | none => rw [h0, h1] at hP; nomatch hP
                                    | some _ => rw [h0, h1] at hP; nomatch hP
                                  | some x0 =>
                                    cases r1 with
                                    | none => rw [h0, h1] at hP; nomatch hP
                                    | some x1 =>
                                      rw [h0, h1] at hP; dsimp only at hP
                                      injection hP with hS; injection hS with hPv; subst hPv
                                      refine ⟨?_, ?_, ?_, ?_⟩
                                      · change (checkValV2 x0 (.int .isize false) &&
                                          (checkValV2 x1 (.int .isize false) && true)) = true
                                        rw [checkValV2_decodeVal_isize h0, checkValV2_decodeVal_isize h1]; rfl
                                      · unfold refsValidInMem ownedValidInMem recOwnedValidV2 recOwnedValidAtV2
                                          recOwnedWalkV2 recOwnedWalkNthV2 recOwnedWalkListV2
                                        rfl
                                      · intro cm; unfold refsStayInCallerMem
                                        change (refAllocIds (.int .isize false) x0 ++
                                          (refAllocIds (.int .isize false) x1 ++ [])).all _ = true
                                        rw [refAllocIds_int .isize false x0, refAllocIds_int .isize false x1]; rfl
                                      · unfold valueAccessSpans
                                        rw [show tyHasNestedHeapHandleV2 Spec.castParamsInnerTy = false from rfl]
                                        change spansPairwiseDisjoint
                                          (refAccessSpans (.int .isize false) x0 ++
                                            (refAccessSpans (.int .isize false) x1 ++ [])) = true
                                        rw [refAccessSpans_int .isize false x0, refAccessSpans_int .isize false x1]; rfl
                            | succ i1 =>
                              cases i1 with
                              | zero =>
                                unfold decodeValNthV2 Spec.castParamsInnerVariants at hP
                                unfold decodeValNthV2 at hP
                                dsimp only at hP
                                unfold decodeValV2 at hP
                                rw [show layoutOfTyV2 _ = some ⟨24, 3⟩ from rfl] at hP
                                dsimp only at hP
                                rw [hBLen, ite_bool_false rfl] at hP
                                unfold decodeStructFieldsV2 at hP
                                rw [show layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ from rfl] at hP
                                dsimp only at hP
                                unfold decodeStructFieldsV2 at hP
                                cases h0 : decodeValV2 profileV2TargetEndian (.int .isize false) ((bs.drop 8).take 8) with
                                | error _ => rw [h0] at hP; nomatch hP
                                | ok r0 =>
                                  cases r0 with
                                  | none => rw [h0] at hP; nomatch hP
                                  | some x0 =>
                                    rw [h0] at hP; dsimp only at hP
                                    injection hP with hS; injection hS with hPv; subst hPv
                                    refine ⟨?_, ?_, ?_, ?_⟩
                                    · change (checkValV2 x0 (.int .isize false) && true) = true
                                      rw [checkValV2_decodeVal_isize h0]; rfl
                                    · unfold refsValidInMem ownedValidInMem recOwnedValidV2 recOwnedValidAtV2
                                        recOwnedWalkV2 recOwnedWalkNthV2 recOwnedWalkListV2
                                      rfl
                                    · intro cm; unfold refsStayInCallerMem
                                      change (refAllocIds (.int .isize false) x0 ++ []).all _ = true
                                      rw [refAllocIds_int .isize false x0]; rfl
                                    · unfold valueAccessSpans
                                      rw [show tyHasNestedHeapHandleV2 Spec.castParamsInnerTy = false from rfl]
                                      change spansPairwiseDisjoint (refAccessSpans (.int .isize false) x0 ++ []) = true
                                      rw [refAccessSpans_int .isize false x0]; rfl
                              | succ i2 =>
                                cases i2 with
                                | zero =>
                                  unfold decodeValNthV2 Spec.castParamsInnerVariants at hP
                                  unfold decodeValNthV2 at hP
                                  unfold decodeValNthV2 at hP
                                  dsimp only at hP
                                  unfold decodeValV2 at hP
                                  rw [show layoutOfTyV2 _ = some ⟨24, 3⟩ from rfl] at hP
                                  dsimp only at hP
                                  rw [hBLen, ite_bool_false rfl] at hP
                                  unfold decodeStructFieldsV2 at hP
                                  injection hP with hS; injection hS with hPv; subst hPv
                                  refine ⟨rfl, ?_, fun _ => rfl, rfl⟩
                                  unfold refsValidInMem ownedValidInMem recOwnedValidV2 recOwnedValidAtV2
                                    recOwnedWalkV2 recOwnedWalkNthV2
                                  rfl
                                | succ k =>
                                  exact absurd hiLt (Nat.not_lt_of_le (Nat.le_add_left 3 k))
                exact ⟨aid, off, w, decVal, rfl, hLoad, hProps⟩
  all_goals (unfold refValidInMem at hRef; nomatch hRef)

private theorem readPlaceV2_deref_adt {bodyLocals : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy}
    {aid : AllocId} {off : UInt64} {w : IntWidth} {v0 : Val}
    (hNotRef : match ty with | .ref _ _ => False | _ => True)
    (hUnsized : isUnsizedTy ty = false)
    (hLay : layoutOfTyV2 ty = some ⟨24, 3⟩)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 = some (.ref .shared ty))
    (hSlot : Trusted.MirSemantics.getElem? l 1 =
      some (.immediate (some (.ptr ⟨some aid, off, w⟩))))
    (hLoad : loadIndirectV2 m ty ⟨aid, off.toNat⟩ = .ok (some v0)) :
    readPlaceV2 bodyLocals l m false ⟨1, [.deref]⟩ = .ok (ty, some v0, l, m) := by
  unfold readPlaceV2; rw [hTy, hSlot]; dsimp only
  rw [ite_bool_false rfl, ite_bool_false (b := !([] : List ProjectionElem).isEmpty) rfl,
    ite_bool_false (b := isUnsizedTy ty) hUnsized, hLay]
  dsimp only; rw [hLoad]
  cases ty <;> first | exact rfl | exact False.elim hNotRef

set_option maxRecDepth 8192 in
private theorem castParamsInner_clone_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0 (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.adtCloneBodyPost Captured.program 0 "rust-path-v1::<<layout::cast_from::CastFrom<Dst> as pointer::cast::Project<Src, Dst>>::project::CastParamsInner as core::clone::Clone>::clone" Spec.castParamsInnerTy := by
  have hExec : ∀ q : Query, ValidEntryArgsV2 Captured.body_0 q →
      ∃ self v : Val, q.args = [self] ∧ Spec.derefAdtEntry q Spec.castParamsInnerTy self = some v ∧
        execProgV2 (entryProgForBody Captured.program 0) 2 q
          (fun o => o = .returned ⟨v, q.callerMem⟩) := by
    intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    have hParams : (Captured.body_0.locals.drop 1).take Captured.body_0.argumentCount =
        [.ref .shared Spec.castParamsInnerTy] := rfl
    let ⟨self, hArgs⟩ := single_arg_of_valid hParams hValid
    have hRefs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
        [.ref .shared Spec.castParamsInnerTy] [self] = true := by
      have h := hValid.2.2.1; rw [hParams, hArgs] at h; exact h
    let ⟨aid, off, w, decVal, hSelf, hLoad, hChk, hRVal, hStay, hDisj⟩ :=
      castParamsInner_adt_ref_load rfl (by decide) (refValid_of_single hRefs)
    subst hSelf
    have hDeref : Spec.derefAdtEntry q Spec.castParamsInnerTy (.ptr ⟨some aid, off, w⟩) = some decVal := by
      unfold Spec.derefAdtEntry; dsimp only; rw [hLoad]
    refine ⟨_, decVal, hArgs, hDeref, ?_⟩
    let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
    have hAdm0 : BodyStaticAdmittedV2 Captured.program Captured.body_0 = true :=
      bodyStaticAdmittedV2_of_parts (by decide)
    have hInitState :
        initStateV2 (entryProgForBody Captured.program 0) q =
        .ok (stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some (.ptr ⟨some aid, off, w⟩))])
          q.callerMem (entryMemoryWithCaller q.callerMem)) := by
      have h := ctx.initStateV2_ok_frameV2 rfl hAdm0 hValid (by decide)
      rw [hArgs] at h; exact h
    unfold execProgV2; rw [hInitState]
    have hRead := readPlaceV2_deref_adt (bodyLocals := Captured.body_0.locals)
      (ty := Spec.castParamsInnerTy)
      (l := [.immediate none, .immediate (some (.ptr ⟨some aid, off, w⟩))])
      trivial rfl rfl rfl rfl hLoad
    have hStep1 :
        evalStepV2 (entryProgForBody Captured.program 0)
          (stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some (.ptr ⟨some aid, off, w⟩))])
            q.callerMem (entryMemoryWithCaller q.callerMem)) =
        .step (stateV2 (frameV2 0 0 1 [.immediate (some decVal), .immediate (some (.ptr ⟨some aid, off, w⟩))])
          q.callerMem (entryMemoryWithCaller q.callerMem)) :=
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_copy_of_read hRead (by decide))
        (writePlaceDestV2_immediate_ok hChk rfl rfl)
        rfl
    apply execOutcomeStateV2_step hStep1
    exact execOutcomeStateV2_done
      (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl (hStay q.callerMem) hRVal hDisj (by decide))
      (by rw [extractReturnMemoryV2_entryMemory, extractCallerMemory_entry q.callerMem hCM])
  refine ⟨⟨rfl, bodyStaticAdmittedV2_of_parts (by decide), fun q hValid _ => ?_⟩, ?_⟩
  · let ⟨_, _, _, _, hE⟩ := hExec q hValid
    exact (returnsExactly_of_exec hE).1
  · unfold Spec.adtCloneBodyPost
    exact ⟨rfl, rfl, rfl, fun q hValid => by
      let ⟨self, v, hA, hD, hE⟩ := hExec q hValid
      rw [hA]
      exact ⟨v, hD, (returnsExactly_of_exec hE).2⟩⟩


private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0 (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.adtCloneBodyPost Captured.program 0 "rust-path-v1::<<layout::cast_from::CastFrom<Dst> as pointer::cast::Project<Src, Dst>>::project::CastParamsInner as core::clone::Clone>::clone" Spec.castParamsInnerTy :=
  castParamsInner_clone_verified

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1 (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.unitMetaBodyPost Captured.program 1 "rust-path-v1::_::<impl KnownLayout for [[bool; 2]; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_1.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2 (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.unitMetaBodyPost Captured.program 2 "rust-path-v1::_::<impl KnownLayout for [[byteorder::Order; 2]; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_2.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body3_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3 (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.unitMetaBodyPost Captured.program 3 "rust-path-v1::_::<impl KnownLayout for [[core::ops::range::Range<u8>; 2]; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_3.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body4_verified :
    BodyVerifiedV2 Captured.program 4 Captured.body_4 (Spec.specs.safety Captured.body_4.identity) ∧
    Spec.unitMetaBodyPost Captured.program 4 "rust-path-v1::_::<impl KnownLayout for [byteorder::Order; 1]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_4.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body5_verified :
    BodyVerifiedV2 Captured.program 5 Captured.body_5 (Spec.specs.safety Captured.body_5.identity) ∧
    Spec.unitMetaBodyPost Captured.program 5 "rust-path-v1::_::<impl KnownLayout for [byteorder::Order; 8]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_5.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body6_verified :
    BodyVerifiedV2 Captured.program 6 Captured.body_6 (Spec.specs.safety Captured.body_6.identity) ∧
    Spec.unitMetaBodyPost Captured.program 6 "rust-path-v1::_::<impl KnownLayout for [core::cmp::Ordering; 1]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_6.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body7_verified :
    BodyVerifiedV2 Captured.program 7 Captured.body_7 (Spec.specs.safety Captured.body_7.identity) ∧
    Spec.unitMetaBodyPost Captured.program 7 "rust-path-v1::_::<impl KnownLayout for [core::cmp::Ordering; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_7.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body8_verified :
    BodyVerifiedV2 Captured.program 8 Captured.body_8 (Spec.specs.safety Captured.body_8.identity) ∧
    Spec.unitMetaBodyPost Captured.program 8 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<byteorder::Order>; 4]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_8.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body9_verified :
    BodyVerifiedV2 Captured.program 9 Captured.body_9 (Spec.specs.safety Captured.body_9.identity) ∧
    Spec.unitMetaBodyPost Captured.program 9 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<u16>; 4]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_9.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body10_verified :
    BodyVerifiedV2 Captured.program 10 Captured.body_10 (Spec.specs.safety Captured.body_10.identity) ∧
    Spec.unitMetaBodyPost Captured.program 10 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<u32>; 4]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_10.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body11_verified :
    BodyVerifiedV2 Captured.program 11 Captured.body_11 (Spec.specs.safety Captured.body_11.identity) ∧
    Spec.unitMetaBodyPost Captured.program 11 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeFrom<u16>; 4]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_11.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body12_verified :
    BodyVerifiedV2 Captured.program 12 Captured.body_12 (Spec.specs.safety Captured.body_12.identity) ∧
    Spec.unitMetaBodyPost Captured.program 12 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeTo<u16>; 4]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_12.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body13_verified :
    BodyVerifiedV2 Captured.program 13 Captured.body_13 (Spec.specs.safety Captured.body_13.identity) ∧
    Spec.unitMetaBodyPost Captured.program 13 "rust-path-v1::_::<impl KnownLayout for [error::AllocError; 1]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_13.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body14_verified :
    BodyVerifiedV2 Captured.program 14 Captured.body_14 (Spec.specs.safety Captured.body_14.identity) ∧
    Spec.unitMetaBodyPost Captured.program 14 "rust-path-v1::_::<impl KnownLayout for [error::AllocError; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_14.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body15_verified :
    BodyVerifiedV2 Captured.program 15 Captured.body_15 (Spec.specs.safety Captured.body_15.identity) ∧
    Spec.unitMetaBodyPost Captured.program 15 "rust-path-v1::_::<impl KnownLayout for [error::AllocError; 3]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_15.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body16_verified :
    BodyVerifiedV2 Captured.program 16 Captured.body_16 (Spec.specs.safety Captured.body_16.identity) ∧
    Spec.unitMetaBodyPost Captured.program 16 "rust-path-v1::_::<impl KnownLayout for [layout::CastType; 0]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_16.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body17_verified :
    BodyVerifiedV2 Captured.program 17 Captured.body_17 (Spec.specs.safety Captured.body_17.identity) ∧
    Spec.unitMetaBodyPost Captured.program 17 "rust-path-v1::_::<impl KnownLayout for [layout::CastType; 1]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_17.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body18_verified :
    BodyVerifiedV2 Captured.program 18 Captured.body_18 (Spec.specs.safety Captured.body_18.identity) ∧
    Spec.unitMetaBodyPost Captured.program 18 "rust-path-v1::_::<impl KnownLayout for [layout::CastType; 8]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_18.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body19_verified :
    BodyVerifiedV2 Captured.program 19 Captured.body_19 (Spec.specs.safety Captured.body_19.identity) ∧
    Spec.unitMetaBodyPost Captured.program 19 "rust-path-v1::_::<impl KnownLayout for [pointer::cast::IdCast; 0]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_19.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body20_verified :
    BodyVerifiedV2 Captured.program 20 Captured.body_20 (Spec.specs.safety Captured.body_20.identity) ∧
    Spec.unitMetaBodyPost Captured.program 20 "rust-path-v1::_::<impl KnownLayout for [pointer::cast::IdCast; 1]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_20.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body21_verified :
    BodyVerifiedV2 Captured.program 21 Captured.body_21 (Spec.specs.safety Captured.body_21.identity) ∧
    Spec.unitMetaBodyPost Captured.program 21 "rust-path-v1::_::<impl KnownLayout for [pointer::cast::IdCast; 3]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_21.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body22_verified :
    BodyVerifiedV2 Captured.program 22 Captured.body_22 (Spec.specs.safety Captured.body_22.identity) ∧
    Spec.unitMetaBodyPost Captured.program 22 "rust-path-v1::_::<impl KnownLayout for [u8; 2]>::pointer_to_metadata" :=
  unit_body_verified (t := (Captured.body_22.locals.drop 1).headD .unit)
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun _ _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun v _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body23_verified :
    BodyVerifiedV2 Captured.program 23 Captured.body_23 (Spec.specs.safety Captured.body_23.identity) ∧
    Spec.usizeConstBodyPost Captured.program 23 "rust-path-v1::util::macro_util::__size_of::size_of::<(byteorder::Order, layout::CastType, bool)>" 3 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body24_verified :
    BodyVerifiedV2 Captured.program 24 Captured.body_24 (Spec.specs.safety Captured.body_24.identity) ∧
    Spec.usizeConstBodyPost Captured.program 24 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [bool]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body25_verified :
    BodyVerifiedV2 Captured.program 25 Captured.body_25 (Spec.specs.safety Captured.body_25.identity) ∧
    Spec.usizeConstBodyPost Captured.program 25 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [byteorder::Order]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body26_verified :
    BodyVerifiedV2 Captured.program 26 Captured.body_26 (Spec.specs.safety Captured.body_26.identity) ∧
    Spec.usizeConstBodyPost Captured.program 26 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [char]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body27_verified :
    BodyVerifiedV2 Captured.program 27 Captured.body_27 (Spec.specs.safety Captured.body_27.identity) ∧
    Spec.usizeConstBodyPost Captured.program 27 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [core::cmp::Ordering]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body28_verified :
    BodyVerifiedV2 Captured.program 28 Captured.body_28 (Spec.specs.safety Captured.body_28.identity) ∧
    Spec.usizeConstBodyPost Captured.program 28 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [layout::CastType]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body29_verified :
    BodyVerifiedV2 Captured.program 29 Captured.body_29 (Spec.specs.safety Captured.body_29.identity) ∧
    Spec.usizeConstBodyPost Captured.program 29 "rust-path-v1::util::macro_util::__size_of::size_of::<*const core::ops::range::Range<u8>>" 8 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body30_verified :
    BodyVerifiedV2 Captured.program 30 Captured.body_30 (Spec.specs.safety Captured.body_30.identity) ∧
    Spec.usizeConstBodyPost Captured.program 30 "rust-path-v1::util::macro_util::__size_of::size_of::<*const core::ops::range::RangeFrom<u16>>" 8 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body31_verified :
    BodyVerifiedV2 Captured.program 31 Captured.body_31 (Spec.specs.safety Captured.body_31.identity) ∧
    Spec.usizeConstBodyPost Captured.program 31 "rust-path-v1::util::macro_util::__size_of::size_of::<*const core::ops::range::RangeTo<u16>>" 8 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body32_verified :
    BodyVerifiedV2 Captured.program 32 Captured.body_32 (Spec.specs.safety Captured.body_32.identity) ∧
    Spec.usizeConstBodyPost Captured.program 32 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut [bool]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body33_verified :
    BodyVerifiedV2 Captured.program 33 Captured.body_33 (Spec.specs.safety Captured.body_33.identity) ∧
    Spec.usizeConstBodyPost Captured.program 33 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut [char]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body34_verified :
    BodyVerifiedV2 Captured.program 34 Captured.body_34 (Spec.specs.safety Captured.body_34.identity) ∧
    Spec.usizeConstBodyPost Captured.program 34 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut [core::cmp::Ordering]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body35_verified :
    BodyVerifiedV2 Captured.program 35 Captured.body_35 (Spec.specs.safety Captured.body_35.identity) ∧
    Spec.usizeConstBodyPost Captured.program 35 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut core::ops::range::Range<u8>>" 8 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body36_verified :
    BodyVerifiedV2 Captured.program 36 Captured.body_36 (Spec.specs.safety Captured.body_36.identity) ∧
    Spec.usizeConstBodyPost Captured.program 36 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut core::ops::range::RangeFrom<u16>>" 8 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body37_verified :
    BodyVerifiedV2 Captured.program 37 Captured.body_37 (Spec.specs.safety Captured.body_37.identity) ∧
    Spec.usizeConstBodyPost Captured.program 37 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut core::ops::range::RangeTo<u16>>" 8 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body38_verified :
    BodyVerifiedV2 Captured.program 38 Captured.body_38 (Spec.specs.safety Captured.body_38.identity) ∧
    Spec.usizeConstBodyPost Captured.program 38 "rust-path-v1::util::macro_util::__size_of::size_of::<[[u16; 2]; 4]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body39_verified :
    BodyVerifiedV2 Captured.program 39 Captured.body_39 (Spec.specs.safety Captured.body_39.identity) ∧
    Spec.usizeConstBodyPost Captured.program 39 "rust-path-v1::util::macro_util::__size_of::size_of::<[[u8; 4]; 3]>" 12 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body40_verified :
    BodyVerifiedV2 Captured.program 40 Captured.body_40 (Spec.specs.safety Captured.body_40.identity) ∧
    Spec.usizeConstBodyPost Captured.program 40 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::cmp::Ordering; 4]>" 4 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body41_verified :
    BodyVerifiedV2 Captured.program 41 Captured.body_41 (Spec.specs.safety Captured.body_41.identity) ∧
    Spec.usizeConstBodyPost Captured.program 41 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::Range<byteorder::Order>; 2]>" 4 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body42_verified :
    BodyVerifiedV2 Captured.program 42 Captured.body_42 (Spec.specs.safety Captured.body_42.identity) ∧
    Spec.usizeConstBodyPost Captured.program 42 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::Range<u32>; 2]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body43_verified :
    BodyVerifiedV2 Captured.program 43 Captured.body_43 (Spec.specs.safety Captured.body_43.identity) ∧
    Spec.usizeConstBodyPost Captured.program 43 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::Range<u64>; 2]>" 32 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body44_verified :
    BodyVerifiedV2 Captured.program 44 Captured.body_44 (Spec.specs.safety Captured.body_44.identity) ∧
    Spec.usizeConstBodyPost Captured.program 44 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeFrom<u32>; 2]>" 8 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body45_verified :
    BodyVerifiedV2 Captured.program 45 Captured.body_45 (Spec.specs.safety Captured.body_45.identity) ∧
    Spec.usizeConstBodyPost Captured.program 45 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeTo<u32>; 2]>" 8 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body46_verified :
    BodyVerifiedV2 Captured.program 46 Captured.body_46 (Spec.specs.safety Captured.body_46.identity) ∧
    Spec.usizeConstBodyPost Captured.program 46 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::option::Option<u32>; 2]>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body47_verified :
    BodyVerifiedV2 Captured.program 47 Captured.body_47 (Spec.specs.safety Captured.body_47.identity) ∧
    Spec.usizeConstBodyPost Captured.program 47 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::option::Option<u8>; 4]>" 8 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body48_verified :
    BodyVerifiedV2 Captured.program 48 Captured.body_48 (Spec.specs.safety Captured.body_48.identity) ∧
    Spec.usizeConstBodyPost Captured.program 48 "rust-path-v1::util::macro_util::__size_of::size_of::<[error::AllocError; 4]>" 0 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body49_verified :
    BodyVerifiedV2 Captured.program 49 Captured.body_49 (Spec.specs.safety Captured.body_49.identity) ∧
    Spec.usizeConstBodyPost Captured.program 49 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<u64>>>" 24 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body50_verified :
    BodyVerifiedV2 Captured.program 50 Captured.body_50 (Spec.specs.safety Captured.body_50.identity) ∧
    Spec.usizeConstBodyPost Captured.program 50 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<byteorder::Order>>>" 1 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body51_verified :
    BodyVerifiedV2 Captured.program 51 Captured.body_51 (Spec.specs.safety Captured.body_51.identity) ∧
    Spec.usizeConstBodyPost Captured.program 51 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<i8>>>" 2 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body52_verified :
    BodyVerifiedV2 Captured.program 52 Captured.body_52 (Spec.specs.safety Captured.body_52.identity) ∧
    Spec.usizeConstBodyPost Captured.program 52 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<layout::CastType>>>" 1 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body53_verified :
    BodyVerifiedV2 Captured.program 53 Captured.body_53 (Spec.specs.safety Captured.body_53.identity) ∧
    Spec.usizeConstBodyPost Captured.program 53 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<u64>>>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body54_verified :
    BodyVerifiedV2 Captured.program 54 Captured.body_54 (Spec.specs.safety Captured.body_54.identity) ∧
    Spec.usizeConstBodyPost Captured.program 54 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<byteorder::Order>>>" 1 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body55_verified :
    BodyVerifiedV2 Captured.program 55 Captured.body_55 (Spec.specs.safety Captured.body_55.identity) ∧
    Spec.usizeConstBodyPost Captured.program 55 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<i8>>>" 2 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body56_verified :
    BodyVerifiedV2 Captured.program 56 Captured.body_56 (Spec.specs.safety Captured.body_56.identity) ∧
    Spec.usizeConstBodyPost Captured.program 56 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<layout::CastType>>>" 1 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl (by decide))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body57_verified :
    BodyVerifiedV2 Captured.program 57 Captured.body_57 (Spec.specs.safety Captured.body_57.identity) ∧
    Spec.usizeConstBodyPost Captured.program 57 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<u64>>>" 16 :=
  sizeOf_body_verified
    rfl (bodyStaticAdmittedV2_of_parts (by decide)) (by decide) rfl rfl rfl rfl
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
      forall_getElem?_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact ⟨body0_verified.2, body1_verified.2, body2_verified.2, body3_verified.2, body4_verified.2, body5_verified.2, body6_verified.2, body7_verified.2, body8_verified.2, body9_verified.2, body10_verified.2, body11_verified.2, body12_verified.2, body13_verified.2, body14_verified.2, body15_verified.2, body16_verified.2, body17_verified.2, body18_verified.2, body19_verified.2, body20_verified.2, body21_verified.2, body22_verified.2, body23_verified.2, body24_verified.2, body25_verified.2, body26_verified.2, body27_verified.2, body28_verified.2, body29_verified.2, body30_verified.2, body31_verified.2, body32_verified.2, body33_verified.2, body34_verified.2, body35_verified.2, body36_verified.2, body37_verified.2, body38_verified.2, body39_verified.2, body40_verified.2, body41_verified.2, body42_verified.2, body43_verified.2, body44_verified.2, body45_verified.2, body46_verified.2, body47_verified.2, body48_verified.2, body49_verified.2, body50_verified.2, body51_verified.2, body52_verified.2, body53_verified.2, body54_verified.2, body55_verified.2, body56_verified.2, body57_verified.2⟩

end Proof
