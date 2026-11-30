-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem refsValid2_elim {m : MemoryState} {v1 v2 : Val} {t1 t2 : MirTy}
    (h : refsValidInMemList m [t1, t2] [v1, v2] = true) :
    refsValidInMem m t1 v1 = true ∧ refsValidInMem m t2 v2 = true := by
  dsimp only [refsValidInMemList] at h
  cases h1 : refsValidInMem m t1 v1 with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    cases h2 : refsValidInMem m t2 v2 with
    | false => rw [h2] at h; cases h
    | true => exact ⟨rfl, rfl⟩

private theorem val_ptr_of_check_ref_u64 {v : Val}
    (h : checkValV2 v (.ref .shared (.int .i64 false)) = true) :
    ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  cases v with
  | ptr p =>
    unfold checkValV2 at h
    cases hw : p.width <;> rw [hw] at h <;> try cases h
    exact ⟨p, rfl, hw⟩
  | boxPtr _ opt => cases opt <;> cases h
  | optionVal opt => cases opt <;> cases h
  | _ => cases h

private theorem decodeVal_u64_is_scalar {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.int .i64 false) bs =
      .ok (some v)) :
    ∃ sv : ScalarVal, v = .scalar sv ∧ sv.width = .i64 ∧ sv.signed = false ∧
      truncateBits .i64 sv.bits = sv.bits := by
  have hLay : layoutOfTy (.int .i64 false) = some ⟨8, 3⟩ := rfl
  change decodeVal profileV2TargetEndian (.int .i64 false) bs = .ok (some v) at h
  unfold decodeVal at h
  dsimp only at h
  rw [hLay] at h
  dsimp only at h
  cases hLen : Nat.beq bs.length 8 with
  | false => rw [hLen] at h; cases h
  | true =>
    rw [hLen] at h
    dsimp only [Nat.beq] at h
    cases hInit : initBytes? bs with
    | none => rw [hInit] at h; cases h
    | some raw =>
      rw [hInit] at h
      unfold evalConstLit at h
      dsimp only at h
      cases hTr : (truncateBits IntWidth.i64
          (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
          BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
      | true => rw [hTr] at h; cases h
      | false =>
        rw [hTr] at h
        injection h with hSome
        injection hSome with hVal
        have hEq : truncateBits IntWidth.i64
            (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) =
            BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw) := by
          cases hB : (truncateBits IntWidth.i64
              (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) ==
              BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
          | true => exact beq_iff_eq.mp hB
          | false =>
            have hT : (truncateBits IntWidth.i64
                (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
                BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) = true := by
              change (!(_ == _)) = true; rw [hB]; rfl
            rw [hT] at hTr; cases hTr
        refine ⟨_, hVal.symm, rfl, rfl, ?_⟩
        dsimp only
        rw [hEq]; exact hEq

private theorem refValid_u64_inv {m : MemoryState} {p : PtrVal}
    (h : refValidInMem m .shared (.int .i64 false) (.ptr p) = .ok ()) :
    ∃ (id : AllocId) (a : Allocation) (sv : ScalarVal),
      p.allocId = some id ∧
      findAllocation id m.allocations = some a ∧
      a.live = true ∧
      isInBounds a p.offsetBytes.toNat 8 = true ∧
      isAligned a p.offsetBytes.toNat 3 = true ∧
      decodeValV2 profileV2TargetEndian (.int .i64 false)
        ((a.bytes.drop p.offsetBytes.toNat).take 8) = .ok (some (.scalar sv)) ∧
      loadIndirectV2 m (.int .i64 false) ⟨id, p.offsetBytes.toNat⟩ =
        .ok (some (.scalar sv)) ∧
      sv.width = .i64 ∧ sv.signed = false ∧
      truncateBits .i64 sv.bits = sv.bits := by
  have hLay : layoutOfTyV2 (.int .i64 false) = some ⟨8, 3⟩ := rfl
  unfold refValidInMem at h
  dsimp only [isSupportedV2PointeeTy, isSizedNoRefV2Ty, isSupportedV2DataTy,
    isOverflowPairTy, isSupportedScalarOrUnitTy, isHeapHandleTyV2,
    Mutability.beq] at h
  rw [hLay] at h
  dsimp only at h
  cases hId : p.allocId with
  | none =>
    rw [hId] at h
    dsimp only [Nat.blt, Nat.ble] at h
    cases hZ : Nat.beq p.offsetBytes.toNat 0 <;> rw [hZ] at h <;> cases h
  | some id =>
    rw [hId] at h
    dsimp only at h
    cases hFind : findAllocation id m.allocations with
    | none => rw [hFind] at h; cases h
    | some a =>
      rw [hFind] at h
      dsimp only at h
      cases hLive : a.live with
      | false => rw [hLive] at h; cases h
      | true =>
        rw [hLive] at h
        cases hBnd : isInBounds a p.offsetBytes.toNat 8 with
        | false => rw [hBnd] at h; cases h
        | true =>
          rw [hBnd] at h
          cases hAl : isAligned a p.offsetBytes.toNat 3 with
          | false => rw [hAl] at h; cases h
          | true =>
            rw [hAl] at h
            cases hDec : decodeValV2 profileV2TargetEndian (.int .i64 false)
                ((a.bytes.drop p.offsetBytes.toNat).take 8) with
            | error k => rw [hDec] at h; cases h
            | ok optV =>
              rw [hDec] at h
              cases optV with
              | none => cases h
              | some v =>
                let ⟨sv, hV, hW, hS, hT⟩ := decodeVal_u64_is_scalar hDec
                subst hV
                have hLoad : loadIndirectV2 m (.int .i64 false)
                    ⟨id, p.offsetBytes.toNat⟩ = .ok (some (.scalar sv)) := by
                  unfold loadIndirectV2 readBytes
                  rw [hLay]; dsimp only
                  rw [hFind]; dsimp only
                  rw [hLive, hBnd, hAl]
                  change (match (if false = true then Except.error FaultKind.undefined
                      else Except.ok ((a.bytes.drop p.offsetBytes.toNat).take 8)) with
                    | Except.error k => Except.error k
                    | Except.ok bytes =>
                      decodeValV2 profileV2TargetEndian (.int .i64 false) bytes) =
                    Except.ok (some (.scalar sv))
                  exact hDec
                exact ⟨id, a, sv, rfl, hFind, hLive, hBnd, hAl, hDec, hLoad, hW, hS, hT⟩

private theorem checkValV2_u64_of_fields {sv : ScalarVal}
    (hW : sv.width = .i64) (hS : sv.signed = false)
    (hT : truncateBits .i64 sv.bits = sv.bits) :
    checkValV2 (.scalar sv) (.int .i64 false) = true := by
  unfold checkValV2 checkVal Val.ty? ScalarVal.wf
  dsimp only
  rw [hW, hS]
  change (match (if (truncateBits .i64 sv.bits == sv.bits) = true then
      some (MirTy.int IntWidth.i64 false) else none) with
    | some ty => MirTy.beq ty (MirTy.int IntWidth.i64 false)
    | none => false) = true
  rw [hT, beq_self_eq_true]; rfl

private theorem checkValV2_trunc_u64 (x : BitVec 128) :
    checkValV2 (.scalar ⟨.i64, false, truncateBits .i64 x⟩) (.int .i64 false) = true :=
  checkValV2_u64_of_fields rfl rfl (truncateBits_idem .i64 x)

private theorem read_deref_u64_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {m : MemoryState} {lid : LocalId}
    {p : PtrVal} {id : AllocId} {sv : ScalarVal}
    (hBTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (.ref .shared (.int .i64 false)))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.ptr p))))
    (hId : p.allocId = some id)
    (hLoad : loadIndirectV2 m (.int .i64 false) ⟨id, p.offsetBytes.toNat⟩ =
      .ok (some (.scalar sv))) :
    readPlaceV2 bodyLocals locals m false ⟨lid, [.deref]⟩ =
      .ok (.int .i64 false, some (.scalar sv), locals, m) := by
  unfold readPlaceV2
  rw [hBTy, hSlot]; dsimp only
  have hLay : layoutOfTyV2 (.int .i64 false) = some ⟨8, 3⟩ := rfl
  rw [hLay]; dsimp only
  rw [hId]; dsimp only
  rw [hLoad]; rfl

/-! ## Body 0: `ref_wrapping_ops` -/

private theorem body0_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.ptr p1, .ptr p2] =>
      match p1.allocId, p2.allocId with
      | some id1, some id2 =>
        match loadIndirectV2 (entryMemoryWithCaller q.callerMem)
            (.int .i64 false) ⟨id1, p1.offsetBytes.toNat⟩,
          loadIndirectV2 (entryMemoryWithCaller q.callerMem)
            (.int .i64 false) ⟨id2, p2.offsetBytes.toNat⟩ with
        | .ok (some (.scalar sv1)), .ok (some (.scalar sv2)) =>
          let addV : Val := .scalar ⟨.i64, false,
            truncateBits .i64 (bvOfInt 128 (decodeScalar sv1 + decodeScalar sv2))⟩
          let subV : Val := .scalar ⟨.i64, false,
            truncateBits .i64 (bvOfInt 128 (decodeScalar sv1 - decodeScalar sv2))⟩
          let mulV : Val := .scalar ⟨.i64, false,
            truncateBits .i64 (bvOfInt 128 (decodeScalar sv1 * decodeScalar sv2))⟩
          BehaviorV2 (entryProgForBody Captured.program 0) q
            (TerminalOut.returned
              ⟨.tuple [addV, subV, mulV], q.callerMem⟩)
        | _, _ => False
      | _, _ => False
    | _ => False := by
  have ⟨hCM, hArgs, hRefs, hDisj⟩ := hValid
  let ⟨v1, v2, hQ, hArg1, hArg2⟩ := checkArgsMatchV2_pair_inv hArgs
  let ⟨p1, hV1, _⟩ := val_ptr_of_check_ref_u64 hArg1
  let ⟨p2, hV2, _⟩ := val_ptr_of_check_ref_u64 hArg2
  subst hV1; subst hV2
  rw [hQ] at hArgs hRefs hDisj
  have ⟨hRefs1, hRefs2⟩ := refsValid2_elim hRefs
  have hR1 : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared (.int .i64 false) (.ptr p1) = .ok () := by
    unfold refsValidInMem at hRefs1
    cases h1 : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared (.int .i64 false) (.ptr p1) with
    | ok u => cases u; rfl
    | error k => rw [h1] at hRefs1; cases hRefs1
  have hR2 : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared (.int .i64 false) (.ptr p2) = .ok () := by
    unfold refsValidInMem at hRefs2
    cases h2 : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared (.int .i64 false) (.ptr p2) with
    | ok u => cases u; rfl
    | error k => rw [h2] at hRefs2; cases hRefs2
  let ⟨id1, _, sv1, hId1, _, _, _, _, _, hLoad1, hW1, hS1, hT1⟩ := refValid_u64_inv hR1
  let ⟨id2, _, sv2, hId2, _, _, _, _, _, hLoad2, hW2, hS2, hT2⟩ := refValid_u64_inv hR2
  have hChk1 := checkValV2_u64_of_fields hW1 hS1 hT1
  have hChk2 := checkValV2_u64_of_fields hW2 hS2 hT2
  let p := entryProgForBody Captured.program 0
  let m0 := entryMemoryWithCaller q.callerMem
  let addV : Val := .scalar ⟨.i64, false,
    truncateBits .i64 (bvOfInt 128 (decodeScalar sv1 + decodeScalar sv2))⟩
  let subV : Val := .scalar ⟨.i64, false,
    truncateBits .i64 (bvOfInt 128 (decodeScalar sv1 - decodeScalar sv2))⟩
  let mulV : Val := .scalar ⟨.i64, false,
    truncateBits .i64 (bvOfInt 128 (decodeScalar sv1 * decodeScalar sv2))⟩
  have hChkAdd := checkValV2_trunc_u64 (bvOfInt 128 (decodeScalar sv1 + decodeScalar sv2))
  have hChkSub := checkValV2_trunc_u64 (bvOfInt 128 (decodeScalar sv1 - decodeScalar sv2))
  have hChkMul := checkValV2_trunc_u64 (bvOfInt 128 (decodeScalar sv1 * decodeScalar sv2))
  have hInit : initStateV2 p q =
      .ok ⟨[⟨0, 0, 0,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold initStateV2
    rw [hCM, hQ]
    change (if false = true then Except.error FaultKind.unsupported
      else if false = true then _
      else if !checkArgsMatchV2 [.ptr p1, .ptr p2]
          (List.take Captured.body_0.argumentCount
            (List.drop 1 Captured.body_0.locals)) then _
      else if !refsValidInMemList m0
          (List.take Captured.body_0.argumentCount
            (List.drop 1 Captured.body_0.locals)) [.ptr p1, .ptr p2] ||
          !spansPairwiseDisjoint (valueAccessSpansList m0
            (List.take Captured.body_0.argumentCount
              (List.drop 1 Captured.body_0.locals)) [.ptr p1, .ptr p2]) then _
      else _) = _
    rw [hArgs, hRefs, hDisj]; rfl
  have hLoadStep : ∀ (bb : BasicBlock) (bbIdx stmtIdx srcLid dstLid : Nat) (ls : List LocalSlot)
      (srcP : PtrVal) (srcId : AllocId) (sv : ScalarVal) (ls' : List LocalSlot),
      Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks bbIdx = some bb →
      Trusted.MirSemantics.getElem? bb.statements stmtIdx =
        some (.assign ⟨dstLid, []⟩ (.use (.copy ⟨srcLid, [.deref]⟩))) →
      Trusted.MirSemantics.getElem? Captured.body_0.locals srcLid =
        some (.ref .shared (.int .i64 false)) →
      Trusted.MirSemantics.getElem? Captured.body_0.locals dstLid =
        some (.int .i64 false) →
      Trusted.MirSemantics.getElem? ls srcLid = some (.immediate (some (.ptr srcP))) →
      Trusted.MirSemantics.getElem? ls dstLid = some (.immediate none) →
      srcP.allocId = some srcId →
      loadIndirectV2 m0 (.int .i64 false) ⟨srcId, srcP.offsetBytes.toNat⟩ =
        .ok (some (.scalar sv)) →
      checkValV2 (.scalar sv) (.int .i64 false) = true →
      setElem? ls dstLid (.immediate (some (.scalar sv))) = some ls' →
      evalStepV2 p ⟨[⟨0, bbIdx, stmtIdx, ls, none, none, none⟩], q.callerMem, m0⟩ =
        .step ⟨[⟨0, bbIdx, stmtIdx + 1, ls', none, none, none⟩], q.callerMem, m0⟩ := by
    intro bb bbIdx stmtIdx srcLid dstLid ls srcP srcId sv ls' hBb hSt hSrcTy hDstTy
      hSrcSlot hDstSlot hSrcId hLd hChk hSet
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Trusted.MirSemantics.getElem?,
      activeFrameBody, attachCallers]
    rw [hBb]; dsimp only
    rw [hSt]; dsimp only [placeStaticTyV2, resolvePlaceDestV2]
    rw [hDstTy]; dsimp only [evalRvalueV2, evalOperandToSlotV2]
    rw [read_deref_u64_ok hSrcTy hSrcSlot hSrcId hLd]
    dsimp only [MirTy.beq, IntWidth.beq]
    change (match writePlaceDestV2 ls m0 (PlaceDestV2.local dstLid)
        (.int .i64 false) (.scalar sv) with
      | Except.error k => StepResult.fault k
      | Except.ok (locals2, mem2) =>
        (StepResult.step : State → StepResult State TerminalOut)
          ⟨[⟨0, bbIdx, stmtIdx + 1, locals2, none, none, none⟩], q.callerMem, mem2⟩) = _
    unfold writePlaceDestV2
    rw [hChk]; dsimp only
    rw [hDstSlot]; dsimp only
    rw [hSet]; rfl
  have hAddCall : evalBinOp .add (.scalar sv1) (.scalar sv2) = .ok addV := by
    unfold evalBinOp; dsimp only [BinOp.isShift]; rw [hW1, hW2, hS1, hS2]
    change (if ((_ || _) && false) = true then Except.error FaultKind.undefined
      else Except.ok addV) = Except.ok addV
    rw [Bool.and_false]; rfl
  have hSubCall : evalBinOp .sub (.scalar sv1) (.scalar sv2) = .ok subV := by
    unfold evalBinOp; dsimp only [BinOp.isShift]; rw [hW1, hW2, hS1, hS2]
    change (if ((_ || _) && false) = true then Except.error FaultKind.undefined
      else Except.ok subV) = Except.ok subV
    rw [Bool.and_false]; rfl
  have hMulCall : evalBinOp .mul (.scalar sv1) (.scalar sv2) = .ok mulV := by
    unfold evalBinOp; dsimp only [BinOp.isShift]; rw [hW1, hW2, hS1, hS2]
    change (if ((_ || _) && false) = true then Except.error FaultKind.undefined
      else Except.ok mulV) = Except.ok mulV
    rw [Bool.and_false]; rfl
  have hTermAdd :
      evalStepV2 p ⟨[⟨0, 0, 5,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate none, .immediate (some (.scalar sv1)), .immediate (some (.scalar sv2)),
         .dead, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 1, 0,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some addV), .immediate none, .immediate none,
         .dead, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_0,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq]
    change (if false = true then StepResult.fault FaultKind.unsupported else
      match evalBinOp .add (.scalar sv1) (.scalar sv2) with
      | Except.error k => StepResult.fault k
      | Except.ok resVal =>
        match writePlaceV2 Captured.body_0.locals
            [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
             .immediate none, .immediate none, .immediate none,
             .dead, .dead, .dead, .dead, .dead, .dead] m0 ⟨3, []⟩ (.int .i64 false) resVal with
        | Except.error k => StepResult.fault k
        | Except.ok (ls2, m2) =>
          (StepResult.step : State → StepResult State TerminalOut)
            ⟨[⟨0, 1, 0, ls2, none, none, none⟩], q.callerMem, m2⟩) = _
    rw [hAddCall]; dsimp only
    unfold writePlaceV2 writePlaceDestV2; dsimp only [resolvePlaceDestV2]
    rw [hChkAdd]; rfl
  have hTermSub :
      evalStepV2 p ⟨[⟨0, 1, 7,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some addV), .dead, .dead,
         .immediate none, .immediate (some (.scalar sv1)), .immediate (some (.scalar sv2)),
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 2, 0,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some addV), .dead, .dead,
         .immediate (some subV), .immediate none, .immediate none,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_0,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq]
    change (if false = true then StepResult.fault FaultKind.unsupported else
      match evalBinOp .sub (.scalar sv1) (.scalar sv2) with
      | Except.error k => StepResult.fault k
      | Except.ok resVal =>
        match writePlaceV2 Captured.body_0.locals
            [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
             .immediate (some addV), .dead, .dead,
             .immediate none, .immediate none, .immediate none,
             .dead, .dead, .dead] m0 ⟨6, []⟩ (.int .i64 false) resVal with
        | Except.error k => StepResult.fault k
        | Except.ok (ls2, m2) =>
          (StepResult.step : State → StepResult State TerminalOut)
            ⟨[⟨0, 2, 0, ls2, none, none, none⟩], q.callerMem, m2⟩) = _
    rw [hSubCall]; dsimp only
    unfold writePlaceV2 writePlaceDestV2; dsimp only [resolvePlaceDestV2]
    rw [hChkSub]; rfl
  have hTermMul :
      evalStepV2 p ⟨[⟨0, 2, 7,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some addV), .dead, .dead,
         .immediate (some subV), .dead, .dead,
         .immediate none, .immediate (some (.scalar sv1)), .immediate (some (.scalar sv2))],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 3, 0,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some addV), .dead, .dead,
         .immediate (some subV), .dead, .dead,
         .immediate (some mulV), .immediate none, .immediate none],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_0,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq]
    change (if false = true then StepResult.fault FaultKind.unsupported else
      match evalBinOp .mul (.scalar sv1) (.scalar sv2) with
      | Except.error k => StepResult.fault k
      | Except.ok resVal =>
        match writePlaceV2 Captured.body_0.locals
            [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
             .immediate (some addV), .dead, .dead,
             .immediate (some subV), .dead, .dead,
             .immediate none, .immediate none, .immediate none] m0 ⟨9, []⟩ (.int .i64 false) resVal with
        | Except.error k => StepResult.fault k
        | Except.ok (ls2, m2) =>
          (StepResult.step : State → StepResult State TerminalOut)
            ⟨[⟨0, 3, 0, ls2, none, none, none⟩], q.callerMem, m2⟩) = _
    rw [hMulCall]; dsimp only
    unfold writePlaceV2 writePlaceDestV2; dsimp only [resolvePlaceDestV2]
    rw [hChkMul]; rfl
  have hTupStep :
      evalStepV2 p ⟨[⟨0, 3, 2,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some addV), .dead, .dead,
         .immediate (some subV), .dead, .dead,
         .immediate (some mulV), .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 3, 3,
        [.immediate (some (.tuple [addV, subV, mulV])),
         .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate none, .dead, .dead,
         .immediate none, .dead, .dead,
         .immediate none, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    have hList : checkValV2List [addV, subV, mulV]
        [.int .i64 false, .int .i64 false, .int .i64 false] = true := by
      change (checkValV2 addV (.int .i64 false) &&
        (checkValV2 subV (.int .i64 false) &&
         (checkValV2 mulV (.int .i64 false) && true))) = true
      rw [hChkAdd, hChkSub, hChkMul]; rfl
    have hTup : checkValV2 (.tuple [addV, subV, mulV])
        (.tuple [.int .i64 false, .int .i64 false, .int .i64 false]) = true := hList
    change (match (if !checkValV2List [addV, subV, mulV]
          [.int .i64 false, .int .i64 false, .int .i64 false] then
          Except.error FaultKind.unsupported
        else
          Except.ok (Val.tuple [addV, subV, mulV],
            [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
             .immediate none, .dead, .dead,
             .immediate none, .dead, .dead,
             .immediate none, .dead, .dead], m0)) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, ls1, m1) =>
        match writePlaceDestV2 ls1 m1 (.local 0)
            (.tuple [.int .i64 false, .int .i64 false, .int .i64 false]) val with
        | Except.error k => StepResult.fault k
        | Except.ok (ls2, m2) =>
          (StepResult.step : State → StepResult State TerminalOut)
            ⟨[⟨0, 3, 3, ls2, none, none, none⟩], q.callerMem, m2⟩) = _
    rw [hList]
    change (match writePlaceDestV2
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate none, .dead, .dead,
         .immediate none, .dead, .dead,
         .immediate none, .dead, .dead] m0 (.local 0)
        (.tuple [.int .i64 false, .int .i64 false, .int .i64 false])
        (.tuple [addV, subV, mulV]) with
      | Except.error k => StepResult.fault k
      | Except.ok (ls2, m2) =>
        (StepResult.step : State → StepResult State TerminalOut)
          ⟨[⟨0, 3, 3, ls2, none, none, none⟩], q.callerMem, m2⟩) = _
    unfold writePlaceDestV2; rw [hTup]; rfl
  have hRuns : RunsV2 p
      (fun o => o = .returned ⟨.tuple [addV, subV, mulV], q.callerMem⟩)
      (stateV2 (frameV2 0 0 0
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead])
        q.callerMem m0) := by
    refine runsV2_step (s' := stateV2 (frameV2 0 0 1
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 0 2
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate none, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (hLoadStep _ 0 2 1 4 _ p1 id1 sv1 _ rfl rfl rfl rfl rfl rfl hId1 hLoad1 hChk1 rfl) ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 0 4
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate none, .immediate (some (.scalar sv1)), .immediate none,
       .dead, .dead, .dead, .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (hLoadStep _ 0 4 2 5 _ p2 id2 sv2 _ rfl rfl rfl rfl rfl rfl hId2 hLoad2 hChk2 rfl) ?_
    refine runsV2_step hTermAdd ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 1 1
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .immediate none, .dead,
       .dead, .dead, .dead, .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 1 2
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .dead, .dead, .dead, .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 1 3
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .immediate none, .dead, .dead, .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 1 4
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .immediate none, .immediate none, .dead, .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (hLoadStep _ 1 4 1 7 _ p1 id1 sv1 _ rfl rfl rfl rfl rfl rfl hId1 hLoad1 hChk1 rfl) ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 1 6
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .immediate none, .immediate (some (.scalar sv1)), .immediate none,
       .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (hLoadStep _ 1 6 2 8 _ p2 id2 sv2 _ rfl rfl rfl rfl rfl rfl hId2 hLoad2 hChk2 rfl) ?_
    refine runsV2_step hTermSub ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 2 1
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .immediate (some subV), .immediate none, .dead,
       .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 2 2
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .immediate (some subV), .dead, .dead,
       .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 2 3
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .immediate (some subV), .dead, .dead,
       .immediate none, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 2 4
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .immediate (some subV), .dead, .dead,
       .immediate none, .immediate none, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (hLoadStep _ 2 4 1 10 _ p1 id1 sv1 _ rfl rfl rfl rfl rfl rfl hId1 hLoad1 hChk1 rfl) ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 2 6
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .immediate (some subV), .dead, .dead,
       .immediate none, .immediate (some (.scalar sv1)), .immediate none])
      q.callerMem m0) rfl ?_
    refine runsV2_step (hLoadStep _ 2 6 2 11 _ p2 id2 sv2 _ rfl rfl rfl rfl rfl rfl hId2 hLoad2 hChk2 rfl) ?_
    refine runsV2_step hTermMul ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 3 1
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .immediate (some subV), .dead, .dead,
       .immediate (some mulV), .immediate none, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 3 2
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some addV), .dead, .dead,
       .immediate (some subV), .dead, .dead,
       .immediate (some mulV), .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step hTupStep ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 3 4
      [.immediate (some (.tuple [addV, subV, mulV])),
       .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate none, .dead, .dead,
       .immediate none, .dead, .dead,
       .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 3 5
      [.immediate (some (.tuple [addV, subV, mulV])),
       .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate none, .dead, .dead,
       .dead, .dead, .dead,
       .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    refine runsV2_step (s' := stateV2 (frameV2 0 3 6
      [.immediate (some (.tuple [addV, subV, mulV])),
       .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .dead, .dead, .dead,
       .dead, .dead, .dead,
       .dead, .dead, .dead])
      q.callerMem m0) rfl ?_
    exact runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
  have ⟨hWf, hBeh⟩ := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hWf, ?_⟩
  rw [hQ]; dsimp only
  rw [hId1, hId2]; dsimp only
  rw [hLoad1, hLoad2]
  exact hBeh

/-! ## Body 1: `ref_unchecked_add` -/

private theorem decodeScalar_u64 {sv : ScalarVal}
    (hW : sv.width = .i64) (hS : sv.signed = false)
    (hT : truncateBits .i64 sv.bits = sv.bits) :
    decodeScalar sv = Int.ofNat sv.bits.toNat := by
  unfold decodeScalar
  rw [hW, hS]
  change Int.ofNat (truncateBits .i64 sv.bits).toNat = Int.ofNat sv.bits.toNat
  rw [hT]

private theorem truncateBits_i64_bvOfInt_of_lt {n : Nat} (h : n < 2 ^ 64) :
    truncateBits .i64 (bvOfInt 128 (Int.ofNat n)) = bvOfInt 128 (Int.ofNat n) := by
  have hLt128 : n < 2 ^ 128 := Nat.lt_trans h (by decide)
  unfold truncateBits bvOfInt IntWidth.bitWidth
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hMod : Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 128)) = Int.ofNat n := by
    change Int.ofNat (n % 2 ^ 128) = Int.ofNat n
    rw [Nat.mod_eq_of_lt hLt128]
  change (BitVec.ofNat 128
      ((BitVec.ofNat 128 (Int.toNat (Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 128))))).toNat % 2 ^ 64)).toNat =
    (BitVec.ofNat 128 (Int.toNat (Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 128))))).toNat
  rw [hMod]
  change (BitVec.ofNat 128 ((BitVec.ofNat 128 n).toNat % 2 ^ 64)).toNat = (BitVec.ofNat 128 n).toNat
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt128,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hLt128]

private theorem body1_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q)
    (hSafe : Spec.uncheckedAddSafety q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    match q.args with
    | [.ptr p1, .ptr p2] =>
      match p1.allocId, p2.allocId with
      | some id1, some id2 =>
        match loadIndirectV2 (entryMemoryWithCaller q.callerMem)
            (.int .i64 false) ⟨id1, p1.offsetBytes.toNat⟩,
          loadIndirectV2 (entryMemoryWithCaller q.callerMem)
            (.int .i64 false) ⟨id2, p2.offsetBytes.toNat⟩ with
        | .ok (some (.scalar sv1)), .ok (some (.scalar sv2)) =>
          let sumV : Val := .scalar ⟨.i64, false,
            truncateBits .i64 (bvOfInt 128 (decodeScalar sv1 + decodeScalar sv2))⟩
          BehaviorV2 (entryProgForBody Captured.program 1) q
            (TerminalOut.returned ⟨sumV, q.callerMem⟩)
        | _, _ => False
      | _, _ => False
    | _ => False := by
  have ⟨hCM, hArgs, hRefs, hDisj⟩ := hValid
  let ⟨v1, v2, hQ, hArg1, hArg2⟩ := checkArgsMatchV2_pair_inv hArgs
  let ⟨p1, hV1, _⟩ := val_ptr_of_check_ref_u64 hArg1
  let ⟨p2, hV2, _⟩ := val_ptr_of_check_ref_u64 hArg2
  subst hV1; subst hV2
  rw [hQ] at hArgs hRefs hDisj
  have ⟨hRefs1, hRefs2⟩ := refsValid2_elim hRefs
  have hR1 : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared (.int .i64 false) (.ptr p1) = .ok () := by
    unfold refsValidInMem at hRefs1
    cases h1 : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared (.int .i64 false) (.ptr p1) with
    | ok u => cases u; rfl
    | error k => rw [h1] at hRefs1; cases hRefs1
  have hR2 : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared (.int .i64 false) (.ptr p2) = .ok () := by
    unfold refsValidInMem at hRefs2
    cases h2 : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared (.int .i64 false) (.ptr p2) with
    | ok u => cases u; rfl
    | error k => rw [h2] at hRefs2; cases hRefs2
  let ⟨id1, _, sv1, hId1, _, _, _, _, _, hLoad1, hW1, hS1, hT1⟩ := refValid_u64_inv hR1
  let ⟨id2, _, sv2, hId2, _, _, _, _, _, hLoad2, hW2, hS2, hT2⟩ := refValid_u64_inv hR2
  have hNoOvf : sv1.bits.toNat + sv2.bits.toNat < 2 ^ 64 := by
    unfold Spec.uncheckedAddSafety at hSafe
    rw [hQ] at hSafe; dsimp only at hSafe
    rw [hId1, hId2] at hSafe; dsimp only at hSafe
    rw [hLoad1, hLoad2] at hSafe
    exact hSafe
  have hChk1 := checkValV2_u64_of_fields hW1 hS1 hT1
  have hChk2 := checkValV2_u64_of_fields hW2 hS2 hT2
  let p := entryProgForBody Captured.program 1
  let m0 := entryMemoryWithCaller q.callerMem
  let sumV : Val := .scalar ⟨.i64, false,
    truncateBits .i64 (bvOfInt 128 (decodeScalar sv1 + decodeScalar sv2))⟩
  have hChkSum := checkValV2_trunc_u64 (bvOfInt 128 (decodeScalar sv1 + decodeScalar sv2))
  have hInit : initStateV2 p q =
      .ok ⟨[⟨1, 0, 0,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold initStateV2
    rw [hCM, hQ]
    change (if false = true then Except.error FaultKind.unsupported
      else if false = true then _
      else if !checkArgsMatchV2 [.ptr p1, .ptr p2]
          (List.take Captured.body_1.argumentCount
            (List.drop 1 Captured.body_1.locals)) then _
      else if !refsValidInMemList m0
          (List.take Captured.body_1.argumentCount
            (List.drop 1 Captured.body_1.locals)) [.ptr p1, .ptr p2] ||
          !spansPairwiseDisjoint (valueAccessSpansList m0
            (List.take Captured.body_1.argumentCount
              (List.drop 1 Captured.body_1.locals)) [.ptr p1, .ptr p2]) then _
      else _) = _
    rw [hArgs, hRefs, hDisj]; rfl
  have hStep1 :
      evalStepV2 p ⟨[⟨1, 0, 1,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate none, .dead],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨1, 0, 2,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some (.scalar sv1)), .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, activeFrameBody, attachCallers,
      placeStaticTyV2, resolvePlaceDestV2, evalRvalueV2, evalOperandToSlotV2]
    have hRd := read_deref_u64_ok
      (bodyLocals := Captured.body_1.locals)
      (locals := [.immediate none, .immediate (some (.ptr p1)),
        .immediate (some (.ptr p2)), .immediate none, .dead])
      (lid := 1) rfl rfl hId1 hLoad1
    dsimp only [Captured.body_1] at hRd
    rw [hRd]; dsimp only [MirTy.beq, IntWidth.beq]
    change (match writePlaceDestV2
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate none, .dead] m0 (.local 3) (.int .i64 false) (.scalar sv1) with
      | Except.error k => StepResult.fault k
      | Except.ok (ls2, m2) =>
        (StepResult.step : State → StepResult State TerminalOut)
          ⟨[⟨1, 0, 2, ls2, none, none, none⟩], q.callerMem, m2⟩) = _
    unfold writePlaceDestV2; rw [hChk1]; rfl
  have hStep3 :
      evalStepV2 p ⟨[⟨1, 0, 3,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some (.scalar sv1)), .immediate none],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨1, 0, 4,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some (.scalar sv1)), .immediate (some (.scalar sv2))],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, activeFrameBody, attachCallers,
      placeStaticTyV2, resolvePlaceDestV2, evalRvalueV2, evalOperandToSlotV2]
    have hRd := read_deref_u64_ok
      (bodyLocals := Captured.body_1.locals)
      (locals := [.immediate none, .immediate (some (.ptr p1)),
        .immediate (some (.ptr p2)), .immediate (some (.scalar sv1)), .immediate none])
      (lid := 2) rfl rfl hId2 hLoad2
    dsimp only [Captured.body_1] at hRd
    rw [hRd]; dsimp only [MirTy.beq, IntWidth.beq]
    change (match writePlaceDestV2
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some (.scalar sv1)), .immediate none] m0 (.local 4)
        (.int .i64 false) (.scalar sv2) with
      | Except.error k => StepResult.fault k
      | Except.ok (ls2, m2) =>
        (StepResult.step : State → StepResult State TerminalOut)
          ⟨[⟨1, 0, 4, ls2, none, none, none⟩], q.callerMem, m2⟩) = _
    unfold writePlaceDestV2; rw [hChk2]; rfl
  have hUncheckedCall : evalBinOp .addUnchecked (.scalar sv1) (.scalar sv2) = .ok sumV := by
    have hSum : decodeScalar sv1 + decodeScalar sv2 =
        Int.ofNat (sv1.bits.toNat + sv2.bits.toNat) := by
      rw [decodeScalar_u64 hW1 hS1 hT1, decodeScalar_u64 hW2 hS2 hT2]; rfl
    have hLt128 : sv1.bits.toNat + sv2.bits.toNat < 2 ^ 128 :=
      Nat.lt_trans hNoOvf (by decide)
    have hNotNeg : decide (Int.ofNat (sv1.bits.toNat + sv2.bits.toNat) < (0 : Int)) = false :=
      decide_eq_false (fun h => Nat.not_lt_zero _ (Int.ofNat_lt.mp h))
    have hNotGe : decide (Int.ofNat (sv1.bits.toNat + sv2.bits.toNat) ≥
        HPow.hPow (2 : Int) 128) = false :=
      decide_eq_false (fun h => Nat.not_le_of_gt hLt128 (Int.ofNat_le.mp h))
    have hNoLoss : (truncateBits .i64 (bvOfInt 128 (Int.ofNat (sv1.bits.toNat + sv2.bits.toNat))) !=
        bvOfInt 128 (Int.ofNat (sv1.bits.toNat + sv2.bits.toNat))) = false := by
      rw [truncateBits_i64_bvOfInt_of_lt hNoOvf]
      change (!(_ == _)) = false
      rw [beq_self_eq_true]; rfl
    unfold evalBinOp; dsimp only [BinOp.isShift]
    rw [hW1, hW2, hS1, hS2]
    unfold evalArithOp truncateScalar BinOp.isUnchecked BinOp.isOverflowing
    dsimp only [sumV]
    rw [hSum, hNotNeg, hNotGe, hNoLoss]; rfl
  have hTermUnchecked :
      evalStepV2 p ⟨[⟨1, 0, 4,
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate (some (.scalar sv1)), .immediate (some (.scalar sv2))],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨1, 1, 0,
        [.immediate (some sumV), .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .immediate none, .immediate none],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq]
    change (if false = true then StepResult.fault FaultKind.unsupported else
      match evalBinOp .addUnchecked (.scalar sv1) (.scalar sv2) with
      | Except.error k => StepResult.fault k
      | Except.ok resVal =>
        match writePlaceV2 Captured.body_1.locals
            [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
             .immediate none, .immediate none] m0 ⟨0, []⟩ (.int .i64 false) resVal with
        | Except.error k => StepResult.fault k
        | Except.ok (ls2, m2) =>
          (StepResult.step : State → StepResult State TerminalOut)
            ⟨[⟨1, 1, 0, ls2, none, none, none⟩], q.callerMem, m2⟩) = _
    rw [hUncheckedCall]; dsimp only
    unfold writePlaceV2 writePlaceDestV2; dsimp only [resolvePlaceDestV2]
    rw [hChkSum]; rfl
  have hRuns : RunsV2 p
      (fun o => o = .returned ⟨sumV, q.callerMem⟩)
      (stateV2 (frameV2 1 0 0
        [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
         .dead, .dead]) q.callerMem m0) :=
    runsV2_step (s' := stateV2 (frameV2 1 0 1
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate none, .dead]) q.callerMem m0) rfl <|
    runsV2_step hStep1 <|
    runsV2_step (s' := stateV2 (frameV2 1 0 3
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate (some (.scalar sv1)), .immediate none]) q.callerMem m0) rfl <|
    runsV2_step hStep3 <|
    runsV2_step hTermUnchecked <|
    runsV2_step (s' := stateV2 (frameV2 1 1 1
      [.immediate (some sumV), .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .immediate none, .dead]) q.callerMem m0) rfl <|
    runsV2_step (s' := stateV2 (frameV2 1 1 2
      [.immediate (some sumV), .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
       .dead, .dead]) q.callerMem m0) rfl <|
    runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
  have ⟨hWf, hBeh⟩ := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hWf, ?_⟩
  rw [hQ]; dsimp only
  rw [hId1, hId2]; dsimp only
  rw [hLoad1, hLoad2]
  exact hBeh

/-! ## Top-Level CrateTheoremV2 -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro defId body hGet
    cases defId with
    | zero =>
      injection hGet with hEq; subst hEq
      exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
        fun q hV _ => (body0_ok q hV).1⟩
    | succ d1 =>
      cases d1 with
      | zero =>
        injection hGet with hEq; subst hEq
        exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
          fun q hV hS => (body1_ok q hV (hS rfl)).1⟩
      | succ _ => cases hGet
  · refine ⟨⟨Captured.body_0, rfl, rfl, fun q hV => (body0_ok q hV).2⟩,
      ⟨Captured.body_1, rfl, rfl, fun q hV hS => (body1_ok q hV hS).2⟩⟩

end Proof
