-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem val_ptr_of_check_ref_unit {v : Val}
    (h : checkValV2 v (.ref .mut .unit) = true) :
    ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  cases v with
  | ptr p =>
    unfold checkValV2 at h
    cases hw : p.width <;> rw [hw] at h <;> try cases h
    exact ⟨p, rfl, hw⟩
  | boxPtr _ opt => cases opt <;> cases h
  | optionVal opt => cases opt <;> cases h
  | _ => cases h

private theorem val_u32_of_check {v : Val}
    (h : checkValV2 v (.int .i32 false) = true) :
    ∃ sv : ScalarVal, v = .scalar sv ∧ checkValV2 (.scalar sv) (.int .i32 false) = true := by
  cases v with
  | scalar sv => exact ⟨sv, rfl, h⟩
  | boxPtr _ opt => cases opt <;> cases h
  | optionVal opt => cases opt <;> cases h
  | _ => cases h

/-! ## Body 0: `make_unit` -/

private theorem body0_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    BehaviorV2 (entryProgForBody Captured.program 0) q
      (TerminalOut.returned ⟨.unit, q.callerMem⟩) := by
  have ⟨hCM, hArgs, _, _⟩ := hValid
  cases hQ : q.args with
  | cons _ _ => rw [hQ] at hArgs; cases hArgs
  | nil =>
    let p := entryProgForBody Captured.program 0
    let m0 := entryMemoryWithCaller q.callerMem
    let s0 : State :=
      stateV2 (frameV2 0 0 0 [.immediate (some .unit), .dead]) q.callerMem m0
    have hInit : initStateV2 p q = .ok s0 := by
      unfold initStateV2; rw [hCM, hQ]; rfl
    have hRuns : RunsV2 p (fun o => o = .returned ⟨.unit, q.callerMem⟩) s0 :=
      runsV2_step
        (s' := stateV2 (frameV2 0 0 1 [.immediate (some .unit), .immediate (some .unit)])
          q.callerMem m0) rfl <|
      runsV2_step
        (s' := stateV2 (frameV2 0 0 2 [.immediate (some .unit), .immediate (some .unit)])
          q.callerMem m0) rfl <|
      runsV2_step
        (s' := stateV2 (frameV2 0 0 3 [.immediate (some .unit), .immediate (some .unit)])
          q.callerMem m0) rfl <|
      runsV2_step
        (s' := stateV2 (frameV2 0 0 4 [.immediate (some .unit), .dead])
          q.callerMem m0) rfl <|
      runsV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
    exact wellFormed_and_behaviorV2_of_runsV2 hInit hRuns

/-! ## Body 1: `write_unit` -/

private theorem write_unit_deref_ok {m : MemoryState} {pv : PtrVal}
    (hRef : refValidInMem m .mut .unit (.ptr pv) = .ok ()) :
    writePlaceDestV2 [.immediate (some .unit), .immediate (some (.ptr pv))] m
      (.deref .unit ⟨0, 0⟩ pv) .unit .unit =
      .ok ([.immediate (some .unit), .immediate (some (.ptr pv))], m) := by
  have hLay : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl
  let ls : List LocalSlot := [.immediate (some .unit), .immediate (some (.ptr pv))]
  unfold refValidInMem at hRef
  dsimp only [isSupportedV2PointeeTy, isSizedNoRefV2Ty, isSupportedV2DataTy,
    isOverflowPairTy, isSupportedScalarOrUnitTy, isHeapHandleTyV2,
    Mutability.beq] at hRef
  rw [hLay] at hRef
  dsimp only at hRef
  cases hId : pv.allocId with
  | none =>
    rw [hId] at hRef
    dsimp only at hRef
    cases hZ : Nat.beq pv.offsetBytes.toNat 0 with
    | true => rw [hZ] at hRef; cases hRef
    | false =>
      rw [hZ] at hRef
      unfold writePlaceDestV2
      change (if false = true then Except.error FaultKind.unsupported else
        match pv.allocId with
        | none =>
          if (Nat.beq pv.offsetBytes.toNat 0 || false ||
              !Nat.beq (Nat.mod pv.offsetBytes.toNat 1) 0) = true then
            Except.error FaultKind.undefined
          else
            match encodeValV2 profileV2TargetEndian .unit .unit with
            | Except.error k => Except.error k
            | Except.ok [] => Except.ok (ls, m)
            | Except.ok (_ :: _) => Except.error FaultKind.unsupported
        | some _ => _) = Except.ok (ls, m)
      rw [hId, hZ]
      have hMod : Nat.mod pv.offsetBytes.toNat 1 = 0 := Nat.mod_one _
      rw [hMod]; rfl
  | some id =>
    rw [hId] at hRef
    dsimp only at hRef
    cases hFind : findAllocation id m.allocations with
    | none => rw [hFind] at hRef; cases hRef
    | some a =>
      rw [hFind] at hRef
      dsimp only at hRef
      cases hLive : a.live with
      | false => rw [hLive] at hRef; cases hRef
      | true =>
        rw [hLive] at hRef
        cases hBnd : isInBounds a pv.offsetBytes.toNat 0 with
        | false => rw [hBnd] at hRef; cases hRef
        | true =>
          rw [hBnd] at hRef
          cases hAl : isAligned a pv.offsetBytes.toNat 0 with
          | false => rw [hAl] at hRef; cases hRef
          | true =>
            rw [hAl] at hRef
            unfold writePlaceDestV2
            dsimp only
            rw [hId]; dsimp only
            rw [hFind]; dsimp only
            change (if false = true then Except.error FaultKind.undefined else
              match storeIndirectV2 m .unit ⟨id, pv.offsetBytes.toNat⟩ .unit with
              | Except.ok mem1 => Except.ok (ls, mem1)
              | Except.error k => Except.error k) = Except.ok (ls, m)
            have hStore : storeIndirectV2 m .unit ⟨id, pv.offsetBytes.toNat⟩ .unit = .ok m := by
              unfold storeIndirectV2 writeBytes
              rw [hLay]; dsimp only
              change (match findAllocation id m.allocations with
                | none => Except.error FaultKind.undefined
                | some alloc =>
                  if (!isAligned alloc pv.offsetBytes.toNat 0) = true then
                    Except.error FaultKind.undefined
                  else Except.ok m) = Except.ok m
              rw [hFind]; dsimp only; rw [hAl]; rfl
            rw [hStore]; rfl

private theorem body1_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    BehaviorV2 (entryProgForBody Captured.program 1) q
      (TerminalOut.returned ⟨.unit, q.callerMem⟩) := by
  have ⟨hCM, hArgs, hRefs, hDisj⟩ := hValid
  let ⟨v1, hQ, hArg1⟩ := checkArgsMatchV2_singleton_inv hArgs
  let ⟨pv, hV1, _⟩ := val_ptr_of_check_ref_unit hArg1
  subst hV1
  rw [hQ] at hArgs hRefs hDisj
  have hRefOk : refValidInMem (entryMemoryWithCaller q.callerMem) .mut .unit (.ptr pv) = .ok () := by
    dsimp only [refsValidInMemList, Captured.body_1, List.drop, List.take] at hRefs
    cases h1 : refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .mut .unit) (.ptr pv) with
    | false => rw [h1] at hRefs; cases hRefs
    | true =>
      unfold refsValidInMem at h1
      cases h2 : refValidInMem (entryMemoryWithCaller q.callerMem) .mut .unit (.ptr pv) with
      | ok u => cases u; rfl
      | error k => rw [h2] at h1; cases h1
  let p := entryProgForBody Captured.program 1
  let m0 := entryMemoryWithCaller q.callerMem
  let s0 : State :=
    stateV2 (frameV2 1 0 0 [.immediate (some .unit), .immediate (some (.ptr pv))])
      q.callerMem m0
  have hInit : initStateV2 p q = .ok s0 := by
    unfold initStateV2
    rw [hCM, hQ]
    change (if false = true then _ else if false = true then _
      else if !checkArgsMatchV2 [.ptr pv]
          (List.take Captured.body_1.argumentCount
            (List.drop 1 Captured.body_1.locals)) then _
      else if !refsValidInMemList m0
          (List.take Captured.body_1.argumentCount
            (List.drop 1 Captured.body_1.locals)) [.ptr pv] ||
          !spansPairwiseDisjoint (valueAccessSpansList m0
            (List.take Captured.body_1.argumentCount
              (List.drop 1 Captured.body_1.locals)) [.ptr pv]) then _
      else _) = _
    rw [hArgs, hRefs, hDisj]; rfl
  have hStep0 : evalStepV2 p s0 =
      .step (stateV2 (frameV2 1 0 1 [.immediate (some .unit), .immediate (some (.ptr pv))])
        q.callerMem m0) := by
    rw [evalStepV2_stmt rfl rfl rfl]
    unfold evalStatementV2
    dsimp only [Captured.body_1, Trusted.MirSemantics.getElem?, placeStaticTyV2,
      resolvePlaceDestV2, evalRvalueV2, layoutOfTyV2, layoutOfTy, isUnsizedTy,
      MirTy.beq, Mutability.beq]
    change (match writePlaceDestV2 [.immediate (some .unit), .immediate (some (.ptr pv))] m0
        (.deref .unit ⟨0, 0⟩ pv) .unit .unit with
      | Except.error k => StepResult.fault k
      | Except.ok (locals2, mem2) =>
        (StepResult.step : State → StepResult State TerminalOut)
          (stateV2 (frameV2 1 0 1 locals2) q.callerMem mem2)) = _
    rw [write_unit_deref_ok hRefOk]
  have hRuns : RunsV2 p (fun o => o = .returned ⟨.unit, q.callerMem⟩) s0 :=
    runsV2_step hStep0 <|
    runsV2_step
      (s' := stateV2 (frameV2 1 0 2 [.immediate (some .unit), .immediate (some (.ptr pv))])
        q.callerMem m0) rfl <|
    runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
  exact wellFormed_and_behaviorV2_of_runsV2 hInit hRuns

/-! ## Body 2: `pair_with_unit` -/

private theorem body2_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q ∧
    match q.args with
    | [.scalar sv] =>
      BehaviorV2 (entryProgForBody Captured.program 2) q
        (TerminalOut.returned ⟨.tuple [.scalar sv, .unit], q.callerMem⟩)
    | _ => False := by
  have ⟨hCM, hArgs, _, _⟩ := hValid
  let ⟨v1, hQ, hArg1⟩ := checkArgsMatchV2_singleton_inv hArgs
  let ⟨sv, hV1, hCheckSv⟩ := val_u32_of_check hArg1
  subst hV1
  rw [hQ] at hArgs
  let p := entryProgForBody Captured.program 2
  let m0 := entryMemoryWithCaller q.callerMem
  let s0 : State :=
    stateV2 (frameV2 2 0 0 [.immediate none, .immediate (some (.scalar sv)), .dead, .dead])
      q.callerMem m0
  have hInit : initStateV2 p q = .ok s0 := by
    unfold initStateV2
    rw [hCM, hQ]
    change (if false = true then _ else if false = true then _
      else if !checkArgsMatchV2 [.scalar sv]
          (List.take Captured.body_2.argumentCount
            (List.drop 1 Captured.body_2.locals)) then _
      else _) = _
    rw [hArgs]; rfl
  have hStep1 :
      evalStepV2 p (stateV2 (frameV2 2 0 1
        [.immediate none, .immediate (some (.scalar sv)), .immediate none, .dead])
        q.callerMem m0) =
      .step (stateV2 (frameV2 2 0 2
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate (some (.scalar sv)), .dead])
        q.callerMem m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hCheckSv rfl rfl)
  have hStep4 :
      evalStepV2 p (stateV2 (frameV2 2 0 4
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate (some (.scalar sv)), .immediate (some .unit)])
        q.callerMem m0) =
      .step (stateV2 (frameV2 2 0 5
        [.immediate (some (.tuple [.scalar sv, .unit])),
         .immediate (some (.scalar sv)), .immediate none, .immediate (some .unit)])
        q.callerMem m0) := by
    have hList : checkValV2List [.scalar sv, .unit] [.int .i32 false, .unit] = true := by
      change (checkValV2 (.scalar sv) (.int .i32 false) && true) = true
      rw [hCheckSv]; rfl
    have hTup : checkValV2 (.tuple [.scalar sv, .unit])
        (.tuple [.int .i32 false, .unit]) = true := hList
    refine evalStepV2_assign_local rfl rfl rfl rfl ?_
      (writePlaceDestV2_immediate_ok
        (locals := [.immediate none, .immediate (some (.scalar sv)),
          .immediate none, .immediate (some .unit)]) hTup rfl rfl)
    change (if !checkValV2List [.scalar sv, .unit] [.int .i32 false, .unit] then
        Except.error FaultKind.unsupported
      else
        Except.ok (Val.tuple [.scalar sv, .unit],
          [LocalSlot.immediate none, LocalSlot.immediate (some (.scalar sv)),
           LocalSlot.immediate none, LocalSlot.immediate (some .unit)], m0)) = _
    rw [hList]; rfl
  have hRuns : RunsV2 p
      (fun o => o = .returned ⟨.tuple [.scalar sv, .unit], q.callerMem⟩) s0 :=
    runsV2_step
      (s' := stateV2 (frameV2 2 0 1
        [.immediate none, .immediate (some (.scalar sv)), .immediate none, .dead])
        q.callerMem m0) rfl <|
    runsV2_step hStep1 <|
    runsV2_step
      (s' := stateV2 (frameV2 2 0 3
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate (some (.scalar sv)), .immediate (some .unit)])
        q.callerMem m0) rfl <|
    runsV2_step
      (s' := stateV2 (frameV2 2 0 4
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate (some (.scalar sv)), .immediate (some .unit)])
        q.callerMem m0) rfl <|
    runsV2_step hStep4 <|
    runsV2_step
      (s' := stateV2 (frameV2 2 0 6
        [.immediate (some (.tuple [.scalar sv, .unit])),
         .immediate (some (.scalar sv)), .immediate none, .dead])
        q.callerMem m0) rfl <|
    runsV2_step
      (s' := stateV2 (frameV2 2 0 7
        [.immediate (some (.tuple [.scalar sv, .unit])),
         .immediate (some (.scalar sv)), .dead, .dead])
        q.callerMem m0) rfl <|
    runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
  have ⟨hWf, hBeh⟩ := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hWf, ?_⟩
  rw [hQ]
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
          fun q hV _ => (body1_ok q hV).1⟩
      | succ d2 =>
        cases d2 with
        | zero =>
          injection hGet with hEq; subst hEq
          exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
            fun q hV _ => (body2_ok q hV).1⟩
        | succ _ => cases hGet
  · refine ⟨⟨Captured.body_0, rfl, rfl, fun q hV => (body0_ok q hV).2⟩,
      ⟨Captured.body_1, rfl, rfl, fun q hV => (body1_ok q hV).2⟩,
      ⟨Captured.body_2, rfl, rfl, fun q hV => (body2_ok q hV).2⟩⟩

end Proof
