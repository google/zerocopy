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

namespace Proof

open Trusted.MirAst Trusted.MirSemantics

private inductive ChainStepV2 (p : Program) :
    State → StepResult State TerminalOut → Prop where
  | base {s : State} {r : StepResult State TerminalOut}
      (h : evalStepV2 p s = r) : ChainStepV2 p s r
  | step {s s' : State} {r : StepResult State TerminalOut}
      (h : evalStepV2 p s = .step s')
      (rest : ChainStepV2 p s' r) : ChainStepV2 p s r

private def isStepResult : StepResult State TerminalOut → Bool
  | .step _ => true
  | _ => false

private theorem reachesV2_chainStepV2 {p : Program} {s₀ s : State}
    {r : StepResult State TerminalOut}
    (hNonStep : isStepResult r = false)
    (hChain : ChainStepV2 p s₀ r) (hReach : ReachesV2 p s₀ s) :
    ChainStepV2 p s r := by
  induction hReach with
  | refl => exact hChain
  | tail _ hStep ih =>
    cases ih with
    | base hEnd =>
      let ⟨_, _, hEval⟩ := hStep
      have hEval' : evalStepV2 p _ = .step _ := hEval
      rw [hEnd] at hEval'
      rw [hEval'] at hNonStep
      cases hNonStep
    | step hNext rest =>
      let ⟨_, _, hEval⟩ := hStep
      have hEval' : evalStepV2 p _ = .step _ := hEval
      rw [hNext] at hEval'
      injection hEval' with hEq
      subst hEq
      exact rest

private theorem chainStepV2_reaches {p : Program} {s : State}
    {r : StepResult State TerminalOut} (hChain : ChainStepV2 p s r) :
    ∃ s', ReachesV2 p s s' ∧ StepV2 p s' r := by
  induction hChain with
  | base h => exact ⟨_, ReachesV2.refl _, ⟨0, rfl, h⟩⟩
  | step h _ ih =>
    let ⟨s', hR, hEnd⟩ := ih
    have hTrans : ∀ {a b c : State},
        ReachesV2 p a b → ReachesV2 p b c → ReachesV2 p a c := by
      intro a b c hab hbc
      induction hbc with
      | refl => exact hab
      | tail _ hSt ih2 => exact ReachesV2.tail ih2 hSt
    exact ⟨s', hTrans (ReachesV2.tail (ReachesV2.refl _) ⟨0, rfl, h⟩) hR, hEnd⟩

private theorem wellFormed_and_behavior_of_chain {p : Program} {q : Query}
    {s₀ : State} {out : TerminalOut}
    (hInit : initStateV2 p q = .ok s₀)
    (hChain : ChainStepV2 p s₀ (.done out)) :
    WellFormedV2 p q ∧ BehaviorV2 p q out := by
  have hBeh : BehaviorV2 p q out := by
    unfold BehaviorV2 ReachesResultV2
    rw [hInit]
    exact chainStepV2_reaches hChain
  have hWf : WellFormedV2 p q := by
    refine ⟨⟨s₀, hInit, fun _ _ => ⟨0, rfl⟩⟩, fun k hFault => ?_⟩
    unfold ReachesResultV2 at hFault
    rw [hInit] at hFault
    let ⟨s, hReach, _, _, hEval⟩ := hFault
    cases reachesV2_chainStepV2 rfl hChain hReach with
    | base hDone =>
      have hEval' : evalStepV2 p s = .fault k := hEval
      rw [hDone] at hEval'
      cases hEval'
    | step hNext _ =>
      have hEval' : evalStepV2 p s = .fault k := hEval
      rw [hNext] at hEval'
      cases hEval'
  exact ⟨hWf, hBeh⟩

private theorem natNotElem_forall_ne {x : AllocId} :
    ∀ {l : List AllocId}, natNotElem x l = true → ∀ s ∈ l, x ≠ s
  | [], _, _, hs => by cases hs
  | l0 :: ls, hn, s, hs => by
    dsimp only [natNotElem] at hn
    cases hEq : Nat.beq x l0 with
    | true => rw [hEq] at hn; cases hn
    | false =>
      rw [hEq] at hn
      cases hs with
      | head _ => exact fun h => by rw [h, Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact natNotElem_forall_ne hn s hIn

private theorem findAllocation_in_valid_prefix {ext : List Allocation} :
    ∀ (seen : List AllocId) (pref : List Allocation),
      (∀ s ∈ seen, ∀ a ∈ pref, s ≠ a.allocId) →
      allocIdsValid seen pref = true →
      ∀ a ∈ pref, findAllocation a.allocId (pref ++ ext) = some a := by
  intro seen pref hSeen hVal a ha
  induction pref generalizing seen with
  | nil => cases ha
  | cons x xs ih =>
    dsimp only [allocIdsValid] at hVal
    cases h0 : Nat.beq x.allocId 0 with
    | true => rw [h0] at hVal; cases hVal
    | false =>
      rw [h0] at hVal
      cases hN : natNotElem x.allocId seen with
      | false => rw [hN] at hVal; cases hVal
      | true =>
        rw [hN] at hVal
        cases hB : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hB] at hVal; cases hVal
        | true =>
          rw [hB] at hVal
          cases hA : Nat.ble x.alignLog2 29 with
          | false => rw [hA] at hVal; cases hVal
          | true =>
            rw [hA] at hVal
            have hValidNotTail : ∀ y ∈ xs, x.allocId ≠ y.allocId := by
              have hAux : ∀ (sL : List AllocId) (ys : List Allocation),
                  x.allocId ∈ sL → allocIdsValid sL ys = true →
                  ∀ y ∈ ys, x.allocId ≠ y.allocId := by
                intro sL ys hInSL hV y hy hXY
                induction ys generalizing sL with
                | nil => cases hy
                | cons z zs ihZ =>
                  dsimp only [allocIdsValid] at hV
                  cases hz0 : Nat.beq z.allocId 0 with
                  | true => rw [hz0] at hV; cases hV
                  | false =>
                    rw [hz0] at hV
                    cases hzn : natNotElem z.allocId sL with
                    | false => rw [hzn] at hV; cases hV
                    | true =>
                      rw [hzn] at hV
                      cases hy with
                      | head _ =>
                        exact natNotElem_forall_ne hzn x.allocId hInSL hXY.symm
                      | tail _ hInZs =>
                        cases hzb : Nat.blt z.bytes.length isizeMaxBytes with
                        | false => rw [hzb] at hV; cases hV
                        | true =>
                          rw [hzb] at hV
                          cases hza : Nat.ble z.alignLog2 29 with
                          | false => rw [hza] at hV; cases hV
                          | true =>
                            rw [hza] at hV
                            exact ihZ (z.allocId :: sL)
                              (.tail z.allocId hInSL) hV hInZs
              exact hAux (x.allocId :: seen) xs (.head _) hVal
            cases ha with
            | head _ =>
              change (if Nat.beq a.allocId a.allocId then some a
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [Nat.beq_refl]; rfl
            | tail _ hInXs =>
              have hXNeA : Nat.beq x.allocId a.allocId = false := by
                cases hEq : Nat.beq x.allocId a.allocId with
                | false => rfl
                | true =>
                  exact absurd (Nat.eq_of_beq_eq_true hEq) (hValidNotTail a hInXs)
              change (if Nat.beq x.allocId a.allocId then some x
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [hXNeA]
              exact ih (x.allocId :: seen)
                (fun s hs y hy => by
                  cases hs with
                  | head _ => exact hValidNotTail y hy
                  | tail _ hInS => exact hSeen s hInS y (.tail x hy))
                hVal hInXs

private theorem natNotElem_false_of_mem {x : AllocId} :
    ∀ {l : List AllocId}, x ∈ l → natNotElem x l = false
  | [], h => by cases h
  | l0 :: ls, h => by
    dsimp only [natNotElem]
    cases hEq : Nat.beq x l0 with
    | true => rfl
    | false =>
      cases h with
      | head _ => rw [Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact natNotElem_false_of_mem hIn

private theorem allocId_mem_allocIdsOf {a : Allocation} :
    ∀ {l : List Allocation}, a ∈ l → a.allocId ∈ allocIdsOf l
  | [], h => by cases h
  | b :: rest, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hIn => exact .tail _ (allocId_mem_allocIdsOf hIn)

private theorem calleeLive_caller (fIds : List AllocId)
    (cm : List Allocation) :
    ∀ l : List Allocation, (∀ a ∈ l, a ∈ cm) →
      calleeLiveAllocations (allocIdsOf cm) fIds l = []
  | [], _ => rfl
  | a :: rest, h => by
    change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId (allocIdsOf cm) &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations (allocIdsOf cm) fIds rest
      else calleeLiveAllocations (allocIdsOf cm) fIds rest) = []
    rw [natNotElem_false_of_mem (allocId_mem_allocIdsOf (h a (.head rest)))]
    rw [Bool.and_false, Bool.false_and]
    exact calleeLive_caller fIds cm rest (fun b hb => h b (.tail a hb))

private theorem extractReturnMemoryV2_entry {cm : CallerMemory}
    {locals : List LocalSlot} (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals = cm := by
  cases cm with
  | mk allocs =>
    have hFind := findAllocation_in_valid_prefix (ext := []) [] allocs
      (fun _ hs => by cases hs) hCM
    have hLoop : ∀ xs : List Allocation,
        (∀ a ∈ xs, findAllocation a.allocId allocs = some a) →
        extractCallerAllocations (entryMemoryWithCaller ⟨allocs⟩) xs = xs := by
      intro xs hF
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        dsimp only [extractCallerAllocations, entryMemoryWithCaller]
        rw [hF y (.head ys)]
        exact congrArg (y :: ·) (ih (fun a ha => hF a (.tail y ha)))
    have hFind' : ∀ a ∈ allocs, findAllocation a.allocId allocs = some a := by
      intro a ha
      have h := hFind a ha
      rw [List.append_nil] at h
      exact h
    unfold extractReturnMemoryV2 extractCallerMemory
    rw [hLoop allocs hFind']
    change CallerMemory.mk (allocs ++ calleeLiveAllocations (allocIdsOf allocs)
      (frameLocalAllocIds locals) allocs) = CallerMemory.mk allocs
    rw [calleeLive_caller _ allocs allocs (fun _ h => h), List.append_nil]

private theorem checkArgs_len1 {args : List Val} {t1 : MirTy}
    (h : checkArgsMatchV2 args [t1] = true) :
    ∃ v1 : Val, args = [v1] ∧ checkValV2 v1 t1 = true := by
  cases args with
  | nil => cases h
  | cons v1 rest1 =>
    cases rest1 with
    | cons _ _ =>
      dsimp only [checkArgsMatchV2] at h
      cases h1 : checkValV2 v1 t1 <;> rw [h1] at h <;> cases h
    | nil =>
      dsimp only [checkArgsMatchV2] at h
      cases h1 : checkValV2 v1 t1 with
      | false => rw [h1] at h; cases h
      | true => exact ⟨v1, rfl, h1⟩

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
      ⟨[⟨0, 0, 0, [.immediate (some .unit), .dead], none, none, none⟩], q.callerMem, m0⟩
    have hInit : initStateV2 p q = .ok s0 := by
      unfold initStateV2; rw [hCM, hQ]; rfl
    have hChain : ChainStepV2 p s0
        (.done (.returned ⟨.unit, q.callerMem⟩)) := by
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 0, 1, [.immediate (some .unit), .immediate (some .unit)], none, none, none⟩],
          q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 0, 2, [.immediate (some .unit), .immediate (some .unit)],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 0, 3, [.immediate (some .unit), .immediate (some .unit)],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 0, 4, [.immediate (some .unit), .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      apply ChainStepV2.base
      unfold evalStepV2 evalTerminatorV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_0,
        Trusted.MirSemantics.getElem?, List.length, Nat.beq,
        hasEscapingRodataPtr, ptrOrRefAllocIds, anyRodataAllocId,
        refsStayInCallerMem, refAllocIds, refsValidInMem,
        refAccessSpans, spansPairwiseDisjoint]
      rw [extractReturnMemoryV2_entry hCM]; rfl
    exact wellFormed_and_behavior_of_chain hInit hChain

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
  let ⟨v1, hQ, hArg1⟩ := checkArgs_len1 hArgs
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
    ⟨[⟨1, 0, 0, [.immediate (some .unit), .immediate (some (.ptr pv))], none, none, none⟩],
      q.callerMem, m0⟩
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
          !spansPairwiseDisjoint (refAccessSpansList
            (List.take Captured.body_1.argumentCount
              (List.drop 1 Captured.body_1.locals)) [.ptr pv]) then _
      else _) = _
    rw [hArgs, hRefs, hDisj]; rfl
  have hStep0 : evalStepV2 p s0 =
      .step ⟨[⟨1, 0, 1, [.immediate (some .unit), .immediate (some (.ptr pv))],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold evalStepV2 evalStatementV2
    dsimp only [p, s0, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2,
      evalRvalueV2, layoutOfTyV2, layoutOfTy, isUnsizedTy, MirTy.beq,
      Mutability.beq]
    change (match writePlaceDestV2 [.immediate (some .unit), .immediate (some (.ptr pv))] m0
        (.deref .unit ⟨0, 0⟩ pv) .unit .unit with
      | Except.error k => StepResult.fault k
      | Except.ok (locals2, mem2) =>
        (StepResult.step : State → StepResult State TerminalOut)
          ⟨[⟨1, 0, 1, locals2, none, none, none⟩], q.callerMem, mem2⟩) = _
    rw [write_unit_deref_ok hRefOk]
  have hChain : ChainStepV2 p s0 (.done (.returned ⟨.unit, q.callerMem⟩)) := by
    refine ChainStepV2.step hStep0 ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 0, 2, [.immediate (some .unit), .immediate (some (.ptr pv))],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    apply ChainStepV2.base
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq,
      hasEscapingRodataPtr, ptrOrRefAllocIds, anyRodataAllocId,
      refsStayInCallerMem, refAllocIds, refsValidInMem,
      refAccessSpans, spansPairwiseDisjoint]
    rw [extractReturnMemoryV2_entry hCM]; rfl
  exact wellFormed_and_behavior_of_chain hInit hChain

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
  let ⟨v1, hQ, hArg1⟩ := checkArgs_len1 hArgs
  let ⟨sv, hV1, hCheckSv⟩ := val_u32_of_check hArg1
  subst hV1
  rw [hQ] at hArgs
  let p := entryProgForBody Captured.program 2
  let m0 := entryMemoryWithCaller q.callerMem
  let s0 : State :=
    ⟨[⟨2, 0, 0, [.immediate none, .immediate (some (.scalar sv)), .dead, .dead],
      none, none, none⟩], q.callerMem, m0⟩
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
      evalStepV2 p ⟨[⟨2, 0, 1,
        [.immediate none, .immediate (some (.scalar sv)), .immediate none, .dead],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨2, 0, 2,
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate (some (.scalar sv)), .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    change (match writePlaceDestV2
        [.immediate none, .immediate (some (.scalar sv)), .immediate none, .dead]
        m0 (.local 2) (.int .i32 false) (.scalar sv) with
      | Except.error k => StepResult.fault k
      | Except.ok (ls, m') =>
        (StepResult.step : State → StepResult State TerminalOut)
          ⟨[⟨2, 0, 2, ls, none, none, none⟩], q.callerMem, m'⟩) = _
    unfold writePlaceDestV2; rw [hCheckSv]; rfl
  have hStep4 :
      evalStepV2 p ⟨[⟨2, 0, 4,
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate (some (.scalar sv)), .immediate (some .unit)],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨2, 0, 5,
        [.immediate (some (.tuple [.scalar sv, .unit])),
         .immediate (some (.scalar sv)), .immediate none, .immediate (some .unit)],
        none, none, none⟩], q.callerMem, m0⟩ := by
    change (match (if !checkValV2List [.scalar sv, .unit] [.int .i32 false, .unit] then
          Except.error FaultKind.unsupported
        else
          Except.ok (Val.tuple [.scalar sv, .unit],
            [.immediate none, .immediate (some (.scalar sv)),
             .immediate none, .immediate (some .unit)], m0)) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, locals1, mem1) =>
        match writePlaceDestV2 locals1 mem1 (.local 0)
            (.tuple [.int .i32 false, .unit]) val with
        | Except.error k => StepResult.fault k
        | Except.ok (locals2, mem2) =>
          (StepResult.step : State → StepResult State TerminalOut)
            ⟨[⟨2, 0, 5, locals2, none, none, none⟩], q.callerMem, mem2⟩) = _
    have hList : checkValV2List [.scalar sv, .unit] [.int .i32 false, .unit] = true := by
      change (checkValV2 (.scalar sv) (.int .i32 false) && true) = true
      rw [hCheckSv]; rfl
    have hTup : checkValV2 (.tuple [.scalar sv, .unit])
        (.tuple [.int .i32 false, .unit]) = true := by
      change checkValV2List [.scalar sv, .unit] [.int .i32 false, .unit] = true
      exact hList
    rw [hList]
    change (match writePlaceDestV2
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate none, .immediate (some .unit)] m0 (.local 0)
        (.tuple [.int .i32 false, .unit]) (.tuple [.scalar sv, .unit]) with
      | Except.error k => StepResult.fault k
      | Except.ok (locals2, mem2) =>
        (StepResult.step : State → StepResult State TerminalOut)
          ⟨[⟨2, 0, 5, locals2, none, none, none⟩], q.callerMem, mem2⟩) = _
    unfold writePlaceDestV2; rw [hTup]; rfl
  have hChain : ChainStepV2 p s0
      (.done (.returned ⟨.tuple [.scalar sv, .unit], q.callerMem⟩)) := by
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 0, 1,
        [.immediate none, .immediate (some (.scalar sv)), .immediate none, .dead],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step hStep1 ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 0, 3,
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate (some (.scalar sv)), .immediate (some .unit)],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 0, 4,
        [.immediate none, .immediate (some (.scalar sv)),
         .immediate (some (.scalar sv)), .immediate (some .unit)],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step hStep4 ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 0, 6,
        [.immediate (some (.tuple [.scalar sv, .unit])),
         .immediate (some (.scalar sv)), .immediate none, .dead],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 0, 7,
        [.immediate (some (.tuple [.scalar sv, .unit])),
         .immediate (some (.scalar sv)), .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    apply ChainStepV2.base
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_2,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq,
      hasEscapingRodataPtr, ptrOrRefAllocIds, ptrOrRefAllocIdsList,
      anyRodataAllocId, refsStayInCallerMem, refAllocIds, refAllocIdsList,
      refsValidInMem, refsValidInMemList, refAccessSpans, refAccessSpansList,
      spansPairwiseDisjoint]
    rw [extractReturnMemoryV2_entry hCM]; rfl
  have ⟨hWf, hBeh⟩ := wellFormed_and_behavior_of_chain hInit hChain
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
