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
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Step, Prefix-Memory & CallerMemory Helpers -/

private theorem natBeq_add_left (n i j : Nat) :
    Nat.beq (n + i) (n + j) = Nat.beq i j := by
  cases h : Nat.beq i j with
  | true => rw [Nat.eq_of_beq_eq_true h, Nat.beq_refl]
  | false =>
    cases h2 : Nat.beq (n + i) (n + j) with
    | false => rfl
    | true =>
      have hIJ := Nat.add_left_cancel (Nat.eq_of_beq_eq_true h2)
      rw [hIJ, Nat.beq_refl] at h
      cases h

private theorem natBeq_add_ne (nid i j : Nat) (h : Nat.beq i j = false) :
    Nat.beq (nid + i) (nid + j) = false := by
  rw [natBeq_add_left, h]

private theorem natBeq_add_eq (nid i j : Nat) (h : Nat.beq i j = true) :
    Nat.beq (nid + i) (nid + j) = true := by
  rw [natBeq_add_left, h]

private theorem ite_bool_false {α : Type} (c : Bool) {a b : α}
    (h : c = false) :
    (if c = true then a else b) = b := by
  rw [h]; rfl

private theorem ite_bool_true {α : Type} (c : Bool) {a b : α}
    (h : c = true) :
    (if c = true then a else b) = a := by
  rw [h]; rfl

private theorem findAllocation_append_of_lt {id : AllocId}
    {pref ext : List Allocation}
    (hLt : ∀ a ∈ pref, a.allocId < id) :
    findAllocation id (pref ++ ext) = findAllocation id ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x.allocId id then some x
        else findAllocation id (xs ++ ext)) =
      findAllocation id ext
    have hNe : Nat.beq x.allocId id = false := by
      cases hEq : Nat.beq x.allocId id with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hEq)
          (Nat.ne_of_lt (hLt x (.head xs)))
    rw [hNe]
    exact ih (fun a ha => hLt a (.tail x ha))

private theorem replaceAllocation_append_of_lt {a' : Allocation}
    {pref ext : List Allocation}
    (hLt : ∀ a ∈ pref, a.allocId < a'.allocId) :
    replaceAllocation a' (pref ++ ext) =
      pref ++ replaceAllocation a' ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x.allocId a'.allocId then a' :: (xs ++ ext)
        else x :: replaceAllocation a' (xs ++ ext)) =
      x :: (xs ++ replaceAllocation a' ext)
    have hNe : Nat.beq x.allocId a'.allocId = false := by
      cases hEq : Nat.beq x.allocId a'.allocId with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hEq)
          (Nat.ne_of_lt (hLt x (.head xs)))
    rw [hNe]
    exact congrArg (x :: ·) (ih (fun a ha => hLt a (.tail x ha)))

private theorem findAllocation_cons_ne {id : AllocId} {x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId id = false) :
    findAllocation id (x :: xs) = findAllocation id xs := by
  change (if Nat.beq x.allocId id = true then some x
    else findAllocation id xs) = findAllocation id xs
  rw [h]; rfl

private theorem findAllocation_cons_eq {id : AllocId} {x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId id = true) :
    findAllocation id (x :: xs) = some x := by
  change (if Nat.beq x.allocId id = true then some x
    else findAllocation id xs) = some x
  rw [h]; rfl

private theorem replaceAllocation_cons_ne {a' x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId a'.allocId = false) :
    replaceAllocation a' (x :: xs) = x :: replaceAllocation a' xs := by
  change (if Nat.beq x.allocId a'.allocId = true then a' :: xs
    else x :: replaceAllocation a' xs) = x :: replaceAllocation a' xs
  rw [h]; rfl

private theorem replaceAllocation_cons_eq {a' x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId a'.allocId = true) :
    replaceAllocation a' (x :: xs) = a' :: xs := by
  change (if Nat.beq x.allocId a'.allocId = true then a' :: xs
    else x :: replaceAllocation a' xs) = a' :: xs
  rw [h]; rfl

private theorem maxAllocId_ge (a : Allocation) :
    ∀ allocs : List Allocation,
      a ∈ allocs → a.allocId ≤ maxAllocId allocs
  | [], h => by cases h
  | x :: xs, h => by
    cases h with
    | head _ =>
      dsimp only [maxAllocId]
      exact Nat.le_max_left _ _
    | tail _ hIn =>
      dsimp only [maxAllocId]
      exact Nat.le_trans (maxAllocId_ge a xs hIn) (Nat.le_max_right _ _)

private theorem mem_lt_entryNextAllocId (cm : CallerMemory) (k : Nat) :
    ∀ a ∈ cm.allocations,
      a.allocId < (entryMemoryWithCaller cm).nextAllocId + k := by
  intro a ha
  have h1 : a.allocId < maxAllocId cm.allocations + 1 :=
    Nat.lt_succ_of_le (maxAllocId_ge a cm.allocations ha)
  have h2 : maxAllocId cm.allocations + 1 ≤
      (entryMemoryWithCaller cm).nextAllocId := by
    dsimp only [entryMemoryWithCaller]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_max_left _ _))
      (Nat.le_max_right _ _)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) (Nat.le_add_right _ k)

private theorem findAllocation_append_nid {cm : CallerMemory}
    {ext : List Allocation} (k : Nat) :
    findAllocation ((entryMemoryWithCaller cm).nextAllocId + k)
        (cm.allocations ++ ext) =
      findAllocation ((entryMemoryWithCaller cm).nextAllocId + k) ext :=
  findAllocation_append_of_lt (mem_lt_entryNextAllocId cm k)

private theorem replaceAllocation_append_nid {cm : CallerMemory}
    {a' : Allocation} {ext : List Allocation} {k : Nat}
    (hId : a'.allocId = (entryMemoryWithCaller cm).nextAllocId + k) :
    replaceAllocation a' (cm.allocations ++ ext) =
      cm.allocations ++ replaceAllocation a' ext :=
  replaceAllocation_append_of_lt
    (fun x hx => hId ▸ mem_lt_entryNextAllocId cm k x hx)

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
              rw [Nat.beq_refl]
              rfl
            | tail _ hInXs =>
              have hXNeA : Nat.beq x.allocId a.allocId = false := by
                cases hEq : Nat.beq x.allocId a.allocId with
                | false => rfl
                | true =>
                  exact absurd (Nat.eq_of_beq_eq_true hEq)
                    (hValidNotTail a hInXs)
              change (if Nat.beq x.allocId a.allocId then some x
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [hXNeA]
              exact ih (x.allocId :: seen)
                (fun s hs y hy => by
                  cases hs with
                  | head _ => exact hValidNotTail y hy
                  | tail _ hInS => exact hSeen s hInS y (.tail x hy))
                hVal hInXs

private theorem extractCallerMemory_append_eq {cm : CallerMemory}
    {nid' : Nat} {ext : List Allocation}
    (hCM : validCallerMemory cm = true) :
    extractCallerMemory cm ⟨nid', cm.allocations ++ ext⟩ = cm := by
  cases cm with
  | mk allocs =>
    have hFind := findAllocation_in_valid_prefix (ext := ext) [] allocs
      (fun _ hs => by cases hs) hCM
    have hLoop : ∀ xs : List Allocation,
        (∀ a ∈ xs, findAllocation a.allocId (allocs ++ ext) = some a) →
        extractCallerAllocations ⟨nid', allocs ++ ext⟩ xs = xs := by
      intro xs hF
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        dsimp only [extractCallerAllocations]
        rw [hF y (.head ys)]
        exact congrArg (y :: ·) (ih (fun a ha => hF a (.tail y ha)))
    dsimp only [extractCallerMemory]
    rw [hLoop allocs hFind]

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

private theorem calleeLive_append (cIds fIds : List AllocId) :
    ∀ l1 l2 : List Allocation,
      calleeLiveAllocations cIds fIds (l1 ++ l2) =
        calleeLiveAllocations cIds fIds l1 ++
          calleeLiveAllocations cIds fIds l2
  | [], _ => rfl
  | a :: rest, l2 => by
    change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds (rest ++ l2)
      else calleeLiveAllocations cIds fIds (rest ++ l2)) =
      (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds rest
      else calleeLiveAllocations cIds fIds rest) ++
        calleeLiveAllocations cIds fIds l2
    cases (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
        natNotElem a.allocId fIds) with
    | true =>
      exact congrArg (a :: ·) (calleeLive_append cIds fIds rest l2)
    | false =>
      exact calleeLive_append cIds fIds rest l2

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

private theorem calleeLive_cons_dead {cIds fIds : List AllocId}
    {a : Allocation} {rest : List Allocation}
    (hLive : a.live = false) :
    calleeLiveAllocations cIds fIds (a :: rest) =
      calleeLiveAllocations cIds fIds rest := by
  change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
      natNotElem a.allocId fIds) = true then
      a :: calleeLiveAllocations cIds fIds rest
    else calleeLiveAllocations cIds fIds rest) = _
  rw [hLive]; rfl

/-- On return from memory `cm ++ ext`, the caller-visible memory is `cm`
followed by the live callee allocations in `ext`. -/
private theorem extractReturnMemoryV2_append {cm : CallerMemory}
    {nid' : Nat} {ext : List Allocation} {locals : List LocalSlot}
    (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm ⟨nid', cm.allocations ++ ext⟩ locals =
      ⟨cm.allocations ++ calleeLiveAllocations (allocIdsOf cm.allocations)
        (frameLocalAllocIds locals) ext⟩ := by
  unfold extractReturnMemoryV2
  rw [extractCallerMemory_append_eq hCM]
  rw [calleeLive_append, calleeLive_caller _ cm.allocations cm.allocations
    (fun _ h => h)]
  rfl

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

private theorem chainStepV2_reachesResultV2 {p : Program} {s : State}
    {r : StepResult State TerminalOut}
    (hChain : ChainStepV2 p s r) :
    ∃ sEnd, ReachesV2 p s sEnd ∧ StepV2 p sEnd r := by
  induction hChain with
  | @base sEnd r h => exact ⟨sEnd, .refl sEnd, ⟨0, rfl, h⟩⟩
  | @step s s' r h _ ih =>
    let ⟨sEnd, hRest, hEnd⟩ := ih
    exact ⟨sEnd, ReachesV2.head ⟨0, rfl, h⟩ hRest, hEnd⟩

private theorem spec_and_behaviorV2_of_chainStep {p : Program} {q : Query}
    {s₀ : State} {out : TerminalOut}
    (hInit : initStateV2 p q = .ok s₀)
    (hChain : ChainStepV2 p s₀ (.done out)) :
    WellFormedV2 p q ∧ BehaviorV2 p q out := by
  have hNon : isStepResult (.done out) = false := rfl
  refine ⟨⟨⟨s₀, hInit, fun _ _ => ⟨0, rfl⟩⟩, ?_⟩, ?_⟩
  · intro k hFault
    unfold ReachesResultV2 at hFault
    rw [hInit] at hFault
    let ⟨s, hReach, _, _, hEval⟩ := hFault
    have hEval' : evalStepV2 p s = .fault k := hEval
    cases reachesV2_chainStepV2 hNon hChain hReach with
    | base hDone => rw [hDone] at hEval'; cases hEval'
    | step hStep _ => rw [hStep] at hEval'; cases hEval'
  · unfold BehaviorV2 ReachesResultV2
    rw [hInit]
    exact chainStepV2_reachesResultV2 hChain

/-! ## O(1) Small-Step, Memory, and Contract Helpers -/

private theorem getElem_statements_length_none {α : Type} :
    ∀ xs : List α, Trusted.MirSemantics.getElem? xs xs.length = none
  | [] => rfl
  | _ :: rest => getElem_statements_length_none rest

private theorem evalStepV2_stmt {p : Program} {s : State} {frame : FrameState}
    {body : Body} {bb : BasicBlock} {stmt : StatementKind}
    (hF : s.frames = [frame])
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt :
      Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = some stmt) :
    evalStepV2 p s = evalStatementV2 body frame s.mem s.callerMem stmt := by
  unfold evalStepV2; rw [hF]; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hSt]; rfl

private theorem evalStepV2_term {p : Program} {s : State} {frame : FrameState}
    {body : Body} {bb : BasicBlock}
    (hF : s.frames = [frame])
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hNC : (match bb.terminator with
      | .call _ _ _ _ _ | .callNe _ _ _ _ _ => false
      | _ => true) = true) :
    evalStepV2 p s =
      evalTerminatorV2 body bb frame s.mem s.callerMem p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
  unfold evalStepV2; rw [hF]; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hEnd, getElem_statements_length_none]
  simp only [Nat.beq_refl]
  cases hT : bb.terminator <;> rw [hT] at hNC <;>
    first | rfl | (simp at hNC)

private theorem readBytes_ok {m : MemoryState} {place : MemPlace}
    {size alignLog2 : Nat} {a : Allocation}
    (hSz : Nat.beq size 0 = false)
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hBounds : isInBounds a place.offset size = true)
    (hAlign : isAligned a place.offset alignLog2 = true) :
    readBytes m place size alignLog2 =
      .ok ((a.bytes.drop place.offset).take size) := by
  unfold readBytes
  rw [hFind]; dsimp only
  rw [ite_bool_false (Nat.beq size 0) hSz]
  rw [ite_bool_false
    (!a.live || !isInBounds a place.offset size ||
      !isAligned a place.offset alignLog2)
    (by rw [hLive, hBounds, hAlign]; rfl)]

private theorem writeBytes_ok {m : MemoryState} {place : MemPlace}
    {alignLog2 : Nat} {bs : List AllocByte} (a : Allocation)
    (hBs : Nat.beq bs.length 0 = false)
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hBounds : isInBounds a place.offset bs.length = true)
    (hAlign : isAligned a place.offset alignLog2 = true)
    (hMut : a.mutability = .mut) :
    writeBytes m place alignLog2 bs =
      .ok ⟨m.nextAllocId, replaceAllocation
        ⟨a.allocId, a.alignLog2, a.mutability,
          a.bytes.take place.offset ++ bs ++
            a.bytes.drop (place.offset + bs.length),
          a.live⟩
        m.allocations⟩ := by
  unfold writeBytes
  rw [hFind]; dsimp only
  rw [ite_bool_false (Nat.beq bs.length 0) hBs]
  rw [ite_bool_false
    (!a.live || !isInBounds a place.offset bs.length ||
      !isAligned a place.offset alignLog2)
    (by rw [hLive, hBounds, hAlign]; rfl)]
  rw [hMut]

private theorem writeUninit_ok {m m' : MemoryState} {place : MemPlace}
    {size alignLog2 : Nat}
    (hW : writeBytes m place alignLog2 (List.replicate size .uninit) = .ok m') :
    writeUninit m place size alignLog2 = .ok m' := hW

private theorem loadIndirectV2_ok {m : MemoryState} {ty : MirTy}
    {place : MemPlace} {lay : LayoutData} {bs : List AllocByte}
    {optVal : Option Val}
    (hLay : layoutOfTyV2 ty = some lay)
    (hRead : readBytes m place lay.size lay.alignLog2 = .ok bs)
    (hDec : decodeValV2 profileV2TargetEndian ty bs = .ok optVal) :
    loadIndirectV2 m ty place = .ok optVal := by
  unfold loadIndirectV2; rw [hLay]; dsimp only; rw [hRead]; dsimp only
  exact hDec

private theorem storeIndirectV2_ok {m m' : MemoryState} {ty : MirTy}
    {place : MemPlace} {val : Val} {lay : LayoutData} {bs : List AllocByte}
    (hLay : layoutOfTyV2 ty = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian ty val = .ok bs)
    (hWrite : writeBytes m place lay.alignLog2 bs = .ok m') :
    storeIndirectV2 m ty place val = .ok m' := by
  unfold storeIndirectV2; rw [hLay]; dsimp only; rw [hEnc]; dsimp only
  exact hWrite

private theorem deallocateStack_ok {m : MemoryState} {place : MemPlace}
    (a : Allocation)
    (hOff : Nat.beq place.offset 0 = true)
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut) :
    deallocateStack m place =
      .ok ⟨m.nextAllocId, replaceAllocation
        ⟨a.allocId, a.alignLog2, a.mutability, a.bytes, false⟩
        m.allocations⟩ := by
  unfold deallocateStack
  rw [ite_bool_false (!Nat.beq place.offset 0) (by rw [hOff]; rfl)]
  rw [hFind]; dsimp only
  rw [ite_bool_false (!a.live) (by rw [hLive]; rfl)]
  rw [hMut]

private theorem readPtrProv_init8 (aid : AllocId)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    readPtrProv? [.init b0 (some aid), .init b1 (some aid),
      .init b2 (some aid), .init b3 (some aid), .init b4 (some aid),
      .init b5 (some aid), .init b6 (some aid), .init b7 (some aid)] =
      some (some aid) := by
  dsimp only [readPtrProv?, provMatch]
  simp only [Nat.beq_refl, ite_true]

private theorem encodeValV2_vec_u8 (aid : AllocId) (cap len : UInt64)
    (hCapLt : Nat.blt cap.toNat isizeMaxBytes = true := by decide) :
    encodeValV2 profileV2TargetEndian (.vec (.int .i8 false))
        (.vec ⟨some aid, 0, .isize⟩ cap len) =
      .ok ((encodeUInt .little 8 cap.toNat).map (fun b => .init b none) ++
        List.replicate 8 (.init 0 (some aid)) ++
        (encodeUInt .little 8 len.toNat).map (fun b => .init b none)) := by
  have hZ : encodeUInt profileV2TargetEndian 8 (UInt64.toNat 0) =
      [0, 0, 0, 0, 0, 0, 0, 0] := rfl
  have hChk : checkValV2 (.vec ⟨some aid, 0, .isize⟩ cap len)
      (.vec (.int .i8 false)) = true := rfl
  delta encodeValV2; dsimp only; delta encodeValV2._f; dsimp only
  rw [hChk]; try dsimp only
  rw [ite_bool_false (!Nat.blt cap.toNat isizeMaxBytes)
    (by rw [hCapLt]; rfl)]
  dsimp only [encodeVecHandleV2]
  rw [hZ]; rfl

private theorem decodeValV2_vec_u8_zero (aid : AllocId)
    (c0 c1 c2 c3 c4 c5 c6 c7 l0 l1 l2 l3 l4 l5 l6 l7 : UInt8)
    (hCapLt : Nat.blt (decodeUInt profileV2TargetEndian
      [c0, c1, c2, c3, c4, c5, c6, c7]) isizeMaxBytes = true := by decide) :
    decodeValV2 profileV2TargetEndian (.vec (.int .i8 false))
        [.init c0 none, .init c1 none, .init c2 none, .init c3 none,
         .init c4 none, .init c5 none, .init c6 none, .init c7 none,
         .init 0 (some aid), .init 0 (some aid), .init 0 (some aid),
         .init 0 (some aid), .init 0 (some aid), .init 0 (some aid),
         .init 0 (some aid), .init 0 (some aid),
         .init l0 none, .init l1 none, .init l2 none, .init l3 none,
         .init l4 none, .init l5 none, .init l6 none, .init l7 none] =
      .ok (some (.vec ⟨some aid, 0, .isize⟩
        (UInt64.ofNat (decodeUInt profileV2TargetEndian
          [c0, c1, c2, c3, c4, c5, c6, c7]))
        (UInt64.ofNat (decodeUInt profileV2TargetEndian
          [l0, l1, l2, l3, l4, l5, l6, l7])))) := by
  delta decodeValV2; dsimp only; delta decodeValV2._f; dsimp only
  dsimp only [decodeVecHandleV2, vecWordV2, vecPtrOffsetV2,
    vecCapOffsetV2, vecLenOffsetV2, List.length, List.take, List.drop,
    initBytes?]
  rw [readPtrProv_init8]; dsimp only
  rw [ite_bool_false
    (!Nat.blt (decodeUInt profileV2TargetEndian
      [c0, c1, c2, c3, c4, c5, c6, c7]) isizeMaxBytes)
    (by rw [hCapLt]; rfl)]
  rfl

private theorem layoutOfTyV2_vec_u8 :
    layoutOfTyV2 (.vec (.int .i8 false)) = some ⟨24, 3⟩ := rfl
private theorem layoutOfTyV2_u8 :
    layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ := rfl
private theorem heapBufValidInMem_int_ok {m : MemoryState} {isMut : Bool}
    {w : IntWidth} {signed : Bool} {aid : AllocId} {off : UInt64}
    {cap len : UInt64} {lay : LayoutData} (a : Allocation)
    (hLay : layoutOfTyV2 (.int w signed) = some lay)
    (hLaySz : Nat.beq lay.size 0 = false)
    (hLenCap : Nat.ble len.toNat cap.toNat = true)
    (hBound : Nat.blt (cap.toNat * lay.size) isizeMaxBytes = true)
    (hCapPos : Nat.beq cap.toNat 0 = false)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a off.toNat (cap.toNat * lay.size) = true)
    (hAlign : isAligned a off.toNat lay.alignLog2 = true)
    (hMut : (isMut && !Mutability.beq a.mutability .mut) = false)
    (hInit : isSliceAllInit
      ((a.bytes.drop off.toNat).take (len.toNat * lay.size)) = true) :
    heapBufValidInMem m isMut (.int w signed) ⟨some aid, off, .isize⟩ cap len =
      .ok () := by
  unfold heapBufValidInMem
  rw [ite_bool_false (!IntWidth.beq .isize .isize) rfl]
  rw [hLay]; dsimp only
  rw [ite_bool_false (!Nat.beq lay.size 0 && !Nat.ble len.toNat cap.toNat)
    (by rw [hLaySz, hLenCap]; rfl)]
  rw [ite_bool_false (!Nat.blt (cap.toNat * lay.size) isizeMaxBytes)
    (by rw [hBound]; rfl)]
  rw [ite_bool_false (Nat.beq lay.size 0) hLaySz]
  rw [ite_bool_false (Nat.beq cap.toNat 0) hCapPos]
  rw [hFind]; dsimp only
  rw [ite_bool_false
    (!a.live || !isInBounds a off.toNat (cap.toNat * lay.size) ||
      !isAligned a off.toNat lay.alignLog2)
    (by rw [hLive, hInB, hAlign]; rfl)]
  rw [ite_bool_false (isMut && !Mutability.beq a.mutability .mut) hMut]
  rw [ite_bool_true (isIntMirTy (.int w signed)) rfl]
  rw [ite_bool_false
    (!isSliceAllInit
      ((a.bytes.drop off.toNat).take (len.toNat * lay.size)))
    (by rw [hInit]; rfl)]

private theorem ownedBuf_of_heap {m : MemoryState} {isMut : Bool}
    {w : IntWidth} {signed : Bool} {aid : AllocId}
    {cap len : UInt64} {lay : LayoutData} (a : Allocation)
    (hHeap : heapBufValidInMem m isMut (.int w signed)
      ⟨some aid, 0, .isize⟩ cap len = .ok ())
    (hLay : layoutOfTyV2 (.int w signed) = some lay)
    (hLaySz : Nat.beq lay.size 0 = false)
    (hCapPos : Nat.beq cap.toNat 0 = false)
    (hFind : findAllocation aid m.allocations = some a)
    (hLenEq : Nat.beq a.bytes.length (cap.toNat * lay.size) = true)
    (hAlEq : Nat.beq a.alignLog2 lay.alignLog2 = true) :
    ownedHeapBufValidInMem m isMut (.int w signed) ⟨some aid, 0, .isize⟩
      cap len = .ok () := by
  unfold ownedHeapBufValidInMem
  rw [hHeap]; dsimp only; rw [hLay]; dsimp only
  rw [ite_bool_false (Nat.beq lay.size 0 || Nat.beq cap.toNat 0)
    (by rw [hLaySz, hCapPos]; rfl)]
  rw [hFind]; dsimp only
  rw [ite_bool_false (!Nat.beq (UInt64.toNat 0) 0 ||
      !Nat.beq a.bytes.length (cap.toNat * lay.size) ||
      !Nat.beq a.alignLog2 lay.alignLog2)
    (by rw [hLenEq, hAlEq]; rfl)]

private theorem ownedBuf_int_ok {m : MemoryState} {isMut : Bool}
    {w : IntWidth} {signed : Bool} {aid : AllocId}
    {cap len : UInt64} {lay : LayoutData} (a : Allocation)
    (hLay : layoutOfTyV2 (.int w signed) = some lay)
    (hLaySz : Nat.beq lay.size 0 = false)
    (hLenCap : Nat.ble len.toNat cap.toNat = true)
    (hBound : Nat.blt (cap.toNat * lay.size) isizeMaxBytes = true)
    (hCapPos : Nat.beq cap.toNat 0 = false)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a (UInt64.toNat 0) (cap.toNat * lay.size) = true)
    (hAlign : isAligned a (UInt64.toNat 0) lay.alignLog2 = true)
    (hMut : (isMut && !Mutability.beq a.mutability .mut) = false)
    (hInit : isSliceAllInit
      ((a.bytes.drop (UInt64.toNat 0)).take (len.toNat * lay.size)) = true)
    (hLenEq : Nat.beq a.bytes.length (cap.toNat * lay.size) = true := by rfl)
    (hAlEq : Nat.beq a.alignLog2 lay.alignLog2 = true := by rfl) :
    ownedHeapBufValidInMem m isMut (.int w signed) ⟨some aid, 0, .isize⟩
      cap len = .ok () :=
  ownedBuf_of_heap a
    (heapBufValidInMem_int_ok a hLay hLaySz hLenCap hBound hCapPos hFind
      hLive hInB hAlign hMut hInit)
    hLay hLaySz hCapPos hFind hLenEq hAlEq

private theorem ptrGuard_vecU8 :
    (!isSupportedV2PointeeTy (.vec (.int .i8 false)) &&
      !isOwnedDataTyV2 (.vec (.int .i8 false))) = false := by decide

private theorem allocIdListContains_nil (x : AllocId) :
    allocIdListContains x [] = false := rfl

private theorem cap_lt_isizeMaxBytes_of_ownedHeapBuf_u8 {m : MemoryState}
    {isMut : Bool} {p : PtrVal} {cap len : UInt64}
    (hBuf : ownedHeapBufValidInMem m isMut (.int .i8 false) p cap len =
      .ok ()) :
    Nat.blt cap.toNat isizeMaxBytes = true := by
  unfold ownedHeapBufValidInMem heapBufValidInMem at hBuf
  cases hW : IntWidth.beq p.width .isize with
  | false => rw [hW] at hBuf; cases hBuf
  | true =>
    rw [hW] at hBuf
    rw [layoutOfTyV2_u8] at hBuf
    dsimp only at hBuf
    rw [show (!Nat.beq 1 0) = true from rfl, Bool.true_and] at hBuf
    cases hBle : Nat.ble len.toNat cap.toNat with
    | false => rw [hBle] at hBuf; cases hBuf
    | true =>
      rw [hBle] at hBuf
      cases hLim : Nat.blt (cap.toNat * 1) isizeMaxBytes with
      | false => rw [hLim] at hBuf; cases hBuf
      | true => rw [Nat.mul_one] at hLim; exact hLim

private theorem ownedValidInMem_vec_int {m : MemoryState} {isMut : Bool}
    {w : IntWidth} {s : Bool} {p : PtrVal} {cap len : UInt64}
    (hCapLt : Nat.blt cap.toNat isizeMaxBytes = true) :
    ownedValidInMem m isMut (.vec (.int w s)) (.vec p cap len) =
      ownedHeapBufValidInMem m isMut (.int w s) p cap len := by
  unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2 recOwnedWalkV2
  rw [show recResolveV2 none (.int w s) = some (.int w s) from rfl]
  try dsimp only
  rw [ite_bool_false (!Nat.blt cap.toNat isizeMaxBytes)
    (by rw [hCapLt]; rfl)]
  unfold recEnterBufV2
  try dsimp only
  have hTy : (!tyHasHeapHandleV2 (.int w s)) = true := rfl
  cases layoutOfTyV2 (.int w s) with
  | none =>
    try dsimp only
    cases p.allocId <;>
    (try dsimp only) <;>
    (try rw [ite_bool_false _ (allocIdListContains_nil _)]) <;>
    (try dsimp only
     cases ownedHeapBufValidInMem m isMut (.int w s) p cap len with
     | error k => rfl
     | ok u => cases u; try dsimp only; rw [ite_bool_true _ hTy])
  | some lay =>
    try dsimp only
    cases !Nat.beq (cap.toNat * lay.size) 0 <;>
    (try dsimp only) <;>
    cases p.allocId <;>
    (try dsimp only) <;>
    (try rw [ite_bool_false _ (allocIdListContains_nil _)]) <;>
    (try dsimp only
     cases ownedHeapBufValidInMem m isMut (.int w s) p cap len with
     | error k => rfl
     | ok u => cases u; try dsimp only; rw [ite_bool_true _ hTy])

private theorem refValidInMem_vec_u8_ok {m : MemoryState}
    {reqMut : Mutability} {aid : AllocId} {a : Allocation}
    {bufPtr : PtrVal} {cap len : UInt64}
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a 0 24 = true)
    (hAlign : isAligned a 0 3 = true)
    (hMut : (Mutability.beq reqMut .mut &&
      !Mutability.beq a.mutability .mut) = false)
    (hDec : decodeValV2 profileV2TargetEndian (.vec (.int .i8 false))
      ((a.bytes.drop 0).take 24) = .ok (some (.vec bufPtr cap len)))
    (hBuf : ownedHeapBufValidInMem m (Mutability.beq reqMut .mut)
      (.int .i8 false) bufPtr cap len = .ok ()) :
    refValidInMem m reqMut (.vec (.int .i8 false))
      (.ptr ⟨some aid, UInt64.ofNat 0, .isize⟩) = .ok () := by
  have hZ0 : (UInt64.ofNat 0).toNat = 0 := rfl
  unfold refValidInMem
  rw [layoutOfTyV2_vec_u8]; dsimp only
  rw [ite_bool_false _ ptrGuard_vecU8]
  rw [hFind, hZ0]; dsimp only
  rw [ite_bool_false
    (!a.live || !isInBounds a 0 24 || !isAligned a 0 3)
    (by rw [hLive, hInB, hAlign]; rfl)]
  rw [ite_bool_false
    (Mutability.beq reqMut .mut && Nat.blt 0 24 &&
      !Mutability.beq a.mutability .mut)
    (by cases reqMut <;> exact hMut)]
  rw [hDec]; dsimp only
  rw [ownedValidInMem_vec_int (cap_lt_isizeMaxBytes_of_ownedHeapBuf_u8 hBuf)]
  exact hBuf

private theorem readVecFromRef_u8_ok {m : MemoryState} {reqMut : Bool}
    {aid : AllocId} {bufPtr : PtrVal} {cap len : UInt64}
    (hRef : refValidInMem m (if reqMut then .mut else .shared)
      (.vec (.int .i8 false)) (.ptr ⟨some aid, UInt64.ofNat 0, .isize⟩) =
      .ok ())
    (hLoad : loadIndirectV2 m (.vec (.int .i8 false)) ⟨aid, 0⟩ =
      .ok (some (.vec bufPtr cap len)))
    (hBuf : ownedHeapBufValidInMem m reqMut (.int .i8 false) bufPtr cap len =
      .ok ()) :
    readVecFromRef m reqMut (.int .i8 false)
      ⟨some aid, UInt64.ofNat 0, .isize⟩ =
      .ok ⟨.int .i8 false, bufPtr, cap, len⟩ := by
  have hZ0 : (UInt64.ofNat 0).toNat = 0 := rfl
  unfold readVecFromRef
  rw [ite_bool_false (!isOwnedDataTyV2 (.int .i8 false)) rfl]
  dsimp only
  rw [hRef]; dsimp only; rw [hZ0, hLoad]; dsimp only [vecValidInMem]
  rw [ite_bool_false (!isOwnedDataTyV2 (.int .i8 false)) rfl]
  rw [ite_bool_false (!Nat.blt cap.toNat isizeMaxBytes)
    (by rw [cap_lt_isizeMaxBytes_of_ownedHeapBuf_u8 hBuf]; rfl)]
  rw [hBuf]

private theorem writeVecToRef_u8_ok {m m' : MemoryState} {aid : AllocId}
    {bufPtr : PtrVal} {cap len : UInt64}
    (hStore : storeIndirectV2 m (.vec (.int .i8 false)) ⟨aid, 0⟩
      (.vec bufPtr cap len) = .ok m') :
    writeVecToRef m ⟨some aid, UInt64.ofNat 0, .isize⟩
      ⟨.int .i8 false, bufPtr, cap, len⟩ = .ok m' := by
  have hZ0 : (UInt64.ofNat 0).toNat = 0 := rfl
  unfold writeVecToRef
  dsimp only [VecModel.toVal]; rw [hZ0]; exact hStore

private theorem writePlaceV2_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {val : Val} :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val =
      writePlaceDestV2 locals mem (.local lid) ty val := rfl

private theorem writePlaceDestV2_imm_ok {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {val : Val}
    {oldOpt : Option Val}
    (hChk : checkValV2 val ty = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid
      (.immediate (some val)) = some locals') :
    writePlaceDestV2 locals mem (.local lid) ty val = .ok (locals', mem) :=
  by
  unfold writePlaceDestV2
  rw [ite_bool_false (!checkValV2 val ty) (by rw [hChk]; rfl)]
  dsimp only; rw [hGet]; dsimp only; rw [hSet]

private theorem writePlaceV2_imm_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState}
    {lid : LocalId} {ty : MirTy} {val : Val} {oldOpt : Option Val}
    (hChk : checkValV2 val ty = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid
      (.immediate (some val)) = some locals') :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val = .ok (locals', mem) :=
  writePlaceV2_local.trans (writePlaceDestV2_imm_ok hChk hGet hSet)

private theorem promoteLocalToMemory_imm_ok {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem mem2 : MemoryState}
    {src : LocalId} {localTy : MirTy} {val : Val} {lay : LayoutData}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals src = some localTy)
    (hSlot : Trusted.MirSemantics.getElem? locals src =
      some (.immediate (some val)))
    (hLay : layoutOfTyV2 localTy = some lay)
    (hStore : storeIndirectV2
      ⟨mem.nextAllocId + 1, mem.allocations ++
        [⟨mem.nextAllocId, lay.alignLog2, .mut,
          List.replicate lay.size .uninit, true⟩]⟩
      localTy ⟨mem.nextAllocId, 0⟩ val = .ok mem2)
    (hSet : Trusted.MirSemantics.setElem? locals src
      (.indirect ⟨mem.nextAllocId, 0⟩) = some locals1) :
    promoteLocalToMemory bodyLocals locals mem src =
      .ok (localTy, ⟨mem.nextAllocId, 0⟩, locals1, mem2) := by
  unfold promoteLocalToMemory allocateStack MemoryState.reserveAllocId
  rw [hTy, hSlot]; dsimp only; rw [hLay]; dsimp only; rw [hStore]; dsimp only
  rw [hSet]

private theorem evalStepV2_assign_ref_local {p : Program} {frame : FrameState}
    {mem mem1 : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock} {dst src : LocalId} {reqMut : Mutability}
    {localTy : MirTy} {mplace : MemPlace} {locals1 locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.ref reqMut ⟨src, []⟩)))
    (hTy : placeStaticTyV2 body.locals ⟨dst, []⟩ = some (.ref reqMut localTy))
    (hProm : promoteLocalToMemory body.locals frame.locals mem src =
      .ok (localTy, mplace, locals1, mem1))
    (hRef : refValidInMem mem1 reqMut localTy
      (.ptr ⟨some mplace.allocId, UInt64.ofNat mplace.offset, .isize⟩) =
      .ok ())
    (hWp : writePlaceV2 body.locals locals1 mem1 ⟨dst, []⟩ (.ref reqMut localTy)
      (.ptr ⟨some mplace.allocId, UInt64.ofNat mplace.offset, .isize⟩) =
      .ok (locals2, mem1)) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem1⟩ := by
  rw [writePlaceV2_local] at hWp
  rw [evalStepV2_stmt rfl hB hBB hSt]
  unfold evalStatementV2; dsimp only; rw [hTy]; dsimp only
  unfold resolvePlaceDestV2
  dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  unfold evalRvalueV2 evalRefRvalueV2; dsimp only; rw [hProm]; dsimp only
  rw [MirTy.beq_iff.mpr rfl, hRef]
  rw [ite_bool_false (!true) rfl]; dsimp only; rw [hWp]; rfl

private theorem writePlaceV2_local_live {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem mem' : MemoryState}
    {dst : Place} {dstTy : MirTy} {val : Val}
    (hNoProj : dst.projection.isEmpty = true)
    (hWp : writePlaceV2 bodyLocals locals mem dst dstTy val =
      .ok (locals', mem')) :
    ∃ s, Trusted.MirSemantics.getElem? locals dst.localId = some s ∧
      s ≠ .dead := by
  have hP : dst.projection = [] := by
    cases h : dst.projection with
    | nil => rfl
    | cons _ _ => rw [h] at hNoProj; cases hNoProj
  unfold writePlaceV2 resolvePlaceDestV2 writePlaceDestV2 at hWp
  rw [hP] at hWp; dsimp only at hWp
  cases hChk : checkValV2 val dstTy with
  | false =>
    rw [hChk] at hWp; rw [ite_bool_true (!false) rfl] at hWp; cases hWp
  | true =>
    rw [hChk] at hWp; rw [ite_bool_false (!true) rfl] at hWp
    cases hDst : Trusted.MirSemantics.getElem? locals dst.localId with
    | none => rw [hDst] at hWp; cases hWp
    | some s =>
      cases s with
      | dead => rw [hDst] at hWp; cases hWp
      | immediate _ | indirect _ | partialTuple _ =>
        exact ⟨_, rfl, by intro h; cases h⟩

/-- Fixture-local `Except` projection over `CoreCallOutcome`. -/
private noncomputable def coreOutcomeToExcept :
    CoreCallOutcome → Except FaultKind (Val × MemoryState)
  | .ok v m => .ok (v, m)
  | .panicked => .error corePanicTrap
  | .fault k => .error k

/-- Fixture-local `Except` projection over `execCoreCallOpWithMemOutcome`. -/
private noncomputable def execCoreCallOpWithMem (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  coreOutcomeToExcept (execCoreCallOpWithMemOutcome m op args dstTy)

/-- A `CoreCallOutcome` whose `Except` projection is `.ok (v, m)` is
`.ok v m`. -/
private theorem coreOutcome_eq_ok {o : CoreCallOutcome} {v : Val}
    {m : MemoryState} (h : coreOutcomeToExcept o = .ok (v, m)) :
    o = .ok v m := by
  cases o <;> unfold coreOutcomeToExcept at h <;> cases h <;> rfl

/-- `CoreCallOutcome.ofExcept` round-trips through `coreOutcomeToExcept`. -/
private theorem coreOutcome_toExcept_ofExcept
    (e : Except FaultKind (Val × MemoryState)) :
    coreOutcomeToExcept (CoreCallOutcome.ofExcept e) = e := by
  cases e with
  | error k => rfl
  | ok r => cases r; rfl

/-- An allocation call without a modeled panic path returns the result of
`execAllocCoreCallInfallible`. -/
private theorem execCoreCallOpWithMem_eq_allocInfallible {m : MemoryState}
    {op : CoreCallOp} {args : List (MirTy × Val)} {dstTy : MirTy}
    {e : Except FaultKind (Val × MemoryState)}
    (hO : execAllocCoreCallOutcome m op args dstTy =
      match execAllocCoreCallInfallible m op args dstTy with
      | some res => some (CoreCallOutcome.ofExcept res)
      | none => none)
    (h : execAllocCoreCallInfallible m op args dstTy = some e) :
    execCoreCallOpWithMem m op args dstTy = e := by
  unfold execCoreCallOpWithMem execCoreCallOpWithMemOutcome
  rw [hO, h]; exact coreOutcome_toExcept_ofExcept e

/-- An allocation call whose outcome is `.ok v m'` returns `.ok (v, m')`. -/
private theorem execCoreCallOpWithMem_eq_allocOutcome {m m' : MemoryState}
    {op : CoreCallOp} {args : List (MirTy × Val)} {dstTy : MirTy} {v : Val}
    (h : execAllocCoreCallOutcome m op args dstTy = some (.ok v m')) :
    execCoreCallOpWithMem m op args dstTy = .ok (v, m') := by
  unfold execCoreCallOpWithMem execCoreCallOpWithMemOutcome
  rw [h]; rfl

private theorem evalStepV2_coreCall {p : Program} {frame : FrameState}
    {mem mem2 mem3 : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock} {op : CoreCallOp} {args : List Operand} {dst : Place}
    {target : BasicBlockId} {uw : UnwindAction} {dstTy : MirTy}
    {typedArgs : List (MirTy × Val)} {resVal : Val}
    {locals1 locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hNoProj : dst.projection.isEmpty = true)
    (hTy : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hArgs : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (typedArgs, locals1, mem))
    (hCall :
      execCoreCallOpWithMem mem op typedArgs dstTy = .ok (resVal, mem2))
    (hWp : writePlaceV2 body.locals locals1 mem2 dst dstTy resVal =
      .ok (locals2, mem3)) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[
        { frame with
          blockIdx := target, stmtIdx := 0, locals := locals2 }], cm, mem3⟩
      := by
  rw [evalStepV2_term rfl hB hBB hEnd (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [ite_bool_false (!dst.projection.isEmpty) (by rw [hNoProj]; rfl)]
  have hCall' : execCoreCallOpWithMemOutcome mem op typedArgs dstTy =
      .ok resVal mem2 := coreOutcome_eq_ok hCall
  rw [hTy]; dsimp only; rw [hArgs]; dsimp only
  let ⟨slot, hSlot, hNeDead⟩ := writePlaceV2_local_live hNoProj hWp
  rw [hSlot]
  cases slot with
  | dead => exact False.elim (hNeDead rfl)
  | immediate _ | indirect _ | partialTuple _ =>
    dsimp only; rw [hCall']; dsimp only; rw [hWp]; rfl

private theorem evalStepV2_storageDead_indirect {p : Program}
    {frame : FrameState} {mem mem1 : MemoryState} {cm : CallerMemory}
    {body : Body} {bb : BasicBlock} {lid : LocalId} {mplace : MemPlace}
    {locals1 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageDead lid))
    (hNz : Nat.beq lid 0 = false)
    (hGet : Trusted.MirSemantics.getElem? frame.locals lid =
      some (.indirect mplace))
    (hSet : Trusted.MirSemantics.setElem? frame.locals lid .dead =
      some locals1)
    (hDealloc : deallocateStack mem mplace = .ok mem1) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals1 }],
        cm, mem1⟩ := by
  rw [evalStepV2_stmt rfl hB hBB hSt]
  unfold evalStatementV2; dsimp only
  rw [ite_bool_false (Nat.beq lid 0) hNz]
  rw [hGet]; dsimp only; rw [hSet]; dsimp only
  unfold deallocateLocal; dsimp only; rw [hDealloc]

private theorem evalVecPush_u8_inBounds {m m1 m2 : MemoryState}
    {vecAid bufAid : AllocId} {cap curLen : UInt64} {val : Val}
    {valBytes : List AllocByte}
    (hRead : readVecFromRef m true (.int .i8 false)
      ⟨some vecAid, UInt64.ofNat 0, .isize⟩ =
      .ok ⟨.int .i8 false, ⟨some bufAid, 0, .isize⟩, cap, curLen⟩)
    (hEnc : encodeValV2 profileV2TargetEndian (.int .i8 false) val =
      .ok valBytes)
    (hVal : checkValV2 val (.int .i8 false) = true)
    (hLe1 : Nat.ble curLen.toNat (curLen.toNat + 1) = true)
    (hCap : Nat.ble (curLen.toNat + 1) cap.toNat = true)
    (hWrBuf : writeBytes m ⟨bufAid, curLen.toNat⟩ 0 valBytes = .ok m1)
    (hWrVec : writeVecToRef m1 ⟨some vecAid, UInt64.ofNat 0, .isize⟩
      ⟨.int .i8 false, ⟨some bufAid, 0, .isize⟩, cap,
        UInt64.ofNat (curLen.toNat + 1)⟩ = .ok m2) :
    execCoreCallOpWithMem m .vecPush
      [(.ref .mut (.vec (.int .i8 false)),
          .ptr ⟨some vecAid, UInt64.ofNat 0, .isize⟩),
       (.int .i8 false, val)]
      .unit = .ok (.unit, m2) := by
  have hZ0 : UInt64.toNat 0 = 0 := rfl
  refine execCoreCallOpWithMem_eq_allocOutcome ?_
  unfold execAllocCoreCallOutcome evalVecPushOutcome
  try dsimp only
  rw [ite_bool_false (!MirTy.unit.beq .unit ||
      !MirTy.beq (.int .i8 false) (.int .i8 false)) rfl]
  try dsimp only
  rw [ite_bool_false (!checkValV2 val (.int .i8 false)) (by rw [hVal]; rfl)]
  rw [hRead, layoutOfTyV2_u8, hEnc]
  dsimp only [ensureVecCapacityOutcome]
  rw [ite_bool_false (!Nat.ble curLen.toNat (curLen.toNat + 1))
    (by rw [hLe1]; rfl)]
  rw [ite_bool_false (Nat.beq 1 0) rfl]
  rw [ite_bool_true (Nat.ble (curLen.toNat + 1) cap.toNat) hCap]
  dsimp only
  rw [ite_bool_false (Nat.beq 1 0) rfl]
  rw [hZ0, Nat.zero_add, Nat.mul_one, hWrBuf]; dsimp only; rw [hWrVec]
  rfl


private theorem evalVecLen_u8 {m : MemoryState} {reqMut : Mutability}
    {vecAid : AllocId} {bufPtr : PtrVal} {cap len : UInt64}
    (hRead : readVecFromRef m false (.int .i8 false)
      ⟨some vecAid, UInt64.ofNat 0, .isize⟩ =
      .ok ⟨.int .i8 false, bufPtr, cap, len⟩) :
    execCoreCallOpWithMem m .vecLen
      [(.ref reqMut (.vec (.int .i8 false)),
          .ptr ⟨some vecAid, UInt64.ofNat 0, .isize⟩)]
      (.int .isize false) = .ok (usizeScalarVal len.toNat, m) := by
  refine execCoreCallOpWithMem_eq_allocInfallible rfl ?_
  unfold execAllocCoreCallInfallible evalVecLen
  try dsimp only
  rw [ite_bool_false (!MirTy.beq (.int .isize false) (.int .isize false)) rfl]
  (try dsimp only); rw [hRead]

private theorem evalStepV2_return_imm {p : Program} {frame : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {body : Body} {bb : BasicBlock}
    {retTy : MirTy} {retVal : Val}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .return_)
    (hNoClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hRefs : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hNoRodata : hasEscapingRodataPtr cm mem retTy retVal = false := by rfl) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .done (.returned
        ⟨retVal, extractReturnMemoryV2 cm mem frame.locals⟩) := by
  rw [evalStepV2_term rfl hB hBB hEnd (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [ite_bool_false bb.cleanup hNoClean]
  rw [hRetTy, hRetSlot]; dsimp only
  rw [ite_bool_false _ hNoRodata]
  rw [ite_bool_false (!refsStayInCallerMem cm retTy retVal ||
      !refsValidInMem mem retTy retVal ||
      !spansPairwiseDisjoint (valueAccessSpans mem retTy retVal))
    (by rw [hStay, hRefs, hDisj]; rfl)]

private theorem promoteLocalToMemory_indirect_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {src : LocalId}
    {localTy : MirTy} {aid off : Nat}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals src = some localTy)
    (hSlot : Trusted.MirSemantics.getElem? locals src =
      some (.indirect ⟨aid, off⟩))
    (hUnsized : isUnsizedTy localTy = false) :
    promoteLocalToMemory bodyLocals locals mem src =
      .ok (localTy, ⟨aid, off⟩, locals, mem) := by
  unfold promoteLocalToMemory; rw [hTy, hSlot]; dsimp only
  rw [ite_bool_false (isUnsizedTy localTy) hUnsized]

private theorem initStateV2_ok_of {p : Program} {body : Body} {q : Query}
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hStatic : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false := by rfl) :
    initStateV2 p q =
      .ok ⟨[⟨p.entryDefId, 0, 0, initLocalsLoop body q.args 0 body.locals,
          none, none, none⟩],
        q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
  have hMem : entryMemoryForArgsV2 q.callerMem
      ((body.locals.drop 1).take body.argumentCount) q.args =
      entryMemoryWithCaller q.callerMem := by
    unfold entryMemoryForArgsV2; rw [hNoRaw]; rfl
  have hStatic' := hStatic
  unfold BodyStaticAdmittedV2 at hStatic'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hStatic'
  rcases hStatic' with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPW, hMV⟩, _⟩, hEmpty⟩, hArgLt⟩, hStB⟩, hDisc⟩, hCast⟩,
      hAssert⟩, _⟩, _⟩, _⟩, hLocs⟩, _⟩
  rcases hValid with ⟨hCM, hArgs, hRefs, hSpans⟩
  unfold initStateV2
  rw [ite_bool_false (!Nat.beq p.pointerWidthBits 64 ||
      !Nat.beq p.mirProfileVersion 2) (by rw [hPW, hMV]; rfl)]
  rw [ite_bool_false (!validCallerMemory q.callerMem) (by rw [hCM]; rfl)]
  rw [hEntry]; dsimp only
  rw [ite_bool_false body.basicBlocks.isEmpty hEmpty]
  rw [ite_bool_false (!Nat.blt body.argumentCount body.locals.length)
    (by rw [hArgLt]; rfl)]
  rw [ite_bool_false (!storageAnnotationsInBounds body) (by rw [hStB]; rfl)]
  rw [ite_bool_false (!discriminantTypesValidV2 body) (by rw [hDisc]; rfl)]
  rw [ite_bool_false (!castTypesValid body) (by rw [hCast]; rfl)]
  rw [ite_bool_false (!assertConditionTypesValid body) (by rw [hAssert]; rfl)]
  rw [ite_bool_false (!body.locals.all isSupportedV2LocalTy)
    (by rw [hLocs]; rfl)]
  rw [ite_bool_false (!checkArgsMatchV2 q.args
      ((body.locals.drop 1).take body.argumentCount))
    (by rw [hArgs]; rfl)]
  rw [hMem]
  rw [ite_bool_false (!refsValidInMemList (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args ||
      !spansPairwiseDisjoint (valueAccessSpansList
        (entryMemoryWithCaller q.callerMem)
        ((body.locals.drop 1).take body.argumentCount) q.args))
    (by rw [hRefs, hSpans]; rfl)]


/-! ## Drop Glue Helpers -/

/-- Drop glue of an owned `Vec<u8>` whose buffer has nonzero capacity: `u8`
has no drop glue, so `dropVecV2` checks the handle and frees the buffer. -/
private theorem dropGlueV2_vec_u8_ok {m m1 : MemoryState} {aid : AllocId}
    {cap len : UInt64}
    (hValid : ownedHeapBufValidInMem m true (.int .i8 false)
      ⟨some aid, 0, .isize⟩ cap len = .ok ())
    (hCap : Nat.beq cap.toNat 0 = false)
    (hRetire : deallocateStack m ⟨aid, 0⟩ = .ok m1) :
    dropGlueV2 m (.vec (.int .i8 false)) (.vec ⟨some aid, 0, .isize⟩ cap len) =
      .ok m1 := by
  unfold dropGlueV2
  unfold dropVecV2 vecValidInMem
  rw [ite_bool_false (!isOwnedDataTyV2 (.int .i8 false)) rfl]
  rw [ite_bool_false (!Nat.blt cap.toNat isizeMaxBytes)
    (by rw [cap_lt_isizeMaxBytes_of_ownedHeapBuf_u8 hValid]; rfl)]
  rw [hValid, layoutOfTyV2_u8]
  dsimp only
  unfold dropOwnedElemsV2
  rw [ite_bool_true (!tyNeedsDropV2 (.int .i8 false) ||
    Nat.beq (UInt64.toNat len) 0) rfl]
  dsimp only
  rw [ite_bool_false (Nat.beq 1 0 || Nat.beq cap.toNat 0)
    (by rw [hCap]; rfl)]
  exact hRetire

/-- A `Drop` of an unprojected in-memory local whose type has drop glue loads
the value, runs its drop glue, deinitializes the local, and jumps to
`target`. -/
private theorem evalStepV2_drop_indirect {p : Program} {frame : FrameState}
    {mem mem1 mem2 : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock} {lid : LocalId} {target : BasicBlockId}
    {uw : UnwindAction} {ty : MirTy} {mplace : MemPlace} {v : Val}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .drop ⟨lid, []⟩ target uw)
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals lid =
      some (.indirect mplace))
    (hSupp : isSupportedV2LocalTy ty = true)
    (hNeeds : tyNeedsDropV2 ty = true)
    (hLoad : loadIndirectV2 mem ty mplace = .ok (some v))
    (hGlue : dropGlueV2 mem ty v = .ok mem1)
    (hDeinit : deinitIndirectV2 mem1 ty mplace = .ok mem2) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with blockIdx := target, stmtIdx := 0 }], cm, mem2⟩ := by
  rw [evalStepV2_term rfl hB hBB hEnd (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [hTy, hSlot]; dsimp only
  rw [ite_bool_false (!isSupportedV2LocalTy ty) (by rw [hSupp]; rfl)]
  rw [ite_bool_false (!tyNeedsDropV2 ty) (by rw [hNeeds]; rfl)]
  rw [hLoad]; dsimp only; rw [hGlue]; dsimp only; rw [hDeinit]; rfl

/-! ## Body 0: `vec_build_and_drop` -/

private noncomputable def aBuf (nid : Nat) (b : AllocByte) (live : Bool) :
    Allocation :=
  ⟨nid + 0, 0, .mut, [b], live⟩

private noncomputable def aVec (nid : Nat) (len : UInt8) : Allocation :=
  ⟨nid + 1, 3, .mut,
    [.init 1 none, .init 0 none, .init 0 none, .init 0 none,
     .init 0 none, .init 0 none, .init 0 none, .init 0 none,
     .init 0 (some (nid + 0)), .init 0 (some (nid + 0)),
     .init 0 (some (nid + 0)), .init 0 (some (nid + 0)),
     .init 0 (some (nid + 0)), .init 0 (some (nid + 0)),
     .init 0 (some (nid + 0)), .init 0 (some (nid + 0)),
     .init len none, .init 0 none, .init 0 none, .init 0 none,
     .init 0 none, .init 0 none, .init 0 none, .init 0 none], true⟩

private noncomputable def aVecUninit (nid : Nat) (live : Bool) : Allocation :=
  ⟨nid + 1, 3, .mut, List.replicate 24 .uninit, live⟩

private noncomputable def retU1 : Val :=
  .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 1)⟩

/-- The frame of `vec_build_and_drop` at block `blk`, statement `stmt`. -/
private noncomputable def st (cm : CallerMemory) (blk stmt : Nat)
    (locals : List LocalSlot) (mem : MemoryState) : State :=
  ⟨[⟨0, blk, stmt, locals, none, none, none⟩], cm, mem⟩

private noncomputable def vecRef (nid : Nat) : LocalSlot :=
  .immediate (some (.ptr ⟨some (nid + 1), UInt64.ofNat 0, .isize⟩))

private theorem aVec_dec (nid : Nat) (len : UInt8) :
    decodeValV2 profileV2TargetEndian (.vec (.int .i8 false))
      (((aVec nid len).bytes.drop 0).take 24) =
      .ok (some (.vec ⟨some (nid + 0), 0, .isize⟩
        (UInt64.ofNat (decodeUInt profileV2TargetEndian
          [1, 0, 0, 0, 0, 0, 0, 0]))
        (UInt64.ofNat (decodeUInt profileV2TargetEndian
          [len, 0, 0, 0, 0, 0, 0, 0])))) :=
  decodeValV2_vec_u8_zero (nid + 0) 1 0 0 0 0 0 0 0 len 0 0 0 0 0 0 0

/-- Both callee allocations in a memory of shape `cm ++ [aBuf, x]`, where `x`
is `v`'s stack slot. -/
private theorem mem2_find {cm : CallerMemory} {b : AllocByte} {bl : Bool}
    {x : Allocation}
    (hx : x.allocId = (entryMemoryWithCaller cm).nextAllocId + 1) :
    findAllocation ((entryMemoryWithCaller cm).nextAllocId + 0)
        (cm.allocations ++
          [aBuf (entryMemoryWithCaller cm).nextAllocId b bl, x]) =
        some (aBuf (entryMemoryWithCaller cm).nextAllocId b bl) ∧
      findAllocation ((entryMemoryWithCaller cm).nextAllocId + 1)
        (cm.allocations ++
          [aBuf (entryMemoryWithCaller cm).nextAllocId b bl, x]) =
        some x := by
  let nid := (entryMemoryWithCaller cm).nextAllocId
  refine ⟨?_, ?_⟩
  · rw [findAllocation_append_nid 0]
    rw [findAllocation_cons_eq (natBeq_add_eq nid 0 0 rfl)]
  · rw [findAllocation_append_nid 1]
    rw [findAllocation_cons_ne (natBeq_add_ne nid 0 1 rfl)]
    rw [findAllocation_cons_eq (by rw [hx]; exact Nat.beq_refl _)]

/-- Reading `v` through a reference to its stack slot, for both the `&mut`
taken before `push` and the `&` taken before `len`. -/
private theorem readVec_mem2 (cm : CallerMemory) (b : AllocByte)
    (len : UInt8) (n : UInt64) (reqMut : Bool)
    (hLen : UInt64.ofNat (decodeUInt profileV2TargetEndian
      [len, 0, 0, 0, 0, 0, 0, 0]) = n)
    (hBuf : ownedHeapBufValidInMem
      ⟨(entryMemoryWithCaller cm).nextAllocId + 2, cm.allocations ++
        [aBuf (entryMemoryWithCaller cm).nextAllocId b true,
         aVec (entryMemoryWithCaller cm).nextAllocId len]⟩
      reqMut (.int .i8 false)
      ⟨some ((entryMemoryWithCaller cm).nextAllocId + 0), 0, .isize⟩ 1 n =
      .ok ()) :
    let m : MemoryState :=
      ⟨(entryMemoryWithCaller cm).nextAllocId + 2, cm.allocations ++
        [aBuf (entryMemoryWithCaller cm).nextAllocId b true,
         aVec (entryMemoryWithCaller cm).nextAllocId len]⟩
    refValidInMem m (if reqMut then .mut else .shared) (.vec (.int .i8 false))
        (.ptr ⟨some ((entryMemoryWithCaller cm).nextAllocId + 1),
          UInt64.ofNat 0, .isize⟩) = .ok () ∧
      loadIndirectV2 m (.vec (.int .i8 false))
        ⟨(entryMemoryWithCaller cm).nextAllocId + 1, 0⟩ =
        .ok (some (.vec
          ⟨some ((entryMemoryWithCaller cm).nextAllocId + 0), 0, .isize⟩ 1 n)) ∧
      readVecFromRef m reqMut (.int .i8 false)
        ⟨some ((entryMemoryWithCaller cm).nextAllocId + 1),
          UInt64.ofNat 0, .isize⟩ =
        .ok ⟨.int .i8 false,
          ⟨some ((entryMemoryWithCaller cm).nextAllocId + 0), 0, .isize⟩,
          1, n⟩ := by
  intro m
  let nid := (entryMemoryWithCaller cm).nextAllocId
  have hFindV := (mem2_find (cm := cm) (b := b) (bl := true)
    (x := aVec nid len) rfl).2
  have hDec : decodeValV2 profileV2TargetEndian (.vec (.int .i8 false))
      (((aVec nid len).bytes.drop 0).take 24) =
      .ok (some (.vec ⟨some (nid + 0), 0, .isize⟩ 1 n)) := by
    rw [aVec_dec, hLen]; rfl
  have hRef : refValidInMem m (if reqMut then .mut else .shared)
      (.vec (.int .i8 false))
      (.ptr ⟨some (nid + 1), UInt64.ofNat 0, .isize⟩) = .ok () := by
    refine refValidInMem_vec_u8_ok hFindV rfl rfl rfl ?_ hDec ?_
    · cases reqMut <;> rfl
    · cases reqMut <;> exact hBuf
  have hLoad : loadIndirectV2 m (.vec (.int .i8 false)) ⟨nid + 1, 0⟩ =
      .ok (some (.vec ⟨some (nid + 0), 0, .isize⟩ 1 n)) :=
    loadIndirectV2_ok layoutOfTyV2_vec_u8
      (readBytes_ok rfl hFindV rfl rfl rfl) hDec
  exact ⟨hRef, hLoad, readVecFromRef_u8_ok hRef hLoad hBuf⟩

private theorem bufValid (cm : CallerMemory) (b : AllocByte) (len : UInt8)
    (n : UInt64) (isMut : Bool) (hLe : Nat.ble n.toNat 1 = true)
    (hInit : isSliceAllInit (([b].drop 0).take (n.toNat * 1)) = true) :
    ownedHeapBufValidInMem
      ⟨(entryMemoryWithCaller cm).nextAllocId + 2, cm.allocations ++
        [aBuf (entryMemoryWithCaller cm).nextAllocId b true,
         aVec (entryMemoryWithCaller cm).nextAllocId len]⟩
      isMut (.int .i8 false)
      ⟨some ((entryMemoryWithCaller cm).nextAllocId + 0), 0, .isize⟩ 1 n =
      .ok () := by
  have hFindB := (mem2_find (cm := cm) (b := b) (bl := true)
    (x := aVec (entryMemoryWithCaller cm).nextAllocId len) rfl).1
  refine ownedBuf_int_ok (aBuf (entryMemoryWithCaller cm).nextAllocId b true)
    layoutOfTyV2_u8 rfl hLe rfl rfl hFindB rfl rfl rfl ?_ ?_
  · cases isMut <;> rfl
  · exact hInit

private noncomputable def s0 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 0 0 [.immediate none, .dead, .dead, .dead, .dead]
    ⟨nid + 0, cm.allocations⟩

private noncomputable def s1 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 0 1 [.immediate none, .immediate none, .dead, .dead, .dead]
    ⟨nid + 0, cm.allocations⟩

private noncomputable def s2 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 1 0
    [.immediate none, .immediate (some (.vec ⟨some (nid + 0), 0, .isize⟩ 1 0)),
     .dead, .dead, .dead]
    ⟨nid + 1, cm.allocations ++ [aBuf nid .uninit true]⟩

private noncomputable def s3 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 1 2
    [.immediate none, .immediate (some (.vec ⟨some (nid + 0), 0, .isize⟩ 1 0)),
     .immediate (some .unit), .immediate none, .dead]
    ⟨nid + 1, cm.allocations ++ [aBuf nid .uninit true]⟩

private noncomputable def s4 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 1 3
    [.immediate none, .indirect ⟨nid + 1, 0⟩, .immediate (some .unit),
     vecRef nid, .dead]
    ⟨nid + 2, cm.allocations ++ [aBuf nid .uninit true, aVec nid 0]⟩

private noncomputable def s5 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 2 0
    [.immediate none, .indirect ⟨nid + 1, 0⟩, .immediate (some .unit),
     .immediate none, .dead]
    ⟨nid + 2, cm.allocations ++ [aBuf nid (.init 9 none) true, aVec nid 1]⟩

private noncomputable def s6 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 2 3
    [.immediate none, .indirect ⟨nid + 1, 0⟩, .dead, .dead, .immediate none]
    ⟨nid + 2, cm.allocations ++ [aBuf nid (.init 9 none) true, aVec nid 1]⟩

private noncomputable def s7 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 2 4
    [.immediate none, .indirect ⟨nid + 1, 0⟩, .dead, .dead, vecRef nid]
    ⟨nid + 2, cm.allocations ++ [aBuf nid (.init 9 none) true, aVec nid 1]⟩

private noncomputable def s8 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 3 0
    [.immediate (some retU1), .indirect ⟨nid + 1, 0⟩, .dead, .dead,
     .immediate none]
    ⟨nid + 2, cm.allocations ++ [aBuf nid (.init 9 none) true, aVec nid 1]⟩

private noncomputable def s9 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 3 1
    [.immediate (some retU1), .indirect ⟨nid + 1, 0⟩, .dead, .dead, .dead]
    ⟨nid + 2, cm.allocations ++ [aBuf nid (.init 9 none) true, aVec nid 1]⟩

private noncomputable def s10 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 4 0
    [.immediate (some retU1), .indirect ⟨nid + 1, 0⟩, .dead, .dead, .dead]
    ⟨nid + 2, cm.allocations ++
      [aBuf nid (.init 9 none) false, aVecUninit nid true]⟩

private noncomputable def s11 (cm : CallerMemory) (nid : Nat) : State :=
  st cm 4 1 [.immediate (some retU1), .dead, .dead, .dead, .dead]
    ⟨nid + 2, cm.allocations ++
      [aBuf nid (.init 9 none) false, aVecUninit nid false]⟩

/-- `bb0`: `_1 = Vec::with_capacity(1)` allocates a 1-byte buffer. -/
private theorem tr_withCap (cm : CallerMemory) :
    evalStepV2 (entryProgForBody Captured.program 0)
      (s1 cm (entryMemoryWithCaller cm).nextAllocId) =
      .step (s2 cm (entryMemoryWithCaller cm).nextAllocId) := by
  let nid := (entryMemoryWithCaller cm).nextAllocId
  have hCall : execCoreCallOpWithMem ⟨nid + 0, cm.allocations⟩
      (.vecWithCapacity (.int .i8 false))
      [(.int .isize false,
        .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 1)⟩)]
      (.vec (.int .i8 false)) =
      .ok (.vec ⟨some (nid + 0), 0, .isize⟩ 1 0,
        ⟨nid + 1, cm.allocations ++ [aBuf nid .uninit true]⟩) := by
    unfold execCoreCallOpWithMem execCoreCallOpWithMemOutcome
      execAllocCoreCallOutcome evalVecWithCapacityOutcome
    rfl
  exact evalStepV2_coreCall rfl rfl rfl rfl rfl rfl rfl hCall
    (writePlaceV2_imm_ok rfl rfl rfl)

/-- `bb1`: `_3 = &mut _1` moves `v` into a fresh stack allocation. -/
private theorem tr_refMut (cm : CallerMemory) :
    evalStepV2 (entryProgForBody Captured.program 0)
      (s3 cm (entryMemoryWithCaller cm).nextAllocId) =
      .step (s4 cm (entryMemoryWithCaller cm).nextAllocId) := by
  let nid := (entryMemoryWithCaller cm).nextAllocId
  have hFindV0 := (mem2_find (cm := cm) (b := .uninit) (bl := true)
    (x := ⟨nid + 1, 3, .mut, List.replicate 24 .uninit, true⟩) rfl).2
  have hStore : storeIndirectV2
      ⟨nid + 2, cm.allocations ++ [aBuf nid .uninit true,
        ⟨nid + 1, 3, .mut, List.replicate 24 .uninit, true⟩]⟩
      (.vec (.int .i8 false)) ⟨nid + 1, 0⟩
      (.vec ⟨some (nid + 0), 0, .isize⟩ 1 0) =
      .ok ⟨nid + 2, cm.allocations ++ [aBuf nid .uninit true, aVec nid 0]⟩ := by
    refine storeIndirectV2_ok layoutOfTyV2_vec_u8
      (encodeValV2_vec_u8 (nid + 0) 1 0) ?_
    rw [writeBytes_ok _ rfl hFindV0 rfl rfl rfl rfl]
    dsimp only
    rw [replaceAllocation_append_nid rfl]
    rw [replaceAllocation_cons_ne (natBeq_add_ne nid 0 1 rfl)]
    rw [replaceAllocation_cons_eq (natBeq_add_eq nid 1 1 rfl)]
    rfl
  have hStore' : storeIndirectV2
      ⟨nid + 2, (cm.allocations ++ [aBuf nid .uninit true]) ++
        [⟨nid + 1, 3, .mut, List.replicate 24 .uninit, true⟩]⟩
      (.vec (.int .i8 false)) ⟨nid + 1, 0⟩
      (.vec ⟨some (nid + 0), 0, .isize⟩ 1 0) =
      .ok ⟨nid + 2, cm.allocations ++ [aBuf nid .uninit true, aVec nid 0]⟩ := by
    rw [List.append_assoc]; exact hStore
  have hRef := (readVec_mem2 cm .uninit 0 0 true rfl
    (bufValid cm .uninit 0 0 true rfl rfl)).1
  exact evalStepV2_assign_ref_local rfl rfl rfl rfl
    (promoteLocalToMemory_imm_ok rfl rfl layoutOfTyV2_vec_u8 hStore' rfl)
    hRef (writePlaceV2_imm_ok rfl rfl rfl)

/-- `bb1`: `_2 = Vec::push(move _3, 9)` writes into the spare capacity. -/
private theorem tr_push (cm : CallerMemory) :
    evalStepV2 (entryProgForBody Captured.program 0)
      (s4 cm (entryMemoryWithCaller cm).nextAllocId) =
      .step (s5 cm (entryMemoryWithCaller cm).nextAllocId) := by
  let nid := (entryMemoryWithCaller cm).nextAllocId
  have hRead := (readVec_mem2 cm .uninit 0 0 true rfl
    (bufValid cm .uninit 0 0 true rfl rfl)).2.2
  have hFind := mem2_find (cm := cm) (b := .uninit) (bl := true)
    (x := aVec nid 0) rfl
  have hWrBuf : writeBytes
      ⟨nid + 2, cm.allocations ++ [aBuf nid .uninit true, aVec nid 0]⟩
      ⟨nid + 0, UInt64.toNat 0⟩ 0 [.init 9 none] =
      .ok ⟨nid + 2, cm.allocations ++
        [aBuf nid (.init 9 none) true, aVec nid 0]⟩ := by
    rw [writeBytes_ok _ rfl hFind.1 rfl rfl rfl rfl]
    dsimp only
    rw [replaceAllocation_append_nid rfl]
    rw [replaceAllocation_cons_eq (natBeq_add_eq nid 0 0 rfl)]
    rfl
  have hFindV1 := (mem2_find (cm := cm) (b := .init 9 none) (bl := true)
    (x := aVec nid 0) rfl).2
  have hWrVec : writeVecToRef
      ⟨nid + 2, cm.allocations ++ [aBuf nid (.init 9 none) true, aVec nid 0]⟩
      ⟨some (nid + 1), UInt64.ofNat 0, .isize⟩
      ⟨.int .i8 false, ⟨some (nid + 0), 0, .isize⟩, 1,
        UInt64.ofNat (UInt64.toNat 0 + 1)⟩ =
      .ok ⟨nid + 2, cm.allocations ++
        [aBuf nid (.init 9 none) true, aVec nid 1]⟩ := by
    refine writeVecToRef_u8_ok
      (storeIndirectV2_ok layoutOfTyV2_vec_u8
        (encodeValV2_vec_u8 (nid + 0) 1 1) ?_)
    rw [writeBytes_ok _ rfl hFindV1 rfl rfl rfl rfl]
    dsimp only
    rw [replaceAllocation_append_nid rfl]
    rw [replaceAllocation_cons_ne (natBeq_add_ne nid 0 1 rfl)]
    rw [replaceAllocation_cons_eq (natBeq_add_eq nid 1 1 rfl)]
    rfl
  exact evalStepV2_coreCall rfl rfl rfl rfl rfl rfl rfl
    (evalVecPush_u8_inBounds hRead rfl rfl rfl rfl hWrBuf hWrVec)
    (writePlaceV2_imm_ok rfl rfl rfl)

/-- `bb2`: `_4 = &_1` borrows the in-memory `v`. -/
private theorem tr_refShared (cm : CallerMemory) :
    evalStepV2 (entryProgForBody Captured.program 0)
      (s6 cm (entryMemoryWithCaller cm).nextAllocId) =
      .step (s7 cm (entryMemoryWithCaller cm).nextAllocId) := by
  have hRef := (readVec_mem2 cm (.init 9 none) 1 1 false rfl
    (bufValid cm (.init 9 none) 1 1 false rfl rfl)).1
  exact evalStepV2_assign_ref_local rfl rfl rfl rfl
    (promoteLocalToMemory_indirect_ok rfl rfl rfl)
    hRef (writePlaceV2_imm_ok rfl rfl rfl)

/-- `bb2`: `_0 = Vec::len(move _4)` reads length `1`. -/
private theorem tr_len (cm : CallerMemory) :
    evalStepV2 (entryProgForBody Captured.program 0)
      (s7 cm (entryMemoryWithCaller cm).nextAllocId) =
      .step (s8 cm (entryMemoryWithCaller cm).nextAllocId) := by
  have hRead := (readVec_mem2 cm (.init 9 none) 1 1 false rfl
    (bufValid cm (.init 9 none) 1 1 false rfl rfl)).2.2
  exact evalStepV2_coreCall rfl rfl rfl rfl rfl rfl rfl
    (evalVecLen_u8 hRead)
    (writePlaceV2_imm_ok rfl rfl rfl)

/-- `bb3`: `drop(_1)` frees the buffer and deinitializes `v`'s slot. -/
private theorem tr_drop (cm : CallerMemory) :
    evalStepV2 (entryProgForBody Captured.program 0)
      (s9 cm (entryMemoryWithCaller cm).nextAllocId) =
      .step (s10 cm (entryMemoryWithCaller cm).nextAllocId) := by
  let nid := (entryMemoryWithCaller cm).nextAllocId
  have hVec := readVec_mem2 cm (.init 9 none) 1 1 true rfl
    (bufValid cm (.init 9 none) 1 1 true rfl rfl)
  have hFind := mem2_find (cm := cm) (b := .init 9 none) (bl := true)
    (x := aVec nid 1) rfl
  have hRetire : deallocateStack
      ⟨nid + 2, cm.allocations ++ [aBuf nid (.init 9 none) true, aVec nid 1]⟩
      ⟨nid + 0, 0⟩ =
      .ok ⟨nid + 2, cm.allocations ++
        [aBuf nid (.init 9 none) false, aVec nid 1]⟩ := by
    rw [deallocateStack_ok _ rfl hFind.1 rfl rfl]
    rw [replaceAllocation_append_nid rfl]
    rw [replaceAllocation_cons_eq (natBeq_add_eq nid 0 0 rfl)]
    rfl
  have hGlue := dropGlueV2_vec_u8_ok
    (bufValid cm (.init 9 none) 1 1 true rfl rfl) rfl hRetire
  have hFindV := (mem2_find (cm := cm) (b := .init 9 none) (bl := false)
    (x := aVec nid 1) rfl).2
  have hDeinit : deinitIndirectV2
      ⟨nid + 2, cm.allocations ++ [aBuf nid (.init 9 none) false, aVec nid 1]⟩
      (.vec (.int .i8 false)) ⟨nid + 1, 0⟩ =
      .ok ⟨nid + 2, cm.allocations ++
        [aBuf nid (.init 9 none) false, aVecUninit nid true]⟩ := by
    unfold deinitIndirectV2
    rw [layoutOfTyV2_vec_u8]; dsimp only
    apply writeUninit_ok
    rw [writeBytes_ok _ rfl hFindV rfl rfl rfl rfl]
    dsimp only
    rw [replaceAllocation_append_nid rfl]
    rw [replaceAllocation_cons_ne (natBeq_add_ne nid 0 1 rfl)]
    rw [replaceAllocation_cons_eq (natBeq_add_eq nid 1 1 rfl)]
    rfl
  exact evalStepV2_drop_indirect rfl rfl rfl rfl rfl rfl rfl rfl
    hVec.2.1 hGlue hDeinit

/-- `bb4`: `StorageDead(_1)` frees `v`'s stack slot. -/
private theorem tr_deadV (cm : CallerMemory) :
    evalStepV2 (entryProgForBody Captured.program 0)
      (s10 cm (entryMemoryWithCaller cm).nextAllocId) =
      .step (s11 cm (entryMemoryWithCaller cm).nextAllocId) := by
  let nid := (entryMemoryWithCaller cm).nextAllocId
  have hFind := (mem2_find (cm := cm) (b := .init 9 none) (bl := false)
    (x := aVecUninit nid true) rfl).2
  have hDealloc : deallocateStack
      ⟨nid + 2, cm.allocations ++
        [aBuf nid (.init 9 none) false, aVecUninit nid true]⟩
      ⟨nid + 1, 0⟩ =
      .ok ⟨nid + 2, cm.allocations ++
        [aBuf nid (.init 9 none) false, aVecUninit nid false]⟩ := by
    rw [deallocateStack_ok _ rfl hFind rfl rfl]
    rw [replaceAllocation_append_nid rfl]
    rw [replaceAllocation_cons_ne (natBeq_add_ne nid 0 1 rfl)]
    rw [replaceAllocation_cons_eq (natBeq_add_eq nid 1 1 rfl)]
    rfl
  exact evalStepV2_storageDead_indirect rfl rfl rfl rfl rfl rfl hDealloc

/-- `bb4`: `return` with every allocation the call made dead, so the
caller-visible memory is the caller's. -/
private theorem tr_return (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    evalStepV2 (entryProgForBody Captured.program 0)
      (s11 cm (entryMemoryWithCaller cm).nextAllocId) =
      .done (.returned ⟨retU1, cm⟩) := by
  let nid := (entryMemoryWithCaller cm).nextAllocId
  have hMem : extractReturnMemoryV2 cm
      ⟨nid + 2, cm.allocations ++
        [aBuf nid (.init 9 none) false, aVecUninit nid false]⟩
      [.immediate (some retU1), .dead, .dead, .dead, .dead] = cm := by
    rw [extractReturnMemoryV2_append hCM]
    rw [calleeLive_cons_dead (a := aBuf nid (.init 9 none) false) rfl]
    rw [calleeLive_cons_dead (a := aVecUninit nid false) rfl]
    change (⟨cm.allocations ++ []⟩ : CallerMemory) = cm
    rw [List.append_nil]
  refine Eq.trans
    (evalStepV2_return_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  exact congrArg (fun c => StepResult.done (TerminalOut.returned ⟨retU1, c⟩))
    hMem

private theorem body0_chain (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    ChainStepV2 (entryProgForBody Captured.program 0)
      (s0 cm (entryMemoryWithCaller cm).nextAllocId)
      (.done (.returned ⟨retU1, cm⟩)) :=
  .step rfl <| .step (tr_withCap cm) <| .step rfl <| .step rfl <|
  .step (tr_refMut cm) <| .step (tr_push cm) <| .step rfl <| .step rfl <|
  .step rfl <| .step (tr_refShared cm) <| .step (tr_len cm) <| .step rfl <|
  .step (tr_drop cm) <| .step (tr_deadV cm) <| .base (tr_return cm hCM)

private theorem body0_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    BehaviorV2 (entryProgForBody Captured.program 0) q
      (TerminalOut.returned ⟨retU1, q.callerMem⟩) := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hInit : initStateV2 (entryProgForBody Captured.program 0) q =
      .ok (s0 q.callerMem (entryMemoryWithCaller q.callerMem).nextAllocId) := by
    rcases hValid with ⟨_, hArgs, hRefs, hSpans⟩
    have hStatic :
        BodyStaticAdmittedV2 (entryProgForBody Captured.program 0)
          Captured.body_0 = true := by
      unfold BodyStaticAdmittedV2; decide
    have hBase := initStateV2_ok_of (p := (entryProgForBody Captured.program 0))
      (body := Captured.body_0) rfl hStatic ⟨hCM, hArgs, hRefs, hSpans⟩
    have hP0 : (entryProgForBody Captured.program 0).entryDefId = 0 := rfl
    have hArgsEmpty : q.args = [] := by
      cases hQ : q.args with
      | nil => rfl
      | cons _ _ =>
        rw [hQ] at hArgs
        unfold checkArgsMatchV2 at hArgs
        cases hArgs
    rw [hBase, hP0, hArgsEmpty]; rfl
  exact spec_and_behaviorV2_of_chainStep hInit (body0_chain q.callerMem hCM)

/-! ## Top-Level Crate Verification Theorem -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, ?_⟩
      intro q hValid _
      exact (body0_ok q hValid).1
    | succ _ =>
      cases hBody
  · intro q hValid
    exact body0_ok q hValid

end Proof
