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

namespace Proof

open Trusted.MirAst Trusted.MirSemantics

/-! ## Generic Step, List, and Return-Memory Helpers -/

private theorem ite_bool_false {α : Type u} {b : Bool} {t f : α}
    (h : b = false) : (if b = true then t else f) = f := by
  rw [h]; rfl

private theorem ite_bool_true {α : Type u} {b : Bool} {t f : α}
    (h : b = true) : (if b = true then t else f) = t := by
  rw [h]; rfl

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

private theorem findAllocation_append_of_lt {id : AllocId}
    {pref ext : List Allocation}
    (hLt : ∀ a ∈ pref, a.allocId < id) :
    findAllocation id (pref ++ ext) = findAllocation id ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x.allocId id then some x
      else findAllocation id (xs ++ ext)) = findAllocation id ext
    have hNe : Nat.beq x.allocId id = false := by
      cases hEq : Nat.beq x.allocId id with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hEq) (Nat.ne_of_lt (hLt x (.head xs)))
    rw [hNe]
    exact ih (fun a ha => hLt a (.tail x ha))

private theorem replaceAllocation_append_of_lt {a' : Allocation}
    {pref ext : List Allocation}
    (hLt : ∀ a ∈ pref, a.allocId < a'.allocId) :
    replaceAllocation a' (pref ++ ext) = pref ++ replaceAllocation a' ext := by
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
        exact absurd (Nat.eq_of_beq_eq_true hEq) (Nat.ne_of_lt (hLt x (.head xs)))
    rw [hNe]
    exact congrArg (x :: ·) (ih (fun a ha => hLt a (.tail x ha)))

private theorem findAllocation_append_of_some {id : AllocId}
    {pref ext : List Allocation} {a : Allocation}
    (h : findAllocation id pref = some a) :
    findAllocation id (pref ++ ext) = some a := by
  induction pref with
  | nil => cases h
  | cons x xs ih =>
    change (if Nat.beq x.allocId id then some x
      else findAllocation id xs) = some a at h
    change (if Nat.beq x.allocId id then some x
      else findAllocation id (xs ++ ext)) = some a
    cases hEq : Nat.beq x.allocId id with
    | true => rw [hEq] at h; exact h
    | false => rw [hEq] at h; exact ih h

private theorem maxAllocId_ge (a : Allocation) :
    ∀ allocs : List Allocation, a ∈ allocs → a.allocId ≤ maxAllocId allocs
  | [], h => by cases h
  | x :: xs, h => by
    cases h with
    | head _ => dsimp only [maxAllocId]; exact Nat.le_max_left _ _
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
    dsimp only [entryMemoryWithCaller]; exact Nat.le_trans
      (Nat.succ_le_succ (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) (Nat.le_add_right _ k)

private theorem mem_lt_entryNextAllocId0 (cm : CallerMemory) :
    ∀ a ∈ cm.allocations,
      a.allocId < (entryMemoryWithCaller cm).nextAllocId := by
  intro a ha
  have h := mem_lt_entryNextAllocId cm 0 a ha
  rw [Nat.add_zero] at h
  exact h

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
        natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds (rest ++ l2)
      else calleeLiveAllocations cIds fIds (rest ++ l2)) =
      (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds rest
      else calleeLiveAllocations cIds fIds rest) ++
        calleeLiveAllocations cIds fIds l2
    cases (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds && natNotElem a.allocId fIds) with
    | true => exact congrArg (a :: ·) (calleeLive_append cIds fIds rest l2)
    | false => exact calleeLive_append cIds fIds rest l2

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

private theorem calleeLive_cons_frame {cIds fIds : List AllocId}
    {a : Allocation} {rest : List Allocation}
    (hF : natNotElem a.allocId fIds = false) :
    calleeLiveAllocations cIds fIds (a :: rest) =
      calleeLiveAllocations cIds fIds rest := by
  change (if (a.live && Mutability.beq a.mutability .mut &&
      natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
      a :: calleeLiveAllocations cIds fIds rest
    else calleeLiveAllocations cIds fIds rest) = _
  rw [hF, Bool.and_false]; rfl

private theorem extractReturnMemoryV2_append_frame2 {cm : CallerMemory}
    {nid' : Nat} {a1 a2 : Allocation} {locals : List LocalSlot}
    (hCM : validCallerMemory cm = true)
    (hF1 : natNotElem a1.allocId (frameLocalAllocIds locals) = false)
    (hF2 : natNotElem a2.allocId (frameLocalAllocIds locals) = false) :
    extractReturnMemoryV2 cm ⟨nid', cm.allocations ++ [a1, a2]⟩ locals = cm := by
  unfold extractReturnMemoryV2
  rw [extractCallerMemory_append_eq hCM]
  rw [calleeLive_append, calleeLive_caller _ cm.allocations cm.allocations
    (fun _ h => h)]
  rw [calleeLive_cons_frame hF1, calleeLive_cons_frame hF2]
  cases cm with
  | mk allocs =>
    change CallerMemory.mk (allocs ++ []) = CallerMemory.mk allocs
    rw [List.append_nil]

private theorem extractReturnMemoryV2_entry {cm : CallerMemory}
    {locals : List LocalSlot} (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals = cm := by
  have h1 : entryMemoryWithCaller cm =
      ⟨(entryMemoryWithCaller cm).nextAllocId, cm.allocations ++ []⟩ := by
    dsimp only [entryMemoryWithCaller]; rw [List.append_nil]
  rw [h1]
  unfold extractReturnMemoryV2
  rw [extractCallerMemory_append_eq hCM]
  rw [calleeLive_append, calleeLive_caller _ cm.allocations cm.allocations
    (fun _ h => h)]
  cases cm with
  | mk allocs =>
    change CallerMemory.mk (allocs ++ []) = CallerMemory.mk allocs
    rw [List.append_nil]

/-! ## Little-Endian Pointer Roundtrip Helpers -/

private theorem natOfLe_leBytes :
    ∀ (n v : Nat), v < 256 ^ n → natOfLeBytes (leBytesOfNat n v) = v
  | 0, v, h => by
    have hv : v = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le v)
    rw [hv]; rfl
  | n + 1, v, h => by
    have hDiv : v / 256 < 256 ^ n :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    change (BitVec.ofNat 8 (v % 256)).toNat +
      256 * natOfLeBytes (leBytesOfNat n (v / 256)) = v
    rw [BitVec.toNat_ofNat, natOfLe_leBytes n (v / 256) hDiv]
    rw [Nat.mod_eq_of_lt (Nat.mod_lt v (by decide) : v % 256 < 2 ^ 8)]
    exact Nat.mod_add_div v 256

private theorem uint64_ofNat_toNat (c : UInt64) : UInt64.ofNat c.toNat = c := by
  cases c with
  | ofBitVec bv =>
    exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq
      (by
        change (BitVec.ofNat 64 bv.toNat).toNat = bv.toNat
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bv.isLt))

private theorem uint64_toNat_lt (c : UInt64) : c.toNat < 256 ^ 8 := by
  cases c with
  | ofBitVec bv => exact bv.isLt

private theorem decode_le8 (c : UInt64) :
    UInt64.ofNat (decodeUInt profileV2TargetEndian
      (encodeUInt .little 8 c.toNat)) = c := by
  change UInt64.ofNat (natOfLeBytes (leBytesOfNat 8 c.toNat)) = c
  rw [natOfLe_leBytes 8 c.toNat (uint64_toNat_lt c), uint64_ofNat_toNat]

private theorem initBytes_map_init (bs : List UInt8) (prov : Option AllocId) :
    initBytes? (bs.map (fun b => AllocByte.init b prov)) = some bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    dsimp only [List.map, initBytes?]
    rw [ih]

private theorem provMatch_all_eq (prov : Option AllocId) :
    ∀ (bs : List UInt8),
      provMatch prov (bs.map (fun b => AllocByte.init b prov)) = some prov
  | [] => rfl
  | b :: rest => by
    dsimp only [List.map, provMatch]
    cases prov with
    | none => exact provMatch_all_eq none rest
    | some id =>
      dsimp only
      rw [Nat.beq_refl]
      exact provMatch_all_eq (some id) rest

private theorem readPtrProv_all_eq (prov : Option AllocId) :
    ∀ (bs : List UInt8),
      bs ≠ [] →
      readPtrProv? (bs.map (fun b => AllocByte.init b prov)) = some prov
  | [], h => absurd rfl h
  | b :: rest, _ => by
    dsimp only [List.map, readPtrProv?]
    exact provMatch_all_eq prov rest

private noncomputable def ptrBytes (p : PtrVal) : List AllocByte :=
  (encodeUInt .little 8 p.offsetBytes.toNat).map
    (fun b => AllocByte.init b p.allocId)

private theorem encodeValV2_shared_ref_u32 (p : PtrVal) (hW : p.width = .isize) :
    encodeValV2 profileV2TargetEndian (.ref .shared (.int .i32 false))
        (.ptr p) = .ok (ptrBytes p) := by
  cases p with
  | mk prov off w =>
    cases hW; rfl

private theorem decodeValV2_ptrBytes_shared_ref_u32 (p : PtrVal)
    (hW : p.width = .isize) :
    decodeValV2 profileV2TargetEndian (.ref .shared (.int .i32 false))
        (ptrBytes p) = .ok (some (.ptr p)) := by
  cases p with
  | mk prov off w =>
    cases hW
    have hLen : (ptrBytes ⟨prov, off, .isize⟩).length = 8 := rfl
    have hNe : encodeUInt .little 8 off.toNat ≠ [] := by
      intro h; cases h
    dsimp only [ptrBytes, decodeValV2, decodePtrLikeV2, isUnsizedTy]
    rw [ite_bool_false (by rfl), initBytes_map_init,
      readPtrProv_all_eq prov _ hNe]
    dsimp only
    rw [decode_le8]; rfl

private theorem checkArgs2_elim {v1 v2 : Val} {t1 t2 : MirTy}
    (h : checkArgsMatchV2 [v1, v2] [t1, t2] = true) :
    checkValV2 v1 t1 = true ∧ checkValV2 v2 t2 = true := by
  dsimp only [checkArgsMatchV2] at h
  cases h1 : checkValV2 v1 t1 with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    cases h2 : checkValV2 v2 t2 with
    | false => rw [h2] at h; cases h
    | true => exact ⟨rfl, rfl⟩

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

private theorem val_ptr_of_check_ref_u32 {v : Val}
    (h : checkValV2 v (.ref .shared (.int .i32 false)) = true) :
    ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  cases v with
  | ptr p =>
    unfold checkValV2 at h
    cases hw : p.width <;> rw [hw] at h <;> try cases h
    exact ⟨p, rfl, hw⟩
  | boxPtr _ opt => cases opt <;> cases h
  | optionVal opt => cases opt <;> cases h
  | _ => cases h

private theorem val_unit_of_check {v : Val}
    (h : checkValV2 v .unit = true) : v = .unit := by
  cases v with
  | unit => rfl
  | boxPtr _ opt => cases opt <;> cases h
  | optionVal opt => cases opt <;> cases h
  | _ => cases h

private theorem val_u8_of_check {v : Val}
    (h : checkValV2 v (.int .i8 false) = true) :
    ∃ sv : ScalarVal, v = .scalar sv ∧ sv.width = .i8 ∧
      sv.signed = false ∧ truncateBits .i8 sv.bits = sv.bits := by
  cases v with
  | scalar sv =>
    unfold checkValV2 checkVal Val.ty? ScalarVal.wf at h
    dsimp only at h
    cases ht : (truncateBits sv.width sv.bits == sv.bits) with
    | false => rw [ht] at h; cases h
    | true =>
      rw [ht] at h
      cases hw : sv.width <;> rw [hw] at h <;> try cases h
      cases hs : sv.signed <;> rw [hs] at h <;> try cases h
      rw [hw] at ht
      exact ⟨sv, rfl, hw, hs, beq_iff_eq.mp ht⟩
  | boxPtr _ opt => cases opt <;> cases h
  | optionVal opt => cases opt <;> cases h
  | _ => cases h

private theorem checkArgs_len2 {args : List Val} {t1 t2 : MirTy}
    (h : checkArgsMatchV2 args [t1, t2] = true) :
    ∃ v1 v2 : Val, args = [v1, v2] ∧
      checkValV2 v1 t1 = true ∧ checkValV2 v2 t2 = true := by
  cases args with
  | nil => cases h
  | cons v1 rest1 =>
    cases rest1 with
    | nil =>
      dsimp only [checkArgsMatchV2] at h
      cases h1 : checkValV2 v1 t1 <;> rw [h1] at h <;> cases h
    | cons v2 rest2 =>
      cases rest2 with
      | cons _ _ =>
        dsimp only [checkArgsMatchV2] at h
        cases h1 : checkValV2 v1 t1 <;> rw [h1] at h <;> try cases h
        cases h2 : checkValV2 v2 t2 <;> rw [h2] at h <;> cases h
      | nil =>
        have ⟨h1, h2⟩ := checkArgs2_elim h
        exact ⟨v1, v2, rfl, h1, h2⟩

/-! ## Body 0: `default_u32_and_bool` -/

private theorem body0_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    BehaviorV2 (entryProgForBody Captured.program 0) q
      (TerminalOut.returned
        ⟨.tuple [.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩, .bool false],
          q.callerMem⟩) := by
  have ⟨hCM, hArgs, _, _⟩ := hValid
  cases hQ : q.args with
  | cons _ _ => rw [hQ] at hArgs; cases hArgs
  | nil =>
    let s0 : State :=
      ⟨[⟨0, 0, 0, [.immediate none, .dead, .dead], none, none, none⟩],
        q.callerMem, entryMemoryWithCaller q.callerMem⟩
    have hInit : initStateV2 (entryProgForBody Captured.program 0) q = .ok s0 := by
      unfold initStateV2
      rw [hCM, hQ]; rfl
    let m0 := entryMemoryWithCaller q.callerMem
    let u0 := Val.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩
    have hChain : ChainStepV2 (entryProgForBody Captured.program 0) s0
        (.done (.returned ⟨.tuple [u0, .bool false], q.callerMem⟩)) := by
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 0, 1, [.immediate none, .immediate none, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 1, 0, [.immediate none, .immediate (some u0), .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 1, 1, [.immediate none, .immediate (some u0), .immediate none],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 2, 0, [.immediate none, .immediate (some u0),
          .immediate (some (.bool false))], none, none, none⟩],
          q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 2, 1, [.immediate (some (.tuple [u0, .bool false])),
          .immediate none, .immediate none], none, none, none⟩],
          q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 2, 2, [.immediate (some (.tuple [u0, .bool false])),
          .immediate none, .dead], none, none, none⟩],
          q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 2, 3, [.immediate (some (.tuple [u0, .bool false])),
          .dead, .dead], none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      apply ChainStepV2.base
      unfold evalStepV2 evalTerminatorV2
      dsimp only [entryProgForBody, Captured.program, Captured.body_0,
        Trusted.MirSemantics.getElem?, List.length, Nat.beq, hasEscapingRodataPtr,
        ptrOrRefAllocIds, ptrOrRefAllocIdsList, anyRodataAllocId,
        refsStayInCallerMem, refAllocIds, refAllocIdsList, refsValidInMem,
        refsValidInMemList, valueAccessSpans, tyHasNestedHeapHandleV2,
        refAccessSpans, refAccessSpansList,
        spansPairwiseDisjoint]
      rw [extractReturnMemoryV2_entry hCM]; rfl
    exact wellFormed_and_behavior_of_chain hInit hChain

/-! ## Body 1: `ref_u32_eq_ne` -/

private theorem decodeVal_u32_is_scalar {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.int .i32 false) bs =
      .ok (some v)) :
    ∃ sv : ScalarVal, v = .scalar sv ∧ sv.width = .i32 ∧ sv.signed = false := by
  have hLay : layoutOfTy (.int .i32 false) = some ⟨4, 2⟩ := rfl
  change decodeVal profileV2TargetEndian (.int .i32 false) bs = .ok (some v) at h
  unfold decodeVal at h
  dsimp only at h
  rw [hLay] at h
  dsimp only at h
  cases hLen : Nat.beq bs.length 4 with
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
      cases hTr : (truncateBits IntWidth.i32
          (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
          BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
      | true => rw [hTr] at h; cases h
      | false =>
        rw [hTr] at h
        injection h with hSome
        injection hSome with hVal
        exact ⟨_, hVal.symm, rfl, rfl⟩

private theorem refValid_u32_inv {m : MemoryState} {p : PtrVal}
    (h : refValidInMem m .shared (.int .i32 false) (.ptr p) = .ok ()) :
    ∃ (id : AllocId) (a : Allocation) (sv : ScalarVal),
      p.allocId = some id ∧
      findAllocation id m.allocations = some a ∧
      a.live = true ∧
      isInBounds a p.offsetBytes.toNat 4 = true ∧
      isAligned a p.offsetBytes.toNat 2 = true ∧
      decodeValV2 profileV2TargetEndian (.int .i32 false)
        ((a.bytes.drop p.offsetBytes.toNat).take 4) = .ok (some (.scalar sv)) ∧
      loadIndirectV2 m (.int .i32 false) ⟨id, p.offsetBytes.toNat⟩ =
        .ok (some (.scalar sv)) ∧
      sv.width = .i32 ∧ sv.signed = false := by
  have hLay : layoutOfTyV2 (.int .i32 false) = some ⟨4, 2⟩ := rfl
  unfold refValidInMem at h
  dsimp only [isSupportedV2PointeeTy, isSizedNoRefV2Ty, isSupportedV2DataTy,
    isOverflowPairTy, isSupportedScalarOrUnitTy, isHeapHandleTyV2] at h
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
        cases hBnd : isInBounds a p.offsetBytes.toNat 4 with
        | false => rw [hBnd] at h; cases h
        | true =>
          rw [hBnd] at h
          cases hAl : isAligned a p.offsetBytes.toNat 2 with
          | false => rw [hAl] at h; cases h
          | true =>
            rw [hAl] at h
            cases hDec : decodeValV2 profileV2TargetEndian (.int .i32 false)
                ((a.bytes.drop p.offsetBytes.toNat).take 4) with
            | error k => rw [hDec] at h; cases h
            | ok optV =>
              rw [hDec] at h
              cases optV with
              | none => cases h
              | some v =>
                let ⟨sv, hV, hW, hS⟩ := decodeVal_u32_is_scalar hDec
                subst hV
                have hLoad : loadIndirectV2 m (.int .i32 false)
                    ⟨id, p.offsetBytes.toNat⟩ = .ok (some (.scalar sv)) := by
                  unfold loadIndirectV2 readBytes
                  rw [hLay]; dsimp only
                  rw [hFind]; dsimp only
                  rw [hLive, hBnd, hAl]
                  change (match (if false = true then Except.error FaultKind.undefined
                      else Except.ok ((a.bytes.drop p.offsetBytes.toNat).take 4)) with
                    | Except.error k => Except.error k
                    | Except.ok bytes =>
                      decodeValV2 profileV2TargetEndian (.int .i32 false) bytes) =
                    Except.ok (some (.scalar sv))
                  exact hDec
                exact ⟨id, a, sv, rfl, hFind, hLive, hBnd, hAl, hDec, hLoad, hW, hS⟩

private theorem sharedIntRefValid_of_find {m : MemoryState} {p : PtrVal}
    {id : AllocId} {a : Allocation} {sv : ScalarVal}
    (hId : p.allocId = some id)
    (hFind : findAllocation id m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a p.offsetBytes.toNat 4 = true)
    (hAl : isAligned a p.offsetBytes.toNat 2 = true)
    (hDec : decodeValV2 profileV2TargetEndian (.int .i32 false)
      ((a.bytes.drop p.offsetBytes.toNat).take 4) = .ok (some (.scalar sv))) :
    sharedIntRefValidInMem m .i32 false p = .ok () := by
  have hLay : intLayout .i32 = ⟨4, 2⟩ := rfl
  unfold sharedIntRefValidInMem
  rw [hLay]
  dsimp only
  rw [hId]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hLive, hBnd, hAl]
  change (if false = true then Except.error FaultKind.undefined else
    match decodeValV2 profileV2TargetEndian (.int .i32 false)
        ((a.bytes.drop p.offsetBytes.toNat).take 4) with
    | Except.ok (some _) => Except.ok ()
    | Except.ok none => Except.error FaultKind.undefined
    | Except.error k => Except.error k) = Except.ok ()
  rw [hDec]; rfl

private theorem loadIndirect_u32_of_find {m : MemoryState} {id : AllocId}
    {off : Nat} {a : Allocation} {sv : ScalarVal}
    (hFind : findAllocation id m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a off 4 = true)
    (hAl : isAligned a off 2 = true)
    (hDec : decodeValV2 profileV2TargetEndian (.int .i32 false)
      ((a.bytes.drop off).take 4) = .ok (some (.scalar sv))) :
    loadIndirectV2 m (.int .i32 false) ⟨id, off⟩ = .ok (some (.scalar sv)) := by
  have hLay : layoutOfTyV2 (.int .i32 false) = some ⟨4, 2⟩ := rfl
  unfold loadIndirectV2 readBytes
  rw [hLay]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hLive, hBnd, hAl]
  change (match (if false = true then Except.error FaultKind.undefined
      else Except.ok ((a.bytes.drop off).take 4)) with
    | Except.error k => Except.error k
    | Except.ok bytes =>
      decodeValV2 profileV2TargetEndian (.int .i32 false) bytes) =
    Except.ok (some (.scalar sv))
  exact hDec

private theorem body1_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    match q.args with
    | [.ptr p1, .ptr p2] =>
      match p1.allocId, p2.allocId with
      | some id1, some id2 =>
        match loadIndirectV2 (entryMemoryWithCaller q.callerMem)
            (.int .i32 false) ⟨id1, p1.offsetBytes.toNat⟩,
          loadIndirectV2 (entryMemoryWithCaller q.callerMem)
            (.int .i32 false) ⟨id2, p2.offsetBytes.toNat⟩ with
        | .ok (some (.scalar sv1)), .ok (some (.scalar sv2)) =>
          let eqB := decide (decodeScalar sv1 = decodeScalar sv2)
          BehaviorV2 (entryProgForBody Captured.program 1) q
            (TerminalOut.returned ⟨.tuple [.bool eqB, .bool (!eqB)], q.callerMem⟩)
        | _, _ => False
      | _, _ => False
    | _ => False := by
  have ⟨hCM, hArgs, hRefs, hDisj⟩ := hValid
  let ⟨v1, v2, hQ, hArg1, hArg2⟩ := checkArgs_len2 hArgs
  let ⟨p1, hV1, hW1⟩ := val_ptr_of_check_ref_u32 hArg1
  let ⟨p2, hV2, hW2⟩ := val_ptr_of_check_ref_u32 hArg2
  subst hV1; subst hV2
  rw [hQ] at hArgs hRefs hDisj
  have ⟨hRefs1, hRefs2⟩ := refsValid2_elim hRefs
  have hR1 : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared (.int .i32 false) (.ptr p1) = .ok () := by
    unfold refsValidInMem at hRefs1
    cases h1 : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared (.int .i32 false) (.ptr p1) with
    | ok u => cases u; rfl
    | error k => rw [h1] at hRefs1; cases hRefs1
  have hR2 : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared (.int .i32 false) (.ptr p2) = .ok () := by
    unfold refsValidInMem at hRefs2
    cases h2 : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared (.int .i32 false) (.ptr p2) with
    | ok u => cases u; rfl
    | error k => rw [h2] at hRefs2; cases hRefs2
  let ⟨id1, a1, sv1, hId1, hFind1, hLive1, hBnd1, hAl1, hDec1, hLoad1, hSv1W, hSv1S⟩ :=
    refValid_u32_inv hR1
  let ⟨id2, a2, sv2, hId2, hFind2, hLive2, hBnd2, hAl2, hDec2, hLoad2, hSv2W, hSv2S⟩ :=
    refValid_u32_inv hR2
  let m0 := entryMemoryWithCaller q.callerMem
  let nid := m0.nextAllocId
  let bs1 := ptrBytes p1
  let bs2 := ptrBytes p2
  let alloc1 : Allocation := ⟨nid, 3, .mut, bs1, true⟩
  let alloc2 : Allocation := ⟨nid + 1, 3, .mut, bs2, true⟩
  let m1 : MemoryState := ⟨nid + 1, q.callerMem.allocations ++ [alloc1]⟩
  let m2 : MemoryState :=
    ⟨nid + 2, q.callerMem.allocations ++ [alloc1, alloc2]⟩
  have hDecBs1 := decodeValV2_ptrBytes_shared_ref_u32 p1 hW1
  have hDecBs2 := decodeValV2_ptrBytes_shared_ref_u32 p2 hW2
  have hEncBs1 := encodeValV2_shared_ref_u32 p1 hW1
  have hEncBs2 := encodeValV2_shared_ref_u32 p2 hW2
  have hLenBs1 : bs1.length = 8 := rfl
  have hLenBs2 : bs2.length = 8 := rfl
  have hFind1_m1 : findAllocation id1 m1.allocations = some a1 :=
    findAllocation_append_of_some hFind1
  have hFind1_m2 : findAllocation id1 m2.allocations = some a1 :=
    findAllocation_append_of_some hFind1
  have hFind2_m2 : findAllocation id2 m2.allocations = some a2 :=
    findAllocation_append_of_some hFind2
  have hFindNid_m1 : findAllocation nid m1.allocations = some alloc1 := by
    change findAllocation nid (q.callerMem.allocations ++ [alloc1]) =
      some alloc1
    rw [findAllocation_append_of_lt (mem_lt_entryNextAllocId0 q.callerMem)]
    dsimp only [findAllocation]; rw [Nat.beq_refl]; rfl
  have hFindNid_m2 : findAllocation nid m2.allocations = some alloc1 := by
    change findAllocation nid
      (q.callerMem.allocations ++ [alloc1, alloc2]) = some alloc1
    rw [findAllocation_append_of_lt (mem_lt_entryNextAllocId0 q.callerMem)]
    dsimp only [findAllocation]; rw [Nat.beq_refl]; rfl
  have hFindNid1_m2 :
      findAllocation (nid + 1) m2.allocations = some alloc2 := by
    change findAllocation (nid + 1)
      (q.callerMem.allocations ++ [alloc1, alloc2]) = some alloc2
    rw [findAllocation_append_of_lt (mem_lt_entryNextAllocId q.callerMem 1)]
    dsimp only [findAllocation]
    have hNe : Nat.beq nid (nid + 1) = false := by
      cases hE : Nat.beq nid (nid + 1) with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hE)
          (Nat.ne_of_lt (Nat.lt_succ_self nid))
    rw [hNe, Nat.beq_refl]; rfl
  have hStore1 : storeIndirectV2
      ⟨nid + 1, q.callerMem.allocations ++
        [⟨nid, 3, .mut, List.replicate 8 .uninit, true⟩]⟩
      (.ref .shared (.int .i32 false)) ⟨nid, 0⟩ (.ptr p1) = .ok m1 := by
    unfold storeIndirectV2
    rw [hEncBs1]
    unfold writeBytes
    change (match findAllocation nid (q.callerMem.allocations ++
        [⟨nid, 3, .mut, List.replicate 8 .uninit, true⟩]) with
      | none => Except.error FaultKind.undefined
      | some a => _) = Except.ok m1
    rw [findAllocation_append_of_lt (mem_lt_entryNextAllocId0 q.callerMem)]
    dsimp only [findAllocation]; rw [Nat.beq_refl]
    dsimp only [isInBounds, isAligned, Mutability.beq, List.length_replicate]
    have hRep : replaceAllocation
        { allocId := nid, alignLog2 := 3, mutability := .mut,
          bytes := bs1 ++ (List.replicate 8 .uninit).drop bs1.length,
          live := true }
        (q.callerMem.allocations ++
          [⟨nid, 3, .mut, List.replicate 8 .uninit, true⟩]) =
        q.callerMem.allocations ++ [alloc1] := by
      rw [replaceAllocation_append_of_lt
        (mem_lt_entryNextAllocId0 q.callerMem)]
      dsimp only [replaceAllocation]; rw [Nat.beq_refl]
      dsimp only [alloc1]
      rw [hLenBs1]; rfl
    change (if false = true then Except.error FaultKind.undefined else
      Except.ok (MemoryState.mk (nid + 1)
        (replaceAllocation
          ⟨nid, 3, .mut, bs1 ++ (List.replicate 8 .uninit).drop bs1.length, true⟩
          (q.callerMem.allocations ++
            [⟨nid, 3, .mut, List.replicate 8 .uninit, true⟩])))) =
      Except.ok m1
    rw [hRep]; rfl
  have hStore2 : storeIndirectV2
      ⟨nid + 2, (q.callerMem.allocations ++ [alloc1]) ++
        [⟨nid + 1, 3, .mut, List.replicate 8 .uninit, true⟩]⟩
      (.ref .shared (.int .i32 false)) ⟨nid + 1, 0⟩ (.ptr p2) =
      .ok m2 := by
    unfold storeIndirectV2
    rw [hEncBs2]
    unfold writeBytes
    rw [List.append_assoc]
    change (match findAllocation (nid + 1) (q.callerMem.allocations ++
        [alloc1, ⟨nid + 1, 3, .mut, List.replicate 8 .uninit, true⟩]) with
      | none => Except.error FaultKind.undefined
      | some a => _) = Except.ok m2
    rw [findAllocation_append_of_lt (mem_lt_entryNextAllocId q.callerMem 1)]
    dsimp only [findAllocation]
    have hNe : Nat.beq nid (nid + 1) = false := by
      cases hE : Nat.beq nid (nid + 1) with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hE)
          (Nat.ne_of_lt (Nat.lt_succ_self nid))
    rw [hNe, Nat.beq_refl]
    dsimp only [isInBounds, isAligned, Mutability.beq, List.length_replicate]
    have hRep : replaceAllocation
        { allocId := nid + 1, alignLog2 := 3, mutability := .mut,
          bytes := bs2 ++ (List.replicate 8 .uninit).drop bs2.length,
          live := true }
        (q.callerMem.allocations ++
          [alloc1, ⟨nid + 1, 3, .mut, List.replicate 8 .uninit, true⟩]) =
        q.callerMem.allocations ++ [alloc1, alloc2] := by
      rw [replaceAllocation_append_of_lt
        (mem_lt_entryNextAllocId q.callerMem 1)]
      dsimp only [replaceAllocation]; rw [hNe, Nat.beq_refl]
      dsimp only [alloc2]
      rw [hLenBs2]; rfl
    change (if false = true then Except.error FaultKind.undefined else
      Except.ok (MemoryState.mk (nid + 2)
        (replaceAllocation
          ⟨nid + 1, 3, .mut, bs2 ++ (List.replicate 8 .uninit).drop bs2.length, true⟩
          (q.callerMem.allocations ++
            [alloc1, ⟨nid + 1, 3, .mut, List.replicate 8 .uninit, true⟩])))) =
      Except.ok m2
    rw [hRep]; rfl
  have hTakeBs1 : (List.drop 0 alloc1.bytes).take 8 = bs1 := by
    dsimp only [alloc1]; exact List.take_of_length_le (Nat.le_of_eq hLenBs1)
  have hTakeBs2 : (List.drop 0 alloc2.bytes).take 8 = bs2 := by
    dsimp only [alloc2]; exact List.take_of_length_le (Nat.le_of_eq hLenBs2)
  have hOuterRef1_m1 :
      refValidInMem m1 .shared (.ref .shared (.int .i32 false))
        (.ptr ⟨some nid, 0, .isize⟩) = .ok () := by
    unfold refValidInMem
    dsimp only [Mutability.beq]
    rw [hFindNid_m1]
    change (if false = true then Except.error FaultKind.undefined else
      match decodeValV2 profileV2TargetEndian (.ref .shared (.int .i32 false))
          ((List.drop 0 alloc1.bytes).take 8) with
      | Except.ok (some (Val.ptr innerP)) => sharedIntRefValidInMem m1 .i32 false innerP
      | Except.ok (some _) => Except.error FaultKind.unsupported
      | Except.ok none => Except.error FaultKind.undefined
      | Except.error k => Except.error k) = Except.ok ()
    rw [hTakeBs1, hDecBs1]
    exact sharedIntRefValid_of_find hId1 hFind1_m1 hLive1 hBnd1 hAl1 hDec1
  have hOuterRef1_m2 :
      refValidInMem m2 .shared (.ref .shared (.int .i32 false))
        (.ptr ⟨some nid, 0, .isize⟩) = .ok () := by
    unfold refValidInMem
    dsimp only [Mutability.beq]
    rw [hFindNid_m2]
    change (if false = true then Except.error FaultKind.undefined else
      match decodeValV2 profileV2TargetEndian (.ref .shared (.int .i32 false))
          ((List.drop 0 alloc1.bytes).take 8) with
      | Except.ok (some (Val.ptr innerP)) => sharedIntRefValidInMem m2 .i32 false innerP
      | Except.ok (some _) => Except.error FaultKind.unsupported
      | Except.ok none => Except.error FaultKind.undefined
      | Except.error k => Except.error k) = Except.ok ()
    rw [hTakeBs1, hDecBs1]
    exact sharedIntRefValid_of_find hId1 hFind1_m2 hLive1 hBnd1 hAl1 hDec1
  have hOuterRef2_m2 :
      refValidInMem m2 .shared (.ref .shared (.int .i32 false))
        (.ptr ⟨some (nid + 1), 0, .isize⟩) = .ok () := by
    unfold refValidInMem
    dsimp only [Mutability.beq]
    rw [hFindNid1_m2]
    change (if false = true then Except.error FaultKind.undefined else
      match decodeValV2 profileV2TargetEndian (.ref .shared (.int .i32 false))
          ((List.drop 0 alloc2.bytes).take 8) with
      | Except.ok (some (Val.ptr innerP)) => sharedIntRefValidInMem m2 .i32 false innerP
      | Except.ok (some _) => Except.error FaultKind.unsupported
      | Except.ok none => Except.error FaultKind.undefined
      | Except.error k => Except.error k) = Except.ok ()
    rw [hTakeBs2, hDecBs2]
    exact sharedIntRefValid_of_find hId2 hFind2_m2 hLive2 hBnd2 hAl2 hDec2
  have hLoadRef1 : loadRefIntV2 m2 .i32 false ⟨some nid, 0, .isize⟩ =
      .ok (.scalar sv1) := by
    unfold loadRefIntV2; dsimp only
    rw [hOuterRef1_m2]
    dsimp only
    have hLoadOuter : loadIndirectV2 m2
        (.ref .shared (.int .i32 false)) ⟨nid, 0⟩ = .ok (some (.ptr p1)) := by
      have hLayR : layoutOfTyV2 (.ref .shared (.int .i32 false)) = some ⟨8, 3⟩ := rfl
      unfold loadIndirectV2 readBytes
      rw [hLayR]; dsimp only
      rw [hFindNid_m2]
      change decodeValV2 profileV2TargetEndian (.ref .shared (.int .i32 false))
          ((List.drop 0 alloc1.bytes).take 8) = Except.ok (some (.ptr p1))
      rw [hTakeBs1, hDecBs1]
    have hZ0 : UInt64.toNat 0 = 0 := rfl
    rw [hZ0, hLoadOuter]
    dsimp only
    rw [hId1]
    dsimp only
    rw [loadIndirect_u32_of_find hFind1_m2 hLive1 hBnd1 hAl1 hDec1]
  have hLoadRef2 :
      loadRefIntV2 m2 .i32 false ⟨some (nid + 1), 0, .isize⟩ =
        .ok (.scalar sv2) := by
    unfold loadRefIntV2; dsimp only
    rw [hOuterRef2_m2]
    dsimp only
    have hLoadOuter : loadIndirectV2 m2
        (.ref .shared (.int .i32 false)) ⟨nid + 1, 0⟩ =
        .ok (some (.ptr p2)) := by
      have hLayR : layoutOfTyV2 (.ref .shared (.int .i32 false)) = some ⟨8, 3⟩ := rfl
      unfold loadIndirectV2 readBytes
      rw [hLayR]; dsimp only
      rw [hFindNid1_m2]
      change decodeValV2 profileV2TargetEndian (.ref .shared (.int .i32 false))
          ((List.drop 0 alloc2.bytes).take 8) = Except.ok (some (.ptr p2))
      rw [hTakeBs2, hDecBs2]
    have hZ0 : UInt64.toNat 0 = 0 := rfl
    rw [hZ0, hLoadOuter]
    dsimp only
    rw [hId2]
    dsimp only
    rw [loadIndirect_u32_of_find hFind2_m2 hLive2 hBnd2 hAl2 hDec2]
  have hEqEval : evalBinOp .eq (.scalar sv1) (.scalar sv2) =
      .ok (.bool (decide (decodeScalar sv1 = decodeScalar sv2))) := by
    unfold evalBinOp; dsimp only [BinOp.isShift]
    rw [hSv1W, hSv2W, hSv1S, hSv2S]; rfl
  have hNeEval : evalBinOp .ne (.scalar sv1) (.scalar sv2) =
      .ok (.bool (!decide (decodeScalar sv1 = decodeScalar sv2))) := by
    unfold evalBinOp; dsimp only [BinOp.isShift]
    rw [hSv1W, hSv2W, hSv1S, hSv2S]; rfl
  let eqB := decide (decodeScalar sv1 = decodeScalar sv2)
  let p := entryProgForBody Captured.program 1
  have hInit : initStateV2 p q =
      .ok ⟨[⟨1, 0, 0,
        [.immediate none, .immediate (some (.ptr p1)),
         .immediate (some (.ptr p2)),
         .dead, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold initStateV2
    rw [hCM, hQ]
    change (if false = true then _ else if false = true then _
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
  have hStepRef1 :
      evalStepV2 p
        ⟨[⟨1, 0, 2,
          [.immediate none, .immediate (some (.ptr p1)),
           .immediate (some (.ptr p2)),
           .immediate none, .immediate none, .dead, .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨1, 0, 3,
        [.immediate none, .indirect ⟨nid, 0⟩,
         .immediate (some (.ptr p2)),
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m1⟩ := by
    have hProm : promoteLocalToMemory Captured.body_1.locals
        [.immediate none, .immediate (some (.ptr p1)),
         .immediate (some (.ptr p2)),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead] m0 1 =
        .ok (.ref .shared (.int .i32 false), ⟨nid, 0⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some (.ptr p2)),
           .immediate none, .immediate none, .dead, .dead, .dead, .dead], m1) := by
      unfold promoteLocalToMemory allocateStack
      have hLayR : layoutOfTyV2 (.ref .shared (.int .i32 false)) = some ⟨8, 3⟩ := rfl
      dsimp only [Captured.body_1, Trusted.MirSemantics.getElem?]
      rw [hLayR]; dsimp only
      change (match storeIndirectV2
          ⟨nid + 1, q.callerMem.allocations ++
            [⟨nid, 3, .mut, List.replicate 8 .uninit, true⟩]⟩
          (.ref .shared (.int .i32 false)) ⟨nid, 0⟩ (.ptr p1) with
        | Except.error k => Except.error k
        | Except.ok mem2 => _) = _
      rw [hStore1]; rfl
    have hRv : evalRvalueV2 Captured.body_1.locals
        [.immediate none, .immediate (some (.ptr p1)),
         .immediate (some (.ptr p2)),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead]
        m0 (.ref .shared (.ref .shared (.int .i32 false)))
        (.ref .shared ⟨1, []⟩) =
        .ok (.ptr ⟨some nid, 0, .isize⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some (.ptr p2)),
           .immediate none, .immediate none, .dead, .dead, .dead, .dead], m1) := by
      unfold evalRvalueV2 evalRefRvalueV2; dsimp only; rw [hProm]; dsimp only
      change (if false = true then Except.error FaultKind.unsupported else
        match refValidInMem m1 .shared (.ref .shared (.int .i32 false))
            (.ptr ⟨some nid, 0, .isize⟩) with
        | Except.error k => Except.error k
        | Except.ok () => _) = _
      rw [hOuterRef1_m1]; rfl
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2]
    change (match evalRvalueV2 Captured.body_1.locals
        [.immediate none, .immediate (some (.ptr p1)),
         .immediate (some (.ptr p2)),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead]
        m0 (.ref .shared (.ref .shared (.int .i32 false)))
        (.ref .shared ⟨1, []⟩) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, locals1, mem1) => _) = _
    rw [hRv]; rfl
  have hStepRef2 :
      evalStepV2 p
        ⟨[⟨1, 0, 4,
          [.immediate none, .indirect ⟨nid, 0⟩,
           .immediate (some (.ptr p2)),
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate none, .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m1⟩ =
      .step ⟨[⟨1, 0, 5,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate (some (.ptr ⟨some (nid + 1), 0, .isize⟩)),
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩ := by
    have hProm : promoteLocalToMemory Captured.body_1.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some (.ptr p2)),
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none, .dead, .dead, .dead] m1 2 =
        .ok (.ref .shared (.int .i32 false), ⟨nid + 1, 0⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate none, .dead, .dead, .dead], m2) := by
      unfold promoteLocalToMemory allocateStack
      have hLayR : layoutOfTyV2 (.ref .shared (.int .i32 false)) = some ⟨8, 3⟩ := rfl
      dsimp only [Captured.body_1, Trusted.MirSemantics.getElem?]
      rw [hLayR]; dsimp only
      change (match storeIndirectV2
          ⟨nid + 2, (q.callerMem.allocations ++ [alloc1]) ++
            [⟨nid + 1, 3, .mut, List.replicate 8 .uninit, true⟩]⟩
          (.ref .shared (.int .i32 false)) ⟨nid + 1, 0⟩ (.ptr p2) with
        | Except.error k => Except.error k
        | Except.ok mem2 => _) = _
      rw [hStore2]; rfl
    have hRv : evalRvalueV2 Captured.body_1.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some (.ptr p2)),
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none, .dead, .dead, .dead]
        m1 (.ref .shared (.ref .shared (.int .i32 false)))
        (.ref .shared ⟨2, []⟩) =
        .ok (.ptr ⟨some (nid + 1), 0, .isize⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate none, .dead, .dead, .dead], m2) := by
      unfold evalRvalueV2 evalRefRvalueV2; dsimp only; rw [hProm]; dsimp only
      change (if false = true then Except.error FaultKind.unsupported else
        match refValidInMem m2 .shared (.ref .shared (.int .i32 false))
            (.ptr ⟨some (nid + 1), 0, .isize⟩) with
        | Except.error k => Except.error k
        | Except.ok () => _) = _
      rw [hOuterRef2_m2]; rfl
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2]
    change (match evalRvalueV2 Captured.body_1.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some (.ptr p2)),
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none, .dead, .dead, .dead]
        m1 (.ref .shared (.ref .shared (.int .i32 false)))
        (.ref .shared ⟨2, []⟩) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, locals1, mem1) => _) = _
    rw [hRv]; rfl
  have hCallEq : execCoreCallOpWithMem m2 (.refIntPartialEq .i32 false false)
      [(.ref .shared (.ref .shared (.int .i32 false)),
          .ptr ⟨some nid, 0, .isize⟩),
       (.ref .shared (.ref .shared (.int .i32 false)),
          .ptr ⟨some (nid + 1), 0, .isize⟩)] .bool =
      .ok (.bool eqB, m2) := by
    unfold execCoreCallOpWithMem execAllocCoreCall execCoreCallWithMem
      execCoreCallOp execCoreContractOp
    change (if false = true then Except.error FaultKind.unsupported else
      match loadRefIntV2 m2 .i32 false ⟨some nid, 0, .isize⟩,
          loadRefIntV2 m2 .i32 false ⟨some (nid + 1), 0, .isize⟩ with
      | Except.error k, _ => Except.error k
      | _, Except.error k => Except.error k
      | Except.ok v1, Except.ok v2 =>
        match evalBinOp .eq v1 v2 with
        | Except.error k => Except.error k
        | Except.ok res => Except.ok (res, m2)) = _
    rw [hLoadRef1, hLoadRef2]; dsimp only; rw [hEqEval]; rfl
  have hStepCallEq :
      evalStepV2 p
        ⟨[⟨1, 0, 5,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate (some (.ptr ⟨some (nid + 1), 0, .isize⟩)),
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m2⟩ =
      .step ⟨[⟨1, 1, 0,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .immediate none, .immediate none,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩ := by
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq]
    change (match execCoreCallOpWithMem m2 (.refIntPartialEq .i32 false false)
        [(.ref .shared (.ref .shared (.int .i32 false)),
            .ptr ⟨some nid, 0, .isize⟩),
         (.ref .shared (.ref .shared (.int .i32 false)),
            .ptr ⟨some (nid + 1), 0, .isize⟩)] .bool with
      | Except.error k => StepResult.fault k
      | Except.ok (resVal, mem2) => _) = _
    rw [hCallEq]; rfl
  have hStepReRef1 :
      evalStepV2 p
        ⟨[⟨1, 1, 4,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate (some (.bool eqB)), .dead, .dead,
           .immediate none, .immediate none, .dead],
          none, none, none⟩], q.callerMem, m2⟩ =
      .step ⟨[⟨1, 1, 5,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .dead],
        none, none, none⟩], q.callerMem, m2⟩ := by
    have hRv : evalRvalueV2 Captured.body_1.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate none, .immediate none, .dead]
        m2 (.ref .shared (.ref .shared (.int .i32 false)))
        (.ref .shared ⟨1, []⟩) =
        .ok (.ptr ⟨some nid, 0, .isize⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate (some (.bool eqB)), .dead, .dead,
           .immediate none, .immediate none, .dead], m2) := by
      unfold evalRvalueV2 evalRefRvalueV2
      change (match refValidInMem m2 .shared (.ref .shared (.int .i32 false))
          (.ptr ⟨some nid, 0, .isize⟩) with
        | Except.error k => Except.error k
        | Except.ok () => _) = _
      rw [hOuterRef1_m2]; rfl
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2]
    change (match evalRvalueV2 Captured.body_1.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate none, .immediate none, .dead]
        m2 (.ref .shared (.ref .shared (.int .i32 false)))
        (.ref .shared ⟨1, []⟩) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, locals1, mem1) => _) = _
    rw [hRv]; rfl
  have hStepReRef2 :
      evalStepV2 p
        ⟨[⟨1, 1, 6,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate (some (.bool eqB)), .dead, .dead,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate none],
          none, none, none⟩], q.callerMem, m2⟩ =
      .step ⟨[⟨1, 1, 7,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate (some (.ptr ⟨some (nid + 1), 0, .isize⟩))],
        none, none, none⟩], q.callerMem, m2⟩ := by
    have hRv : evalRvalueV2 Captured.body_1.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none]
        m2 (.ref .shared (.ref .shared (.int .i32 false)))
        (.ref .shared ⟨2, []⟩) =
        .ok (.ptr ⟨some (nid + 1), 0, .isize⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate (some (.bool eqB)), .dead, .dead,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate none], m2) := by
      unfold evalRvalueV2 evalRefRvalueV2
      change (match refValidInMem m2 .shared (.ref .shared (.int .i32 false))
          (.ptr ⟨some (nid + 1), 0, .isize⟩) with
        | Except.error k => Except.error k
        | Except.ok () => _) = _
      rw [hOuterRef2_m2]; rfl
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2]
    change (match evalRvalueV2 Captured.body_1.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none]
        m2 (.ref .shared (.ref .shared (.int .i32 false)))
        (.ref .shared ⟨2, []⟩) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, locals1, mem1) => _) = _
    rw [hRv]; rfl
  have hCallNe : execCoreCallOpWithMem m2 (.refIntPartialEq .i32 false true)
      [(.ref .shared (.ref .shared (.int .i32 false)),
          .ptr ⟨some nid, 0, .isize⟩),
       (.ref .shared (.ref .shared (.int .i32 false)),
          .ptr ⟨some (nid + 1), 0, .isize⟩)] .bool =
      .ok (.bool (!eqB), m2) := by
    unfold execCoreCallOpWithMem execAllocCoreCall execCoreCallWithMem
      execCoreCallOp execCoreContractOp
    change (if false = true then Except.error FaultKind.unsupported else
      match loadRefIntV2 m2 .i32 false ⟨some nid, 0, .isize⟩,
          loadRefIntV2 m2 .i32 false ⟨some (nid + 1), 0, .isize⟩ with
      | Except.error k, _ => Except.error k
      | _, Except.error k => Except.error k
      | Except.ok v1, Except.ok v2 =>
        match evalBinOp .ne v1 v2 with
        | Except.error k => Except.error k
        | Except.ok res => Except.ok (res, m2)) = _
    rw [hLoadRef1, hLoadRef2]; dsimp only; rw [hNeEval]; rfl
  have hStepCallNe :
      evalStepV2 p
        ⟨[⟨1, 1, 7,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate (some (.bool eqB)), .dead, .dead,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate (some (.ptr ⟨some (nid + 1), 0, .isize⟩))],
          none, none, none⟩], q.callerMem, m2⟩ =
      .step ⟨[⟨1, 2, 0,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate (some (.bool (!eqB))), .immediate none, .immediate none],
        none, none, none⟩], q.callerMem, m2⟩ := by
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq]
    change (match execCoreCallOpWithMem m2 (.refIntPartialEq .i32 false true)
        [(.ref .shared (.ref .shared (.int .i32 false)),
            .ptr ⟨some nid, 0, .isize⟩),
         (.ref .shared (.ref .shared (.int .i32 false)),
            .ptr ⟨some (nid + 1), 0, .isize⟩)] .bool with
      | Except.error k => StepResult.fault k
      | Except.ok (resVal, mem2) => _) = _
    rw [hCallNe]; rfl
  have hChain : ChainStepV2 p
      ⟨[⟨1, 0, 0,
        [.immediate none, .immediate (some (.ptr p1)),
         .immediate (some (.ptr p2)),
         .dead, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩
      (.done (.returned ⟨.tuple [.bool eqB, .bool (!eqB)], q.callerMem⟩)) := by
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 0, 1,
        [.immediate none, .immediate (some (.ptr p1)),
         .immediate (some (.ptr p2)),
         .immediate none, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 0, 2,
        [.immediate none, .immediate (some (.ptr p1)),
         .immediate (some (.ptr p2)),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step hStepRef1 ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 0, 4,
        [.immediate none, .indirect ⟨nid, 0⟩,
         .immediate (some (.ptr p2)),
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m1⟩) rfl ?_
    refine ChainStepV2.step hStepRef2 ?_
    refine ChainStepV2.step hStepCallEq ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 1, 1,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .immediate none, .dead,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 1, 2,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 1, 3,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate none, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 1, 4,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate none, .immediate none, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step hStepReRef1 ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 1, 6,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step hStepReRef2 ?_
    refine ChainStepV2.step hStepCallNe ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 2, 1,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate (some (.bool (!eqB))), .immediate none, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 2, 2,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool eqB)), .dead, .dead,
         .immediate (some (.bool (!eqB))), .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 2, 3,
        [.immediate (some (.tuple [.bool eqB, .bool (!eqB)])),
         .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate none, .dead, .dead,
         .immediate none, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 2, 4,
        [.immediate (some (.tuple [.bool eqB, .bool (!eqB)])),
         .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate none, .dead, .dead,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨1, 2, 5,
        [.immediate (some (.tuple [.bool eqB, .bool (!eqB)])),
         .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .dead, .dead, .dead,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    apply ChainStepV2.base
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program,
      Captured.body_1, Trusted.MirSemantics.getElem?, List.length, Nat.beq,
      hasEscapingRodataPtr, ptrOrRefAllocIds,
      ptrOrRefAllocIdsList, anyRodataAllocId, refsStayInCallerMem,
      refAllocIds, refAllocIdsList, refsValidInMem,
      refsValidInMemList, valueAccessSpans, tyHasNestedHeapHandleV2,
      refAccessSpans, refAccessSpansList,
      spansPairwiseDisjoint]
    have hF1 : natNotElem nid (frameLocalAllocIds
        [.immediate (some (.tuple [.bool eqB, .bool (!eqB)])),
         .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .dead, .dead, .dead, .dead, .dead, .dead]) = false := by
      dsimp only [frameLocalAllocIds, natNotElem]; rw [Nat.beq_refl]; rfl
    have hF2 : natNotElem (nid + 1) (frameLocalAllocIds
        [.immediate (some (.tuple [.bool eqB, .bool (!eqB)])),
         .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .dead, .dead, .dead, .dead, .dead, .dead]) = false := by
      dsimp only [frameLocalAllocIds, natNotElem]
      rw [Nat.beq_refl]; exact Bool.and_false _
    rw [extractReturnMemoryV2_append_frame2 hCM hF1 hF2]; rfl
  have ⟨hWf, hBeh⟩ := wellFormed_and_behavior_of_chain hInit hChain
  refine ⟨hWf, ?_⟩
  rw [hQ]
  dsimp only
  rw [hId1, hId2]
  dsimp only
  rw [hLoad1, hLoad2]
  exact hBeh

/-! ## Body 2: `unit_eq_ne` -/

private theorem body2_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q ∧
    BehaviorV2 (entryProgForBody Captured.program 2) q
      (TerminalOut.returned ⟨.tuple [.bool true, .bool false], q.callerMem⟩) := by
  have ⟨hCM, hArgs, _, _⟩ := hValid
  let ⟨v1, v2, hQ, hArg1, hArg2⟩ := checkArgs_len2 hArgs
  have hV1 := val_unit_of_check hArg1
  have hV2 := val_unit_of_check hArg2
  subst hV1; subst hV2
  rw [hQ] at hArgs
  let m0 := entryMemoryWithCaller q.callerMem
  let nid := m0.nextAllocId
  let alloc1 : Allocation := ⟨nid, 0, .mut, [], true⟩
  let alloc2 : Allocation := ⟨nid + 1, 0, .mut, [], true⟩
  let m1 : MemoryState := ⟨nid + 1, q.callerMem.allocations ++ [alloc1]⟩
  let m2 : MemoryState :=
    ⟨nid + 2, q.callerMem.allocations ++ [alloc1, alloc2]⟩
  have hNeNid : Nat.beq nid (nid + 1) = false := by
    cases hE : Nat.beq nid (nid + 1) with
    | false => rfl
    | true =>
      exact absurd (Nat.eq_of_beq_eq_true hE)
        (Nat.ne_of_lt (Nat.lt_succ_self nid))
  have hFindNid_m1 : findAllocation nid m1.allocations = some alloc1 := by
    change findAllocation nid (q.callerMem.allocations ++ [alloc1]) =
      some alloc1
    rw [findAllocation_append_of_lt (mem_lt_entryNextAllocId0 q.callerMem)]
    dsimp only [findAllocation]; rw [Nat.beq_refl]; rfl
  have hFindNid_m2 : findAllocation nid m2.allocations = some alloc1 := by
    change findAllocation nid
      (q.callerMem.allocations ++ [alloc1, alloc2]) = some alloc1
    rw [findAllocation_append_of_lt (mem_lt_entryNextAllocId0 q.callerMem)]
    dsimp only [findAllocation]; rw [Nat.beq_refl]; rfl
  have hFindNid1_m2 :
      findAllocation (nid + 1) m2.allocations = some alloc2 := by
    change findAllocation (nid + 1)
      (q.callerMem.allocations ++ [alloc1, alloc2]) = some alloc2
    rw [findAllocation_append_of_lt (mem_lt_entryNextAllocId q.callerMem 1)]
    dsimp only [findAllocation]; rw [hNeNid, Nat.beq_refl]; rfl
  have hStore1 : storeIndirectV2 m1 .unit ⟨nid, 0⟩ .unit = .ok m1 := by
    have hLayU : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl
    unfold storeIndirectV2 writeBytes
    rw [hLayU]
    dsimp only [encodeValV2, checkValV2, encodeVal]
    rw [hFindNid_m1]; rfl
  have hStore2 : storeIndirectV2
      ⟨nid + 2, (q.callerMem.allocations ++ [alloc1]) ++ [alloc2]⟩
      .unit ⟨nid + 1, 0⟩ .unit = .ok m2 := by
    have hLayU : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl
    rw [List.append_assoc]
    change storeIndirectV2 m2 .unit ⟨nid + 1, 0⟩ .unit = .ok m2
    unfold storeIndirectV2 writeBytes
    rw [hLayU]
    dsimp only [encodeValV2, checkValV2, encodeVal]
    rw [hFindNid1_m2]; rfl
  have hRef1_m1 : refValidInMem m1 .shared .unit
      (.ptr ⟨some nid, 0, .isize⟩) = .ok () := by
    have hLayU : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl
    unfold refValidInMem
    dsimp only [isSupportedV2PointeeTy, isSizedNoRefV2Ty,
      isSupportedV2DataTy, isOverflowPairTy, isSupportedScalarOrUnitTy,
      isHeapHandleTyV2]
    rw [hLayU]; dsimp only; rw [hFindNid_m1]; rfl
  have hRef1_m2 : refValidInMem m2 .shared .unit
      (.ptr ⟨some nid, 0, .isize⟩) = .ok () := by
    have hLayU : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl
    unfold refValidInMem
    dsimp only [isSupportedV2PointeeTy, isSizedNoRefV2Ty,
      isSupportedV2DataTy, isOverflowPairTy, isSupportedScalarOrUnitTy,
      isHeapHandleTyV2]
    rw [hLayU]; dsimp only; rw [hFindNid_m2]; rfl
  have hRef2_m2 : refValidInMem m2 .shared .unit
      (.ptr ⟨some (nid + 1), 0, .isize⟩) = .ok () := by
    have hLayU : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl
    unfold refValidInMem
    dsimp only [isSupportedV2PointeeTy, isSizedNoRefV2Ty,
      isSupportedV2DataTy, isOverflowPairTy, isSupportedScalarOrUnitTy,
      isHeapHandleTyV2]
    rw [hLayU]; dsimp only; rw [hFindNid1_m2]; rfl
  let p := entryProgForBody Captured.program 2
  have hInit : initStateV2 p q =
      .ok ⟨[⟨2, 0, 0,
        [.immediate none, .immediate (some .unit),
         .immediate (some .unit),
         .dead, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold initStateV2; rw [hCM, hQ]; rfl
  have hStepRef1 :
      evalStepV2 p
        ⟨[⟨2, 0, 2,
          [.immediate none, .immediate (some .unit),
           .immediate (some .unit),
           .immediate none, .immediate none, .dead, .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨2, 0, 3,
        [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some .unit),
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m1⟩ := by
    have hProm : promoteLocalToMemory Captured.body_2.locals
        [.immediate none, .immediate (some .unit), .immediate (some .unit),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead] m0 1 =
        .ok (.unit, ⟨nid, 0⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some .unit),
           .immediate none, .immediate none, .dead, .dead, .dead, .dead], m1) := by
      unfold promoteLocalToMemory allocateStack
      have hLayU : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl
      dsimp only [Captured.body_2, Trusted.MirSemantics.getElem?]
      rw [hLayU]; dsimp only
      change (match storeIndirectV2 m1 .unit ⟨nid, 0⟩ .unit with
        | Except.error k => Except.error k
        | Except.ok mem2 => _) = _
      rw [hStore1]; rfl
    have hRv : evalRvalueV2 Captured.body_2.locals
        [.immediate none, .immediate (some .unit), .immediate (some .unit),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead]
        m0 (.ref .shared .unit) (.ref .shared ⟨1, []⟩) =
        .ok (.ptr ⟨some nid, 0, .isize⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some .unit),
           .immediate none, .immediate none, .dead, .dead, .dead, .dead], m1) := by
      unfold evalRvalueV2 evalRefRvalueV2; dsimp only; rw [hProm]; dsimp only
      change (if false = true then Except.error FaultKind.unsupported else
        match refValidInMem m1 .shared .unit (.ptr ⟨some nid, 0, .isize⟩) with
        | Except.error k => Except.error k
        | Except.ok () => _) = _
      rw [hRef1_m1]; rfl
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_2,
      Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2]
    change (match evalRvalueV2 Captured.body_2.locals
        [.immediate none, .immediate (some .unit), .immediate (some .unit),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead]
        m0 (.ref .shared .unit) (.ref .shared ⟨1, []⟩) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, locals1, mem1) => _) = _
    rw [hRv]; rfl
  have hStepRef2 :
      evalStepV2 p
        ⟨[⟨2, 0, 4,
          [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some .unit),
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate none, .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m1⟩ =
      .step ⟨[⟨2, 0, 5,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate (some (.ptr ⟨some (nid + 1), 0, .isize⟩)),
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩ := by
    have hProm : promoteLocalToMemory Captured.body_2.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some .unit),
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none, .dead, .dead, .dead] m1 2 =
        .ok (.unit, ⟨nid + 1, 0⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate none, .dead, .dead, .dead], m2) := by
      unfold promoteLocalToMemory allocateStack
      have hLayU : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl
      dsimp only [Captured.body_2, Trusted.MirSemantics.getElem?]
      rw [hLayU]; dsimp only
      change (match storeIndirectV2
          ⟨nid + 2, (q.callerMem.allocations ++ [alloc1]) ++ [alloc2]⟩
          .unit ⟨nid + 1, 0⟩ .unit with
        | Except.error k => Except.error k
        | Except.ok mem2 => _) = _
      rw [hStore2]; rfl
    have hRv : evalRvalueV2 Captured.body_2.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some .unit),
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none, .dead, .dead, .dead]
        m1 (.ref .shared .unit) (.ref .shared ⟨2, []⟩) =
        .ok (.ptr ⟨some (nid + 1), 0, .isize⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate none, .dead, .dead, .dead], m2) := by
      unfold evalRvalueV2 evalRefRvalueV2; dsimp only; rw [hProm]; dsimp only
      change (if false = true then Except.error FaultKind.unsupported else
        match refValidInMem m2 .shared .unit (.ptr ⟨some (nid + 1), 0, .isize⟩) with
        | Except.error k => Except.error k
        | Except.ok () => _) = _
      rw [hRef2_m2]; rfl
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_2,
      Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2]
    change (match evalRvalueV2 Captured.body_2.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some .unit),
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none, .dead, .dead, .dead]
        m1 (.ref .shared .unit) (.ref .shared ⟨2, []⟩) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, locals1, mem1) => _) = _
    rw [hRv]; rfl
  have hCallEq : execCoreCallOpWithMem m2 (.unitPartialEq false)
      [(.ref .shared .unit, .ptr ⟨some nid, 0, .isize⟩),
       (.ref .shared .unit, .ptr ⟨some (nid + 1), 0, .isize⟩)] .bool =
      .ok (.bool true, m2) := by
    unfold execCoreCallOpWithMem execAllocCoreCall execCoreCallWithMem
      execCoreCallOp execCoreContractOp
    change (if false = true then Except.error FaultKind.unsupported else
      match refValidInMem m2 .shared .unit (.ptr ⟨some nid, 0, .isize⟩),
          refValidInMem m2 .shared .unit (.ptr ⟨some (nid + 1), 0, .isize⟩) with
      | Except.error k, _ => Except.error k
      | _, Except.error k => Except.error k
      | Except.ok (), Except.ok () => Except.ok (Val.bool true, m2)) = _
    rw [hRef1_m2, hRef2_m2]; rfl
  have hStepCallEq :
      evalStepV2 p
        ⟨[⟨2, 0, 5,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate (some (.ptr ⟨some (nid + 1), 0, .isize⟩)),
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m2⟩ =
      .step ⟨[⟨2, 1, 0,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .immediate none, .immediate none,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩ := by
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_2,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq]
    change (match execCoreCallOpWithMem m2 (.unitPartialEq false)
        [(.ref .shared .unit, .ptr ⟨some nid, 0, .isize⟩),
         (.ref .shared .unit, .ptr ⟨some (nid + 1), 0, .isize⟩)] .bool with
      | Except.error k => StepResult.fault k
      | Except.ok (resVal, mem2) => _) = _
    rw [hCallEq]; rfl
  have hStepReRef1 :
      evalStepV2 p
        ⟨[⟨2, 1, 4,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate (some (.bool true)), .dead, .dead,
           .immediate none, .immediate none, .dead],
          none, none, none⟩], q.callerMem, m2⟩ =
      .step ⟨[⟨2, 1, 5,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .dead],
        none, none, none⟩], q.callerMem, m2⟩ := by
    have hRv : evalRvalueV2 Captured.body_2.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate none, .immediate none, .dead]
        m2 (.ref .shared .unit) (.ref .shared ⟨1, []⟩) =
        .ok (.ptr ⟨some nid, 0, .isize⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate (some (.bool true)), .dead, .dead,
           .immediate none, .immediate none, .dead], m2) := by
      unfold evalRvalueV2 evalRefRvalueV2
      change (match refValidInMem m2 .shared .unit (.ptr ⟨some nid, 0, .isize⟩) with
        | Except.error k => Except.error k
        | Except.ok () => _) = _
      rw [hRef1_m2]; rfl
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_2,
      Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2]
    change (match evalRvalueV2 Captured.body_2.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate none, .immediate none, .dead]
        m2 (.ref .shared .unit) (.ref .shared ⟨1, []⟩) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, locals1, mem1) => _) = _
    rw [hRv]; rfl
  have hStepReRef2 :
      evalStepV2 p
        ⟨[⟨2, 1, 6,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate (some (.bool true)), .dead, .dead,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate none],
          none, none, none⟩], q.callerMem, m2⟩ =
      .step ⟨[⟨2, 1, 7,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate (some (.ptr ⟨some (nid + 1), 0, .isize⟩))],
        none, none, none⟩], q.callerMem, m2⟩ := by
    have hRv : evalRvalueV2 Captured.body_2.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none]
        m2 (.ref .shared .unit) (.ref .shared ⟨2, []⟩) =
        .ok (.ptr ⟨some (nid + 1), 0, .isize⟩,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate (some (.bool true)), .dead, .dead,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate none], m2) := by
      unfold evalRvalueV2 evalRefRvalueV2
      change (match refValidInMem m2 .shared .unit (.ptr ⟨some (nid + 1), 0, .isize⟩) with
        | Except.error k => Except.error k
        | Except.ok () => _) = _
      rw [hRef2_m2]; rfl
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_2,
      Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2]
    change (match evalRvalueV2 Captured.body_2.locals
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none]
        m2 (.ref .shared .unit) (.ref .shared ⟨2, []⟩) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, locals1, mem1) => _) = _
    rw [hRv]; rfl
  have hCallNe : execCoreCallOpWithMem m2 (.unitPartialEq true)
      [(.ref .shared .unit, .ptr ⟨some nid, 0, .isize⟩),
       (.ref .shared .unit, .ptr ⟨some (nid + 1), 0, .isize⟩)] .bool =
      .ok (.bool false, m2) := by
    unfold execCoreCallOpWithMem execAllocCoreCall execCoreCallWithMem
      execCoreCallOp execCoreContractOp
    change (if false = true then Except.error FaultKind.unsupported else
      match refValidInMem m2 .shared .unit (.ptr ⟨some nid, 0, .isize⟩),
          refValidInMem m2 .shared .unit (.ptr ⟨some (nid + 1), 0, .isize⟩) with
      | Except.error k, _ => Except.error k
      | _, Except.error k => Except.error k
      | Except.ok (), Except.ok () => Except.ok (Val.bool false, m2)) = _
    rw [hRef1_m2, hRef2_m2]; rfl
  have hStepCallNe :
      evalStepV2 p
        ⟨[⟨2, 1, 7,
          [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
           .immediate (some (.bool true)), .dead, .dead,
           .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
           .immediate (some (.ptr ⟨some (nid + 1), 0, .isize⟩))],
          none, none, none⟩], q.callerMem, m2⟩ =
      .step ⟨[⟨2, 2, 0,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate (some (.bool false)), .immediate none, .immediate none],
        none, none, none⟩], q.callerMem, m2⟩ := by
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_2,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq]
    change (match execCoreCallOpWithMem m2 (.unitPartialEq true)
        [(.ref .shared .unit, .ptr ⟨some nid, 0, .isize⟩),
         (.ref .shared .unit, .ptr ⟨some (nid + 1), 0, .isize⟩)] .bool with
      | Except.error k => StepResult.fault k
      | Except.ok (resVal, mem2) => _) = _
    rw [hCallNe]; rfl
  have hChain : ChainStepV2 p
      ⟨[⟨2, 0, 0,
        [.immediate none, .immediate (some .unit),
         .immediate (some .unit),
         .dead, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩
      (.done (.returned ⟨.tuple [.bool true, .bool false], q.callerMem⟩)) := by
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 0, 1,
        [.immediate none, .immediate (some .unit),
         .immediate (some .unit),
         .immediate none, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 0, 2,
        [.immediate none, .immediate (some .unit),
         .immediate (some .unit),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step hStepRef1 ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 0, 4,
        [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some .unit),
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m1⟩) rfl ?_
    refine ChainStepV2.step hStepRef2 ?_
    refine ChainStepV2.step hStepCallEq ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 1, 1,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .immediate none, .dead,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 1, 2,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 1, 3,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate none, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 1, 4,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate none, .immediate none, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step hStepReRef1 ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 1, 6,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate none, .immediate (some (.ptr ⟨some nid, 0, .isize⟩)),
         .immediate none],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step hStepReRef2 ?_
    refine ChainStepV2.step hStepCallNe ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 2, 1,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate (some (.bool false)), .immediate none, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 2, 2,
        [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate (some (.bool true)), .dead, .dead,
         .immediate (some (.bool false)), .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 2, 3,
        [.immediate (some (.tuple [.bool true, .bool false])),
         .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate none, .dead, .dead,
         .immediate none, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 2, 4,
        [.immediate (some (.tuple [.bool true, .bool false])),
         .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .immediate none, .dead, .dead,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨2, 2, 5,
        [.immediate (some (.tuple [.bool true, .bool false])),
         .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .dead, .dead, .dead,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m2⟩) rfl ?_
    apply ChainStepV2.base
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program,
      Captured.body_2, Trusted.MirSemantics.getElem?, List.length, Nat.beq,
      hasEscapingRodataPtr, ptrOrRefAllocIds,
      ptrOrRefAllocIdsList, anyRodataAllocId, refsStayInCallerMem,
      refAllocIds, refAllocIdsList, refsValidInMem,
      refsValidInMemList, valueAccessSpans, tyHasNestedHeapHandleV2,
      refAccessSpans, refAccessSpansList,
      spansPairwiseDisjoint]
    have hF1 : natNotElem nid (frameLocalAllocIds
        [.immediate (some (.tuple [.bool true, .bool false])),
         .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .dead, .dead, .dead, .dead, .dead, .dead]) = false := by
      dsimp only [frameLocalAllocIds, natNotElem]; rw [Nat.beq_refl]; rfl
    have hF2 : natNotElem (nid + 1) (frameLocalAllocIds
        [.immediate (some (.tuple [.bool true, .bool false])),
         .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
         .dead, .dead, .dead, .dead, .dead, .dead]) = false := by
      dsimp only [frameLocalAllocIds, natNotElem]
      rw [Nat.beq_refl]; exact Bool.and_false _
    rw [extractReturnMemoryV2_append_frame2 hCM hF1 hF2]; rfl
  exact wellFormed_and_behavior_of_chain hInit hChain

/-! ## Body 3: `cmp_u8` -/

private theorem body3_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    WellFormedV2 (entryProgForBody Captured.program 3) q ∧
    match q.args with
    | [.scalar aSv, .scalar bSv] =>
      let expected : OrderingVal :=
        if decide (decodeScalar aSv < decodeScalar bSv) then .less
        else if decide (decodeScalar bSv < decodeScalar aSv) then .greater
        else .equal
      BehaviorV2 (entryProgForBody Captured.program 3) q
        (TerminalOut.returned ⟨.ordering expected, q.callerMem⟩)
    | _ => False := by
  have ⟨hCM, hArgs, _, _⟩ := hValid
  let ⟨v1, v2, hQ, hArg1, hArg2⟩ := checkArgs_len2 hArgs
  let ⟨aSv, hV1, hAW, hAS, hAT⟩ := val_u8_of_check hArg1
  let ⟨bSv, hV2, hBW, hBS, hBT⟩ := val_u8_of_check hArg2
  subst hV1; subst hV2
  rw [hQ] at hArgs
  have hA : aSv.width = .i8 ∧ aSv.signed = false ∧
      truncateBits .i8 aSv.bits = aSv.bits := ⟨hAW, hAS, hAT⟩
  have hB : bSv.width = .i8 ∧ bSv.signed = false ∧
      truncateBits .i8 bSv.bits = bSv.bits := ⟨hBW, hBS, hBT⟩
  let p := entryProgForBody Captured.program 3
  let m0 := entryMemoryWithCaller q.callerMem
  have hInit : initStateV2 p q =
      .ok ⟨[⟨3, 0, 0,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .dead, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    unfold initStateV2
    rw [hCM, hQ]
    change (if false = true then _ else if false = true then _
      else if !checkArgsMatchV2 [Val.scalar aSv, Val.scalar bSv]
          (List.take Captured.body_3.argumentCount
            (List.drop 1 Captured.body_3.locals)) then _
      else _) = _
    rw [hArgs]; rfl
  have hCopyA : checkValV2 (.scalar aSv) (.int .i8 false) = true := hArg1
  have hCopyB : checkValV2 (.scalar bSv) (.int .i8 false) = true := hArg2
  have hLtEval : evalBinOp .lt (.scalar aSv) (.scalar bSv) =
      .ok (.bool (decide (decodeScalar aSv < decodeScalar bSv))) := by
    unfold evalBinOp; dsimp only [BinOp.isShift]
    rw [hA.1, hB.1, hA.2.1, hB.2.1]; rfl
  have hGtEval : evalBinOp .gt (.scalar aSv) (.scalar bSv) =
      .ok (.bool (decide (decodeScalar bSv < decodeScalar aSv))) := by
    unfold evalBinOp; dsimp only [BinOp.isShift]
    rw [hA.1, hB.1, hA.2.1, hB.2.1]; rfl
  let ltB := decide (decodeScalar aSv < decodeScalar bSv)
  let gtB := decide (decodeScalar bSv < decodeScalar aSv)
  let expected : OrderingVal :=
    if ltB then .less else if gtB then .greater else .equal
  have hStepCopy4 :
      evalStepV2 p ⟨[⟨3, 0, 2,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨3, 0, 3,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate (some (.scalar aSv)),
         .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    change (match writePlaceDestV2
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead]
        m0 (.local 4) (.int .i8 false) (.scalar aSv) with
      | Except.error k => StepResult.fault k
      | Except.ok (ls, m') =>
        (StepResult.step : State → StepResult State TerminalOut) ⟨[⟨3, 0, 3, ls, none, none, none⟩], q.callerMem, m'⟩) = _
    unfold writePlaceDestV2; rw [hCopyA]; rfl
  have hStepCopy5 :
      evalStepV2 p ⟨[⟨3, 0, 4,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate (some (.scalar aSv)),
         .immediate none, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨3, 0, 5,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    change (match writePlaceDestV2
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate (some (.scalar aSv)),
         .immediate none, .dead, .dead, .dead]
        m0 (.local 5) (.int .i8 false) (.scalar bSv) with
      | Except.error k => StepResult.fault k
      | Except.ok (ls, m') =>
        (StepResult.step : State → StepResult State TerminalOut) ⟨[⟨3, 0, 5, ls, none, none, none⟩], q.callerMem, m'⟩) = _
    unfold writePlaceDestV2; rw [hCopyB]; rfl
  have hStepLt :
      evalStepV2 p ⟨[⟨3, 0, 5,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨3, 0, 6,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate (some (.bool ltB)), .immediate none, .immediate none,
         .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩ := by
    have hRv : evalRvalueV2 Captured.body_3.locals
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)), .dead, .dead, .dead]
        m0 .bool (.binaryOp .lt (.move ⟨4, []⟩) (.move ⟨5, []⟩)) =
        .ok (.bool ltB,
          [.immediate none, .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .immediate none, .immediate none,
           .dead, .dead, .dead], m0) := by
      unfold evalRvalueV2
      change (match evalBinOp .lt (.scalar aSv) (.scalar bSv) with
        | Except.error k => Except.error k
        | Except.ok res => Except.ok (res, _, m0)) = _
      rw [hLtEval]; rfl
    unfold evalStepV2 evalStatementV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_3,
      Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2]
    change (match evalRvalueV2 Captured.body_3.locals
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)), .dead, .dead, .dead]
        m0 .bool (.binaryOp .lt (.move ⟨4, []⟩) (.move ⟨5, []⟩)) with
      | Except.error k => StepResult.fault k
      | Except.ok (val, locals1, mem1) => _) = _
    rw [hRv]; rfl
  have hRet : ∀ (ord : OrderingVal) (ls : List LocalSlot),
      Trusted.MirSemantics.getElem? ls 0 = some (.immediate (some (.ordering ord))) →
      evalStepV2 p ⟨[⟨3, 6, 1, ls, none, none, none⟩], q.callerMem, m0⟩ =
        .done (.returned ⟨.ordering ord, q.callerMem⟩) := by
    intro ord ls hL0
    unfold evalStepV2 evalTerminatorV2
    dsimp only [p, entryProgForBody, Captured.program, Captured.body_3,
      Trusted.MirSemantics.getElem?, List.length, Nat.beq]
    rw [hL0]
    dsimp only [hasEscapingRodataPtr, ptrOrRefAllocIds,
      anyRodataAllocId, refsStayInCallerMem, refAllocIds,
      refsValidInMem, valueAccessSpans, tyHasNestedHeapHandleV2,
      refAccessSpans, spansPairwiseDisjoint]
    rw [extractReturnMemoryV2_entry hCM]; rfl
  have hChain : ChainStepV2 p
      ⟨[⟨3, 0, 0,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .dead, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩
      (.done (.returned ⟨.ordering expected, q.callerMem⟩)) := by
    refine ChainStepV2.step
      (s' := ⟨[⟨3, 0, 1,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .dead, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨3, 0, 2,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate none, .dead, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step hStepCopy4 ?_
    refine ChainStepV2.step
      (s' := ⟨[⟨3, 0, 4,
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)),
         .immediate none, .immediate (some (.scalar aSv)),
         .immediate none, .dead, .dead, .dead],
        none, none, none⟩], q.callerMem, m0⟩) rfl ?_
    refine ChainStepV2.step hStepCopy5 ?_
    refine ChainStepV2.step hStepLt ?_
    cases hLt : ltB with
    | true =>
      have hExp : expected = .less := by dsimp only [expected]; rw [hLt]; rfl
      rw [hExp]
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 1, 0,
          [.immediate none, .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .immediate none, .immediate none,
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 1, 1,
          [.immediate none, .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .immediate none, .dead,
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 1, 2,
          [.immediate none, .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .dead, .dead,
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 1, 3,
          [.immediate (some (.ordering .less)),
           .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .dead, .dead,
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 6, 0,
          [.immediate (some (.ordering .less)),
           .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .dead, .dead,
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 6, 1,
          [.immediate (some (.ordering .less)),
           .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .dead, .dead, .dead,
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      exact ChainStepV2.base (hRet .less _ rfl)
    | false =>
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 2, 0,
          [.immediate none, .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .immediate none, .immediate none,
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 2, 1,
          [.immediate none, .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .immediate none, .dead,
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 2, 2,
          [.immediate none, .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .dead, .dead,
           .dead, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 2, 3,
          [.immediate none, .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .dead, .dead,
           .immediate none, .dead, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 2, 4,
          [.immediate none, .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .dead, .dead,
           .immediate none, .immediate none, .dead],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      have hStepCopy7 :
          evalStepV2 p ⟨[⟨3, 2, 4,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate none, .dead],
            none, none, none⟩], q.callerMem, m0⟩ =
          .step ⟨[⟨3, 2, 5,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate (some (.scalar aSv)), .dead],
            none, none, none⟩], q.callerMem, m0⟩ := by
        change (match writePlaceDestV2
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate none, .dead]
            m0 (.local 7) (.int .i8 false) (.scalar aSv) with
          | Except.error k => StepResult.fault k
          | Except.ok (ls, m') =>
            (StepResult.step : State → StepResult State TerminalOut) ⟨[⟨3, 2, 5, ls, none, none, none⟩],
              q.callerMem, m'⟩) = _
        unfold writePlaceDestV2; rw [hCopyA]; rfl
      refine ChainStepV2.step hStepCopy7 ?_
      refine ChainStepV2.step
        (s' := ⟨[⟨3, 2, 6,
          [.immediate none, .immediate (some (.scalar aSv)),
           .immediate (some (.scalar bSv)),
           .immediate none, .dead, .dead,
           .immediate none, .immediate (some (.scalar aSv)),
           .immediate none],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      have hStepCopy8 :
          evalStepV2 p ⟨[⟨3, 2, 6,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate (some (.scalar aSv)),
             .immediate none],
            none, none, none⟩], q.callerMem, m0⟩ =
          .step ⟨[⟨3, 2, 7,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv))],
            none, none, none⟩], q.callerMem, m0⟩ := by
        change (match writePlaceDestV2
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate (some (.scalar aSv)), .immediate none]
            m0 (.local 8) (.int .i8 false) (.scalar bSv) with
          | Except.error k => StepResult.fault k
          | Except.ok (ls, m') =>
            (StepResult.step : State → StepResult State TerminalOut) ⟨[⟨3, 2, 7, ls, none, none, none⟩],
              q.callerMem, m'⟩) = _
        unfold writePlaceDestV2; rw [hCopyB]; rfl
      refine ChainStepV2.step hStepCopy8 ?_
      have hStepGt :
          evalStepV2 p ⟨[⟨3, 2, 7,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv))],
            none, none, none⟩], q.callerMem, m0⟩ =
          .step ⟨[⟨3, 2, 8,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate (some (.bool gtB)), .immediate none,
             .immediate none],
            none, none, none⟩], q.callerMem, m0⟩ := by
        have hRv : evalRvalueV2 Captured.body_3.locals
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv))]
            m0 .bool (.binaryOp .gt (.move ⟨7, []⟩) (.move ⟨8, []⟩)) =
            .ok (.bool gtB,
              [.immediate none, .immediate (some (.scalar aSv)),
               .immediate (some (.scalar bSv)),
               .immediate none, .dead, .dead,
               .immediate none, .immediate none, .immediate none], m0) := by
          unfold evalRvalueV2
          change (match evalBinOp .gt (.scalar aSv) (.scalar bSv) with
            | Except.error k => Except.error k
            | Except.ok res => Except.ok (res, _, m0)) = _
          rw [hGtEval]; rfl
        unfold evalStepV2 evalStatementV2
        dsimp only [p, entryProgForBody, Captured.program, Captured.body_3,
          Trusted.MirSemantics.getElem?, placeStaticTyV2, resolvePlaceDestV2]
        change (match evalRvalueV2 Captured.body_3.locals
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv))]
            m0 .bool (.binaryOp .gt (.move ⟨7, []⟩) (.move ⟨8, []⟩)) with
          | Except.error k => StepResult.fault k
          | Except.ok (val, locals1, mem1) => _) = _
        rw [hRv]; rfl
      refine ChainStepV2.step hStepGt ?_
      cases hGt : gtB with
      | true =>
        have hExp : expected = .greater := by
          dsimp only [expected]; rw [hLt, hGt]; rfl
        rw [hExp]
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 3, 0,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate none, .immediate none],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 3, 1,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate none, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 3, 2,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 3, 3,
            [.immediate (some (.ordering .greater)),
             .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 5, 0,
            [.immediate (some (.ordering .greater)),
             .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 5, 1,
            [.immediate (some (.ordering .greater)),
             .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .dead, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 6, 0,
            [.immediate (some (.ordering .greater)),
             .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .dead, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 6, 1,
            [.immediate (some (.ordering .greater)),
             .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .dead, .dead, .dead,
             .dead, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        exact ChainStepV2.base (hRet .greater _ rfl)
      | false =>
        have hExp : expected = .equal := by
          dsimp only [expected]; rw [hLt, hGt]; rfl
        rw [hExp]
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 4, 0,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate none, .immediate none],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 4, 1,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .immediate none, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 4, 2,
            [.immediate none, .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 4, 3,
            [.immediate (some (.ordering .equal)),
             .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 5, 0,
            [.immediate (some (.ordering .equal)),
             .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .immediate none, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 5, 1,
            [.immediate (some (.ordering .equal)),
             .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .dead, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 6, 0,
            [.immediate (some (.ordering .equal)),
             .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .immediate none, .dead, .dead,
             .dead, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        refine ChainStepV2.step
          (s' := ⟨[⟨3, 6, 1,
            [.immediate (some (.ordering .equal)),
             .immediate (some (.scalar aSv)),
             .immediate (some (.scalar bSv)),
             .dead, .dead, .dead,
             .dead, .dead, .dead],
            none, none, none⟩], q.callerMem, m0⟩) rfl ?_
        exact ChainStepV2.base (hRet .equal _ rfl)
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
        | succ d3 =>
          cases d3 with
          | zero =>
            injection hGet with hEq; subst hEq
            exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
              fun q hV _ => (body3_ok q hV).1⟩
          | succ _ => cases hGet
  · refine ⟨⟨0, Captured.body_0, rfl, rfl, fun q hV => (body0_ok q hV).2⟩,
      ⟨1, Captured.body_1, rfl, rfl, fun q hV => (body1_ok q hV).2⟩,
      ⟨2, Captured.body_2, rfl, rfl, fun q hV => (body2_ok q hV).2⟩,
      ⟨3, Captured.body_3, rfl, rfl, fun q hV => (body3_ok q hV).2⟩⟩

end Proof
