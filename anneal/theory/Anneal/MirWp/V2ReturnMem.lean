-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.V2Memory

public section

/-!
# Profile v2 Return-Memory & `CallerMemory` Lemmas (`Anneal.MirWp.V2ReturnMem`)

Opt-in shared lemmas for Profile v2 `extractReturnMemoryV2`,
`calleeLiveAllocations`, `extractCallerMemory`, `findAllocation`,
`replaceAllocation`, and `entryMemoryForArgsV2` collapse. Kept separate from
`Anneal.MirWp` and `Anneal.MirWp.V2StepShield` so existing demand-driven theory
retention closures stay unchanged while Profile v2 proofs share one canonical
implementation.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-! ## Allocation-ID and List Lookup Helpers -/

private theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  cases Nat.lt_or_ge b a with
  | inl hLt => rw [ite_prop_false (Nat.not_le_of_gt hLt)]; exact Nat.le_refl a
  | inr hLe => rw [ite_prop_true hLe]; exact hLe

private theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  cases Nat.lt_or_ge b a with
  | inl hLt => rw [ite_prop_false (Nat.not_le_of_gt hLt)]; exact Nat.le_of_lt hLt
  | inr hLe => rw [ite_prop_true hLe]; exact Nat.le_refl b

private theorem nat_max_eq_left {a b : Nat} (h : b ≤ a) : Nat.max a b = a := by
  change (if a ≤ b then b else a) = a
  cases Nat.lt_or_ge b a with
  | inl hLt => rw [ite_prop_false (Nat.not_le_of_gt hLt)]
  | inr hLe => rw [ite_prop_true hLe]; exact Nat.le_antisymm h hLe

/-- `natNotElem x xs` is `false` whenever `x ∈ xs`. -/
theorem natNotElem_false_of_mem {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : natNotElem x xs = false := by
  induction h with
  | head _ =>
    unfold natNotElem
    rw [Nat.beq_refl]
    rfl
  | tail _ _ ih =>
    unfold natNotElem
    rw [ih, Bool.and_false]

/-- Membership of `a` in `l` implies `a.allocId ∈ allocIdsOf l`. -/
theorem mem_allocIdsOf {a : Allocation} {l : List Allocation}
    (h : a ∈ l) : a.allocId ∈ allocIdsOf l := by
  induction h with
  | head _ => exact .head _
  | tail _ _ ih => exact .tail _ ih

/-- Every allocation in `allocs` has `a.allocId ≤ maxAllocId allocs`. -/
theorem allocId_le_maxAllocId {allocs : List Allocation} {a : Allocation}
    (h : a ∈ allocs) : a.allocId ≤ maxAllocId allocs := by
  induction allocs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head _ =>
      change a.allocId ≤ Nat.max a.allocId (maxAllocId xs)
      exact nat_le_max_left _ _
    | tail _ hIn =>
      change a.allocId ≤ Nat.max x.allocId (maxAllocId xs)
      exact Nat.le_trans (ih hIn) (nat_le_max_right _ _)

/-- Any allocation returned by `findAllocation aid allocs` has
`a.allocId = aid`. -/
theorem findAllocation_allocId_eq {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a → a.allocId = aid
  | [], _, h => by cases h
  | x :: xs, a, h => by
    change (if Nat.beq x.allocId aid then some x
      else findAllocation aid xs) = some a at h
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hEq] at h
      cases h
      exact Nat.eq_of_beq_eq_true hEq
    | false =>
      rw [hEq] at h
      exact findAllocation_allocId_eq h

/-- `findAllocation` returns the head allocation when its id matches. -/
theorem findAllocation_cons_eq {aid : AllocId} {x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId aid = true) :
    findAllocation aid (x :: xs) = some x := by
  change (if Nat.beq x.allocId aid then some x
    else findAllocation aid xs) = some x
  rw [h]
  rfl

/-- `findAllocation` skips a head allocation whose id is boolean-unequal. -/
theorem findAllocation_cons_ne_beq {aid : AllocId} {x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId aid = false) :
    findAllocation aid (x :: xs) = findAllocation aid xs := by
  change (if Nat.beq x.allocId aid then some x
    else findAllocation aid xs) = findAllocation aid xs
  rw [h]
  rfl

/-- `findAllocation` skips a head allocation with a different id. -/
theorem findAllocation_cons_ne {aid : AllocId} {x : Allocation}
    {xs : List Allocation} (hNe : x.allocId ≠ aid) :
    findAllocation aid (x :: xs) = findAllocation aid xs := by
  change (if Nat.beq x.allocId aid then some x
    else findAllocation aid xs) = findAllocation aid xs
  cases hEq : Nat.beq x.allocId aid with
  | false => rfl
  | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hEq))

/-- `replaceAllocation` replaces the head allocation when its id matches. -/
theorem replaceAllocation_cons_eq {a' x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId a'.allocId = true) :
    replaceAllocation a' (x :: xs) = a' :: xs := by
  change (if Nat.beq x.allocId a'.allocId then a' :: xs
    else x :: replaceAllocation a' xs) = a' :: xs
  rw [h]
  rfl

/-- `replaceAllocation` skips a head allocation whose id is boolean-unequal. -/
theorem replaceAllocation_cons_ne {a' x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId a'.allocId = false) :
    replaceAllocation a' (x :: xs) = x :: replaceAllocation a' xs := by
  change (if Nat.beq x.allocId a'.allocId then a' :: xs
    else x :: replaceAllocation a' xs) = x :: replaceAllocation a' xs
  rw [h]
  rfl

/-- `findAllocation` skips any prefix whose allocation ids are strictly below
`aid`. -/
theorem findAllocation_append_of_lt {aid : AllocId}
    {pref ext : List Allocation}
    (hLt : ∀ a, a ∈ pref → a.allocId < aid) :
    findAllocation aid (pref ++ ext) = findAllocation aid ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    have hNe : x.allocId ≠ aid := Nat.ne_of_lt (hLt x (.head _))
    dsimp only [List.cons_append]
    rw [findAllocation_cons_ne hNe]
    exact ih (fun a ha => hLt a (.tail _ ha))

/-- `replaceAllocation` skips any prefix whose allocation ids are strictly below
`a'.allocId`. -/
theorem replaceAllocation_append_of_lt {a' : Allocation}
    {pref ext : List Allocation}
    (hLt : ∀ a, a ∈ pref → a.allocId < a'.allocId) :
    replaceAllocation a' (pref ++ ext) = pref ++ replaceAllocation a' ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    have hBeq : Nat.beq x.allocId a'.allocId = false := by
      cases hEq : Nat.beq x.allocId a'.allocId with
      | false => rfl
      | true =>
        exact False.elim
          (Nat.ne_of_lt (hLt x (.head _)) (Nat.eq_of_beq_eq_true hEq))
    dsimp only [List.cons_append]
    rw [replaceAllocation_cons_ne hBeq]
    exact congrArg (x :: ·) (ih (fun a ha => hLt a (.tail _ ha)))

/-- Appending allocations preserves any lookup that already succeeds in `xs`. -/
theorem findAllocation_append_left {aid : AllocId} :
    ∀ {xs ys : List Allocation} {a : Allocation},
      findAllocation aid xs = some a →
      findAllocation aid (xs ++ ys) = some a
  | [], _, _, h => by cases h
  | x :: xs, ys, a, h => by
    unfold findAllocation at h
    unfold findAllocation
    dsimp only [List.cons_append]
    cases hEq : Nat.beq x.allocId aid with
    | true => rw [hEq] at h; exact h
    | false => rw [hEq] at h; exact findAllocation_append_left h

/-- Equality form of `findAllocation_append_left` when `aid` is found in
`xs`. -/
theorem findAllocation_append_left_eq {aid : AllocId}
    {xs ys : List Allocation} (hFound : ∃ a, findAllocation aid xs = some a) :
    findAllocation aid (xs ++ ys) = findAllocation aid xs := by
  let ⟨a, h⟩ := hFound
  rw [findAllocation_append_left h, h]

/-- A freshly appended allocation whose id is absent from `xs` is found by
`findAllocation`. -/
theorem findAllocation_append_single_fresh {xs : List Allocation}
    {x : Allocation} (hFresh : ∀ a, a ∈ xs → a.allocId ≠ x.allocId) :
    findAllocation x.allocId (xs ++ [x]) = some x := by
  induction xs with
  | nil =>
    change (if Nat.beq x.allocId x.allocId then some x else none) = some x
    rw [Nat.beq_refl]
    rfl
  | cons hd tl ih =>
    have hNe : hd.allocId ≠ x.allocId := hFresh hd (.head _)
    have hBeq : Nat.beq hd.allocId x.allocId = false := by
      cases hEq : Nat.beq hd.allocId x.allocId with
      | false => rfl
      | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hEq))
    change (if Nat.beq hd.allocId x.allocId then some hd
      else findAllocation x.allocId (tl ++ [x])) = some x
    rw [hBeq]
    exact ih (fun a ha => hFresh a (.tail _ ha))

/-- Replacing a freshly appended allocation updates only the trailing
element. -/
theorem replaceAllocation_append_fresh {a' u : Allocation}
    (hId : u.allocId = a'.allocId) :
    ∀ (xs : List Allocation), (∀ a, a ∈ xs → a.allocId ≠ a'.allocId) →
      replaceAllocation a' (xs ++ [u]) = xs ++ [a']
  | [], _ => by
    change (if Nat.beq u.allocId a'.allocId then a' :: []
      else u :: replaceAllocation a' []) = [a']
    rw [hId, Nat.beq_refl]
    rfl
  | hd :: tl, hXs => by
    have hNe : hd.allocId ≠ a'.allocId := hXs hd (.head _)
    have hBeq : Nat.beq hd.allocId a'.allocId = false := by
      cases hEq : Nat.beq hd.allocId a'.allocId with
      | false => rfl
      | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hEq))
    change (if Nat.beq hd.allocId a'.allocId then a' :: tl ++ [u]
      else hd :: replaceAllocation a' (tl ++ [u])) = hd :: (tl ++ [a'])
    rw [hBeq]
    exact congrArg (hd :: ·)
      (replaceAllocation_append_fresh hId tl
        (fun a ha => hXs a (.tail _ ha)))

/-- `replaceAllocation` does not introduce any allocation id outside `ids`. -/
theorem mem_replaceAllocation_ids {a' : Allocation} {ids : List AllocId} :
    ∀ {l : List Allocation}, (∀ a, a ∈ l → a.allocId ∈ ids) →
      ∀ a, a ∈ replaceAllocation a' l → a.allocId ∈ ids
  | [], _, _, h => by cases h
  | b :: rest, hl, a, ha => by
    change a ∈ (if Nat.beq b.allocId a'.allocId then a' :: rest
      else b :: replaceAllocation a' rest) at ha
    cases hB : Nat.beq b.allocId a'.allocId with
    | true =>
      rw [hB, ite_bool_true rfl] at ha
      cases ha with
      | head _ =>
        rw [← Nat.eq_of_beq_eq_true hB]
        exact hl b (.head _)
      | tail _ hr => exact hl a (.tail _ hr)
    | false =>
      rw [hB, ite_bool_false rfl] at ha
      cases ha with
      | head _ => exact hl b (.head _)
      | tail _ hr =>
        exact mem_replaceAllocation_ids (fun c hc => hl c (.tail _ hc)) a hr

/-- `writeBytes` preserves membership of all allocation ids in `ids`. -/
theorem writeBytes_allocIds {ids : List AllocId} {m m' : MemoryState}
    {place : MemPlace} {al : Nat} {bs : List AllocByte}
    (h : writeBytes m place al bs = .ok m')
    (hm : ∀ b, b ∈ m.allocations → b.allocId ∈ ids) :
    ∀ b, b ∈ m'.allocations → b.allocId ∈ ids := by
  unfold writeBytes at h
  cases hF : findAllocation place.allocId m.allocations with
  | none => rw [hF] at h; cases h
  | some alloc =>
    rw [hF] at h
    dsimp only at h
    cases hEmpty : bs.length.beq 0 with
    | true =>
      rw [hEmpty] at h
      cases hAl : (!isAligned alloc place.offset al) with
      | true => rw [hAl] at h; cases h
      | false => rw [hAl] at h; cases h; exact hm
    | false =>
      rw [hEmpty] at h
      cases hChk : (!alloc.live || !isInBounds alloc place.offset bs.length ||
          !isAligned alloc place.offset al) with
      | true => rw [hChk] at h; cases h
      | false =>
        rw [hChk] at h
        cases hMut : alloc.mutability with
        | shared => rw [hMut] at h; cases h
        | «mut» =>
          rw [hMut] at h
          cases h
          exact mem_replaceAllocation_ids hm

/-- `storeIndirectV2` preserves membership of all allocation ids in `ids`. -/
theorem storeIndirectV2_allocIds {ids : List AllocId} {m m' : MemoryState}
    {ty : MirTy} {place : MemPlace} {v : Val}
    (h : storeIndirectV2 m ty place v = .ok m')
    (hm : ∀ b, b ∈ m.allocations → b.allocId ∈ ids) :
    ∀ b, b ∈ m'.allocations → b.allocId ∈ ids := by
  unfold storeIndirectV2 at h
  cases hLay : layoutOfTyV2 ty with
  | none => rw [hLay] at h; cases h
  | some lay =>
    rw [hLay] at h
    dsimp only at h
    cases hEnc : encodeValV2 profileV2TargetEndian ty v with
    | error _ => rw [hEnc] at h; cases h
    | ok bs =>
      rw [hEnc] at h
      dsimp only at h
      exact writeBytes_allocIds h hm

/-- Every allocation in `cm.allocations` has id strictly below
`(entryMemoryWithCaller cm).nextAllocId`. -/
theorem entry_allocId_lt (cm : CallerMemory) :
    ∀ a, a ∈ cm.allocations →
      a.allocId < (entryMemoryWithCaller cm).nextAllocId := by
  intro a ha
  have hLe : a.allocId ≤ maxAllocAndProvId cm.allocations :=
    Nat.le_trans (allocId_le_maxAllocId ha) (nat_le_max_left _ _)
  change a.allocId <
    Nat.max entryMemory.nextAllocId (maxAllocAndProvId cm.allocations + 1)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hLe) (nat_le_max_right _ _)

/-- Every allocation in `cm.allocations` has id strictly below
`(entryMemoryWithCaller cm).nextAllocId + k`. -/
theorem entry_allocId_lt_add (cm : CallerMemory) (k : Nat) :
    ∀ a, a ∈ cm.allocations →
      a.allocId < (entryMemoryWithCaller cm).nextAllocId + k :=
  fun a ha => Nat.lt_of_lt_of_le (entry_allocId_lt cm a ha) (Nat.le_add_right _ k)

/-- `findAllocation` at `(entryMemoryWithCaller cm).nextAllocId + k` skips
`cm.allocations`. -/
theorem findAllocation_append_entry_nid {cm : CallerMemory}
    {ext : List Allocation} (k : Nat) :
    findAllocation ((entryMemoryWithCaller cm).nextAllocId + k)
        (cm.allocations ++ ext) =
      findAllocation ((entryMemoryWithCaller cm).nextAllocId + k) ext :=
  findAllocation_append_of_lt (entry_allocId_lt_add cm k)

/-- `replaceAllocation` at `(entryMemoryWithCaller cm).nextAllocId + k` skips
`cm.allocations`. -/
theorem replaceAllocation_append_entry_nid {cm : CallerMemory}
    {a' : Allocation} {ext : List Allocation} {k : Nat}
    (hId : a'.allocId = (entryMemoryWithCaller cm).nextAllocId + k) :
    replaceAllocation a' (cm.allocations ++ ext) =
      cm.allocations ++ replaceAllocation a' ext :=
  replaceAllocation_append_of_lt
    (fun x hx => hId ▸ entry_allocId_lt_add cm k x hx)

/-- Membership in `allocIdsOf l` witnesses a matching element of `l`. -/
theorem mem_allocIdsOf_inv {s : AllocId} :
    ∀ {l : List Allocation}, s ∈ allocIdsOf l → ∃ a, a ∈ l ∧ a.allocId = s
  | [], h => by cases h
  | a :: rest, h => by
    cases h with
    | head _ => exact ⟨a, .head rest, rfl⟩
    | tail _ hIn =>
      let ⟨b, hb, hEq⟩ := mem_allocIdsOf_inv hIn
      exact ⟨b, .tail a hb, hEq⟩

/-- `natNotElem x l = true` whenever every element of `l` is strictly below
`x`. -/
theorem natNotElem_true_of_forall_lt {x : AllocId} :
    ∀ {l : List AllocId}, (∀ s, s ∈ l → s < x) → natNotElem x l = true
  | [], _ => rfl
  | l0 :: ls, h => by
    unfold natNotElem
    have hNe : Nat.beq x l0 = false := by
      cases hEq : Nat.beq x l0 with
      | false => rfl
      | true =>
        have h1 := Nat.eq_of_beq_eq_true hEq
        exact False.elim (Nat.lt_irrefl _ (h1 ▸ h l0 (.head ls)))
    rw [hNe]
    exact natNotElem_true_of_forall_lt (fun s hs => h s (.tail l0 hs))

/-- `(entryMemoryWithCaller cm).nextAllocId + k` is absent from
`allocIdsOf cm.allocations`. -/
theorem natNotElem_entry_callerIds (cm : CallerMemory) (k : Nat) :
    natNotElem ((entryMemoryWithCaller cm).nextAllocId + k)
      (allocIdsOf cm.allocations) = true :=
  natNotElem_true_of_forall_lt (fun _ hs =>
    let ⟨a, ha, hEq⟩ := mem_allocIdsOf_inv hs
    hEq ▸ entry_allocId_lt_add cm k a ha)

/-- Appending an allocation with id `n` preserves the `< nextAllocId` invariant
with successor bound `n + 1`. -/
theorem allocId_lt_append_single {allocs : List Allocation} {n : Nat}
    {x : Allocation} (hLt : ∀ a, a ∈ allocs → a.allocId < n)
    (hX : x.allocId = n) :
    ∀ a, a ∈ allocs ++ [x] → a.allocId < n + 1 := by
  intro a ha
  induction allocs with
  | nil =>
    cases ha with
    | head _ => rw [hX]; exact Nat.lt_succ_self n
    | tail _ ht => cases ht
  | cons _ tl ih =>
    cases ha with
    | head _ => exact Nat.lt_succ_of_lt (hLt a (.head _))
    | tail _ ht => exact ih (fun b hb => hLt b (.tail _ hb)) ht

/-! ## `calleeLiveAllocations`, `extractCallerMemory`, & `extractReturnMemoryV2` -/

/-- No allocation whose id is already in `ids` is reported by
`calleeLiveAllocations`. -/
theorem calleeLiveAllocations_nil_of_sub {ids f : List AllocId} :
    ∀ {l : List Allocation}, (∀ a, a ∈ l → a.allocId ∈ ids) →
      calleeLiveAllocations ids f l = []
  | [], _ => rfl
  | a :: rest, h => by
    change (if a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId ids && natNotElem a.allocId f then
        a :: calleeLiveAllocations ids f rest
      else calleeLiveAllocations ids f rest) = []
    rw [natNotElem_false_of_mem (h a (.head _)), Bool.and_false,
      Bool.false_and]
    exact calleeLiveAllocations_nil_of_sub (fun b hb => h b (.tail _ hb))

/-- `calleeLiveAllocations` is empty when every allocation is either a caller
allocation or dead. -/
theorem calleeLiveAllocations_nil_of_sub_or_dead {ids f : List AllocId} :
    ∀ {l : List Allocation},
      (∀ a, a ∈ l → a.allocId ∈ ids ∨ a.live = false) →
      calleeLiveAllocations ids f l = []
  | [], _ => rfl
  | a :: rest, h => by
    change (if a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId ids && natNotElem a.allocId f then
        a :: calleeLiveAllocations ids f rest
      else calleeLiveAllocations ids f rest) = []
    cases h a (.head _) with
    | inl hIn =>
      rw [natNotElem_false_of_mem hIn, Bool.and_false, Bool.false_and]
      exact calleeLiveAllocations_nil_of_sub_or_dead
        (fun b hb => h b (.tail _ hb))
    | inr hDead =>
      rw [hDead, Bool.false_and, Bool.false_and, Bool.false_and]
      exact calleeLiveAllocations_nil_of_sub_or_dead
        (fun b hb => h b (.tail _ hb))

/-- `calleeLiveAllocations` is empty when every allocation belongs either to
the caller (`ids`) or to the returning frame's own locals (`f`). -/
theorem calleeLiveAllocations_nil_of_sub_or_frame {ids f : List AllocId} :
    ∀ {l : List Allocation},
      (∀ a, a ∈ l → a.allocId ∈ ids ∨ a.allocId ∈ f) →
      calleeLiveAllocations ids f l = []
  | [], _ => rfl
  | a :: rest, h => by
    change (if a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId ids && natNotElem a.allocId f then
        a :: calleeLiveAllocations ids f rest
      else calleeLiveAllocations ids f rest) = []
    cases h a (.head _) with
    | inl hIn =>
      rw [natNotElem_false_of_mem hIn, Bool.and_false, Bool.false_and]
      exact calleeLiveAllocations_nil_of_sub_or_frame
        (fun b hb => h b (.tail _ hb))
    | inr hIn =>
      rw [natNotElem_false_of_mem hIn, Bool.and_false]
      exact calleeLiveAllocations_nil_of_sub_or_frame
        (fun b hb => h b (.tail _ hb))

/-- If the call created no allocation outside `cm`'s ids,
`extractReturnMemoryV2` equals `extractCallerMemory`. -/
theorem extractReturnMemoryV2_of_sub {cm : CallerMemory} {mem : MemoryState}
    (locals : List LocalSlot)
    (h : ∀ a, a ∈ mem.allocations → a.allocId ∈ allocIdsOf cm.allocations) :
    extractReturnMemoryV2 cm mem locals = extractCallerMemory cm mem := by
  unfold extractReturnMemoryV2
  rw [calleeLiveAllocations_nil_of_sub h, List.append_nil]

/-- If every allocation in `mem` is either a caller allocation or dead,
`extractReturnMemoryV2` equals `extractCallerMemory`. -/
theorem extractReturnMemoryV2_of_sub_or_dead {cm : CallerMemory}
    {mem : MemoryState} (locals : List LocalSlot)
    (h : ∀ a, a ∈ mem.allocations →
      a.allocId ∈ allocIdsOf cm.allocations ∨ a.live = false) :
    extractReturnMemoryV2 cm mem locals = extractCallerMemory cm mem := by
  unfold extractReturnMemoryV2
  rw [calleeLiveAllocations_nil_of_sub_or_dead h, List.append_nil]

/-- If every allocation in `mem` belongs either to `cm` or to the returning
frame's locals, `extractReturnMemoryV2` equals `extractCallerMemory`. -/
theorem extractReturnMemoryV2_of_sub_or_frame {cm : CallerMemory}
    {mem : MemoryState} (locals : List LocalSlot)
    (h : ∀ a, a ∈ mem.allocations →
      a.allocId ∈ allocIdsOf cm.allocations ∨
        a.allocId ∈ frameLocalAllocIds locals) :
    extractReturnMemoryV2 cm mem locals = extractCallerMemory cm mem := by
  unfold extractReturnMemoryV2
  rw [calleeLiveAllocations_nil_of_sub_or_frame h, List.append_nil]

/-- On `entryMemoryWithCaller cm`, `extractReturnMemoryV2` reduces to
`extractCallerMemory`. -/
theorem extractReturnMemoryV2_entry (cm : CallerMemory)
    (locals : List LocalSlot) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals =
      extractCallerMemory cm (entryMemoryWithCaller cm) :=
  extractReturnMemoryV2_of_sub locals (fun _ ha => mem_allocIdsOf ha)

/-- For any valid `CallerMemory`, returning from `entryMemoryWithCaller cm`
exposes `cm` unchanged. -/
theorem extractReturnMemoryV2_entry_eq {cm : CallerMemory}
    (locals : List LocalSlot) (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals = cm := by
  rw [extractReturnMemoryV2_entry, extractCallerMemory_entry cm hCM]

/-- `extractCallerAllocations` is the identity on any list whose elements all
resolve to themselves in `m.allocations`. -/
theorem extractCallerAllocations_of_found (m : MemoryState) :
    ∀ (suff : List Allocation),
      (∀ a, a ∈ suff → findAllocation a.allocId m.allocations = some a) →
      extractCallerAllocations m suff = suff
  | [], _ => rfl
  | a :: rest, hFind => by
    change (findAllocation a.allocId m.allocations).getD a ::
      extractCallerAllocations m rest = a :: rest
    rw [hFind a (.head _),
      extractCallerAllocations_of_found m rest (fun b hb => hFind b (.tail _ hb))]
    rfl

/-- `extractCallerMemory` ignores allocations appended after a valid caller's
allocations. -/
theorem extractCallerMemory_append {cm : CallerMemory} {n : Nat}
    (xs : List Allocation) (hValid : validCallerMemory cm = true) :
    extractCallerMemory cm ⟨n, cm.allocations ++ xs⟩ = cm := by
  cases cm with
  | mk allocs =>
    unfold extractCallerMemory
    have hSelf : ∀ a, a ∈ allocs → findAllocation a.allocId allocs = some a :=
      findAllocation_in_allocIdsValid [] allocs [] (fun _ h => by cases h)
        (fun _ h => by cases h) hValid
    have hApp :
        ∀ a, a ∈ allocs → findAllocation a.allocId (allocs ++ xs) = some a := by
      intro a ha
      rw [findAllocation_append_left (hSelf a ha)]
    rw [extractCallerAllocations_of_found _ allocs hApp]

/-- `calleeLiveAllocations` distributes over list append. -/
theorem calleeLiveAllocations_append (cIds fIds : List AllocId) :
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
    | true =>
      exact congrArg (a :: ·) (calleeLiveAllocations_append cIds fIds rest l2)
    | false =>
      exact calleeLiveAllocations_append cIds fIds rest l2

/-- `calleeLiveAllocations` keeps a live mutable non-caller non-frame head. -/
theorem calleeLiveAllocations_cons_keep {cIds fIds : List AllocId}
    {a : Allocation} {rest : List Allocation}
    (hLive : a.live = true) (hC : natNotElem a.allocId cIds = true)
    (hF : natNotElem a.allocId fIds = true)
    (hMut : a.mutability = .mut := by rfl) :
    calleeLiveAllocations cIds fIds (a :: rest) =
      a :: calleeLiveAllocations cIds fIds rest := by
  change (if (a.live && Mutability.beq a.mutability .mut &&
      natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
      a :: calleeLiveAllocations cIds fIds rest
    else calleeLiveAllocations cIds fIds rest) = _
  rw [hLive, hMut, hC, hF]; rfl

/-- `calleeLiveAllocations` drops a dead head allocation. -/
theorem calleeLiveAllocations_cons_dead {cIds fIds : List AllocId}
    {a : Allocation} {rest : List Allocation} (hLive : a.live = false) :
    calleeLiveAllocations cIds fIds (a :: rest) =
      calleeLiveAllocations cIds fIds rest := by
  change (if (a.live && Mutability.beq a.mutability .mut &&
      natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
      a :: calleeLiveAllocations cIds fIds rest
    else calleeLiveAllocations cIds fIds rest) = _
  rw [hLive]; rfl

/-- `calleeLiveAllocations` drops a shared (`.rodata`) head allocation. -/
theorem calleeLiveAllocations_cons_shared {cIds fIds : List AllocId}
    {a : Allocation} {rest : List Allocation} (hMut : a.mutability = .shared) :
    calleeLiveAllocations cIds fIds (a :: rest) =
      calleeLiveAllocations cIds fIds rest := by
  change (if (a.live && Mutability.beq a.mutability .mut &&
      natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
      a :: calleeLiveAllocations cIds fIds rest
    else calleeLiveAllocations cIds fIds rest) = _
  rw [hMut, show Mutability.beq .shared .mut = false from rfl,
    Bool.and_false, Bool.false_and, Bool.false_and]; rfl

/-- `calleeLiveAllocations` drops a head allocation owned by the returning
frame. -/
theorem calleeLiveAllocations_cons_frame {cIds fIds : List AllocId}
    {a : Allocation} {rest : List Allocation}
    (hF : natNotElem a.allocId fIds = false) :
    calleeLiveAllocations cIds fIds (a :: rest) =
      calleeLiveAllocations cIds fIds rest := by
  change (if (a.live && Mutability.beq a.mutability .mut &&
      natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
      a :: calleeLiveAllocations cIds fIds rest
    else calleeLiveAllocations cIds fIds rest) = _
  rw [hF, Bool.and_false]; rfl

/-- A callee `.shared` (`.rodata`) allocation prepended to caller memory is not
caller-visible on return. -/
theorem extractReturnMemoryV2_cons_shared {cm : CallerMemory} {n : Nat}
    {a : Allocation} {locals : List LocalSlot} (hA : a.mutability = .shared) :
    extractReturnMemoryV2 cm ⟨n, a :: cm.allocations⟩ locals =
      extractCallerMemory cm ⟨n, a :: cm.allocations⟩ := by
  unfold extractReturnMemoryV2
  rw [calleeLiveAllocations_cons_shared hA,
    calleeLiveAllocations_nil_of_sub (fun _ hb => mem_allocIdsOf hb),
    List.append_nil]

/-- On return from `cm.allocations ++ ext`, the caller-visible memory is `cm`
followed by the live callee allocations in `ext`. -/
theorem extractReturnMemoryV2_append {cm : CallerMemory} {nid' : Nat}
    {ext : List Allocation} {locals : List LocalSlot}
    (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm ⟨nid', cm.allocations ++ ext⟩ locals =
      ⟨cm.allocations ++ calleeLiveAllocations (allocIdsOf cm.allocations)
        (frameLocalAllocIds locals) ext⟩ := by
  unfold extractReturnMemoryV2
  rw [extractCallerMemory_append ext hCM, calleeLiveAllocations_append,
    calleeLiveAllocations_nil_of_sub (fun _ ha => mem_allocIdsOf ha)]
  rfl

/-- `extractCallerMemory` ignores a fresh allocation prepended ahead of the
caller's allocations. -/
theorem extractCallerMemory_cons_fresh {cm : CallerMemory} {x : Allocation}
    (hGt : maxAllocId cm.allocations < x.allocId) :
    ∀ {next : AllocId},
      extractCallerMemory cm
          { nextAllocId := next, allocations := x :: cm.allocations } =
        extractCallerMemory cm (entryMemoryWithCaller cm) := by
  intro next
  cases cm with
  | mk allocs =>
    unfold extractCallerMemory
    apply congrArg CallerMemory.mk
    have hEq : ∀ suff : List Allocation,
        (∀ a, a ∈ suff → a.allocId ≤ maxAllocId allocs) →
        extractCallerAllocations
            { nextAllocId := next, allocations := x :: allocs } suff =
          extractCallerAllocations (entryMemoryWithCaller ⟨allocs⟩) suff := by
      intro suff hBound
      induction suff with
      | nil => rfl
      | cons a rest ih =>
        have hLe : a.allocId ≤ maxAllocId allocs := hBound a (.head _)
        have hNe : x.allocId ≠ a.allocId :=
          Nat.ne_of_gt (Nat.lt_of_le_of_lt hLe hGt)
        change (findAllocation a.allocId (x :: allocs)).getD a ::
            extractCallerAllocations
              { nextAllocId := next, allocations := x :: allocs } rest =
          (findAllocation a.allocId allocs).getD a ::
            extractCallerAllocations (entryMemoryWithCaller ⟨allocs⟩) rest
        rw [findAllocation_cons_ne hNe, ih (fun b hb => hBound b (.tail _ hb))]
    exact hEq allocs (fun a ha => allocId_le_maxAllocId ha)

/-! ## `entryMemoryForArgsV2` Collapse for Raw-Pointer Arguments -/

/-- Any allocation id found in `allocs` is bounded by `maxAllocId allocs`. -/
theorem maxAllocId_ge_of_find {aid : AllocId} {allocs : List Allocation}
    {a : Allocation} (hFind : findAllocation aid allocs = some a) :
    aid ≤ maxAllocId allocs := by
  have hId := findAllocation_allocId_eq hFind
  rw [← hId]
  exact allocId_le_maxAllocId (findAllocation_mem hFind)

/-- Any allocation id found in `cm.allocations` satisfies
`aid + 1 ≤ (entryMemoryWithCaller cm).nextAllocId`. -/
theorem entryMemoryWithCaller_nextAllocId_ge_succ {cm : CallerMemory}
    {aid : AllocId} {a : Allocation}
    (hFind : findAllocation aid cm.allocations = some a) :
    aid + 1 ≤ (entryMemoryWithCaller cm).nextAllocId :=
  Nat.le_trans
    (Nat.succ_le_succ
      (Nat.le_trans (maxAllocId_ge_of_find hFind) (nat_le_max_left _ _)))
    (nat_le_max_right _ _)

/-- When all raw-pointer argument allocation ids are already below
`(entryMemoryWithCaller cm).nextAllocId`, `entryMemoryForArgsV2` collapses to
`entryMemoryWithCaller cm`. -/
theorem entryMemoryForArgsV2_eq_entryMemoryWithCaller {cm : CallerMemory}
    {paramTys : List MirTy} {args : List Val}
    (hLe : maxValPtrAllocIdList args + 1 ≤
      (entryMemoryWithCaller cm).nextAllocId) :
    entryMemoryForArgsV2 cm paramTys args = entryMemoryWithCaller cm := by
  unfold entryMemoryForArgsV2
  cases tyListHasRawPtrV2 paramTys with
  | false => rfl
  | true =>
    dsimp only
    cases hBase : entryMemoryWithCaller cm with
    | mk nextId allocs =>
      rw [hBase] at hLe
      dsimp only at hLe
      dsimp only
      rw [nat_max_eq_left hLe]
      rfl

end Anneal.MirWp

end
