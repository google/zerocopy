-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.Step
public import Anneal.InitLemmas

@[expose] public section

/-!
# Kripke Memory-Frame Extension Preorder (`Anneal.Generic.MemFrameExt`)

Standalone `anneal/theory/` (`prelude` + locked `Init.*` +
`Trusted.MirSemantics`, `0` `._unsafe_rec`) Kripke memory-extension preorder
`MemFrameExt keep m m'` over `Trusted.MirSemantics.MemoryState`:

1. **Canonical Memory & Preorder (`CanonicalMem`, `MemFrameExt`):** Bundles
   non-zero `nextAllocId`, pairwise-distinct valid allocation metadata
   (`allocIdsValid []`), and strict `allocId < nextAllocId` freshness with
   byte-exact preservation of every allocation satisfying `keep aid = true`.
2. **`Trusted.MirSemantics` Operations & Standalone Stack-Promotion Helpers:**
   Proves that `Trusted.MirSemantics` `allocateStack`, immediate or
   already-dead `deallocateLocal`, indirect `deallocateStack` on unkept fresh
   ids (`keepBelow`), and unkept `writeBytes` / `writeUninit` preserve
   `CanonicalMem` and `MemFrameExt`, alongside standalone theory helpers
   `clearPaddingByMask` and `promoteStackBytes` defined in this module.
3. **Read, Slice, & Standalone Open-Reference Monotonicity:** Lifts
   `Trusted.MirSemantics` `readBytes`, `loadIndirect`, `loadIndirectV2`,
   `sliceRefRawCheck`, `sliceFromRawPartsCheck`, and `extractCallerMemory`
   across `MemFrameExt`, and defines standalone theory helpers
   `SizedRefValidInMem` and `evalOpenRefReborrow` for size/alignment-indexed
   thin pointer validity and reborrow checks (not wired into
   `Trusted.MirSemantics` or `Anneal.Generic.OpenSemantics`).
-/

namespace Anneal.Generic

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-! ## 1. Canonical Memory State & Allocation-Id Filters -/

/-- Well-formedness invariant on `MemoryState`: allocation ids start at `≥ 1`,
`allocations` satisfies `allocIdsValid []` (non-zero, pairwise-distinct ids,
`< isizeMaxBytes` sizes, `≤ 29` alignment exponents), and every recorded
allocation id lies strictly below `nextAllocId`. -/
structure CanonicalMem (m : MemoryState) : Prop where
  nextAllocPos : 1 ≤ m.nextAllocId
  validAllocs : allocIdsValid [] m.allocations = true
  idsBelowNext : ∀ a, a ∈ m.allocations → a.allocId < m.nextAllocId

/-- Keep every allocation id (`MemFrameExt keepAll` forbids mutating or
deallocating any existing allocation while still permitting fresh appends). -/
noncomputable def keepAll : AllocId → Bool := fun _ => true

/-- Keep no allocation ids (`MemFrameExt keepNone` tracks only `CanonicalMem`
and `nextAllocId` monotonicity). -/
noncomputable def keepNone : AllocId → Bool := fun _ => false

/-- Keep allocation ids strictly below `bound` (e.g., `keepBelow m₀.nextAllocId`
preserves all entry/caller allocations while letting callee stack promotions
at `≥ m₀.nextAllocId` be mutated and `StorageDead`-deallocated freely). -/
noncomputable def keepBelow (bound : AllocId) : AllocId → Bool :=
  fun aid => Nat.blt aid bound

/-- Keep every allocation id except a single mutable target `targetId`. -/
noncomputable def keepExcept (targetId : AllocId) : AllocId → Bool :=
  fun aid => !Nat.beq aid targetId

/-- Keep every allocation id currently present in `allocs`. -/
noncomputable def keepInAllocs (allocs : List Allocation) : AllocId → Bool :=
  fun aid => (findAllocation aid allocs).isSome

/-- Kripke memory-frame extension preorder parameterized by `keep`: both states
are canonical, `nextAllocId` advances monotonically, and every allocation in `m`
with `keep aid = true` resolves to the identical `Allocation` record in `m'`. -/
structure MemFrameExt (keep : AllocId → Bool) (m m' : MemoryState) : Prop where
  canonLeft : CanonicalMem m
  canonRight : CanonicalMem m'
  nextLe : m.nextAllocId ≤ m'.nextAllocId
  frameEq :
    ∀ aid a,
      keep aid = true →
      findAllocation aid m.allocations = some a →
      findAllocation aid m'.allocations = some a

theorem MemFrameExt.refl (keep : AllocId → Bool) {m : MemoryState}
    (hCan : CanonicalMem m) : MemFrameExt keep m m :=
  ⟨hCan, hCan, Nat.le_refl m.nextAllocId, fun _ _ _ hFind => hFind⟩

theorem MemFrameExt.trans {keep : AllocId → Bool} {m₁ m₂ m₃ : MemoryState}
    (h₁₂ : MemFrameExt keep m₁ m₂) (h₂₃ : MemFrameExt keep m₂ m₃) :
    MemFrameExt keep m₁ m₃ :=
  ⟨h₁₂.canonLeft,
   h₂₃.canonRight,
   Nat.le_trans h₁₂.nextLe h₂₃.nextLe,
   fun aid a hKeep hFind =>
     h₂₃.frameEq aid a hKeep (h₁₂.frameEq aid a hKeep hFind)⟩

theorem MemFrameExt.antitone_keep {keep₁ keep₂ : AllocId → Bool}
    {m m' : MemoryState}
    (hImpl : ∀ aid, keep₂ aid = true → keep₁ aid = true)
    (hExt : MemFrameExt keep₁ m m') :
    MemFrameExt keep₂ m m' :=
  ⟨hExt.canonLeft,
   hExt.canonRight,
   hExt.nextLe,
   fun aid a hKeep hFind => hExt.frameEq aid a (hImpl aid hKeep) hFind⟩

theorem MemFrameExt.findAllocation_eq {keep : AllocId → Bool}
    {m m' : MemoryState} {aid : AllocId} {a : Allocation}
    (hExt : MemFrameExt keep m m') (hKeep : keep aid = true)
    (hFind : findAllocation aid m.allocations = some a) :
    findAllocation aid m'.allocations = some a :=
  hExt.frameEq aid a hKeep hFind

/-! ## 2. `findAllocation`, `allocIdsValid`, & Entry-Memory Helpers -/

theorem nat_beq_false_of_ne {a b : Nat} (hNe : a ≠ b) :
    Nat.beq a b = false := by
  cases hEq : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hEq))

theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  cases Nat.lt_or_ge b a with
  | inl hLt =>
    rw [ite_false_of (Nat.not_le_of_gt hLt)]
    exact Nat.le_refl a
  | inr hLe =>
    rw [ite_true_of hLe]
    exact hLe

theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  cases Nat.lt_or_ge b a with
  | inl hLt =>
    rw [ite_false_of (Nat.not_le_of_gt hLt)]
    exact Nat.le_of_lt hLt
  | inr hLe =>
    rw [ite_true_of hLe]
    exact Nat.le_refl b

theorem natNotElem_cons_iff (x y : Nat) (ys : List Nat) :
    natNotElem x (y :: ys) = true ↔ (x ≠ y ∧ natNotElem x ys = true) := by
  change (!Nat.beq x y && natNotElem x ys) = true ↔
    (x ≠ y ∧ natNotElem x ys = true)
  constructor
  · intro h
    cases hEq : Nat.beq x y with
    | true => rw [hEq] at h; nomatch h
    | false =>
      rw [hEq] at h
      exact ⟨(fun hxy => by rw [hxy, nat_beq_refl] at hEq; nomatch hEq), h⟩
  · intro ⟨hNe, hTail⟩
    rw [nat_beq_false_of_ne hNe]
    exact hTail

theorem natNotElem_iff_forall_ne (x : Nat) :
    ∀ xs : List Nat, natNotElem x xs = true ↔ ∀ y, y ∈ xs → x ≠ y
  | [] => ⟨(fun _ _ h => by nomatch h), (fun _ => rfl)⟩
  | y :: ys => by
    constructor
    · intro h z hz
      have ⟨hNe, hTail⟩ := (natNotElem_cons_iff x y ys).mp h
      cases hz with
      | head _ => exact hNe
      | tail _ hm => exact (natNotElem_iff_forall_ne x ys).mp hTail z hm
    · intro hAll
      exact (natNotElem_cons_iff x y ys).mpr
        ⟨hAll y (.head _),
         (natNotElem_iff_forall_ne x ys).mpr
           (fun z hz => hAll z (.tail _ hz))⟩

/-- Any allocation returned by `findAllocation aid allocs` has `a.allocId = aid`
and belongs to `allocs`. -/
theorem findAllocation_some_mem {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a → a.allocId = aid ∧ a ∈ allocs
  | [], _, h => by nomatch h
  | x :: xs, a, h => by
    unfold findAllocation at h
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hEq] at h
      injection h with hA
      subst hA
      exact ⟨Nat.eq_of_beq_eq_true hEq, .head _⟩
    | false =>
      rw [hEq] at h
      have ⟨hId, hIn⟩ := findAllocation_some_mem h
      exact ⟨hId, .tail _ hIn⟩

theorem findAllocation_none_of_forall_ne {aid : AllocId} :
    ∀ {allocs : List Allocation},
      (∀ a, a ∈ allocs → a.allocId ≠ aid) →
      findAllocation aid allocs = none
  | [], _ => rfl
  | x :: xs, hNe => by
    unfold findAllocation
    rw [nat_beq_false_of_ne (hNe x (.head _))]
    exact findAllocation_none_of_forall_ne (fun a ha => hNe a (.tail _ ha))

/-- In a canonical memory state, every id `≥ m.nextAllocId` is absent. -/
theorem findAllocation_none_of_canonicalMem_ge {m : MemoryState} {aid : AllocId}
    (hCan : CanonicalMem m) (hGe : m.nextAllocId ≤ aid) :
    findAllocation aid m.allocations = none :=
  findAllocation_none_of_forall_ne (fun a ha hEq => by
    have hLt := hCan.idsBelowNext a ha
    rw [hEq] at hLt
    exact Nat.not_lt_of_ge hGe hLt)

theorem findAllocation_append_left {aid : AllocId} :
    ∀ {xs ys : List Allocation} {a : Allocation},
      findAllocation aid xs = some a →
      findAllocation aid (xs ++ ys) = some a
  | [], _, _, h => by nomatch h
  | x :: xs, ys, a, h => by
    unfold findAllocation at h
    unfold findAllocation
    dsimp only [List.cons_append]
    cases hEq : Nat.beq x.allocId aid with
    | true => rw [hEq] at h; exact h
    | false => rw [hEq] at h; exact findAllocation_append_left h

theorem findAllocation_append_of_none {aid : AllocId} :
    ∀ {xs ys : List Allocation},
      findAllocation aid xs = none →
      findAllocation aid (xs ++ ys) = findAllocation aid ys
  | [], _, _ => rfl
  | x :: xs, ys, hNone => by
    change (if Nat.beq x.allocId aid then some x else findAllocation aid xs) =
      none at hNone
    change (if Nat.beq x.allocId aid then some x
            else findAllocation aid (xs ++ ys)) = findAllocation aid ys
    cases hEq : Nat.beq x.allocId aid with
    | true => rw [hEq] at hNone; nomatch hNone
    | false =>
      rw [hEq] at hNone
      exact findAllocation_append_of_none hNone

theorem findAllocation_append_singleton_self {xs : List Allocation}
    {a : Allocation} (hNone : findAllocation a.allocId xs = none) :
    findAllocation a.allocId (xs ++ [a]) = some a := by
  rw [findAllocation_append_of_none hNone]
  change (if Nat.beq a.allocId a.allocId then some a else none) = some a
  rw [nat_beq_refl a.allocId]
  rfl

theorem maxAllocId_le_of_mem :
    ∀ (allocs : List Allocation) (a : Allocation),
      a ∈ allocs → a.allocId ≤ maxAllocId allocs
  | [], _, h => by nomatch h
  | x :: xs, _, .head _ => nat_le_max_left x.allocId (maxAllocId xs)
  | x :: xs, a, .tail _ hm =>
    Nat.le_trans (maxAllocId_le_of_mem xs a hm)
      (nat_le_max_right x.allocId (maxAllocId xs))

/-- `entryMemoryWithCaller cm` satisfies `CanonicalMem` for every valid
`CallerMemory`. -/
theorem canonicalMem_entryMemoryWithCaller {cm : CallerMemory}
    (hValid : validCallerMemory cm = true) :
    CanonicalMem (entryMemoryWithCaller cm) := by
  unfold entryMemoryWithCaller
  refine ⟨?_, hValid, ?_⟩
  · have hTwo : 1 ≤ entryMemory.nextAllocId := by decide
    exact Nat.le_trans hTwo
      (nat_le_max_left entryMemory.nextAllocId
        (maxAllocAndProvId cm.allocations + 1))
  · intro a ha
    have h1 : a.allocId ≤ maxAllocId cm.allocations :=
      maxAllocId_le_of_mem cm.allocations a ha
    have h2 : maxAllocId cm.allocations ≤ maxAllocAndProvId cm.allocations :=
      nat_le_max_left (maxAllocId cm.allocations)
        (maxAllocBytesProvId cm.allocations)
    have hLt : a.allocId < maxAllocAndProvId cm.allocations + 1 :=
      Nat.lt_succ_of_le (Nat.le_trans h1 h2)
    exact Nat.lt_of_lt_of_le hLt
      (nat_le_max_right entryMemory.nextAllocId
        (maxAllocAndProvId cm.allocations + 1))

theorem allocIdsValid_head_props {seen : List AllocId} {x : Allocation}
    {xs : List Allocation} (h : allocIdsValid seen (x :: xs) = true) :
    (!Nat.beq x.allocId 0) = true ∧
      natNotElem x.allocId seen = true ∧
      Nat.blt x.bytes.length isizeMaxBytes = true ∧
      Nat.ble x.alignLog2 29 = true ∧
      allocIdsValid (x.allocId :: seen) xs = true := by
  unfold allocIdsValid at h
  have hL4 := bool_and_left h
  have hTail := bool_and_right h
  have hL3 := bool_and_left hL4
  have hAl := bool_and_right hL4
  have hL2 := bool_and_left hL3
  have hSz := bool_and_right hL3
  exact ⟨bool_and_left hL2, bool_and_right hL2, hSz, hAl, hTail⟩

theorem allocIdsValid_mk_cons {seen : List AllocId} {x : Allocation}
    {xs : List Allocation}
    (hNz : (!Nat.beq x.allocId 0) = true)
    (hNot : natNotElem x.allocId seen = true)
    (hSz : Nat.blt x.bytes.length isizeMaxBytes = true)
    (hAl : Nat.ble x.alignLog2 29 = true)
    (hTail : allocIdsValid (x.allocId :: seen) xs = true) :
    allocIdsValid seen (x :: xs) = true := by
  unfold allocIdsValid
  rw [hNz, hNot, hSz, hAl, hTail]
  rfl

theorem allocIdsValid_append_singleton :
    ∀ (seen : List AllocId) (xs : List Allocation) (a : Allocation),
      allocIdsValid seen xs = true →
      a.allocId ≠ 0 →
      natNotElem a.allocId seen = true →
      (∀ x, x ∈ xs → a.allocId ≠ x.allocId) →
      a.bytes.length < isizeMaxBytes →
      a.alignLog2 ≤ 29 →
      allocIdsValid seen (xs ++ [a]) = true
  | seen, [], a, _, hNz, hNotSeen, _, hSz, hAl => by
    dsimp only [List.nil_append]
    exact allocIdsValid_mk_cons
      (by rw [nat_beq_false_of_ne hNz]; rfl)
      hNotSeen
      ((nat_blt_iff a.bytes.length isizeMaxBytes).mpr hSz)
      ((nat_ble_iff a.alignLog2 29).mpr hAl)
      rfl
  | seen, x :: xs, a, hValid, hNz, hNotSeen, hDisj, hSz, hAl => by
    dsimp only [List.cons_append]
    have ⟨hxNz, hxNot, hxSz, hxAl, hTail⟩ := allocIdsValid_head_props hValid
    have hNeHead : a.allocId ≠ x.allocId := hDisj x (.head _)
    have hNotCons : natNotElem a.allocId (x.allocId :: seen) = true :=
      (natNotElem_cons_iff a.allocId x.allocId seen).mpr ⟨hNeHead, hNotSeen⟩
    exact allocIdsValid_mk_cons hxNz hxNot hxSz hxAl
      (allocIdsValid_append_singleton (x.allocId :: seen) xs a hTail hNz
        hNotCons (fun y hy => hDisj y (.tail _ hy)) hSz hAl)

theorem findAllocation_replaceAllocation_ne {aid : AllocId} {a' : Allocation}
    (hNe : aid ≠ a'.allocId) :
    ∀ xs : List Allocation,
      findAllocation aid (replaceAllocation a' xs) = findAllocation aid xs
  | [] => rfl
  | x :: xs => by
    unfold replaceAllocation
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      change findAllocation aid (a' :: xs) = findAllocation aid (x :: xs)
      have hxEq : x.allocId = a'.allocId := Nat.eq_of_beq_eq_true hEq
      have hBeqA' : Nat.beq a'.allocId aid = false :=
        nat_beq_false_of_ne (fun h => hNe h.symm)
      have hBeqX : Nat.beq x.allocId aid = false := by rw [hxEq]; exact hBeqA'
      change (if Nat.beq a'.allocId aid then some a'
              else findAllocation aid xs) =
        (if Nat.beq x.allocId aid then some x else findAllocation aid xs)
      rw [hBeqA', hBeqX]
      rfl
    | false =>
      change findAllocation aid (x :: replaceAllocation a' xs) =
        findAllocation aid (x :: xs)
      change (if Nat.beq x.allocId aid then some x
              else findAllocation aid (replaceAllocation a' xs)) =
        (if Nat.beq x.allocId aid then some x else findAllocation aid xs)
      cases Nat.beq x.allocId aid with
      | true => rfl
      | false => exact findAllocation_replaceAllocation_ne hNe xs

theorem findAllocation_replaceAllocation_self {a' : Allocation} :
    ∀ {xs : List Allocation} {a : Allocation},
      findAllocation a'.allocId xs = some a →
      findAllocation a'.allocId (replaceAllocation a' xs) = some a'
  | [], _, h => by nomatch h
  | x :: xs, a, h => by
    change (if Nat.beq x.allocId a'.allocId then some x
            else findAllocation a'.allocId xs) = some a at h
    unfold replaceAllocation
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      change (if Nat.beq a'.allocId a'.allocId then some a'
              else findAllocation a'.allocId xs) = some a'
      rw [nat_beq_refl a'.allocId]
      rfl
    | false =>
      rw [hEq] at h
      change (if Nat.beq x.allocId a'.allocId then some x
              else findAllocation a'.allocId (replaceAllocation a' xs)) =
        some a'
      rw [hEq]
      exact findAllocation_replaceAllocation_self h

theorem mem_replaceAllocation_or {a' : Allocation} :
    ∀ {xs : List Allocation} {y : Allocation},
      y ∈ replaceAllocation a' xs → y = a' ∨ y ∈ xs
  | [], _, h => by nomatch h
  | x :: xs, y, h => by
    unfold replaceAllocation at h
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      rw [hEq] at h
      cases h with
      | head _ => exact .inl rfl
      | tail _ hm => exact .inr (.tail _ hm)
    | false =>
      rw [hEq] at h
      cases h with
      | head _ => exact .inr (.head _)
      | tail _ hm =>
        cases mem_replaceAllocation_or hm with
        | inl hA => exact .inl hA
        | inr hm' => exact .inr (.tail _ hm')

theorem allocIdsValid_replaceAllocation {a' : Allocation}
    (hSz : a'.bytes.length < isizeMaxBytes) (hAl : a'.alignLog2 ≤ 29) :
    ∀ (seen : List AllocId) (xs : List Allocation),
      allocIdsValid seen xs = true →
      allocIdsValid seen (replaceAllocation a' xs) = true
  | _, [], _ => rfl
  | seen, x :: xs, hValid => by
    have ⟨hxNz, hxNot, hxSz, hxAl, hTail⟩ := allocIdsValid_head_props hValid
    unfold replaceAllocation
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      change allocIdsValid seen (a' :: xs) = true
      have hxId : x.allocId = a'.allocId := Nat.eq_of_beq_eq_true hEq
      rw [hxId] at hxNz hxNot hTail
      exact allocIdsValid_mk_cons hxNz hxNot
        ((nat_blt_iff a'.bytes.length isizeMaxBytes).mpr hSz)
        ((nat_ble_iff a'.alignLog2 29).mpr hAl) hTail
    | false =>
      change allocIdsValid seen (x :: replaceAllocation a' xs) = true
      exact allocIdsValid_mk_cons hxNz hxNot hxSz hxAl
        (allocIdsValid_replaceAllocation hSz hAl (x.allocId :: seen) xs hTail)

/-! ## 3. Stack Allocation, Local Promotion, `StorageDead`, & Unkept Writes -/

theorem list_replicate_length {α : Type} :
    ∀ (n : Nat) (v : α), (List.replicate n v).length = n
  | 0, _ => rfl
  | n + 1, v => congrArg Nat.succ (list_replicate_length n v)

/-- Appending a fresh allocation at `m.nextAllocId` preserves `CanonicalMem`
and `MemFrameExt keep` for every predicate `keep` (since every existing
allocation in `m` has `allocId < m.nextAllocId`). -/
theorem append_fresh_alloc_memFrameExt (keep : AllocId → Bool)
    {m : MemoryState} {alignLog2 : Nat} {mutability : Mutability}
    {bs : List AllocByte}
    (hCan : CanonicalMem m)
    (hSz : bs.length < isizeMaxBytes)
    (hAl : alignLog2 ≤ 29) :
    let alloc : Allocation := {
      allocId := m.nextAllocId
      alignLog2 := alignLog2
      mutability := mutability
      bytes := bs
      live := true
    }
    let m' : MemoryState := {
      nextAllocId := m.nextAllocId + 1
      allocations := m.allocations ++ [alloc]
    }
    MemFrameExt keep m m' ∧
      findAllocation m.nextAllocId m'.allocations = some alloc := by
  intro alloc m'
  have hNz : m.nextAllocId ≠ 0 := by
    intro hZero
    have hPos := hCan.nextAllocPos
    rw [hZero] at hPos
    nomatch hPos
  have hDisj : ∀ x, x ∈ m.allocations → m.nextAllocId ≠ x.allocId := by
    intro x hx hEq
    have hLt := hCan.idsBelowNext x hx
    rw [← hEq] at hLt
    exact Nat.lt_irrefl m.nextAllocId hLt
  have hValid' : allocIdsValid [] m'.allocations = true :=
    allocIdsValid_append_singleton [] m.allocations alloc hCan.validAllocs
      hNz rfl hDisj hSz hAl
  have hBelow' : ∀ a, a ∈ m'.allocations → a.allocId < m'.nextAllocId := by
    intro a ha
    have hMemAppend :
        ∀ (xs : List Allocation),
          a ∈ xs ++ [alloc] → a ∈ xs ∨ a = alloc := by
      intro xs hIn
      induction xs with
      | nil =>
        cases hIn with
        | head _ => exact .inr rfl
        | tail _ ht => nomatch ht
      | cons y ys ih =>
        cases hIn with
        | head _ => exact .inl (.head _)
        | tail _ ht =>
          cases ih ht with
          | inl hInYs => exact .inl (.tail _ hInYs)
          | inr hEqA => exact .inr hEqA
    cases hMemAppend m.allocations ha with
    | inl hOld =>
      exact Nat.lt_trans (hCan.idsBelowNext a hOld)
        (Nat.lt_succ_self m.nextAllocId)
    | inr hNew =>
      rw [hNew]
      exact Nat.lt_succ_self m.nextAllocId
  have hCan' : CanonicalMem m' :=
    ⟨Nat.le_trans hCan.nextAllocPos (Nat.le_succ m.nextAllocId),
     hValid', hBelow'⟩
  have hNone : findAllocation alloc.allocId m.allocations = none :=
    findAllocation_none_of_canonicalMem_ge hCan (Nat.le_refl m.nextAllocId)
  exact ⟨⟨hCan, hCan', Nat.le_succ m.nextAllocId,
          fun _ _ _ hFind => findAllocation_append_left hFind⟩,
         findAllocation_append_singleton_self hNone⟩

/-- `allocateStack m layout` preserves `MemFrameExt keep` for every `keep` and
resolves the fresh place `⟨m.nextAllocId, 0⟩` in the post-state. -/
theorem allocateStack_memFrameExt (keep : AllocId → Bool) {m : MemoryState}
    {layout : LayoutData} (hCan : CanonicalMem m)
    (hSz : layout.size < isizeMaxBytes) (hAl : layout.alignLog2 ≤ 29) :
    (allocateStack m layout).2 = ⟨m.nextAllocId, 0⟩ ∧
      MemFrameExt keep m (allocateStack m layout).1 ∧
      findAllocation m.nextAllocId (allocateStack m layout).1.allocations =
        some {
          allocId := m.nextAllocId
          alignLog2 := layout.alignLog2
          mutability := .mut
          bytes := List.replicate layout.size .uninit
          live := true
        } := by
  have hSzRep : (List.replicate layout.size AllocByte.uninit).length <
      isizeMaxBytes := by
    rw [list_replicate_length]
    exact hSz
  have ⟨hExt, hFind⟩ :=
    append_fresh_alloc_memFrameExt keep (mutability := .mut) hCan hSzRep hAl
  exact ⟨rfl, hExt, hFind⟩

/-- Standalone theory helper masking positions marked `false` in a boolean mask
to `AllocByte.uninit` while leaving `true` positions and any trailing tail
unchanged. -/
noncomputable def clearPaddingByMask :
    List Bool → List AllocByte → List AllocByte
  | true :: ms, b :: bs => b :: clearPaddingByMask ms bs
  | false :: ms, _ :: bs => .uninit :: clearPaddingByMask ms bs
  | _, bs => bs

theorem clearPaddingByMask_length :
    ∀ (ms : List Bool) (bs : List AllocByte),
      (clearPaddingByMask ms bs).length = bs.length
  | [], _ => rfl
  | true :: _, [] => rfl
  | false :: _, [] => rfl
  | true :: ms, _ :: bs => congrArg Nat.succ (clearPaddingByMask_length ms bs)
  | false :: ms, _ :: bs => congrArg Nat.succ (clearPaddingByMask_length ms bs)

/-- Standalone theory helper appending a fresh mutable allocation initialized to
`bs` at `⟨m.nextAllocId, 0⟩` (not wired into `Trusted.MirSemantics` or
`Anneal.Generic.OpenSemantics`). -/
noncomputable def promoteStackBytes (m : MemoryState) (alignLog2 : Nat)
    (bs : List AllocByte) : MemoryState × MemPlace :=
  let (m1, id) := m.reserveAllocId
  let alloc : Allocation := {
    allocId := id
    alignLog2 := alignLog2
    mutability := .mut
    bytes := bs
    live := true
  }
  ({ m1 with allocations := m1.allocations ++ [alloc] }, ⟨id, 0⟩)

/-- `promoteStackBytes` preserves `MemFrameExt` for every `keep` and resolves
the fresh allocation at `⟨m.nextAllocId, 0⟩`. -/
theorem promoteStackBytes_memFrameExt (keep : AllocId → Bool) {m : MemoryState}
    {alignLog2 : Nat} {bs : List AllocByte}
    (hCan : CanonicalMem m) (hSz : bs.length < isizeMaxBytes)
    (hAl : alignLog2 ≤ 29) :
    (promoteStackBytes m alignLog2 bs).2 = ⟨m.nextAllocId, 0⟩ ∧
      MemFrameExt keep m (promoteStackBytes m alignLog2 bs).1 ∧
      findAllocation m.nextAllocId
          (promoteStackBytes m alignLog2 bs).1.allocations =
        some {
          allocId := m.nextAllocId
          alignLog2 := alignLog2
          mutability := .mut
          bytes := bs
          live := true
        } := by
  have ⟨hExt, hFind⟩ :=
    append_fresh_alloc_memFrameExt keep (mutability := .mut) hCan hSz hAl
  exact ⟨rfl, hExt, hFind⟩

/-- `StorageDead` on an `.immediate` local leaves `MemoryState` identical. -/
theorem deallocateLocal_immediate_memFrameExt (keep : AllocId → Bool)
    {m : MemoryState} {optVal : Option Val} (hCan : CanonicalMem m) :
    deallocateLocal m (.immediate optVal) = .ok m ∧
      MemFrameExt keep m m :=
  ⟨rfl, MemFrameExt.refl keep hCan⟩

/-- `StorageDead` on a `.dead` local leaves `MemoryState` identical. -/
theorem deallocateLocal_dead_memFrameExt (keep : AllocId → Bool)
    {m : MemoryState} (hCan : CanonicalMem m) :
    deallocateLocal m .dead = .ok m ∧ MemFrameExt keep m m :=
  ⟨rfl, MemFrameExt.refl keep hCan⟩

private theorem except_guard_ok {α : Type} {c : Bool} {k : FaultKind}
    {rest : Except FaultKind α} {v : α}
    (h : (if c = true then Except.error k else rest) = Except.ok v) :
    c = false ∧ rest = Except.ok v := by
  cases c with
  | true => nomatch h
  | false => exact ⟨rfl, h⟩

/-- Replacing an allocation in `m` with a same-id, valid-layout allocation `a'`
when `keep a'.allocId = false` preserves `CanonicalMem` and `MemFrameExt`. -/
theorem replace_unkept_memFrameExt {keep : AllocId → Bool} {m : MemoryState}
    {a a' : Allocation}
    (hCan : CanonicalMem m)
    (hFindA : findAllocation a.allocId m.allocations = some a)
    (hIdEq : a'.allocId = a.allocId)
    (hSz : a'.bytes.length < isizeMaxBytes)
    (hAl : a'.alignLog2 ≤ 29)
    (hUnkept : keep a.allocId = false) :
    MemFrameExt keep m
      { m with allocations := replaceAllocation a' m.allocations } := by
  have ⟨_, hMemA⟩ := findAllocation_some_mem hFindA
  have hValid' : allocIdsValid [] (replaceAllocation a' m.allocations) = true :=
    allocIdsValid_replaceAllocation hSz hAl [] m.allocations hCan.validAllocs
  have hBelow' :
      ∀ b, b ∈ replaceAllocation a' m.allocations →
        b.allocId < m.nextAllocId := by
    intro b hb
    cases mem_replaceAllocation_or hb with
    | inl hEqB =>
      rw [hEqB, hIdEq]
      exact hCan.idsBelowNext a hMemA
    | inr hInM => exact hCan.idsBelowNext b hInM
  refine ⟨hCan, ⟨hCan.nextAllocPos, hValid', hBelow'⟩,
          Nat.le_refl m.nextAllocId, ?_⟩
  intro aid b hKeep hFind
  have hNe : aid ≠ a'.allocId := by
    intro hEq
    rw [hEq, hIdEq, hUnkept] at hKeep
    nomatch hKeep
  rw [findAllocation_replaceAllocation_ne hNe]
  exact hFind

theorem allocIdsValid_bounds_of_mem :
    ∀ (seen : List AllocId) (xs : List Allocation) (a : Allocation),
      allocIdsValid seen xs = true →
      a ∈ xs →
      a.bytes.length < isizeMaxBytes ∧ a.alignLog2 ≤ 29
  | _, [], _, _, ha => by nomatch ha
  | seen, x :: xs, _, hValid, .head _ => by
    have ⟨_, _, hSz, hAl, _⟩ := allocIdsValid_head_props hValid
    exact ⟨(nat_blt_iff x.bytes.length isizeMaxBytes).mp hSz,
           (nat_ble_iff x.alignLog2 29).mp hAl⟩
  | seen, x :: xs, a, hValid, .tail _ hm => by
    have ⟨_, _, _, _, hTail⟩ := allocIdsValid_head_props hValid
    exact allocIdsValid_bounds_of_mem (x.allocId :: seen) xs a hTail hm

/-- Deallocating an unkept stack allocation (`keep place.allocId = false`)
preserves `MemFrameExt keep`. -/
theorem deallocateStack_unkept_memFrameExt {keep : AllocId → Bool}
    {m m' : MemoryState} {place : MemPlace}
    (hCan : CanonicalMem m) (hUnkept : keep place.allocId = false)
    (hDealloc : deallocateStack m place = .ok m') :
    MemFrameExt keep m m' := by
  unfold deallocateStack at hDealloc
  have ⟨_, h1⟩ := except_guard_ok hDealloc
  cases hFind : findAllocation place.allocId m.allocations with
  | none => rw [hFind] at h1; nomatch h1
  | some a =>
    rw [hFind] at h1
    dsimp only at h1
    have ⟨_, h2⟩ := except_guard_ok h1
    cases hMut : a.mutability with
    | shared => rw [hMut] at h2; nomatch h2
    | «mut» =>
      rw [hMut] at h2
      injection h2 with hM'
      rw [← hM']
      have ⟨hIdEq, hMemA⟩ := findAllocation_some_mem hFind
      have ⟨hSz, hAl⟩ :=
        allocIdsValid_bounds_of_mem [] m.allocations a hCan.validAllocs hMemA
      rw [← hIdEq] at hFind hUnkept
      exact replace_unkept_memFrameExt hCan hFind rfl hSz hAl hUnkept

/-- `deallocateLocal` (`StorageDead`) on an indirect local allocated at
`place.allocId ≥ bound` preserves `MemFrameExt (keepBelow bound)`. -/
theorem deallocateLocal_fresh_memFrameExt {bound : AllocId}
    {m m' : MemoryState} {place : MemPlace}
    (hCan : CanonicalMem m) (hFresh : bound ≤ place.allocId)
    (hDealloc : deallocateLocal m (.indirect place) = .ok m') :
    MemFrameExt (keepBelow bound) m m' := by
  have hUnkept : keepBelow bound place.allocId = false :=
    (nat_blt_false_iff place.allocId bound).mpr hFresh
  exact deallocateStack_unkept_memFrameExt hCan hUnkept hDealloc

private theorem take_append_drop_len {α : Type} :
    ∀ (off : Nat) (xs patch : List α),
      off + patch.length ≤ xs.length →
      (xs.take off ++ patch ++ xs.drop (off + patch.length)).length = xs.length
  | 0, xs, patch, hLe => by
    dsimp only [List.take, List.nil_append]
    rw [List.length_append]
    have hDrop :
        ∀ (n : Nat) (ys : List α), (ys.drop n).length = ys.length - n := by
      intro n ys
      induction n generalizing ys with
      | zero => exact (Nat.sub_zero ys.length).symm
      | succ k ih =>
        cases ys with
        | nil =>
          change ([] : List α).length = 0 - (k + 1)
          exact (Nat.zero_sub (k + 1)).symm
        | cons _ rest =>
          dsimp only [List.drop, List.length]
          rw [ih rest]
          exact (Nat.succ_sub_succ_eq_sub rest.length k).symm
    rw [Nat.zero_add] at hLe
    rw [Nat.zero_add, hDrop patch.length xs]
    exact Nat.add_sub_of_le hLe
  | _ + 1, [], _, hLe => by
    rw [Nat.succ_add] at hLe
    nomatch hLe
  | off + 1, x :: xs, patch, hLe => by
    dsimp only [List.take]
    have hLe' : off + patch.length ≤ xs.length := by
      rw [Nat.succ_add] at hLe
      exact Nat.le_of_succ_le_succ hLe
    have hAssoc :
        (x :: xs.take off) ++ patch ++ (x :: xs).drop (off + 1 + patch.length) =
          x :: (xs.take off ++ patch ++ xs.drop (off + patch.length)) := by
      have hOff : off + 1 + patch.length = (off + patch.length) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 patch.length, ← Nat.add_assoc]
      rw [hOff]
      rfl
    rw [hAssoc]
    dsimp only [List.length]
    exact congrArg Nat.succ (take_append_drop_len off xs patch hLe')

/-- Writing bytes into an unkept allocation (`keep place.allocId = false`)
preserves `MemFrameExt keep`. -/
theorem writeBytes_unkept_memFrameExt {keep : AllocId → Bool}
    {m m' : MemoryState} {place : MemPlace} {alignLog2 : Nat}
    {bytes : List AllocByte}
    (hCan : CanonicalMem m) (hUnkept : keep place.allocId = false)
    (hWrite : writeBytes m place alignLog2 bytes = .ok m') :
    MemFrameExt keep m m' := by
  unfold writeBytes at hWrite
  cases hFind : findAllocation place.allocId m.allocations with
  | none => rw [hFind] at hWrite; nomatch hWrite
  | some a =>
    rw [hFind] at hWrite
    dsimp only at hWrite
    cases hZero : Nat.beq bytes.length 0 with
    | true =>
      rw [hZero] at hWrite
      have ⟨_, hOk⟩ := except_guard_ok hWrite
      injection hOk with hEqM
      rw [← hEqM]
      exact MemFrameExt.refl keep hCan
    | false =>
      rw [hZero] at hWrite
      have ⟨hGuards, h2⟩ := except_guard_ok hWrite
      have ⟨hG1, _⟩ := (bool_or_eq_false_iff _ _).mp hGuards
      have ⟨_, hNotOob⟩ := (bool_or_eq_false_iff _ _).mp hG1
      have hBounds : place.offset + bytes.length ≤ a.bytes.length :=
        (nat_ble_iff _ _).mp (bool_not_false_eq_true hNotOob)
      cases hMut : a.mutability with
      | shared => rw [hMut] at h2; nomatch h2
      | «mut» =>
        rw [hMut] at h2
        injection h2 with hEqM
        rw [← hEqM]
        have ⟨hIdEq, hMemA⟩ := findAllocation_some_mem hFind
        have ⟨hSzA, hAlA⟩ :=
          allocIdsValid_bounds_of_mem [] m.allocations a hCan.validAllocs hMemA
        have hNewLen :
            (a.bytes.take place.offset ++ bytes ++
              a.bytes.drop (place.offset + bytes.length)).length <
                isizeMaxBytes := by
          rw [take_append_drop_len place.offset a.bytes bytes hBounds]
          exact hSzA
        rw [← hIdEq] at hFind hUnkept
        exact replace_unkept_memFrameExt hCan hFind rfl hNewLen hAlA hUnkept

/-- `writeUninit` into an unkept allocation preserves `MemFrameExt keep`. -/
theorem writeUninit_unkept_memFrameExt {keep : AllocId → Bool}
    {m m' : MemoryState} {place : MemPlace} {size alignLog2 : Nat}
    (hCan : CanonicalMem m) (hUnkept : keep place.allocId = false)
    (hWrite : writeUninit m place size alignLog2 = .ok m') :
    MemFrameExt keep m m' :=
  writeBytes_unkept_memFrameExt hCan hUnkept hWrite

/-! ## 4. Read, Slice, `CallerMemory`, & Open-Reference Frame Preservation -/

theorem MemFrameExt.readBytes_ok {keep : AllocId → Bool} {m m' : MemoryState}
    {place : MemPlace} {size alignLog2 : Nat} {bs : List AllocByte}
    (hExt : MemFrameExt keep m m') (hKeep : keep place.allocId = true)
    (hRead : readBytes m place size alignLog2 = .ok bs) :
    readBytes m' place size alignLog2 = .ok bs := by
  unfold readBytes at hRead
  unfold readBytes
  cases hFind : findAllocation place.allocId m.allocations with
  | none => rw [hFind] at hRead; nomatch hRead
  | some a =>
    rw [hFind] at hRead
    rw [hExt.findAllocation_eq hKeep hFind]
    exact hRead

theorem MemFrameExt.loadIndirect_ok {keep : AllocId → Bool}
    {m m' : MemoryState} {ty : MirTy} {place : MemPlace}
    {optVal : Option Val}
    (hExt : MemFrameExt keep m m') (hKeep : keep place.allocId = true)
    (hLoad : loadIndirect m ty place = .ok optVal) :
    loadIndirect m' ty place = .ok optVal := by
  unfold loadIndirect at hLoad
  unfold loadIndirect
  cases hLay : layoutOfTy ty with
  | none => rw [hLay] at hLoad; nomatch hLoad
  | some lay =>
    rw [hLay] at hLoad
    dsimp only at hLoad
    dsimp only
    cases hRead : readBytes m place lay.size lay.alignLog2 with
    | error k => rw [hRead] at hLoad; nomatch hLoad
    | ok bs =>
      rw [hRead] at hLoad
      rw [hExt.readBytes_ok hKeep hRead]
      exact hLoad

theorem MemFrameExt.loadIndirectV2_ok {keep : AllocId → Bool}
    {m m' : MemoryState} {ty : MirTy} {place : MemPlace}
    {optVal : Option Val}
    (hExt : MemFrameExt keep m m') (hKeep : keep place.allocId = true)
    (hLoad : loadIndirectV2 m ty place = .ok optVal) :
    loadIndirectV2 m' ty place = .ok optVal := by
  unfold loadIndirectV2 at hLoad
  unfold loadIndirectV2
  cases hLay : layoutOfTyV2 ty with
  | none => rw [hLay] at hLoad; nomatch hLoad
  | some lay =>
    rw [hLay] at hLoad
    dsimp only at hLoad
    dsimp only
    cases hRead : readBytes m place lay.size lay.alignLog2 with
    | error k => rw [hRead] at hLoad; nomatch hLoad
    | ok bs =>
      rw [hRead] at hLoad
      rw [hExt.readBytes_ok hKeep hRead]
      exact hLoad

theorem MemFrameExt.sliceRefRawCheck_ok {keep : AllocId → Bool}
    {m m' : MemoryState} {isMut : Bool} {elemSize elemAlignLog2 : Nat}
    {p : PtrVal} {len : UInt64} {optAlloc : Option Allocation}
    (hExt : MemFrameExt keep m m')
    (hKeep : ∀ aid, p.allocId = some aid → keep aid = true)
    (hCheck : sliceRefRawCheck m isMut elemSize elemAlignLog2 p len =
      .ok optAlloc) :
    sliceRefRawCheck m' isMut elemSize elemAlignLog2 p len = .ok optAlloc := by
  dsimp only [sliceRefRawCheck] at hCheck
  dsimp only [sliceRefRawCheck]
  have ⟨hTot, h1⟩ := except_guard_ok hCheck
  rw [hTot]
  cases hAid : p.allocId with
  | none => rw [hAid] at h1; exact h1
  | some aid =>
    rw [hAid] at h1
    dsimp only at h1
    dsimp only
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at h1; nomatch h1
    | some a =>
      rw [hFind] at h1
      rw [hExt.findAllocation_eq (hKeep aid hAid) hFind]
      exact h1

theorem MemFrameExt.sliceFromRawPartsCheck_ok {keep : AllocId → Bool}
    {m m' : MemoryState} {isMut : Bool} {elemSize elemAlignLog2 : Nat}
    {p : PtrVal} {len : UInt64} {v : Val}
    (hExt : MemFrameExt keep m m')
    (hKeep : ∀ aid, p.allocId = some aid → keep aid = true)
    (hCheck : sliceFromRawPartsCheck m isMut elemSize elemAlignLog2 p len =
      .ok v) :
    sliceFromRawPartsCheck m' isMut elemSize elemAlignLog2 p len = .ok v := by
  unfold sliceFromRawPartsCheck at hCheck
  unfold sliceFromRawPartsCheck
  cases hRaw : sliceRefRawCheck m isMut elemSize elemAlignLog2 p len with
  | error k => rw [hRaw] at hCheck; nomatch hCheck
  | ok optAlloc =>
    rw [hRaw] at hCheck
    rw [hExt.sliceRefRawCheck_ok hKeep hRaw]
    exact hCheck

/-- Extract caller allocations yields identical results across `MemFrameExt`
whenever every caller allocation is present in `m` and kept by `keep`. -/
theorem MemFrameExt.extractCallerMemory_eq {keep : AllocId → Bool}
    {m m' : MemoryState} {orig : CallerMemory}
    (hExt : MemFrameExt keep m m')
    (hKept : ∀ a, a ∈ orig.allocations →
      keep a.allocId = true ∧
        (findAllocation a.allocId m.allocations).isSome = true) :
    extractCallerMemory orig m' = extractCallerMemory orig m := by
  unfold extractCallerMemory
  have hList :
      ∀ xs : List Allocation,
        (∀ a, a ∈ xs →
          keep a.allocId = true ∧
            (findAllocation a.allocId m.allocations).isSome = true) →
        extractCallerAllocations m' xs = extractCallerAllocations m xs := by
    intro xs hAll
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      dsimp only [extractCallerAllocations]
      have ⟨hKeepA, hSomeA⟩ := hAll a (.head _)
      cases hFind : findAllocation a.allocId m.allocations with
      | none => rw [hFind] at hSomeA; nomatch hSomeA
      | some foundA =>
        rw [hExt.findAllocation_eq hKeepA hFind]
        exact congrArg (List.cons foundA)
          (ih (fun b hb => hAll b (.tail _ hb)))
  exact congrArg CallerMemory.mk (hList orig.allocations hKept)

/-! ## 5. Parametric Open-Reference Validity & Reborrow
(`SizedRefValidInMem`) -/

/-- Standalone theory predicate checking that `v` is an `.isize`-width thin
pointer valid in `m` for byte size `size`, alignment exponent `alignLog2`, and
mutability `isMut` (dangling aligned non-null ZST when `allocId = none`, or a
live, in-bounds, aligned allocation in `m` when `allocId = some aid`). -/
noncomputable def SizedRefValidInMem (m : MemoryState) (isMut : Bool)
    (size alignLog2 : Nat) (v : Val) : Bool :=
  if !Nat.blt size isizeMaxBytes || !Nat.ble alignLog2 29 then
    false
  else
    match v with
    | .ptr p =>
      if !IntWidth.beq p.width .isize then
        false
      else
        match p.allocId with
        | none =>
          Nat.beq size 0 && !Nat.beq p.offsetBytes.toNat 0 &&
            Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 alignLog2)) 0
        | some aid =>
          match findAllocation aid m.allocations with
          | none => false
          | some a =>
            a.live &&
              (!isMut || Mutability.beq a.mutability .mut) &&
              isInBounds a p.offsetBytes.toNat size &&
              isAligned a p.offsetBytes.toNat alignLog2
    | _ => false

/-- Provenance-backed `SizedRefValidInMem` resolves a live, in-bounds, aligned
allocation in `m` (and `.mut` when `isMut = true`). -/
theorem sizedRefValidInMem_some_props {m : MemoryState} {isMut : Bool}
    {size alignLog2 : Nat} {p : PtrVal} {aid : AllocId}
    (hValid : SizedRefValidInMem m isMut size alignLog2 (.ptr p) = true)
    (hAid : p.allocId = some aid) :
    ∃ a,
      findAllocation aid m.allocations = some a ∧
        a.live = true ∧
        (!isMut || Mutability.beq a.mutability .mut) = true ∧
        isInBounds a p.offsetBytes.toNat size = true ∧
        isAligned a p.offsetBytes.toNat alignLog2 = true := by
  unfold SizedRefValidInMem at hValid
  cases hLay : (!Nat.blt size isizeMaxBytes || !Nat.ble alignLog2 29) with
  | true => rw [hLay] at hValid; nomatch hValid
  | false =>
    rw [hLay] at hValid
    dsimp only at hValid
    cases hW : (!IntWidth.beq p.width .isize) with
    | true => rw [hW] at hValid; nomatch hValid
    | false =>
      rw [hW, hAid] at hValid
      dsimp only at hValid
      cases hFind : findAllocation aid m.allocations with
      | none => rw [hFind] at hValid; nomatch hValid
      | some a =>
        rw [hFind] at hValid
        dsimp only at hValid
        have hL3 := bool_and_left hValid
        have hAl := bool_and_right hValid
        have hL2 := bool_and_left hL3
        have hIb := bool_and_right hL3
        exact ⟨a, rfl, bool_and_left hL2, bool_and_right hL2, hIb, hAl⟩

/-- `SizedRefValidInMem` is monotonic along `MemFrameExt keep`. -/
theorem MemFrameExt.sizedRefValidInMem_mono {keep : AllocId → Bool}
    {m m' : MemoryState} {isMut : Bool} {size alignLog2 : Nat} {v : Val}
    (hExt : MemFrameExt keep m m')
    (hKeep : ∀ p aid, v = .ptr p → p.allocId = some aid → keep aid = true)
    (hValid : SizedRefValidInMem m isMut size alignLog2 v = true) :
    SizedRefValidInMem m' isMut size alignLog2 v = true := by
  cases v with
  | ptr p =>
    dsimp only [SizedRefValidInMem] at hValid
    dsimp only [SizedRefValidInMem]
    cases hLay : (!Nat.blt size isizeMaxBytes || !Nat.ble alignLog2 29) with
    | true => rw [hLay] at hValid; nomatch hValid
    | false =>
      rw [hLay] at hValid
      cases hW : (!IntWidth.beq p.width .isize) with
      | true => rw [hW] at hValid; nomatch hValid
      | false =>
        rw [hW] at hValid
        cases hAid : p.allocId with
        | none => rw [hAid] at hValid; exact hValid
        | some aid =>
          rw [hAid] at hValid
          dsimp only at hValid
          dsimp only
          cases hFind : findAllocation aid m.allocations with
          | none => rw [hFind] at hValid; nomatch hValid
          | some a =>
            rw [hFind] at hValid
            rw [hExt.findAllocation_eq (hKeep p aid rfl hAid) hFind]
            exact hValid
  | scalar _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _
  | rangeFrom _ | range _ _ | optionVal _ | bool _ | char _ | ordering _
  | unit | enumVal _ _ | tuple _ | array _ | bytes _ =>
    dsimp only [SizedRefValidInMem] at hValid
    cases hLay : (!Nat.blt size isizeMaxBytes || !Nat.ble alignLog2 29) with
    | true => rw [hLay] at hValid; nomatch hValid
    | false => rw [hLay] at hValid; nomatch hValid

/-- Weakening mutability (`&mut P → &P`, or reflexive `&P → &P` /
`&mut P → &mut P`) preserves `SizedRefValidInMem`. -/
theorem sizedRefValidInMem_weaken_mut {m : MemoryState} {srcMut reqMut : Bool}
    {size alignLog2 : Nat} {v : Val}
    (hImpl : reqMut = true → srcMut = true)
    (hValid : SizedRefValidInMem m srcMut size alignLog2 v = true) :
    SizedRefValidInMem m reqMut size alignLog2 v = true := by
  cases reqMut with
  | false =>
    cases v with
    | ptr p =>
      dsimp only [SizedRefValidInMem] at hValid
      dsimp only [SizedRefValidInMem]
      cases hLay : (!Nat.blt size isizeMaxBytes || !Nat.ble alignLog2 29) with
      | true => rw [hLay] at hValid; nomatch hValid
      | false =>
        rw [hLay] at hValid
        cases hW : (!IntWidth.beq p.width .isize) with
        | true => rw [hW] at hValid; nomatch hValid
        | false =>
          rw [hW] at hValid
          cases hAid : p.allocId with
          | none => rw [hAid] at hValid; exact hValid
          | some aid =>
            rw [hAid] at hValid
            dsimp only at hValid
            dsimp only
            cases hFind : findAllocation aid m.allocations with
            | none => rw [hFind] at hValid; nomatch hValid
            | some a =>
              rw [hFind] at hValid
              dsimp only at hValid
              dsimp only
              have hL3 := bool_and_left hValid
              have hAl := bool_and_right hValid
              have hL2 := bool_and_left hL3
              have hIb := bool_and_right hL3
              have hLive := bool_and_left hL2
              rw [hLive, hIb, hAl]
              rfl
    | scalar _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _
    | rangeFrom _ | range _ _ | optionVal _ | bool _ | char _ | ordering _
    | unit | enumVal _ _ | tuple _ | array _ | bytes _ =>
      unfold SizedRefValidInMem at hValid
      cases hLay : (!Nat.blt size isizeMaxBytes || !Nat.ble alignLog2 29) with
      | true => rw [hLay] at hValid; nomatch hValid
      | false => rw [hLay] at hValid; nomatch hValid
  | true =>
    rw [hImpl rfl] at hValid
    exact hValid

/-- Standalone theory helper modeling a thin-reference reborrow check (not wired
into `Trusted.MirSemantics` or `Anneal.Generic.OpenSemantics`): returns `.ok v`
if `SizedRefValidInMem m reqMut size alignLog2 v` holds and `.error .undefined`
otherwise. -/
noncomputable def evalOpenRefReborrow (m : MemoryState) (reqMut : Bool)
    (size alignLog2 : Nat) (v : Val) : Except FaultKind Val :=
  if SizedRefValidInMem m reqMut size alignLog2 v then
    .ok v
  else
    .error .undefined

/-- Reborrowing `&(*_k)` or `&mut (*_k)` from an open reference validated in an
earlier memory `m₀` succeeds in any `MemFrameExt`-extended memory `m` (across
arbitrary intermediate local promotions, fresh `StorageDead`s, and read-only
trait calls) and yields a valid `SizedRefValidInMem m reqMut` reference. -/
theorem evalOpenRefReborrow_ok_of_memFrameExt {keep : AllocId → Bool}
    {m₀ m : MemoryState} {srcMut reqMut : Bool} {size alignLog2 : Nat}
    {v : Val}
    (hExt : MemFrameExt keep m₀ m)
    (hKeep : ∀ p aid, v = .ptr p → p.allocId = some aid → keep aid = true)
    (hImpl : reqMut = true → srcMut = true)
    (hValid₀ : SizedRefValidInMem m₀ srcMut size alignLog2 v = true) :
    evalOpenRefReborrow m reqMut size alignLog2 v = .ok v ∧
      SizedRefValidInMem m reqMut size alignLog2 v = true := by
  have hValidM : SizedRefValidInMem m reqMut size alignLog2 v = true :=
    sizedRefValidInMem_weaken_mut hImpl
      (hExt.sizedRefValidInMem_mono hKeep hValid₀)
  unfold evalOpenRefReborrow
  rw [hValidM]
  exact ⟨rfl, rfl⟩

end Anneal.Generic

end
