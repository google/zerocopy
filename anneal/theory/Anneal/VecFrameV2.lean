-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.CallSummaryV2
public import Anneal.MirWp.Scalars
public import Anneal.InitLemmas

public section

namespace Anneal.VecFrameV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-!
# Profile v2 `Vec` Framing and Inversion (`Anneal.VecFrameV2`)

Partial-correctness (`WlpV2`) proofs about programs that use `Vec<T>` need
two kinds of facts about the `Vec` contracts of
`Trusted.MirSemantics.AllocContracts`, and this module provides both.

1. **Framing.** `readBytes`, `loadIndirectV2`, the buffer validity checks,
   and, for elements without heap handles (`tyHasHeapHandleV2 elem = false`),
   `refValidInMem` and `readVecFromRef` at `Vec<elem>` read memory only
   through `findAllocation` of the handle's allocation and of the buffer the
   handle names. So they give the same result on every memory that agrees on
   those allocations (`readBytes_congr`, `loadIndirectV2_congr`,
   `readVecFromRef_frame`). Nothing else is read: not `nextAllocId`, and not
   any other allocation. `readVecFromRef_framed` restates the last one for a
   `FramedV2` memory change that writes neither allocation.
2. **Inversion.** Under partial correctness a failing operation is a fault
   and needs no proof, so each lemma assumes that the operation returned
   `.ok` and states its effect: `vecLen_inv`, `vecIndex_inv`, `vecPush_inv`
   (with `PushPostV2`; `vecPush_eval` reduces a `Vec::push` call to
   `evalVecPushOutcome`), `promote_vec_inv` for the first borrow of an
   immediate `Vec` local, and `readPlace_move_ind_inv` for a move out of an
   in-memory local.

Allocation effects use `FramedV2` from `Anneal.CallSummaryV2`: every
allocation of the old memory outside a writable set is unchanged. Operations
that allocate (`Vec::push` on a full buffer, the first borrow of a local)
need the next allocation id to be fresh (`FreshV2`): otherwise
`allocHeapBuffer` would append an allocation whose id an older allocation
shadows. `FreshV2` holds at entry (`freshV2_entry`), and every inversion
lemma here preserves it.
-/

/-! ## Part I: Congruence -/

theorem iteF {α : Type} (c : Bool) {a b : α} (h : c = false) :
    (if c = true then a else b) = b := by
  rw [h]; rfl

theorem iteT {α : Type} (c : Bool) {a b : α} (h : c = true) :
    (if c = true then a else b) = a := by
  rw [h]; rfl

/-- `m'` agrees with `m` on the allocation `aid`. -/
abbrev SameAt (m m' : MemoryState) (aid : AllocId) : Prop :=
  findAllocation aid m'.allocations = findAllocation aid m.allocations

/-- `m'` agrees with `m` on the provenance of `p`, if any. -/
abbrev SameAtPtr (m m' : MemoryState) (p : PtrVal) : Prop :=
  ∀ aid, p.allocId = some aid → SameAt m m' aid

theorem readBytes_congr {m m' : MemoryState} {place : MemPlace}
    {size al : Nat} (h : SameAt m m' place.allocId) :
    readBytes m' place size al = readBytes m place size al := by
  unfold readBytes
  rw [h]

theorem loadIndirectV2_congr {m m' : MemoryState} {ty : MirTy}
    {place : MemPlace} (h : SameAt m m' place.allocId) :
    loadIndirectV2 m' ty place = loadIndirectV2 m ty place := by
  unfold loadIndirectV2
  cases layoutOfTyV2 ty with
  | none => rfl
  | some lay =>
    dsimp only
    rw [readBytes_congr h]

theorem zeroCapPtrValidInMem_congr {m m' : MemoryState}
    {al : Nat} {p : PtrVal} (h : SameAtPtr m m' p) :
    zeroCapPtrValidInMem m' al p = zeroCapPtrValidInMem m al p := by
  unfold zeroCapPtrValidInMem
  cases hp : p.allocId with
  | none => rfl
  | some aid =>
    dsimp only
    rw [h aid hp]

theorem heapBufValidInMem_congr {m m' : MemoryState} {isMut : Bool}
    {elem : MirTy} {p : PtrVal} {cap len : UInt64} (h : SameAtPtr m m' p) :
    heapBufValidInMem m' isMut elem p cap len =
      heapBufValidInMem m isMut elem p cap len := by
  unfold heapBufValidInMem
  cases layoutOfTyV2 elem with
  | none => rfl
  | some lay =>
    dsimp only
    rw [zeroCapPtrValidInMem_congr h]
    cases hp : p.allocId with
    | none => rfl
    | some aid =>
      dsimp only
      rw [h aid hp]

theorem ownedHeapBufValidInMem_congr {m m' : MemoryState} {isMut : Bool}
    {elem : MirTy} {p : PtrVal} {cap len : UInt64} (h : SameAtPtr m m' p) :
    ownedHeapBufValidInMem m' isMut elem p cap len =
      ownedHeapBufValidInMem m isMut elem p cap len := by
  unfold ownedHeapBufValidInMem
  rw [heapBufValidInMem_congr h]
  cases layoutOfTyV2 elem with
  | none => rfl
  | some lay =>
    dsimp only
    cases hp : p.allocId with
    | none => rfl
    | some aid =>
      dsimp only
      rw [h aid hp]

/-- A `Vec` of elements without heap handles is valid exactly when its buffer
is, provided `elem` is well-formed (no unbound `.recSelf`); otherwise
`ownedValidInMem` fails with `.unsupported`. -/
theorem ownedValidInMem_vec_noHeap {m : MemoryState} {isMut : Bool}
    {elem : MirTy} {p : PtrVal} {cap len : UInt64}
    (hNH : tyHasHeapHandleV2 elem = false) :
    ownedValidInMem m isMut (.vec elem) (.vec p cap len) =
      if recTyWfV2 none elem then
        if Nat.blt cap.toNat isizeMaxBytes then
          ownedHeapBufValidInMem m isMut elem p cap len
        else .error .undefined
      else .error .unsupported := by
  unfold ownedValidInMem recOwnedValidV2
  change (match recOwnedWalkV2 m isMut
      (recOwnedValidAtV2 m isMut (m.allocations.length + 1))
      none [] (.vec elem) (.vec p cap len) with
    | Except.ok _ => Except.ok ()
    | Except.error k => Except.error k) = _
  unfold recOwnedWalkV2 recResolveV2
  dsimp only
  cases hWf : recTyWfV2 none elem with
  | false => rfl
  | true =>
    cases hCap : Nat.blt cap.toNat isizeMaxBytes with
    | false => rfl
    | true =>
      change (match recEnterBufV2 m isMut
          (recOwnedValidAtV2 m isMut (m.allocations.length + 1))
          [] elem p cap len with
        | Except.ok _ => Except.ok ()
        | Except.error k => Except.error k) =
        ownedHeapBufValidInMem m isMut elem p cap len
      unfold recEnterBufV2
      dsimp only
      cases layoutOfTyV2 elem with
      | none =>
        cases ownedHeapBufValidInMem m isMut elem p cap len with
        | error k => rfl
        | ok u => cases u; rw [hNH]; rfl
      | some lay =>
        dsimp only
        cases !(cap.toNat * lay.size).beq 0 with
        | false =>
          cases ownedHeapBufValidInMem m isMut elem p cap len with
          | error k => rfl
          | ok u => cases u; rw [hNH]; rfl
        | true =>
          cases p.allocId with
          | none =>
            cases ownedHeapBufValidInMem m isMut elem p cap len with
            | error k => rfl
            | ok u => cases u; rw [hNH]; rfl
          | some aid =>
            cases ownedHeapBufValidInMem m isMut elem p cap len with
            | error k => rfl
            | ok u => cases u; rw [hNH]; rfl

theorem vecValidInMem_congr {m m' : MemoryState} {isMut : Bool}
    {v : VecModel} (h : SameAtPtr m m' v.ptr) :
    vecValidInMem m' isMut v = vecValidInMem m isMut v := by
  unfold vecValidInMem
  rw [ownedHeapBufValidInMem_congr h]

theorem or3_false :
    ∀ {a b c : Bool}, (!a || !b || !c) = false →
      a = true ∧ b = true ∧ c = true
  | true, true, true, _ => ⟨rfl, rfl, rfl⟩
  | false, _, _, h => by cases h
  | true, false, _, h => by cases h
  | true, true, false, h => by cases h

private theorem ownedValidInMem_vec_congr_val {m m' : MemoryState}
    {isMut : Bool} {elem : MirTy} (hNH : tyHasHeapHandleV2 elem = false)
    (d : Val) (hB : ∀ bp c l, d = .vec bp c l → SameAtPtr m m' bp) :
    ownedValidInMem m' isMut (.vec elem) d =
      ownedValidInMem m isMut (.vec elem) d := by
  cases d with
  | vec bp c l =>
    rw [ownedValidInMem_vec_noHeap hNH, ownedValidInMem_vec_noHeap hNH]
    cases recTyWfV2 none elem with
    | false => rfl
    | true =>
      cases Nat.blt c.toNat isizeMaxBytes with
      | false => rfl
      | true => rw [ownedHeapBufValidInMem_congr (hB bp c l rfl)]
  | _ => rfl

private theorem refValidInMem_vec_unfold (m : MemoryState) (r : Mutability)
    (elem : MirTy) (p : PtrVal) (aid : AllocId) (hp : p.allocId = some aid) :
    refValidInMem m r (.vec elem) (.ptr p) =
      if !isSupportedV2PointeeTy (.vec elem) && !isOwnedDataTyV2 (.vec elem)
      then .error .unsupported
      else
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat 24 ||
              !isAligned a p.offsetBytes.toNat 3 then
            .error .undefined
          else if Mutability.beq r .mut &&
              !Mutability.beq a.mutability .mut then
            .error .undefined
          else
            match decodeValV2 profileV2TargetEndian (.vec elem)
                ((a.bytes.drop p.offsetBytes.toNat).take 24) with
            | .ok (some d) =>
              ownedValidInMem m (Mutability.beq r .mut) (.vec elem) d
            | .ok none => .error .undefined
            | .error k => .error k := by
  unfold refValidInMem
  dsimp only
  rw [show layoutOfTyV2 (.vec elem) = some ⟨24, 3⟩ from rfl, hp]
  cases r <;> rfl

private theorem refValidInMem_vec_decode {m m' : MemoryState} {isMut : Bool}
    {elem : MirTy} (hNH : tyHasHeapHandleV2 elem = false)
    (bs : List AllocByte)
    (hB : ∀ bp c l, decodeValV2 profileV2TargetEndian (.vec elem) bs =
      .ok (some (.vec bp c l)) → SameAtPtr m m' bp) :
    (match decodeValV2 profileV2TargetEndian (.vec elem) bs with
     | .ok (some d) => ownedValidInMem m' isMut (.vec elem) d
     | .ok none => .error .undefined
     | .error k => .error k) =
    (match decodeValV2 profileV2TargetEndian (.vec elem) bs with
     | .ok (some d) => ownedValidInMem m isMut (.vec elem) d
     | .ok none => .error .undefined
     | .error k => .error k) := by
  cases hD : decodeValV2 profileV2TargetEndian (.vec elem) bs with
  | error k => rfl
  | ok od =>
    cases od with
    | none => rfl
    | some d =>
      exact ownedValidInMem_vec_congr_val hNH d
        (fun bp c l hd => hB bp c l (by rw [hd] at hD; exact hD))

private theorem ite_congr_else {α : Type} (c : Bool) (t e1 e2 : α)
    (h : c = false → e1 = e2) :
    (if c = true then t else e1) = (if c = true then t else e2) := by
  cases hc : c with
  | true => rfl
  | false => exact h hc

/-- `refValidInMem` at a `Vec` pointee without heap handles reads only the
handle's allocation and the buffer that the handle names. -/
theorem refValidInMem_vec_congr {m m' : MemoryState} {r : Mutability}
    {elem : MirTy} {p : PtrVal} {aid : AllocId}
    (hNH : tyHasHeapHandleV2 elem = false) (hp : p.allocId = some aid)
    (hA : SameAt m m' aid)
    (hB : ∀ bp c l, loadIndirectV2 m (.vec elem) ⟨aid, p.offsetBytes.toNat⟩ =
      .ok (some (.vec bp c l)) → SameAtPtr m m' bp) :
    refValidInMem m' r (.vec elem) (.ptr p) =
      refValidInMem m r (.vec elem) (.ptr p) := by
  rw [refValidInMem_vec_unfold m' r elem p aid hp,
    refValidInMem_vec_unfold m r elem p aid hp]
  refine ite_congr_else _ _ _ _ (fun _ => ?_)
  rw [hA]
  cases hF : findAllocation aid m.allocations with
  | none => rfl
  | some a =>
    refine ite_congr_else _ _ _ _ (fun hC => ?_)
    refine ite_congr_else _ _ _ _ (fun _ => ?_)
    let ⟨hLive, hInB, hAl⟩ := or3_false hC
    have hLoad : loadIndirectV2 m (.vec elem) ⟨aid, p.offsetBytes.toNat⟩ =
        decodeValV2 profileV2TargetEndian (.vec elem)
          ((a.bytes.drop p.offsetBytes.toNat).take 24) := by
      unfold loadIndirectV2
      rw [show layoutOfTyV2 (.vec elem) = some ⟨24, 3⟩ from rfl]
      dsimp only
      rw [readBytes_ok_of_alloc hF hLive hInB hAl]
    exact refValidInMem_vec_decode hNH _ (fun bp c l hD =>
      hB bp c l (hLoad.trans hD))

/-- `readVecFromRef` succeeds on every memory that agrees with `m` on the
handle's allocation and on the buffer that the handle names. -/
theorem readVecFromRef_frame {m m' : MemoryState} {r : Bool} {elem : MirTy}
    {p : PtrVal} {vm : VecModel} (hNH : tyHasHeapHandleV2 elem = false)
    (h : readVecFromRef m r elem p = .ok vm) (hA : SameAtPtr m m' p)
    (hB : SameAtPtr m m' vm.ptr) :
    readVecFromRef m' r elem p = .ok vm := by
  rw [← h]
  unfold readVecFromRef at h
  unfold readVecFromRef
  cases hO : isOwnedDataTyV2 elem with
  | false => rfl
  | true =>
    rw [hO] at h
    dsimp only at h
    dsimp only
    cases hp : p.allocId with
    | none =>
      rw [hp] at h
      cases hR : refValidInMem m (if r then .mut else .shared) (.vec elem)
          (.ptr p) with
      | error k => rw [hR] at h; cases h
      | ok u => rw [hR] at h; cases h
    | some aid =>
      rw [hp] at h
      have hLoadEq := loadIndirectV2_congr (ty := .vec elem)
        (place := ⟨aid, p.offsetBytes.toNat⟩) (hA aid hp)
      rw [refValidInMem_vec_congr hNH hp (hA aid hp) ?_]
      · dsimp only
        rw [hLoadEq]
        cases hR : refValidInMem m (if r then .mut else .shared) (.vec elem)
            (.ptr p) with
        | error k => rfl
        | ok u =>
          rw [hR] at h
          dsimp only at h
          dsimp only
          cases hLd : loadIndirectV2 m (.vec elem) ⟨aid, p.offsetBytes.toNat⟩
              with
          | error k => rfl
          | ok od =>
            rw [hLd] at h
            cases od with
            | none => rfl
            | some d =>
              cases d with
              | vec bp c l =>
                dsimp only at h
                dsimp only
                cases hV : vecValidInMem m r ⟨elem, bp, c, l⟩ with
                | error k => rw [hV] at h; cases h
                | ok u2 =>
                  rw [hV] at h
                  injection h with h
                  subst h
                  rw [vecValidInMem_congr hB, hV]
              | _ => rfl
      · intro bp c l hLd
        cases hR : refValidInMem m (if r then .mut else .shared) (.vec elem)
            (.ptr p) with
        | error k => rw [hR] at h; cases h
        | ok u =>
          rw [hR] at h
          dsimp only at h
          rw [hLd] at h
          dsimp only at h
          cases hV : vecValidInMem m r ⟨elem, bp, c, l⟩ with
          | error k => rw [hV] at h; cases h
          | ok u2 =>
            rw [hV] at h
            injection h with h
            rw [← h] at hB
            exact hB

/-! ## Part II: Simple `Vec` Call Inversions -/

/-- `Vec::len` returns the length of a valid `Vec` and leaves memory
unchanged. -/
theorem vecLen_inv {m m' : MemoryState} {r : Mutability} {elem dstTy : MirTy}
    {selfPtr : PtrVal} {v : Val}
    (h : execCoreCallOpWithMemOutcome m .vecLen
      [(.ref r (.vec elem), .ptr selfPtr)] dstTy = .ok v m') :
    m' = m ∧ ∃ vm, readVecFromRef m false elem selfPtr = .ok vm ∧
      v = usizeScalarVal vm.len.toNat := by
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible at h
  dsimp only at h
  cases hc : (!MirTy.beq dstTy (.int .isize false)) with
  | true => rw [iteT _ hc] at h; cases h
  | false =>
    rw [iteF _ hc] at h
    unfold CoreCallOutcome.ofExcept evalVecLen at h
    cases hR : readVecFromRef m false elem selfPtr with
    | error k => rw [hR] at h; cases h
    | ok vm =>
      rw [hR] at h
      injection h with hv hm
      exact ⟨hm.symm, vm, rfl, hv.symm⟩

/-- `Vec::index` returns a valid reference into the buffer of a valid `Vec`
and leaves memory unchanged. -/
theorem vecIndex_inv {m m' : MemoryState} {r : Mutability} {elem dstTy : MirTy}
    {selfPtr : PtrVal} {idxSv : ScalarVal} {v : Val}
    (h : execCoreCallOpWithMemOutcome m .vecIndex
      [(.ref r (.vec elem), .ptr selfPtr), (.int .isize false, .scalar idxSv)]
      dstTy = .ok v m') :
    m' = m ∧ ∃ q vm lay, v = .ptr q ∧
      readVecFromRef m false elem selfPtr = .ok vm ∧
      layoutOfTyV2 elem = some lay ∧
      (UInt64.ofNat idxSv.bits.toNat).toNat < vm.len.toNat ∧
      ptrAdvanceElem m lay.size vm.ptr
        (UInt64.ofNat idxSv.bits.toNat).toNat = .ok q ∧
      refValidInMem m .shared elem (.ptr q) = .ok () := by
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome at h
  dsimp only at h
  cases hc : (!MirTy.beq dstTy (.ref .shared elem)) with
  | true => rw [iteT _ hc] at h; cases h
  | false =>
    rw [iteF _ hc] at h
    unfold evalVecIndexOutcome at h
    dsimp only at h
    cases hR : readVecFromRef m (Mutability.beq .shared .mut) elem selfPtr
        with
    | error k => rw [hR] at h; cases h
    | ok vm =>
      rw [hR] at h
      cases hL : layoutOfTyV2 elem with
      | none => rw [hL] at h; cases h
      | some lay =>
        rw [hL] at h
        dsimp only at h
        cases hB : (!Nat.blt (UInt64.ofNat idxSv.bits.toNat).toNat
            vm.len.toNat) with
        | true => rw [iteT _ hB] at h; cases h
        | false =>
          rw [iteF _ hB] at h
          cases hP : ptrAdvanceElem m lay.size vm.ptr
              (UInt64.ofNat idxSv.bits.toNat).toNat with
          | error k => rw [hP] at h; cases h
          | ok q =>
            rw [hP] at h
            dsimp only at h
            cases hV : refValidInMem m .shared elem (.ptr q) with
            | error k => rw [hV] at h; cases h
            | ok u =>
              rw [hV] at h
              injection h with hv hm
              exact ⟨hm.symm, q, vm, lay, hv.symm, hR, rfl,
                Nat.le_of_ble_eq_true
                  (Anneal.InitLemmas.bool_not_false_eq_true hB), hP,
                by cases u; exact hV⟩

/-! ## Part III: Memory Operations -/

/-- Every allocation that `m` finds has an id below `m.nextAllocId`, so the
next allocation is fresh. -/
@[expose] def FreshV2 (m : MemoryState) : Prop :=
  ∀ id a, findAllocation id m.allocations = some a → id < m.nextAllocId

theorem nat_max_eq_right {a b : Nat} (h : a ≤ b) : Nat.max a b = b := by
  unfold Nat.max
  exact Anneal.InitLemmas.ite_true_of h

theorem nat_max_eq_left {a b : Nat} (h : b < a) : Nat.max a b = a := by
  unfold Nat.max
  exact Anneal.InitLemmas.ite_false_of (Nat.not_le_of_gt h)

theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  cases Nat.lt_or_ge b a with
  | inl h => rw [nat_max_eq_left h]; exact Nat.le_refl a
  | inr h => rw [nat_max_eq_right h]; exact h

theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  cases Nat.lt_or_ge b a with
  | inl h => rw [nat_max_eq_left h]; exact Nat.le_of_lt h
  | inr h => rw [nat_max_eq_right h]; exact Nat.le_refl b

theorem maxAllocId_ge (a : Allocation) :
    ∀ allocs : List Allocation,
      a ∈ allocs → a.allocId ≤ maxAllocId allocs
  | [], h => by cases h
  | x :: xs, h => by
    cases h with
    | head _ => exact nat_le_max_left _ _
    | tail _ hIn =>
      exact Nat.le_trans (maxAllocId_ge a xs hIn) (nat_le_max_right _ _)

/-- The entry memory is fresh. -/
theorem freshV2_entry (cm : CallerMemory) :
    FreshV2 (entryMemoryWithCaller cm) := by
  intro id a h
  have hId := findAllocation_allocId h
  have hMem := findAllocation_mem h
  rw [← hId]
  change a.allocId < Nat.max entryMemory.nextAllocId
    (maxAllocAndProvId cm.allocations + 1)
  have h1 : a.allocId < maxAllocAndProvId cm.allocations + 1 :=
    Nat.lt_succ_of_le
      (Nat.le_trans (maxAllocId_ge a _ hMem) (nat_le_max_left _ _))
  exact Nat.lt_of_lt_of_le h1 (nat_le_max_right _ _)

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hE : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hE) h

/-- Replacing an allocation that `L` finds keeps every lookup of `L` and
finds nothing new. -/
theorem find_replace_cases {x : Allocation} {L : List Allocation} {id : AllocId}
    {b : Allocation} (h : findAllocation id (replaceAllocation x L) = some b) :
    (id = x.allocId ∧ b = x ∧ ∃ a, findAllocation id L = some a) ∨
      (id ≠ x.allocId ∧ findAllocation id L = some b) := by
  cases Nat.decEq id x.allocId with
  | isTrue hE =>
    subst hE
    cases hF : findAllocation x.allocId L with
    | none =>
      have hNone : ∀ L' : List Allocation, findAllocation x.allocId L' = none →
          findAllocation x.allocId (replaceAllocation x L') = none := by
        intro L' hL'
        induction L' with
        | nil => rfl
        | cons y ys ih =>
          cases hY : Nat.beq y.allocId x.allocId with
          | true => rw [findAllocation_cons_eq hY] at hL'; cases hL'
          | false =>
            rw [findAllocation_cons_ne hY] at hL'
            rw [replaceAllocation_cons_ne hY, findAllocation_cons_ne hY]
            exact ih hL'
      rw [hNone L hF] at h
      cases h
    | some a =>
      rw [findAllocation_replace_eq hF] at h
      injection h with h
      exact .inl ⟨rfl, h.symm, a, rfl⟩
  | isFalse hNe =>
    rw [findAllocation_replace_ne (nat_beq_false_of_ne (fun h' => hNe h'.symm))]
      at h
    exact .inr ⟨hNe, h⟩

/-- A successful `writeBytes` keeps the allocation ids, changes only its
target, and preserves freshness. -/
theorem writeBytes_inv {m m' : MemoryState} {place : MemPlace} {al : Nat}
    {bs : List AllocByte} (h : writeBytes m place al bs = .ok m') :
    m'.nextAllocId = m.nextAllocId ∧
      FramedV2 (fun id => id = place.allocId) m m' ∧
      (FreshV2 m → FreshV2 m') ∧
      (∀ id, (∃ a, findAllocation id m'.allocations = some a) →
        ∃ a, findAllocation id m.allocations = some a) ∧
      (Nat.beq bs.length 0 = false →
        ∃ a, findAllocation place.allocId m.allocations = some a ∧
          a.live = true ∧ a.mutability = .mut ∧
          isInBounds a place.offset bs.length = true ∧
          isAligned a place.offset al = true ∧
          findAllocation place.allocId m'.allocations =
            some ⟨a.allocId, a.alignLog2, .mut,
              a.bytes.take place.offset ++ bs ++
                a.bytes.drop (place.offset + bs.length), a.live⟩) := by
  unfold writeBytes at h
  cases hF : findAllocation place.allocId m.allocations with
  | none => rw [hF] at h; cases h
  | some a =>
    rw [hF] at h
    dsimp only at h
    cases hZ : Nat.beq bs.length 0 with
    | true =>
      rw [iteT _ hZ] at h
      cases hA : (!isAligned a place.offset al) with
      | true => rw [iteT _ hA] at h; cases h
      | false =>
        rw [iteF _ hA] at h
        injection h with h
        subst h
        exact ⟨rfl, FramedV2.refl _ _, fun hf => hf, fun _ hx => hx,
          fun hc => by cases hc⟩
    | false =>
      rw [iteF _ hZ] at h
      cases hC : (!a.live || !isInBounds a place.offset bs.length ||
          !isAligned a place.offset al) with
      | true => rw [iteT _ hC] at h; cases h
      | false =>
        rw [iteF _ hC] at h
        let ⟨hLive, hInB, hAl⟩ := or3_false hC
        cases hM : a.mutability with
        | shared => rw [hM] at h; cases h
        | _ =>
          rw [hM] at h
          injection h with h
          subst h
          have hId : a.allocId = place.allocId := findAllocation_allocId hF
          let a' : Allocation := ⟨a.allocId, a.alignLog2, .mut,
            a.bytes.take place.offset ++ bs ++
              a.bytes.drop (place.offset + bs.length), a.live⟩
          have hId' : a'.allocId = place.allocId := hId
          refine ⟨rfl, ?_, ?_, ?_, fun _ => ⟨a, rfl, hLive, hM, hInB, hAl, ?_⟩⟩
          · have hFr := FramedV2.replace m a'
            rw [hId'] at hFr
            exact hFr
          · intro hf id b hb
            cases find_replace_cases hb with
            | inl hl =>
              let ⟨a2, ha2⟩ := hl.2.2
              exact hf id a2 ha2
            | inr hr => exact hf id b hr.2
          · intro id hx
            let ⟨b, hb⟩ := hx
            cases find_replace_cases hb with
            | inl hl => exact hl.2.2
            | inr hr => exact ⟨b, hr.2⟩
          · change findAllocation place.allocId
              (replaceAllocation a' m.allocations) = some a'
            rw [← hId']
            exact findAllocation_replace_eq (a := a) (by rw [hId']; exact hF)

/-- A successful `deallocateStack` keeps the allocation ids, changes only its
target, and preserves freshness. -/
theorem deallocateStack_inv {m m' : MemoryState} {place : MemPlace}
    (h : deallocateStack m place = .ok m') :
    m'.nextAllocId = m.nextAllocId ∧
      FramedV2 (fun id => id = place.allocId) m m' ∧
      (FreshV2 m → FreshV2 m') := by
  unfold deallocateStack at h
  cases hO : (!Nat.beq place.offset 0) with
  | true => rw [iteT _ hO] at h; cases h
  | false =>
    rw [iteF _ hO] at h
    cases hF : findAllocation place.allocId m.allocations with
    | none => rw [hF] at h; cases h
    | some a =>
      rw [hF] at h
      dsimp only at h
      cases hL : (!a.live) with
      | true => rw [iteT _ hL] at h; cases h
      | false =>
        rw [iteF _ hL] at h
        cases hM : a.mutability with
        | shared => rw [hM] at h; cases h
        | _ =>
          rw [hM] at h
          injection h with h
          subst h
          have hId : a.allocId = place.allocId := findAllocation_allocId hF
          let a' : Allocation := ⟨a.allocId, a.alignLog2, .mut, a.bytes, false⟩
          have hId' : a'.allocId = place.allocId := hId
          refine ⟨rfl, ?_, ?_⟩
          · have hFr := FramedV2.replace m a'
            rw [hId'] at hFr
            exact hFr
          · intro hf id b hb
            cases find_replace_cases hb with
            | inl hl =>
              let ⟨a2, ha2⟩ := hl.2.2
              exact hf id a2 ha2
            | inr hr => exact hf id b hr.2

theorem find_append_some {id : AllocId} {R : List Allocation}
    {a : Allocation} :
    ∀ {L : List Allocation}, findAllocation id L = some a →
      findAllocation id (L ++ R) = some a
  | [], h => by cases h
  | y :: ys, h => by
    rw [List.cons_append]
    cases hY : Nat.beq y.allocId id with
    | true =>
      rw [findAllocation_cons_eq hY] at h
      rw [findAllocation_cons_eq hY]
      exact h
    | false =>
      rw [findAllocation_cons_ne hY] at h
      rw [findAllocation_cons_ne hY]
      exact find_append_some h

theorem find_append_cases {id : AllocId} {R : List Allocation}
    {a : Allocation} :
    ∀ {L : List Allocation}, findAllocation id (L ++ R) = some a →
      findAllocation id L = some a ∨
        (findAllocation id L = none ∧ findAllocation id R = some a)
  | [], h => .inr ⟨rfl, h⟩
  | y :: ys, h => by
    rw [List.cons_append] at h
    cases hY : Nat.beq y.allocId id with
    | true =>
      rw [findAllocation_cons_eq hY] at h
      rw [findAllocation_cons_eq hY]
      exact .inl h
    | false =>
      rw [findAllocation_cons_ne hY] at h
      rw [findAllocation_cons_ne hY]
      exact find_append_cases h

/-- The memory after `allocHeapBuffer`. -/
abbrev allocMem (m : MemoryState) (size al : Nat) : MemoryState :=
  ⟨m.nextAllocId + 1, m.allocations ++
    [⟨m.nextAllocId, al, .mut, List.replicate size .uninit, true⟩]⟩

theorem allocHeapBuffer_eq (m : MemoryState) (size al : Nat) :
    allocHeapBuffer m size al =
      (allocMem m size al, ⟨some m.nextAllocId, 0, .isize⟩) := rfl

theorem allocMem_framed {m : MemoryState} {size al : Nat} :
    FramedV2 (fun _ => False) m (allocMem m size al) :=
  fun _ _ h _ => find_append_some h

theorem allocMem_fresh {m : MemoryState} {size al : Nat} (hF : FreshV2 m) :
    FreshV2 (allocMem m size al) := by
  intro id a h
  cases find_append_cases h with
  | inl hl => exact Nat.lt_trans (hF id a hl) (Nat.lt_succ_self _)
  | inr hr =>
    have hId := findAllocation_allocId hr.2
    have hEq : a.allocId = m.nextAllocId := by
      cases hY : Nat.beq m.nextAllocId id with
      | true =>
        rw [findAllocation_cons_eq hY] at hr
        injection hr.2 with h2
        rw [← h2]
      | false =>
        rw [findAllocation_cons_ne hY] at hr
        cases hr.2
    rw [← hId, hEq]
    exact Nat.lt_succ_self _

/-- The tail of a buffer growth: allocate the new buffer and copy into it. -/
theorem grow_tail {m m1 m3 : MemoryState} {W : AllocId → Prop}
    {size al : Nat} {bs : List AllocByte}
    (hFr : FramedV2 W m m1) (hN : m1.nextAllocId = m.nextAllocId)
    (hF1 : FreshV2 m1)
    (hW : writeBytes (allocMem m1 size al) ⟨m1.nextAllocId, 0⟩ al bs =
        .ok m3 ∨ m3 = allocMem m1 size al) :
    FramedV2 W m m3 ∧ FreshV2 m3 ∧ m3.nextAllocId = m.nextAllocId + 1 := by
  have hF2 : FreshV2 (allocMem m1 size al) := allocMem_fresh hF1
  cases hW with
  | inr hEq =>
    subst hEq
    exact ⟨fun id a h hW' => allocMem_framed id a (hFr id a h hW') (fun h => h),
      hF2, by rw [← hN]⟩
  | inl hWr =>
    let ⟨hN3, hFr3, hFresh3, _, _⟩ := writeBytes_inv hWr
    refine ⟨?_, hFresh3 hF2, by rw [hN3, ← hN]⟩
    intro id a h hW'
    have h1 := hFr id a h hW'
    have hLt := hF1 id a h1
    exact hFr3 id a (allocMem_framed id a h1 (fun h => h))
      (fun hE => Nat.lt_irrefl _ (hE ▸ hLt))

theorem FramedV2.mono {W₁ W₂ : AllocId → Prop} {m m' : MemoryState}
    (h : FramedV2 W₁ m m') (hSub : ∀ id, W₁ id → W₂ id) : FramedV2 W₂ m m' :=
  fun id a hF hW => h id a hF (fun h1 => hW (hSub id h1))

theorem grow_finish {m mR m3 m1 : MemoryState} {v v1 : VecModel}
    {newCap size al : Nat} {bs : List AllocByte}
    (hFr : FramedV2 (fun id => some id = v.ptr.allocId) m mR)
    (hN : mR.nextAllocId = m.nextAllocId) (hF1 : FreshV2 mR)
    (hW : writeBytes (allocMem mR size al) ⟨mR.nextAllocId, 0⟩ al bs =
        .ok m3 ∨ m3 = allocMem mR size al)
    (h : (Except.ok (m3,
        { v with
          ptr := ⟨some mR.nextAllocId, 0, .isize⟩
          cap := UInt64.ofNat newCap }) :
        Except FaultKind (MemoryState × VecModel)) = .ok (m1, v1)) :
    v1.elem = v.elem ∧ v1.len = v.len ∧ m.nextAllocId ≤ m1.nextAllocId ∧
      FreshV2 m1 ∧ FramedV2 (fun id => some id = v.ptr.allocId) m m1 ∧
      (v1.ptr = v.ptr ∨
        ∃ b, v1.ptr.allocId = some b ∧ m.nextAllocId ≤ b ∧
          b < m1.nextAllocId) := by
  injection h with h
  injection h with hm hv
  subst hm hv
  let ⟨hFr3, hF3, hN3⟩ := grow_tail hFr hN hF1 hW
  exact ⟨rfl, rfl, by rw [hN3]; exact Nat.le_succ _, hF3, hFr3,
    .inr ⟨mR.nextAllocId, rfl, by rw [hN]; exact Nat.le_refl _,
      by rw [hN3, hN]; exact Nat.lt_succ_self _⟩⟩

/-- A successful `ensureVecCapacityOutcome` keeps the element type and length,
changes only the old buffer among the allocations of `m`, and either keeps the
buffer or moves it to a fresh allocation whose id lies in
`[m.nextAllocId, m1.nextAllocId)`. -/
theorem ensureVecCapacity_inv {m m1 : MemoryState} {lay : LayoutData}
    {v v1 : VecModel} {minCap : Nat} (hFresh : FreshV2 m)
    (h : ensureVecCapacityOutcome m lay v minCap = some (.ok (m1, v1))) :
    v1.elem = v.elem ∧ v1.len = v.len ∧ m.nextAllocId ≤ m1.nextAllocId ∧
      FreshV2 m1 ∧ FramedV2 (fun id => some id = v.ptr.allocId) m m1 ∧
      (v1.ptr = v.ptr ∨
        ∃ b, v1.ptr.allocId = some b ∧ m.nextAllocId ≤ b ∧
          b < m1.nextAllocId) := by
  unfold ensureVecCapacityOutcome at h
  cases hA : (!Nat.ble v.len.toNat minCap) with
  | true => rw [iteT _ hA] at h; cases h
  | false =>
    rw [iteF _ hA] at h
    cases hZ : Nat.beq lay.size 0 with
    | true =>
      rw [iteT _ hZ] at h
      cases hM : (!Nat.blt minCap (Nat.pow 2 64)) with
      | true => rw [iteT _ hM] at h; cases h
      | false =>
        rw [iteF _ hM] at h
        injection h with h
        injection h with h
        injection h with hm hv
        subst hm hv
        exact ⟨rfl, rfl, Nat.le_refl _, hFresh, FramedV2.refl _ _, .inl rfl⟩
    | false =>
      rw [iteF _ hZ] at h
      cases hB : Nat.ble minCap v.cap.toNat with
      | true =>
        rw [iteT _ hB] at h
        injection h with h
        injection h with h
        injection h with hm hv
        subst hm hv
        exact ⟨rfl, rfl, Nat.le_refl _, hFresh, FramedV2.refl _ _, .inl rfl⟩
      | false =>
        rw [iteF _ hB] at h
        cases hG : vecGrowCap lay.size v.cap.toNat minCap with
        | none => rw [hG] at h; cases h
        | some newCap =>
          rw [hG] at h
          injection h with h
          dsimp only [retireHeapBuffer] at h
          cases hC0 : Nat.beq (v.len.toNat * lay.size) 0 with
          | true =>
            rw [iteT _ hC0] at h
            dsimp only at h
            cases hc : Nat.beq v.cap.toNat 0 with
            | true =>
              rw [iteT _ hc] at h
              dsimp only at h
              rw [allocHeapBuffer_eq] at h
              dsimp only at h
              rw [iteT _ hC0] at h
              dsimp only at h
              exact grow_finish (bs := []) (FramedV2.refl _ _) rfl hFresh
                (.inr rfl) h
            | false =>
              rw [iteF _ hc] at h
              cases hp : v.ptr.allocId with
              | none =>
                rw [hp] at h
                dsimp only at h
                rw [allocHeapBuffer_eq] at h
                dsimp only at h
                rw [iteT _ hC0] at h
                dsimp only at h
                rw [← hp]
                exact grow_finish (bs := []) (FramedV2.refl _ _) rfl hFresh
                  (.inr rfl) h
              | some aid =>
                rw [hp] at h
                dsimp only at h
                cases hD : deallocateStack m ⟨aid, v.ptr.offsetBytes.toNat⟩ with
                | error k => rw [hD] at h; cases h
                | ok mR =>
                  rw [hD] at h
                  dsimp only at h
                  rw [allocHeapBuffer_eq] at h
                  dsimp only at h
                  rw [iteT _ hC0] at h
                  dsimp only at h
                  let ⟨hN, hFr, hFrs⟩ := deallocateStack_inv hD
                  rw [← hp]
                  exact grow_finish (bs := [])
                    (FramedV2.mono hFr (fun id hE => by rw [hE, hp]))
                    hN (hFrs hFresh) (.inr rfl) h
          | false =>
            rw [iteF _ hC0] at h
            cases hp : v.ptr.allocId with
            | none => rw [hp] at h; cases h
            | some aid =>
              rw [hp] at h
              dsimp only at h
              cases hR : readBytes m ⟨aid, v.ptr.offsetBytes.toNat⟩
                  (v.len.toNat * lay.size) lay.alignLog2 with
              | error k => rw [hR] at h; cases h
              | ok oldBytes =>
                rw [hR] at h
                dsimp only at h
                cases hc : Nat.beq v.cap.toNat 0 with
                | true =>
                  rw [iteT _ hc] at h
                  dsimp only at h
                  rw [allocHeapBuffer_eq] at h
                  dsimp only at h
                  rw [iteF _ hC0] at h
                  cases hWr : writeBytes (allocMem m (newCap * lay.size)
                      lay.alignLog2) ⟨m.nextAllocId, 0⟩ lay.alignLog2
                      oldBytes with
                  | error k => rw [hWr] at h; cases h
                  | ok m3 =>
                    rw [hWr] at h
                    rw [← hp]
                    exact grow_finish (FramedV2.refl _ _) rfl hFresh
                      (.inl hWr) h
                | false =>
                  rw [iteF _ hc] at h
                  cases hD : deallocateStack m ⟨aid, v.ptr.offsetBytes.toNat⟩
                      with
                  | error k => rw [hD] at h; cases h
                  | ok mR =>
                    rw [hD] at h
                    dsimp only at h
                    rw [allocHeapBuffer_eq] at h
                    dsimp only at h
                    rw [iteF _ hC0] at h
                    let ⟨hN, hFr, hFrs⟩ := deallocateStack_inv hD
                    cases hWr : writeBytes (allocMem mR (newCap * lay.size)
                        lay.alignLog2) ⟨mR.nextAllocId, 0⟩ lay.alignLog2
                        oldBytes with
                    | error k => rw [hWr] at h; cases h
                    | ok m3 =>
                      rw [hWr] at h
                      rw [← hp]
                      exact grow_finish
                        (FramedV2.mono hFr (fun id hE => by rw [hE, hp]))
                        hN (hFrs hFresh) (.inl hWr) h

/-! ## Part IV: The `Vec` Handle Codec -/

theorem encodeValV2_vec (elem : MirTy) (p : PtrVal) (c l : UInt64) :
    encodeValV2 profileV2TargetEndian (.vec elem) (.vec p c l) =
      if !IntWidth.beq p.width .isize then .error .unsupported
      else if !Nat.blt c.toNat isizeMaxBytes then .error .unsupported
      else .ok (encodeVecHandleV2 .little p c l) := rfl

theorem decodeValV2_vec (elem : MirTy) (bs : List AllocByte) :
    decodeValV2 profileV2TargetEndian (.vec elem) bs =
      if !Nat.beq bs.length 24 then .error .unsupported
      else .ok (decodeVecHandleV2 .little bs) := rfl

theorem provMatch_map (a : AllocId) :
    ∀ bs : List UInt8,
      provMatch (some a) (bs.map (fun b => AllocByte.init b (some a))) =
        some (some a)
  | [] => rfl
  | b :: rest => by
    change provMatch (if Nat.beq a a then some a else none)
      (rest.map (fun b => AllocByte.init b (some a))) = some (some a)
    rw [Nat.beq_refl]
    exact provMatch_map a rest

theorem provMatch_map_none :
    ∀ bs : List UInt8,
      provMatch none (bs.map (fun b => AllocByte.init b none)) = some none
  | [] => rfl
  | _ :: rest => provMatch_map_none rest

theorem readPtrProv_map (prov : Option AllocId) (x : Nat) :
    readPtrProv? ((encodeUInt .little 8 x).map
      (fun b => AllocByte.init b prov)) = some prov := by
  cases prov with
  | none =>
    exact provMatch_map_none (leBytesOfNat 7 (Nat.div x 256))
  | some a =>
    exact provMatch_map a (leBytesOfNat 7 (Nat.div x 256))

theorem initBytes_map (prov : Option AllocId) :
    ∀ bs : List UInt8,
      initBytes? (bs.map (fun b => AllocByte.init b prov)) = some bs
  | [] => rfl
  | b :: rest => by
    change (match initBytes? (rest.map (fun b => AllocByte.init b prov)) with
      | some bs => some (b :: bs)
      | none => none) = some (b :: rest)
    rw [initBytes_map prov rest]

theorem natOfLe_leBytes :
    ∀ (n v : Nat), v < Nat.pow 256 n → natOfLeBytes (leBytesOfNat n v) = v
  | 0, v, h => by
    have hv : v = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le v)
    rw [hv]; rfl
  | n + 1, v, h => by
    have hDiv : Nat.div v 256 < Nat.pow 256 n :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    change Nat.mod (Nat.mod v 256) (Nat.pow 2 8) +
      256 * natOfLeBytes (leBytesOfNat n (Nat.div v 256)) = v
    rw [natOfLe_leBytes n (Nat.div v 256) hDiv]
    have hm : Nat.mod (Nat.mod v 256) (Nat.pow 2 8) = Nat.mod v 256 :=
      Nat.mod_eq_of_lt (Nat.mod_lt v (by decide))
    rw [hm]
    exact Nat.mod_add_div v 256

theorem decode_le8 (c : UInt64) :
    UInt64.ofNat (decodeUInt .little (encodeUInt .little 8 c.toNat)) = c := by
  change UInt64.ofNat (natOfLeBytes (leBytesOfNat 8 c.toNat)) = c
  rw [natOfLe_leBytes 8 c.toNat c.toBitVec.isLt, uint64_ofNat_toNat]

/-- Decoding an encoded `Vec` handle with `cap < 2^63` gives the handle
back. -/
theorem decode_encode_vecHandle (p : PtrVal) (c l : UInt64)
    (hw : p.width = .isize) (hc : Nat.blt c.toNat isizeMaxBytes = true) :
    decodeVecHandleV2 .little (encodeVecHandleV2 .little p c l) =
      some (.vec p c l) := by
  have hP : vecWordV2 (encodeVecHandleV2 .little p c l) vecPtrOffsetV2 =
      (encodeUInt .little 8 p.offsetBytes.toNat).map
        (fun b => AllocByte.init b p.allocId) := rfl
  have hC : vecWordV2 (encodeVecHandleV2 .little p c l) vecCapOffsetV2 =
      (encodeUInt .little 8 c.toNat).map (fun b => AllocByte.init b none) :=
    rfl
  have hL : vecWordV2 (encodeVecHandleV2 .little p c l) vecLenOffsetV2 =
      (encodeUInt .little 8 l.toNat).map (fun b => AllocByte.init b none) :=
    rfl
  have hDC : decodeUInt .little (encodeUInt .little 8 c.toNat) = c.toNat :=
    natOfLe_leBytes 8 c.toNat c.toBitVec.isLt
  unfold decodeVecHandleV2
  dsimp only
  rw [hP, hC, hL, initBytes_map, initBytes_map, initBytes_map,
    readPtrProv_map]
  dsimp only
  rw [hDC, iteF (!Nat.blt c.toNat isizeMaxBytes) (by rw [hc]; rfl)]
  rw [uint64_ofNat_toNat, decode_le8, decode_le8]
  cases p with
  | mk a o w =>
    dsimp only at hw
    subst hw
    rfl

/-- Decoding the encoding of a `Vec` value gives the value back. -/
theorem decode_encode_vec {elem : MirTy} {p : PtrVal} {c l : UInt64}
    {E : List AllocByte}
    (hE : encodeValV2 profileV2TargetEndian (.vec elem) (.vec p c l) = .ok E) :
    decodeValV2 profileV2TargetEndian (.vec elem) E =
      .ok (some (.vec p c l)) ∧ E.length = 24 := by
  rw [encodeValV2_vec] at hE
  cases hw : IntWidth.beq p.width .isize with
  | false => rw [hw] at hE; cases hE
  | true =>
    rw [hw] at hE
    cases hc : Nat.blt c.toNat isizeMaxBytes with
    | false => rw [hc] at hE; cases hE
    | true =>
      rw [hc] at hE
      injection hE with hE
      subst hE
      have hW : p.width = .isize := by
        cases p with
        | mk a o w => cases w <;> first | rfl | cases hw
      refine ⟨?_, rfl⟩
      rw [decodeValV2_vec]
      change Except.ok (decodeVecHandleV2 .little
        (encodeVecHandleV2 .little p c l)) = _
      rw [decode_encode_vecHandle p c l hW hc]

/-! ## Part V: `Vec::push` -/

theorem layout_vec (elem : MirTy) : layoutOfTyV2 (.vec elem) = some ⟨24, 3⟩ :=
  rfl

theorem list_len_take_of_le (L : List AllocByte) :
    ∀ n : Nat, n ≤ L.length → (L.take n).length = n := by
  induction L with
  | nil => intro n hn; cases n with
    | zero => rfl
    | succ k => cases hn
  | cons a as ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ k => exact congrArg Nat.succ (ih k (Nat.le_of_succ_le_succ hn))

theorem list_len_drop (L : List AllocByte) :
    ∀ n : Nat, (L.drop n).length = L.length - n := by
  induction L with
  | nil =>
    intro n
    cases n with
    | zero => rfl
    | succ k => exact (Nat.zero_sub (k + 1)).symm
  | cons a as ih =>
    intro n
    cases n with
    | zero => rfl
    | succ k =>
      change (as.drop k).length = (as.length + 1) - (k + 1)
      rw [ih k, Nat.add_sub_add_right]

theorem list_drop_append_len (A B : List AllocByte) :
    ∀ n : Nat, A.length = n → (A ++ B).drop n = B := by
  induction A with
  | nil => intro n hn; subst hn; rfl
  | cons a as ih =>
    intro n hn
    cases n with
    | zero => cases hn
    | succ k =>
      injection hn with hk
      exact ih k hk

theorem list_take_append_len (A B : List AllocByte) :
    ∀ n : Nat, A.length = n → (A ++ B).take n = A := by
  induction A with
  | nil => intro n hn; subst hn; rfl
  | cons a as ih =>
    intro n hn
    cases n with
    | zero => cases hn
    | succ k =>
      injection hn with hk
      exact congrArg (a :: ·) (ih k hk)

theorem splice_len {L E : List AllocByte} {n : Nat}
    (h : n + E.length ≤ L.length) :
    (L.take n ++ E ++ L.drop (n + E.length)).length = L.length := by
  have hn : n ≤ L.length := Nat.le_trans (Nat.le_add_right n E.length) h
  rw [List.length_append, List.length_append, list_len_take_of_le L n hn,
    list_len_drop, Nat.add_sub_of_le h]

theorem splice_read {L E D : List AllocByte} {n : Nat} (h : n ≤ L.length) :
    ((L.take n ++ E ++ D).drop n).take E.length = E := by
  rw [List.append_assoc,
    list_drop_append_len _ _ n (list_len_take_of_le L n h),
    list_take_append_len _ _ E.length rfl]

/-- A load right after a successful store reads back the stored bytes. -/
theorem load_after_store {m m' : MemoryState} {ty : MirTy} {place : MemPlace}
    {val : Val} {lay : LayoutData} {E : List AllocByte}
    (hLay : layoutOfTyV2 ty = some lay)
    (hE : encodeValV2 profileV2TargetEndian ty val = .ok E)
    (hLen : E.length = lay.size) (hPos : Nat.beq E.length 0 = false)
    (h : storeIndirectV2 m ty place val = .ok m') :
    writeBytes m place lay.alignLog2 E = .ok m' ∧
      loadIndirectV2 m' ty place = decodeValV2 profileV2TargetEndian ty E := by
  unfold storeIndirectV2 at h
  rw [hLay] at h
  dsimp only at h
  rw [hE] at h
  dsimp only at h
  refine ⟨h, ?_⟩
  let ⟨_, _, _, _, hW⟩ := writeBytes_inv h
  let ⟨a, _, hLive, _, hInB, hAl, hF'⟩ := hW hPos
  have hLe : place.offset + E.length ≤ a.bytes.length :=
    Nat.le_of_ble_eq_true hInB
  have hOff : place.offset ≤ a.bytes.length :=
    Nat.le_trans (Nat.le_add_right _ _) hLe
  unfold loadIndirectV2
  rw [hLay]
  dsimp only
  rw [readBytes_ok_of_alloc hF' hLive
    (by
      unfold isInBounds
      change Nat.ble (place.offset + lay.size)
        (a.bytes.take place.offset ++ E ++
          a.bytes.drop (place.offset + E.length)).length = true
      rw [splice_len hLe, ← hLen]
      exact hInB)
    hAl]
  dsimp only
  rw [← hLen, splice_read hOff]

/-- A successful `readVecFromRef` names the handle's allocation and returns a
model of element type `elem`. -/
theorem readVecFromRef_inv {m : MemoryState} {r : Bool} {elem : MirTy}
    {p : PtrVal} {vm : VecModel} (h : readVecFromRef m r elem p = .ok vm) :
    (∃ aid, p.allocId = some aid) ∧ vm.elem = elem := by
  unfold readVecFromRef at h
  cases hO : isOwnedDataTyV2 elem with
  | false => rw [hO] at h; cases h
  | true =>
    rw [hO] at h
    dsimp only at h
    cases hR : refValidInMem m (if r then .mut else .shared) (.vec elem)
        (.ptr p) with
    | error k => rw [hR] at h; cases h
    | ok u =>
      rw [hR] at h
      dsimp only at h
      cases hp : p.allocId with
      | none => rw [hp] at h; cases h
      | some aid =>
        rw [hp] at h
        dsimp only at h
        cases hLd : loadIndirectV2 m (.vec elem) ⟨aid, p.offsetBytes.toNat⟩
            with
        | error k => rw [hLd] at h; cases h
        | ok od =>
          rw [hLd] at h
          cases od with
          | none => cases h
          | some d =>
            cases d with
            | vec bp c l =>
              dsimp only at h
              cases hV : vecValidInMem m r ⟨elem, bp, c, l⟩ with
              | error k => rw [hV] at h; cases h
              | ok u2 =>
                rw [hV] at h
                injection h with h
                subst h
                exact ⟨⟨aid, rfl⟩, rfl⟩
            | _ => cases h

/-- What a successful `Vec::push` through `&mut Vec<elem>` at `selfPtr`
establishes: the handle at `selfPtr` now names a buffer with one more
element; only the handle's allocation and the old buffer changed among the
allocations of `m`; a new buffer, if any, has an id in
`[m.nextAllocId, m'.nextAllocId)`; and freshness is preserved. -/
@[expose] def PushPostV2 (m : MemoryState) (elem : MirTy) (selfPtr : PtrVal)
    (m' : MemoryState) : Prop :=
  ∃ (vm : VecModel) (aid : AllocId) (ptr' : PtrVal) (cap' : UInt64),
    selfPtr.allocId = some aid ∧
    readVecFromRef m true elem selfPtr = .ok vm ∧
    loadIndirectV2 m' (.vec elem) ⟨aid, selfPtr.offsetBytes.toNat⟩ =
      .ok (some (.vec ptr' cap' (UInt64.ofNat (vm.len.toNat + 1)))) ∧
    FramedV2 (fun id => id = aid ∨ some id = vm.ptr.allocId) m m' ∧
    m.nextAllocId ≤ m'.nextAllocId ∧ FreshV2 m' ∧
    (ptr'.allocId = vm.ptr.allocId ∨
      ∃ b, ptr'.allocId = some b ∧ m.nextAllocId ≤ b ∧
        b < m'.nextAllocId) ∧
    ∃ a, findAllocation aid m'.allocations = some a ∧ a.live = true ∧
      a.mutability = .mut

/-- The last step of `Vec::push`: writing the grown handle back. -/
theorem push_tail {m m1 m2 m' : MemoryState} {elem : MirTy}
    {selfPtr : PtrVal} {vm v1 : VecModel} {aid : AllocId}
    (hR : readVecFromRef m true elem selfPtr = .ok vm)
    (hAid : selfPtr.allocId = some aid) (hElem : vm.elem = elem)
    (hE1 : v1.elem = vm.elem)
    (hP1 : v1.ptr = vm.ptr ∨
      ∃ b, v1.ptr.allocId = some b ∧ m.nextAllocId ≤ b ∧
        b < m1.nextAllocId)
    (hN1 : m.nextAllocId ≤ m1.nextAllocId)
    (hN2 : m2.nextAllocId = m1.nextAllocId) (hF2 : FreshV2 m2)
    (hFr2 : FramedV2 (fun id => some id = vm.ptr.allocId) m m2)
    (h : writeVecToRef m2 selfPtr
      { elem := v1.elem, ptr := v1.ptr, cap := v1.cap,
        len := UInt64.ofNat (vm.len.toNat + 1) } = .ok m') :
    PushPostV2 m elem selfPtr m' := by
  unfold writeVecToRef at h
  rw [hAid] at h
  dsimp only [VecModel.toVal] at h
  rw [hE1, hElem] at h
  cases hEv : encodeValV2 profileV2TargetEndian (.vec elem)
      (.vec v1.ptr v1.cap (UInt64.ofNat (vm.len.toNat + 1))) with
  | error k =>
    unfold storeIndirectV2 at h
    rw [layout_vec] at h
    dsimp only at h
    rw [hEv] at h
    cases h
  | ok E =>
    let ⟨hDec, hEl⟩ := decode_encode_vec hEv
    let ⟨hWr, hLoad⟩ := load_after_store (layout_vec elem) hEv hEl
      (by rw [hEl]; rfl) h
    let ⟨hN3, hFr3, hF3, _, hW3⟩ := writeBytes_inv hWr
    let ⟨a, _, hLive, _, _, _, hFa⟩ := hW3 (by rw [hEl]; rfl)
    refine ⟨vm, aid, v1.ptr, v1.cap, hAid, hR, hLoad.trans hDec, ?_, ?_,
      hF3 hF2, ?_, _, hFa, hLive, rfl⟩
    · intro id b hFb hNot
      exact hFr3 id b (hFr2 id b hFb (fun h' => hNot (.inr h')))
        (fun h' => hNot (.inl h'))
    · rw [hN3, hN2]
      exact hN1
    · cases hP1 with
      | inl hSame => exact .inl (by rw [hSame])
      | inr hNew =>
        let ⟨b, hb, hLe, hLt⟩ := hNew
        exact .inr ⟨b, hb, hLe, by rw [hN3, hN2]; exact hLt⟩

/-- Inversion of `unitOutcomeOfExcept`. -/
theorem unitOutcomeOfExcept_ok {r : Except FaultKind MemoryState} {v : Val}
    {m' : MemoryState} (h : unitOutcomeOfExcept r = .ok v m') :
    v = .unit ∧ r = .ok m' := by
  cases r with
  | error k => cases h
  | ok m =>
    injection h with hv hm
    exact ⟨hv.symm, by rw [hm]⟩

/-- Inversion of a successful `evalVecPushOutcome`. -/
theorem evalVecPush_inv {m m' : MemoryState} {elem : MirTy}
    {selfPtr : PtrVal} {val v : Val} (hFresh : FreshV2 m)
    (h : evalVecPushOutcome m elem selfPtr val = .ok v m') :
    PushPostV2 m elem selfPtr m' := by
  unfold evalVecPushOutcome at h
  cases hC : (!checkValV2 val elem) with
  | true => rw [iteT _ hC] at h; cases h
  | false =>
    rw [iteF _ hC] at h
    cases hR : readVecFromRef m true elem selfPtr with
    | error k => rw [hR] at h; cases h
    | ok vm =>
      rw [hR] at h
      cases hL : layoutOfTyV2 elem with
      | none => rw [hL] at h; cases h
      | some lay =>
        rw [hL] at h
        cases hE : encodeValV2 profileV2TargetEndian elem val with
        | error k => rw [hE] at h; cases h
        | ok valBytes =>
          rw [hE] at h
          dsimp only at h
          let ⟨⟨aid, hAid⟩, hElem⟩ := readVecFromRef_inv hR
          cases hEn : ensureVecCapacityOutcome m lay vm (vm.len.toNat + 1) with
          | none => rw [hEn] at h; cases h
          | some r0 =>
            cases r0 with
            | error k => rw [hEn] at h; cases h
            | ok r1 =>
              cases r1 with
              | mk m1 v1 =>
                rw [hEn] at h
                dsimp only at h
                let ⟨hE1, _, hN1, hF1, hFr1, hP1⟩ :=
                  ensureVecCapacity_inv hFresh hEn
                cases hZ : Nat.beq lay.size 0 with
                | true =>
                  rw [iteT _ hZ] at h
                  dsimp only at h
                  exact push_tail hR hAid hElem hE1 hP1 hN1 rfl hF1 hFr1
                    (unitOutcomeOfExcept_ok h).2
                | false =>
                  rw [iteF _ hZ] at h
                  cases hp1 : v1.ptr.allocId with
                  | none => rw [hp1] at h; cases h
                  | some baid =>
                    rw [hp1] at h
                    dsimp only at h
                    cases hW : writeBytes m1 ⟨baid, v1.ptr.offsetBytes.toNat +
                        v1.len.toNat * lay.size⟩ lay.alignLog2 valBytes with
                    | error k => rw [hW] at h; cases h
                    | ok m2 =>
                      rw [hW] at h
                      dsimp only at h
                      let ⟨hN2, hFr2, hF2, _, _⟩ := writeBytes_inv hW
                      refine push_tail hR hAid hElem hE1 hP1 hN1 hN2 (hF2 hF1)
                        ?_ (unitOutcomeOfExcept_ok h).2
                      intro id a hFa hNot
                      have h1 := hFr1 id a hFa hNot
                      refine hFr2 id a h1 ?_
                      intro hEq
                      cases hP1 with
                      | inl hSame =>
                        apply hNot
                        rw [hEq, ← hp1, hSame]
                      | inr hNew =>
                        let ⟨b, hb, hNb, _⟩ := hNew
                        rw [hp1] at hb
                        injection hb with hb
                        have hLt := hFresh id a hFa
                        rw [hEq, hb] at hLt
                        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hLt hNb)

/-- A successful `Vec::push` call returns `()` and runs
`evalVecPushOutcome`. -/
theorem vecPush_eval {m m' : MemoryState} {elem valTy dstTy : MirTy}
    {selfPtr : PtrVal} {val v : Val}
    (h : execCoreCallOpWithMemOutcome m .vecPush
      [(.ref .mut (.vec elem), .ptr selfPtr), (valTy, val)] dstTy =
      .ok v m') :
    v = .unit ∧ evalVecPushOutcome m elem selfPtr val = .ok .unit m' := by
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome at h
  dsimp only at h
  cases hc : (!MirTy.beq dstTy .unit || !MirTy.beq valTy elem) with
  | true => rw [iteT _ hc] at h; cases h
  | false =>
    rw [iteF _ hc] at h
    have hv : v = .unit := by
      unfold evalVecPushOutcome at h
      cases hC : (!checkValV2 val elem) with
      | true => rw [iteT _ hC] at h; cases h
      | false =>
        rw [iteF _ hC] at h
        cases hR : readVecFromRef m true elem selfPtr with
        | error k => rw [hR] at h; cases h
        | ok vm =>
          rw [hR] at h
          cases hL : layoutOfTyV2 elem with
          | none => rw [hL] at h; cases h
          | some lay =>
            rw [hL] at h
            cases hE : encodeValV2 profileV2TargetEndian elem val with
            | error k => rw [hE] at h; cases h
            | ok valBytes =>
              rw [hE] at h
              dsimp only at h
              cases hEn : ensureVecCapacityOutcome m lay vm
                  (vm.len.toNat + 1) with
              | none => rw [hEn] at h; cases h
              | some r0 =>
                cases r0 with
                | error k => rw [hEn] at h; cases h
                | ok r1 =>
                  cases r1 with
                  | mk m1 v1 =>
                    rw [hEn] at h
                    dsimp only at h
                    cases hZ : Nat.beq lay.size 0 with
                    | true =>
                      rw [iteT _ hZ] at h
                      dsimp only at h
                      exact (unitOutcomeOfExcept_ok h).1
                    | false =>
                      rw [iteF _ hZ] at h
                      cases hp1 : v1.ptr.allocId with
                      | none => rw [hp1] at h; cases h
                      | some baid =>
                        rw [hp1] at h
                        dsimp only at h
                        cases hW : writeBytes m1
                            ⟨baid, v1.ptr.offsetBytes.toNat +
                              v1.len.toNat * lay.size⟩ lay.alignLog2
                            valBytes with
                        | error k => rw [hW] at h; cases h
                        | ok m2 =>
                          rw [hW] at h
                          dsimp only at h
                          exact (unitOutcomeOfExcept_ok h).1
    subst hv
    exact ⟨rfl, h⟩

/-- Inversion of a successful `Vec::push` call. -/
theorem vecPush_inv {m m' : MemoryState} {elem valTy dstTy : MirTy}
    {selfPtr : PtrVal} {val v : Val} (hFresh : FreshV2 m)
    (h : execCoreCallOpWithMemOutcome m .vecPush
      [(.ref .mut (.vec elem), .ptr selfPtr), (valTy, val)] dstTy =
      .ok v m') :
    v = .unit ∧ PushPostV2 m elem selfPtr m' :=
  let ⟨hv, hP⟩ := vecPush_eval h
  ⟨hv, evalVecPush_inv hFresh hP⟩

/-! ## Part VI: Moving a `Vec` In and Out of Memory -/

/-- The memory after the first `&v` or `&mut v` of an immediate local `v`
holding `.vec p c l`. -/
theorem promote_vec_inv {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot}
    {m m' : MemoryState} {lid : LocalId} {ty : MirTy} {mp : MemPlace}
    {elem : MirTy} {p : PtrVal} {c l : UInt64}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.vec elem))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.vec p c l))))
    (hFresh : FreshV2 m)
    (h : promoteLocalToMemory bodyLocals locals m lid =
      .ok (ty, mp, locals', m')) :
    ty = .vec elem ∧ mp = ⟨m.nextAllocId, 0⟩ ∧
      m'.nextAllocId = m.nextAllocId + 1 ∧
      loadIndirectV2 m' (.vec elem) mp = .ok (some (.vec p c l)) ∧
      FramedV2 (fun _ => False) m m' ∧ FreshV2 m' ∧
      Trusted.MirSemantics.setElem? locals lid (.indirect mp) = some locals' ∧
      ∃ a, findAllocation mp.allocId m'.allocations = some a ∧
        a.live = true ∧ a.mutability = .mut := by
  unfold promoteLocalToMemory allocateStack MemoryState.reserveAllocId at h
  rw [hTy, hSlot] at h
  dsimp only at h
  rw [layout_vec] at h
  dsimp only at h
  cases hS : storeIndirectV2 (allocMem m 24 3) (.vec elem) ⟨m.nextAllocId, 0⟩
      (.vec p c l) with
  | error k => rw [hS] at h; cases h
  | ok m2 =>
    rw [hS] at h
    dsimp only at h
    cases hSet : Trusted.MirSemantics.setElem? locals lid
        (.indirect ⟨m.nextAllocId, 0⟩) with
    | none => rw [hSet] at h; cases h
    | some l1 =>
      rw [hSet] at h
      injection h with h
      injection h with hty h
      injection h with hmp h
      injection h with hl hm
      subst hty hmp hl hm
      cases hEv : encodeValV2 profileV2TargetEndian (.vec elem)
          (.vec p c l) with
      | error k =>
        unfold storeIndirectV2 at hS
        rw [layout_vec] at hS
        dsimp only at hS
        rw [hEv] at hS
        cases hS
      | ok E =>
        let ⟨hDec, hEl⟩ := decode_encode_vec hEv
        let ⟨hWr, hLoad⟩ := load_after_store (layout_vec elem) hEv hEl
          (by rw [hEl]; rfl) hS
        let ⟨hN, hFr, hF, _, hW⟩ := writeBytes_inv hWr
        let ⟨a, _, hLive, _, _, _, hFa⟩ := hW (by rw [hEl]; rfl)
        have hF1 : FreshV2 (allocMem m 24 3) := allocMem_fresh hFresh
        refine ⟨rfl, rfl, hN, hLoad.trans hDec, ?_, hF hF1, hSet,
          _, hFa, hLive, rfl⟩
        intro id b hFb _
        have hLt := hFresh id b hFb
        exact hFr id b (allocMem_framed id b hFb (fun h' => h'))
          (fun hE => Nat.lt_irrefl _ (hE ▸ hLt))

/-- A successful `deinitIndirectV2` changes only the deinitialized
allocation. -/
theorem deinitIndirectV2_inv {m m' : MemoryState} {ty : MirTy}
    {mp : MemPlace} (h : deinitIndirectV2 m ty mp = .ok m') :
    m'.nextAllocId = m.nextAllocId ∧
      FramedV2 (fun id => id = mp.allocId) m m' ∧
      (FreshV2 m → FreshV2 m') := by
  unfold deinitIndirectV2 at h
  cases hL : layoutOfTyV2 ty with
  | none => rw [hL] at h; cases h
  | some lay =>
    rw [hL] at h
    dsimp only at h
    let ⟨hN, hFr, hF, _, _⟩ := writeBytes_inv h
    exact ⟨hN, hFr, hF⟩

/-- Moving out of an in-memory local `lid` at `mp` yields the value loaded
from `mp`, keeps the locals, and changes only the allocation of `mp`. -/
theorem readPlace_move_ind_inv {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {m m' : MemoryState} {lid : LocalId}
    {mp : MemPlace} {ty : MirTy} {optVal : Option Val}
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.indirect mp))
    (h : readPlaceV2 bodyLocals locals m true ⟨lid, []⟩ =
      .ok (ty, optVal, locals', m')) :
    locals' = locals ∧
      Trusted.MirSemantics.getElem? bodyLocals lid = some ty ∧
      loadIndirectV2 m ty mp = .ok optVal ∧
      m'.nextAllocId = m.nextAllocId ∧
      FramedV2 (fun id => id = mp.allocId) m m' ∧
      (FreshV2 m → FreshV2 m') := by
  unfold readPlaceV2 at h
  dsimp only at h
  rw [hSlot] at h
  cases hT : Trusted.MirSemantics.getElem? bodyLocals lid with
  | none => rw [hT] at h; cases h
  | some baseTy =>
    rw [hT] at h
    dsimp only at h
    cases hS : (!isSupportedV2LocalTy baseTy) with
    | true => rw [iteT _ hS] at h; cases h
    | false =>
      rw [iteF _ hS] at h
      cases hLd : loadIndirectV2 m baseTy mp with
      | error k => rw [hLd] at h; cases h
      | ok ov =>
        rw [hLd] at h
        dsimp only at h
        cases hDe : deinitIndirectV2 m baseTy mp with
        | error k => rw [hDe] at h; cases h
        | ok m1 =>
          rw [hDe] at h
          injection h with h
          injection h with hty h
          injection h with hov h
          injection h with hl hm
          subst hty hov hl hm
          let ⟨hN, hFr, hF⟩ := deinitIndirectV2_inv hDe
          exact ⟨rfl, rfl, hLd, hN, hFr, hF⟩

/-! ## Part VII: From `FramedV2` to `readVecFromRef` -/

/-- A successful `readVecFromRef` loads the handle and validates its
buffer. -/
theorem readVecFromRef_parts {m : MemoryState} {r : Bool} {elem : MirTy}
    {p : PtrVal} {vm : VecModel} (h : readVecFromRef m r elem p = .ok vm) :
    ∃ aid, p.allocId = some aid ∧
      loadIndirectV2 m (.vec elem) ⟨aid, p.offsetBytes.toNat⟩ =
        .ok (some (.vec vm.ptr vm.cap vm.len)) ∧
      vecValidInMem m r vm = .ok () := by
  unfold readVecFromRef at h
  cases hO : isOwnedDataTyV2 elem with
  | false => rw [hO] at h; cases h
  | true =>
    rw [hO] at h
    dsimp only at h
    cases hR : refValidInMem m (if r then .mut else .shared) (.vec elem)
        (.ptr p) with
    | error k => rw [hR] at h; cases h
    | ok u =>
      rw [hR] at h
      dsimp only at h
      cases hp : p.allocId with
      | none => rw [hp] at h; cases h
      | some aid =>
        rw [hp] at h
        dsimp only at h
        cases hLd : loadIndirectV2 m (.vec elem) ⟨aid, p.offsetBytes.toNat⟩
            with
        | error k => rw [hLd] at h; cases h
        | ok od =>
          rw [hLd] at h
          cases od with
          | none => cases h
          | some d =>
            cases d with
            | vec bp c l =>
              dsimp only at h
              cases hV : vecValidInMem m r ⟨elem, bp, c, l⟩ with
              | error k => rw [hV] at h; cases h
              | ok u2 =>
                rw [hV] at h
                injection h with h
                subst h
                exact ⟨aid, rfl, hLd, hV⟩
            | _ => cases h

theorem loadIndirectV2_found {m : MemoryState} {ty : MirTy} {place : MemPlace}
    {ov : Option Val} (h : loadIndirectV2 m ty place = .ok ov) :
    ∃ a, findAllocation place.allocId m.allocations = some a := by
  unfold loadIndirectV2 readBytes at h
  cases hL : layoutOfTyV2 ty with
  | none => rw [hL] at h; cases h
  | some lay =>
    rw [hL] at h
    dsimp only at h
    cases hF : findAllocation place.allocId m.allocations with
    | none => rw [hF] at h; cases h
    | some a => exact ⟨a, rfl⟩

/-- A valid heap buffer with provenance names an allocation of `m`. -/
theorem heapBufValidInMem_found {m : MemoryState} {isMut : Bool}
    {elem : MirTy} {p : PtrVal} {cap len : UInt64} {b : AllocId}
    (h : heapBufValidInMem m isMut elem p cap len = .ok ())
    (hp : p.allocId = some b) :
    ∃ a, findAllocation b m.allocations = some a := by
  cases hF : findAllocation b m.allocations with
  | some a => exact ⟨a, rfl⟩
  | none =>
    unfold heapBufValidInMem zeroCapPtrValidInMem at h
    rw [hp] at h
    dsimp only at h
    rw [hF] at h
    dsimp only at h
    cases hw : (!IntWidth.beq p.width .isize) with
    | true => rw [iteT _ hw] at h; cases h
    | false =>
      rw [iteF _ hw] at h
      cases hL : layoutOfTyV2 elem with
      | none => rw [hL] at h; cases h
      | some lay =>
        rw [hL] at h
        dsimp only at h
        cases c1 : (!Nat.beq lay.size 0 && !Nat.ble len.toNat cap.toNat) with
        | true => rw [iteT _ c1] at h; cases h
        | false =>
          rw [iteF _ c1] at h
          cases c2 : (!Nat.blt (cap.toNat * lay.size) isizeMaxBytes) with
          | true => rw [iteT _ c2] at h; cases h
          | false =>
            rw [iteF _ c2] at h
            cases c3 : Nat.beq lay.size 0 with
            | true => rw [iteT _ c3] at h; cases h
            | false =>
              rw [iteF _ c3] at h
              cases c4 : Nat.beq cap.toNat 0 with
              | true => rw [iteT _ c4] at h; cases h
              | false => rw [iteF _ c4] at h; cases h

/-- The allocations that a successful `readVecFromRef` reads exist in
`m`. -/
theorem readVecFromRef_found {m : MemoryState} {r : Bool} {elem : MirTy}
    {p : PtrVal} {vm : VecModel} (h : readVecFromRef m r elem p = .ok vm) :
    (∀ aid, p.allocId = some aid →
      ∃ a, findAllocation aid m.allocations = some a) ∧
    (∀ b, vm.ptr.allocId = some b →
      ∃ a, findAllocation b m.allocations = some a) := by
  let ⟨aid, hp, hLd, hV⟩ := readVecFromRef_parts h
  refine ⟨fun aid' hp' => ?_, fun b hb => ?_⟩
  · rw [hp] at hp'
    injection hp' with hp'
    subst hp'
    exact loadIndirectV2_found hLd
  · unfold vecValidInMem ownedHeapBufValidInMem at hV
    cases hO : isOwnedDataTyV2 vm.elem with
    | false => rw [hO] at hV; cases hV
    | true =>
      rw [hO] at hV
      cases hCap : Nat.blt vm.cap.toNat isizeMaxBytes with
      | false => rw [hCap] at hV; cases hV
      | true =>
        rw [hCap] at hV
        cases hH : heapBufValidInMem m r vm.elem vm.ptr vm.cap vm.len with
        | error k => rw [hH] at hV; cases hV
        | ok u => cases u; exact heapBufValidInMem_found hH hb

theorem sameAt_of_framed {W : AllocId → Prop} {m m' : MemoryState}
    {id : AllocId} {a : Allocation} (hFr : FramedV2 W m m')
    (hF : findAllocation id m.allocations = some a) (hW : ¬ W id) :
    SameAt m m' id :=
  (hFr id a hF hW).trans hF.symm

/-- `readVecFromRef_frame` under `FramedV2`: if neither the handle's
allocation nor its buffer is writable, `readVecFromRef` still succeeds. -/
theorem readVecFromRef_framed {m m' : MemoryState} {W : AllocId → Prop}
    {r : Bool} {elem : MirTy} {p : PtrVal} {vm : VecModel}
    (hNH : tyHasHeapHandleV2 elem = false)
    (h : readVecFromRef m r elem p = .ok vm) (hFr : FramedV2 W m m')
    (hA : ∀ aid, p.allocId = some aid → ¬ W aid)
    (hB : ∀ b, vm.ptr.allocId = some b → ¬ W b) :
    readVecFromRef m' r elem p = .ok vm :=
  let ⟨hFA, hFB⟩ := readVecFromRef_found h
  readVecFromRef_frame hNH h
    (fun aid hp =>
      let ⟨_, hF⟩ := hFA aid hp
      sameAt_of_framed hFr hF (hA aid hp))
    (fun b hb =>
      let ⟨_, hF⟩ := hFB b hb
      sameAt_of_framed hFr hF (hB b hb))

end Anneal.VecFrameV2

end
