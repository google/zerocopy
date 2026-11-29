-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.VecBytesV2
public import Anneal.MirWp.Reflection

public section

namespace Anneal.PushElemV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.CallSummaryV2
open Anneal.VecFrameV2 Anneal.VecBytesV2

/-!
# `Vec::push` and `Vec::index_mut` Facts (`Anneal.PushElemV2`)

Three facts about the Profile v2 `Vec` contracts of
`Trusted.MirSemantics.AllocContracts`, each assuming that the call returned
`.ok` (a failing call is a fault and needs no proof):

1. `vecPush_len_lt`: a successful `Vec::push` started from a length `len`
   with `len + 1 < 2^64`, because `ensureVecCapacityOutcome` with
   `minCap = len + 1` either finds `minCap ≤ cap` or passes the first check of
   `vecGrowCap`. `vecPush_shape` gives the shape of the arguments of a
   successful push.
2. `vecIndexMut_elem`: `Vec::index_mut` returns a pointer `k * size` bytes
   past the start of the buffer, for an index `k < len`, without wrapping.
3. `vecPush_bytes_frame`: a successful `Vec::push` leaves every typed load
   from the handle's allocation outside the 24 handle bytes unchanged,
   provided that the buffer lives in another allocation.
-/

/-! ## Part I: Decomposing `Vec::push` -/

/-- The arguments of a successful `Vec::push`. -/
theorem vecPush_shape {m m' : MemoryState} {ta : List (MirTy × Val)}
    {ty : MirTy} {v : Val}
    (h : execCoreCallOpWithMemOutcome m .vecPush ta ty = .ok v m') :
    ∃ elem sp valTy val,
      ta = [(.ref .mut (.vec elem), .ptr sp), (valTy, val)] := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
  cases ta with
  | nil => intro h; cases h
  | cons a rest =>
    cases a with
    | mk t1 x1 =>
      cases t1 with
      | ref mu pt =>
        cases mu with
        | shared => intro h; cases h
        | _ =>
          cases pt with
          | vec elem =>
            cases x1 with
            | ptr sp =>
              cases rest with
              | nil => intro h; cases h
              | cons b rest2 =>
                cases rest2 with
                | cons _ _ => intro h; cases h
                | nil =>
                  cases b with
                  | mk valTy val => intro _; exact ⟨elem, sp, valTy, val, rfl⟩
            | _ => intro h; cases h
          | _ => intro h; cases h
      | _ => intro h; cases h

/-- The steps of a successful `evalVecPushOutcome`: read the handle, ensure
capacity, write the element (unless it is zero-sized), and write the handle
back. -/
theorem evalVecPush_parts {m m' : MemoryState} {elem : MirTy} {sp : PtrVal}
    {val v : Val} (h : evalVecPushOutcome m elem sp val = .ok v m') :
    ∃ vm lay m1 v1 m2, readVecFromRef m true elem sp = .ok vm ∧
      layoutOfTyV2 elem = some lay ∧
      ensureVecCapacityOutcome m lay vm (vm.len.toNat + 1) =
        some (.ok (m1, v1)) ∧
      (m2 = m1 ∨ ∃ baid off bs, v1.ptr.allocId = some baid ∧
        writeBytes m1 ⟨baid, off⟩ lay.alignLog2 bs = .ok m2) ∧
      writeVecToRef m2 sp
        { elem := v1.elem, ptr := v1.ptr, cap := v1.cap,
          len := UInt64.ofNat (vm.len.toNat + 1) } = .ok m' := by
  unfold evalVecPushOutcome at h
  cases hC : (!checkValV2 val elem) with
  | true => rw [iteT _ hC] at h; cases h
  | false =>
    rw [iteF _ hC] at h
    cases hR : readVecFromRef m true elem sp with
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
                cases hZ : Nat.beq lay.size 0 with
                | true =>
                  rw [iteT _ hZ] at h
                  dsimp only at h
                  exact ⟨vm, lay, m1, v1, m1, rfl, rfl, hEn, .inl rfl,
                    (unitOutcomeOfExcept_ok h).2⟩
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
                      exact ⟨vm, lay, m1, v1, m2, rfl, rfl, hEn,
                        .inr ⟨baid, _, _, hp1, hW⟩,
                        (unitOutcomeOfExcept_ok h).2⟩

/-! ## Part II: The Length Bound of `Vec::push` -/

theorem vecGrowCap_lt {s c mc n : Nat} (h : vecGrowCap s c mc = some n) :
    mc < Nat.pow 2 64 := by
  unfold vecGrowCap at h
  dsimp only at h
  cases hb : Nat.blt mc (Nat.pow 2 64) with
  | true => exact Nat.le_of_ble_eq_true hb
  | false => rw [hb] at h; cases h

/-- A successful `ensureVecCapacityOutcome` asked for fewer than `2^64` slots.
-/
theorem ensureVecCapacity_lt {m m1 : MemoryState} {lay : LayoutData}
    {v v1 : VecModel} {minCap : Nat}
    (h : ensureVecCapacityOutcome m lay v minCap = some (.ok (m1, v1))) :
    minCap < Nat.pow 2 64 := by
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
        exact Nat.le_of_ble_eq_true
          (Anneal.InitLemmas.bool_not_false_eq_true hM)
    | false =>
      rw [iteF _ hZ] at h
      cases hB : Nat.ble minCap v.cap.toNat with
      | true =>
        exact Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hB)
          v.cap.toBitVec.isLt
      | false =>
        rw [iteF _ hB] at h
        cases hG : vecGrowCap lay.size v.cap.toNat minCap with
        | none => rw [hG] at h; cases h
        | some newCap => exact vecGrowCap_lt hG

/-- A successful `Vec::push` started from a length below `2^64 - 1`. -/
theorem vecPush_len_lt {m m' : MemoryState} {elem valTy dstTy : MirTy}
    {sp : PtrVal} {val v : Val} {vm : VecModel}
    (h : execCoreCallOpWithMemOutcome m .vecPush
      [(.ref .mut (.vec elem), .ptr sp), (valTy, val)] dstTy = .ok v m')
    (hR : readVecFromRef m true elem sp = .ok vm) :
    vm.len.toNat + 1 < Nat.pow 2 64 := by
  let ⟨_, hP⟩ := vecPush_eval h
  let ⟨vm0, _, _, _, _, hR0, _, hEn, _, _⟩ := evalVecPush_parts hP
  rw [hR] at hR0
  injection hR0 with hEq
  subst hEq
  exact ensureVecCapacity_lt hEn

/-! ## Part III: `Vec::index_mut` Offsets -/

/-- A successful `Vec::index_mut` call runs `evalVecIndexOutcome`. -/
theorem vecIndexMut_eval {m m' : MemoryState} {ta : List (MirTy × Val)}
    {ty : MirTy} {v : Val}
    (h : execCoreCallOpWithMemOutcome m .vecIndexMut ta ty = .ok v m') :
    ∃ elem sp sv,
      ta = [(.ref .mut (.vec elem), .ptr sp),
        (.int .isize false, .scalar sv)] ∧
      MirTy.beq ty (.ref .mut elem) = true ∧
      evalVecIndexOutcome m .mut elem sp (UInt64.ofNat sv.bits.toNat) =
        .ok v m' := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
  cases ta with
  | nil => intro h; cases h
  | cons a rest =>
    cases a with
    | mk t1 x1 =>
      cases t1 with
      | ref mu pt =>
        cases mu with
        | shared => intro h; cases h
        | _ =>
          cases pt with
          | vec elem =>
            cases x1 with
            | ptr sp =>
              cases rest with
              | nil => intro h; cases h
              | cons b rest2 =>
                cases b with
                | mk t2 x2 =>
                  cases t2 with
                  | int w s =>
                    cases w with
                    | isize =>
                      cases s with
                      | true => intro h; cases h
                      | false =>
                        cases x2 with
                        | scalar sv =>
                          cases rest2 with
                          | cons _ _ => intro h; cases h
                          | nil =>
                            dsimp only
                            cases hT : MirTy.beq ty (.ref .mut elem) with
                            | false => intro h; cases h
                            | true =>
                              intro h
                              exact ⟨elem, sp, sv, rfl, hT, h⟩
                        | _ => intro h; cases h
                    | _ => intro h; cases h
                  | _ => intro h; cases h
            | _ => intro h; cases h
          | _ => intro h; cases h
      | _ => intro h; cases h

/-- The steps of a successful `evalVecIndexOutcome` through `&mut`. -/
theorem evalVecIndex_mut_parts {m m' : MemoryState} {elem : MirTy}
    {sp : PtrVal} {i : UInt64} {v : Val}
    (h : evalVecIndexOutcome m .mut elem sp i = .ok v m') :
    m' = m ∧ ∃ vm lay q, readVecFromRef m true elem sp = .ok vm ∧
      layoutOfTyV2 elem = some lay ∧ i.toNat < vm.len.toNat ∧
      ptrAdvanceElem m lay.size vm.ptr i.toNat = .ok q ∧ v = .ptr q := by
  revert h
  unfold evalVecIndexOutcome
  dsimp only
  have hb : Mutability.beq Mutability.mut Mutability.mut = true := rfl
  rw [hb]
  cases hR : readVecFromRef m true elem sp with
  | error e => intro h; cases h
  | ok vm =>
    cases hL : layoutOfTyV2 elem with
    | none => intro h; cases h
    | some lay =>
      dsimp only
      intro h
      cases hB : (!Nat.blt i.toNat vm.len.toNat) with
      | true => rw [iteT _ hB] at h; cases h
      | false =>
        rw [iteF _ hB] at h
        cases hP : ptrAdvanceElem m lay.size vm.ptr i.toNat with
        | error e => rw [hP] at h; cases h
        | ok q =>
          rw [hP] at h
          dsimp only at h
          cases hV : refValidInMem m .mut elem (.ptr q) with
          | error e => rw [hV] at h; cases h
          | ok u =>
            rw [hV] at h
            injection h with hv hm
            exact ⟨hm.symm, vm, lay, q, rfl, rfl,
              Nat.le_of_ble_eq_true
                (Anneal.InitLemmas.bool_not_false_eq_true hB),
              hP, hv.symm⟩

/-- `ptrAdvanceElem` adds `n * sz` bytes without wrapping, provided that the
pointer starts at offset `0` whenever the elements are not zero-sized. -/
theorem ptrAdvanceElem_off {m : MemoryState} {sz n : Nat} {p q : PtrVal}
    (h : ptrAdvanceElem m sz p n = .ok q)
    (h0 : sz ≠ 0 → p.offsetBytes.toNat = 0) :
    q.allocId = p.allocId ∧
      q.offsetBytes.toNat = p.offsetBytes.toNat + n * sz := by
  unfold ptrAdvanceElem at h
  cases hz : Nat.beq sz 0 with
  | true =>
    rw [iteT _ hz] at h
    injection h with h
    subst h
    rw [Nat.eq_of_beq_eq_true hz, Nat.mul_zero, Nat.add_zero]
    exact ⟨rfl, rfl⟩
  | false =>
    rw [iteF _ hz] at h
    have hs : sz ≠ 0 := Nat.ne_of_beq_eq_false hz
    unfold ptrAddInMem at h
    dsimp only at h
    cases hd : (!Nat.blt (n * sz) isizeMaxBytes) with
    | true => rw [iteT _ hd] at h; cases h
    | false =>
      rw [iteF _ hd] at h
      have hlt : n * sz < isizeMaxBytes :=
        Nat.le_of_ble_eq_true (Anneal.InitLemmas.bool_not_false_eq_true hd)
      cases hp : p.allocId with
      | none =>
        rw [hp] at h
        dsimp only at h
        cases hz2 : Nat.beq (n * sz) 0 with
        | true =>
          rw [iteT _ hz2] at h
          injection h with h
          subst h
          rw [Nat.eq_of_beq_eq_true hz2, Nat.add_zero]
          exact ⟨hp, rfl⟩
        | false => rw [iteF _ hz2] at h; cases h
      | some aid =>
        rw [hp] at h
        dsimp only at h
        cases hF : findAllocation aid m.allocations with
        | none => rw [hF] at h; cases h
        | some a =>
          rw [hF] at h
          dsimp only at h
          cases hc : (!a.live ||
              !Nat.ble (p.offsetBytes.toNat + n * sz) a.bytes.length) with
          | true => rw [iteT _ hc] at h; cases h
          | false =>
            rw [iteF _ hc] at h
            injection h with h
            subst h
            refine ⟨rfl, ?_⟩
            dsimp only
            rw [h0 hs, Nat.zero_add]
            exact toNat_uint64_ofNat_lt (Nat.lt_trans hlt (by decide))

/-- A valid heap buffer of non-zero-sized elements holds at most `cap`
elements. -/
theorem heapBuf_len_le {m : MemoryState} {r : Bool} {elem : MirTy}
    {p : PtrVal} {cap len : UInt64} {lay : LayoutData}
    (h : heapBufValidInMem m r elem p cap len = .ok ())
    (hL : layoutOfTyV2 elem = some lay) (hs : lay.size ≠ 0) :
    len.toNat ≤ cap.toNat := by
  unfold heapBufValidInMem at h
  cases hw : (!IntWidth.beq p.width .isize) with
  | true => rw [iteT _ hw] at h; cases h
  | false =>
    rw [iteF _ hw, hL] at h
    dsimp only at h
    have hZ : (!Nat.beq lay.size 0 && !Nat.ble len.toNat cap.toNat) =
        !Nat.ble len.toNat cap.toNat := by
      rw [nat_beq_false_of_ne hs]
      rfl
    rw [hZ] at h
    cases c1 : (!Nat.ble len.toNat cap.toNat) with
    | true => rw [iteT _ c1] at h; cases h
    | false =>
      exact Nat.le_of_ble_eq_true
        (Anneal.InitLemmas.bool_not_false_eq_true c1)

/-- The buffer of a non-empty `Vec` of non-zero-sized elements starts at
offset `0`. -/
theorem readVec_off_zero {m : MemoryState} {r : Bool} {elem : MirTy}
    {p : PtrVal} {vm : VecModel} {lay : LayoutData}
    (h : readVecFromRef m r elem p = .ok vm)
    (hL : layoutOfTyV2 elem = some lay) (hs : lay.size ≠ 0)
    (hn : vm.len.toNat ≠ 0) :
    vm.ptr.offsetBytes.toNat = 0 := by
  let ⟨_, _, _, hV⟩ := readVecFromRef_parts h
  let ⟨_, hE⟩ := readVecFromRef_inv h
  unfold vecValidInMem ownedHeapBufValidInMem at hV
  rw [hE] at hV
  cases hO : (!isOwnedDataTyV2 elem) with
  | true => rw [iteT _ hO] at hV; cases hV
  | false =>
    rw [iteF _ hO] at hV
    cases hCap : Nat.blt vm.cap.toNat isizeMaxBytes with
    | false => rw [hCap] at hV; cases hV
    | true =>
      rw [hCap] at hV
      cases hH : heapBufValidInMem m r elem vm.ptr vm.cap vm.len with
      | error k => rw [hH] at hV; cases hV
      | ok u =>
        cases u
        have hle := heapBuf_len_le hH hL hs
        have hc : vm.cap.toNat ≠ 0 := by
          intro hc
          rw [hc] at hle
          exact hn (Nat.le_antisymm hle (Nat.zero_le _))
        rw [hH] at hV
        dsimp only at hV
        rw [hL] at hV
        dsimp only at hV
        rw [nat_beq_false_of_ne hs, nat_beq_false_of_ne hc] at hV
        rw [iteF (false || false) rfl] at hV
        cases hp : vm.ptr.allocId with
        | none => rw [hp] at hV; cases hV
        | some aid =>
          rw [hp] at hV
          dsimp only at hV
          cases hF : findAllocation aid m.allocations with
          | none => rw [hF] at hV; cases hV
          | some a =>
            rw [hF] at hV
            dsimp only at hV
            cases hC : (!Nat.beq vm.ptr.offsetBytes.toNat 0 ||
                !Nat.beq a.bytes.length (vm.cap.toNat * lay.size) ||
                !Nat.beq a.alignLog2 lay.alignLog2) with
            | true => rw [iteT _ hC] at hV; cases hV
            | false => exact Nat.eq_of_beq_eq_true (or3_false hC).1

/-- `vecIndexMut_elem` with the type of the first argument and the
destination-type check. -/
theorem vecIndexMut_elem_ty {m m' : MemoryState} {ta : List (MirTy × Val)}
    {ty : MirTy} {v : Val}
    (h : execCoreCallOpWithMemOutcome m .vecIndexMut ta ty = .ok v m') :
    m' = m ∧ ∃ sp rest elem vm lay k q,
      ta = (.ref .mut (.vec elem), .ptr sp) :: rest ∧
      MirTy.beq ty (.ref .mut elem) = true ∧
      readVecFromRef m true elem sp = .ok vm ∧
      layoutOfTyV2 elem = some lay ∧ k < vm.len.toNat ∧ v = .ptr q ∧
      q.allocId = vm.ptr.allocId ∧
      q.offsetBytes.toNat = vm.ptr.offsetBytes.toNat + k * lay.size := by
  let ⟨elem, sp, sv, hta, hT, hE⟩ := vecIndexMut_eval h
  let ⟨hm, vm, lay, q, hR, hL, hk, hP, hv⟩ := evalVecIndex_mut_parts hE
  have hn : vm.len.toNat ≠ 0 := by
    intro h0
    rw [h0] at hk
    exact Nat.not_lt_zero _ hk
  let ⟨hq1, hq2⟩ :=
    ptrAdvanceElem_off hP (fun hs => readVec_off_zero hR hL hs hn)
  exact ⟨hm, sp, _, elem, vm, lay, _, q, hta, hT, hR, hL, hk, hv, hq1, hq2⟩

/-- `Vec::index_mut` returns a pointer `k * size` bytes into the buffer of a
valid `Vec`, for an index `k` below its length, and leaves memory
unchanged. -/
theorem vecIndexMut_elem {m m' : MemoryState} {ta : List (MirTy × Val)}
    {ty : MirTy} {v : Val}
    (h : execCoreCallOpWithMemOutcome m .vecIndexMut ta ty = .ok v m') :
    m' = m ∧ ∃ t1 sp rest elem vm lay k q, ta = (t1, .ptr sp) :: rest ∧
      readVecFromRef m true elem sp = .ok vm ∧
      layoutOfTyV2 elem = some lay ∧ k < vm.len.toNat ∧ v = .ptr q ∧
      q.allocId = vm.ptr.allocId ∧
      q.offsetBytes.toNat = vm.ptr.offsetBytes.toNat + k * lay.size :=
  let ⟨hm, sp, _, elem, vm, lay, _, q, hta, _, hR, hL, hk, hv, hq1, hq2⟩ :=
    vecIndexMut_elem_ty h
  ⟨hm, _, sp, _, elem, vm, lay, _, q, hta, hR, hL, hk, hv, hq1, hq2⟩

/-- The destination-type check of `Vec::index_mut` at `&mut Vec<x>` names a
`Vec` element. -/
theorem beq_ref_vec {ty elem x : MirTy}
    (h : MirTy.beq ty (.ref .mut elem) = true)
    (hty : ty = .ref .mut (.vec x)) : elem = .vec x := by
  have he := mirTy_beq_sound _ _ h
  rw [hty] at he
  injection he with _ he
  exact he.symm

/-- `beq_ref_vec` as a layout. -/
theorem beq_ref_vec_layout {ty elem x : MirTy}
    (h : MirTy.beq ty (.ref .mut elem) = true)
    (hty : ty = .ref .mut (.vec x)) : layoutOfTyV2 elem = some ⟨24, 3⟩ := by
  have he := beq_ref_vec h hty
  subst he
  exact layout_vec x

/-! ## Part IV: Framing the Handle's Allocation Across `Vec::push` -/

/-- A successful `Vec::push` whose buffer lives outside the handle's
allocation `b` leaves every typed load from `b` that is disjoint from the 24
handle bytes unchanged. -/
theorem vecPush_bytes_frame {m m' : MemoryState} {elem valTy dstTy : MirTy}
    {sp : PtrVal} {val v : Val} {vm : VecModel} {b : AllocId}
    (h : execCoreCallOpWithMemOutcome m .vecPush
      [(.ref .mut (.vec elem), .ptr sp), (valTy, val)] dstTy = .ok v m')
    (hFresh : FreshV2 m) (hR : readVecFromRef m true elem sp = .ok vm)
    (hb : sp.allocId = some b) (hNe : vm.ptr.allocId ≠ some b)
    {ty : MirTy} {lay' : LayoutData} (hL' : layoutOfTyV2 ty = some lay')
    {o' : Nat}
    (hD : o' + lay'.size ≤ sp.offsetBytes.toNat ∨
      sp.offsetBytes.toNat + 24 ≤ o') :
    loadIndirectV2 m' ty ⟨b, o'⟩ = loadIndirectV2 m ty ⟨b, o'⟩ := by
  let ⟨_, hP⟩ := vecPush_eval h
  let ⟨vm0, lay, m1, v1, m2, hR0, _, hEn, hW2, hW3⟩ := evalVecPush_parts hP
  rw [hR] at hR0
  injection hR0 with hEq
  subst hEq
  let ⟨_, _, _, _, hFr1, hP1⟩ := ensureVecCapacity_inv hFresh hEn
  let ⟨hFA, _⟩ := readVecFromRef_found hR
  let ⟨ab, hFb⟩ := hFA b hb
  have hbLt : b < m.nextAllocId := hFresh b ab hFb
  have hS1 : SameAt m m1 b := sameAt_of_framed hFr1 hFb (fun hE => hNe hE.symm)
  have hS2 : SameAt m m2 b := by
    cases hW2 with
    | inl he => rw [he]; exact hS1
    | inr hw =>
      let ⟨baid, _, _, hp1, hWr⟩ := hw
      let ⟨_, hFr2, _, _, _⟩ := writeBytes_inv hWr
      have hne : b ≠ baid := by
        intro hE
        cases hP1 with
        | inl hSame =>
          rw [hSame] at hp1
          rw [hE] at hNe
          exact hNe hp1
        | inr hNew =>
          let ⟨b', hb', hle, _⟩ := hNew
          rw [hp1] at hb'
          injection hb' with hb'
          rw [← hb', ← hE] at hle
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hbLt hle)
      have hF1 : findAllocation b m1.allocations = some ab := hS1.trans hFb
      exact (sameAt_of_framed hFr2 hF1 hne).trans hS1
  unfold writeVecToRef at hW3
  rw [hb] at hW3
  dsimp only [VecModel.toVal] at hW3
  rw [storeIndirectV2_vec_load_disjoint hW3 (fun lay hL => by
      rw [hL'] at hL
      injection hL with hL
      rw [← hL]
      exact hD),
    loadIndirectV2_congr (place := ⟨b, o'⟩) hS2]

end Anneal.PushElemV2

end
