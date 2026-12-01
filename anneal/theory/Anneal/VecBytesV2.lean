-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.VecFrameV2

public section

namespace Anneal.VecBytesV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2 Anneal.VecFrameV2

/-!
# Byte-Level Facts About Profile v2 `Vec` Buffers (`Anneal.VecBytesV2`)

`Anneal.VecFrameV2` reasons about `Vec` handles and whole allocations. This
module adds facts about the bytes inside allocations.

1. **Provenance-free buffers.** `NoProvBuf m elem H` says that the buffer
   named by the `Vec` handle at `H` holds no pointer provenance. `Vec::push`
   preserves it when the pushed value's encoding has none (`push_noProv`),
   whether the push writes in place or reallocates. A handle loaded from a
   provenance-free allocation has no provenance either (`noProv_vec_load`),
   and `NoProvBuf` survives a `FramedV2` change that writes neither the
   handle's allocation nor the buffer (`noProvBuf_framed`).
2. **Intra-allocation framing.** A write to one byte range of an allocation
   does not change a load from a disjoint range of the same allocation
   (`writeBytes_load_disjoint`, `storeIndirectV2_load_disjoint`).
-/

/-! ## Part I: Provenance-Free Bytes -/

/-- The byte `x` carries no provenance. -/
@[expose] def NoProvByte : AllocByte → Prop
  | .uninit => True
  | .init _ p => p = none

/-- No byte of `bs` carries provenance. -/
@[expose] def NoProvBytes : List AllocByte → Prop
  | [] => True
  | x :: xs => NoProvByte x ∧ NoProvBytes xs

/-- `NoProvBytes bs` says exactly that every byte of `bs` is `.uninit` or
`.init _ none`. -/
theorem noProvBytes_iff :
    ∀ bs : List AllocByte, NoProvBytes bs ↔
      ∀ x, x ∈ bs → x = .uninit ∨ ∃ y, x = .init y none
  | [] => ⟨fun _ _ hx => (by cases hx), fun _ => True.intro⟩
  | x :: xs =>
    have ih := noProvBytes_iff xs
    ⟨fun ⟨hx, hxs⟩ z hz => by
      cases hz with
      | head _ =>
        cases x with
        | uninit => exact .inl rfl
        | init y p =>
          have hp : p = none := hx
          rw [hp]
          exact .inr ⟨y, rfl⟩
      | tail _ hIn => exact ih.mp hxs z hIn,
    fun h => by
      refine ⟨?_, ih.mpr (fun z hz => h z (.tail _ hz))⟩
      cases h x (.head _) with
      | inl hu => rw [hu]; exact True.intro
      | inr hi =>
        let ⟨y, hy⟩ := hi
        rw [hy]
        exact rfl⟩

theorem noProv_append :
    ∀ {A B : List AllocByte}, NoProvBytes A → NoProvBytes B →
      NoProvBytes (A ++ B)
  | [], _, _, hB => hB
  | _ :: _, _, ⟨hx, hA⟩, hB => ⟨hx, noProv_append hA hB⟩

theorem noProv_take :
    ∀ (L : List AllocByte) (n : Nat), NoProvBytes L → NoProvBytes (L.take n)
  | [], 0, _ => True.intro
  | [], _ + 1, _ => True.intro
  | _ :: _, 0, _ => True.intro
  | _ :: xs, n + 1, ⟨hx, h⟩ => ⟨hx, noProv_take xs n h⟩

theorem noProv_drop :
    ∀ (L : List AllocByte) (n : Nat), NoProvBytes L → NoProvBytes (L.drop n)
  | [], 0, _ => True.intro
  | [], _ + 1, _ => True.intro
  | _ :: _, 0, h => h
  | _ :: xs, n + 1, ⟨_, h⟩ => noProv_drop xs n h

theorem noProv_replicate_uninit :
    ∀ n : Nat, NoProvBytes (List.replicate n AllocByte.uninit)
  | 0 => True.intro
  | n + 1 => ⟨True.intro, noProv_replicate_uninit n⟩

theorem noProv_map_none :
    ∀ bs : List UInt8, NoProvBytes (bs.map (fun b => AllocByte.init b none))
  | [] => True.intro
  | _ :: rest => ⟨rfl, noProv_map_none rest⟩

theorem noProv_splice {L bs : List AllocByte} {o k : Nat}
    (hL : NoProvBytes L) (hBs : NoProvBytes bs) :
    NoProvBytes (L.take o ++ bs ++ L.drop k) :=
  noProv_append (noProv_append (noProv_take L o hL) hBs) (noProv_drop L k hL)

/-- Allocation `b` of `m`, if any, holds no provenance. -/
@[expose] def NoProvAt (m : MemoryState) (b : AllocId) : Prop :=
  ∀ a, findAllocation b m.allocations = some a → NoProvBytes a.bytes

/-- The buffer named by the `Vec<elem>` handle at `H` holds no provenance:
if the handle loads as `.vec vp vc vl` with `vp.allocId = some b`, every
byte of allocation `b` is `.uninit` or `.init _ none` (`noProvBytes_iff`). -/
@[expose] def NoProvBuf (m : MemoryState) (elem : MirTy) (H : MemPlace) :
    Prop :=
  ∀ vp vc vl b a,
    loadIndirectV2 m (.vec elem) H = .ok (some (.vec vp vc vl)) →
    vp.allocId = some b → findAllocation b m.allocations = some a →
    NoProvBytes a.bytes

/-- A handle without provenance names no buffer. -/
theorem noProvBuf_of_load_none {m : MemoryState} {elem : MirTy}
    {H : MemPlace} {vp : PtrVal} {vc vl : UInt64}
    (hL : loadIndirectV2 m (.vec elem) H = .ok (some (.vec vp vc vl)))
    (hp : vp.allocId = none) : NoProvBuf m elem H := by
  intro vp' vc' vl' b a hL' hb _
  rw [hL] at hL'
  injection hL' with hL'
  injection hL' with hL'
  injection hL' with hvp
  rw [← hvp, hp] at hb
  cases hb

/-! ## Part II: Bytes Through Memory Operations -/

theorem readBytes_noProv {m : MemoryState} {place : MemPlace}
    {size al : Nat} {bs : List AllocByte}
    (h : readBytes m place size al = .ok bs)
    (hN : NoProvAt m place.allocId) : NoProvBytes bs := by
  unfold readBytes at h
  cases hF : findAllocation place.allocId m.allocations with
  | none => rw [hF] at h; cases h
  | some a =>
    rw [hF] at h
    dsimp only at h
    cases hZ : Nat.beq size 0 with
    | true =>
      rw [iteT _ hZ] at h
      cases hA : (!isAligned a place.offset al) with
      | true => rw [iteT _ hA] at h; cases h
      | false =>
        rw [iteF _ hA] at h
        injection h with h
        rw [← h]
        exact True.intro
    | false =>
      rw [iteF _ hZ] at h
      cases hC : (!a.live || !isInBounds a place.offset size ||
          !isAligned a place.offset al) with
      | true => rw [iteT _ hC] at h; cases h
      | false =>
        rw [iteF _ hC] at h
        injection h with h
        rw [← h]
        exact noProv_take _ _ (noProv_drop _ _ (hN a hF))

/-- A successful `writeBytes` keeps every provenance-free allocation
provenance-free, provided the written bytes are provenance-free whenever
they land in it. -/
theorem writeBytes_noProvAt {m m' : MemoryState} {place : MemPlace}
    {al : Nat} {bs : List AllocByte} {b : AllocId}
    (h : writeBytes m place al bs = .ok m')
    (hBs : b = place.allocId → NoProvBytes bs) (hN : NoProvAt m b) :
    NoProvAt m' b := by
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
        rw [← h]
        exact hN
    | false =>
      rw [iteF _ hZ] at h
      cases hC : (!a.live || !isInBounds a place.offset bs.length ||
          !isAligned a place.offset al) with
      | true => rw [iteT _ hC] at h; cases h
      | false =>
        rw [iteF _ hC] at h
        cases hM : a.mutability with
        | shared => rw [hM] at h; cases h
        | _ =>
          rw [hM] at h
          injection h with h
          rw [← h]
          intro a2 hF2
          cases find_replace_cases hF2 with
          | inl hl =>
            let ⟨hId, hA2, _⟩ := hl
            have hAI : a.allocId = place.allocId := findAllocation_allocId hF
            have hIdP : b = place.allocId := hId.trans hAI
            have hFa : findAllocation b m.allocations = some a := by
              rw [hIdP]
              exact hF
            rw [hA2]
            exact noProv_splice (hN a hFa) (hBs hIdP)
          | inr hr => exact hN a2 hr.2

/-- The new allocation of `allocMem` holds no provenance. -/
theorem allocMem_noProvAt {m : MemoryState} {size al : Nat}
    (hF : FreshV2 m) : NoProvAt (allocMem m size al) m.nextAllocId := by
  intro a h
  cases find_append_cases h with
  | inl hl => exact absurd (hF _ a hl) (Nat.lt_irrefl _)
  | inr hr =>
    cases hY : Nat.beq m.nextAllocId m.nextAllocId with
    | true =>
      have h2 := hr.2
      rw [findAllocation_cons_eq hY] at h2
      injection h2 with h2
      rw [← h2]
      exact noProv_replicate_uninit size
    | false => rw [Nat.beq_refl] at hY; cases hY

/-! ## Part III: The Handle Codec and Provenance -/

theorem provMatch_none :
    ∀ (L : List AllocByte) (c : Option AllocId),
      provMatch none L = some c → c = none
  | [], _, h => by injection h with h; exact h.symm
  | .uninit :: _, _, h => by cases h
  | .init _ _ :: rest, c, h => provMatch_none rest c h

theorem readPtrProv_noProv :
    ∀ (L : List AllocByte) (c : Option AllocId), NoProvBytes L →
      readPtrProv? L = some c → c = none
  | [], _, _, h => by cases h
  | .uninit :: _, _, _, h => by cases h
  | .init _ p :: rest, c, ⟨hp, _⟩, h => by
    have hp' : p = none := hp
    rw [hp'] at h
    exact provMatch_none rest c h

/-- A `Vec` handle decoded from provenance-free bytes has no provenance. -/
theorem decodeVecHandle_noProv {bs : List AllocByte} {ip : PtrVal}
    {ic il : UInt64} (hN : NoProvBytes bs)
    (h : decodeVecHandleV2 .little bs = some (.vec ip ic il)) :
    ip.allocId = none := by
  have hP : NoProvBytes (vecWordV2 bs vecPtrOffsetV2) :=
    noProv_take _ _ (noProv_drop _ _ hN)
  unfold decodeVecHandleV2 at h
  dsimp only at h
  cases h1 : initBytes? (vecWordV2 bs vecPtrOffsetV2) with
  | none => rw [h1] at h; cases h
  | some pRaw =>
    rw [h1] at h
    cases h2 : readPtrProv? (vecWordV2 bs vecPtrOffsetV2) with
    | none => rw [h2] at h; cases h
    | some prov =>
      rw [h2] at h
      cases h3 : initBytes? (vecWordV2 bs vecCapOffsetV2) with
      | none => rw [h3] at h; cases h
      | some cRaw =>
        rw [h3] at h
        cases h4 : initBytes? (vecWordV2 bs vecLenOffsetV2) with
        | none => rw [h4] at h; cases h
        | some lRaw =>
          rw [h4] at h
          dsimp only at h
          cases hCap : Nat.blt (decodeUInt .little cRaw) isizeMaxBytes with
          | false => rw [hCap] at h; cases h
          | true =>
            rw [hCap] at h
            injection h with h
            injection h with hip
            rw [← hip]
            exact readPtrProv_noProv _ prov hP h2

/-- A `Vec` handle loaded from a provenance-free allocation has no
provenance. -/
theorem noProv_vec_load {m : MemoryState} {place : MemPlace}
    {a : Allocation} {t : MirTy} {ip : PtrVal} {ic il : UInt64}
    (hF : findAllocation place.allocId m.allocations = some a)
    (hN : NoProvBytes a.bytes)
    (h : loadIndirectV2 m (.vec t) place = .ok (some (.vec ip ic il))) :
    ip.allocId = none := by
  have hNA : NoProvAt m place.allocId := by
    intro a' hF'
    rw [hF] at hF'
    injection hF' with hF'
    rw [← hF']
    exact hN
  unfold loadIndirectV2 at h
  rw [layout_vec] at h
  dsimp only at h
  cases hR : readBytes m place 24 3 with
  | error k => rw [hR] at h; cases h
  | ok bs =>
    rw [hR] at h
    dsimp only at h
    rw [decodeValV2_vec] at h
    cases hl : Nat.beq bs.length 24 with
    | false => rw [hl] at h; cases h
    | true =>
      rw [hl] at h
      injection h with h
      exact decodeVecHandle_noProv (readBytes_noProv hR hNA) h

/-- The encoding of a `Vec` handle without provenance has none. -/
theorem encodeVecHandle_noProv {e : TargetEndian} {p : PtrVal}
    {c l : UInt64} (hp : p.allocId = none) :
    NoProvBytes (encodeVecHandleV2 e p c l) := by
  unfold encodeVecHandleV2
  rw [hp]
  exact noProv_append (noProv_append (noProv_map_none _) (noProv_map_none _))
    (noProv_map_none _)

/-- Every encoding of a `Vec` value without provenance is
provenance-free. -/
theorem encode_vec_noProv {elem : MirTy} {p : PtrVal} {c l : UInt64}
    {E : List AllocByte} (hp : p.allocId = none)
    (hE : encodeValV2 profileV2TargetEndian (.vec elem) (.vec p c l) = .ok E) :
    NoProvBytes E := by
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
      rw [← hE]
      exact encodeVecHandle_noProv hp

/-- A `Vec` value whose pointer has no provenance and whose capacity is below
`2^63`, such as the dangling pointer of an empty `Vec`, encodes at every element
type, and its encoding is provenance-free. -/
theorem encode_dangling_noProv {elem : MirTy} {off c l : UInt64}
    (hc : Nat.blt c.toNat isizeMaxBytes = true) :
    ∃ E, encodeValV2 profileV2TargetEndian (.vec elem)
        (.vec ⟨none, off, .isize⟩ c l) = .ok E ∧ NoProvBytes E := by
  refine ⟨encodeVecHandleV2 .little ⟨none, off, .isize⟩ c l, ?_,
    encodeVecHandle_noProv rfl⟩
  rw [encodeValV2_vec]
  dsimp only
  exact iteF (!Nat.blt c.toNat isizeMaxBytes) (by rw [hc]; rfl)

/-! ## Part IV: Framing `NoProvBuf` -/

/-- `NoProvBuf` reads only the handle's allocation and its buffer. -/
theorem noProvBuf_congr {m m' : MemoryState} {elem : MirTy} {H : MemPlace}
    (hA : SameAt m m' H.allocId)
    (hB : ∀ vp vc vl b,
      loadIndirectV2 m (.vec elem) H = .ok (some (.vec vp vc vl)) →
      vp.allocId = some b → SameAt m m' b)
    (hN : NoProvBuf m elem H) : NoProvBuf m' elem H := by
  intro vp vc vl b a hL hb hF
  rw [loadIndirectV2_congr hA] at hL
  exact hN vp vc vl b a hL hb ((hB vp vc vl b hL hb).symm.trans hF)

/-- `NoProvBuf` survives a `FramedV2 W` change when neither the
handle's allocation nor its buffer is in `W`. Both must exist in `m`:
`FramedV2` leaves allocations that `m` lacks unconstrained. -/
theorem noProvBuf_framed {W : AllocId → Prop} {m m' : MemoryState}
    {elem : MirTy} {H : MemPlace}
    (hFr : FramedV2 W m m') (hN : NoProvBuf m elem H)
    (hA : ¬ W H.allocId)
    (hFA : ∃ a, findAllocation H.allocId m.allocations = some a)
    (hB : ∀ vp vc vl b,
      loadIndirectV2 m (.vec elem) H = .ok (some (.vec vp vc vl)) →
      vp.allocId = some b →
      ¬ W b ∧ ∃ a, findAllocation b m.allocations = some a) :
    NoProvBuf m' elem H := by
  let ⟨_, hF⟩ := hFA
  refine noProvBuf_congr (sameAt_of_framed hFr hF hA) ?_ hN
  intro vp vc vl b hL hb
  let ⟨hW, _, hFb⟩ := hB vp vc vl b hL hb
  exact sameAt_of_framed hFr hFb hW

/-- `noProvBuf_framed` for a handle that `readVecFromRef` validated, which
supplies both allocations. -/
theorem noProvBuf_framed_read {W : AllocId → Prop} {m m' : MemoryState}
    {r : Bool} {elem : MirTy} {selfPtr : PtrVal} {vm : VecModel}
    {aid : AllocId}
    (hFr : FramedV2 W m m') (hR : readVecFromRef m r elem selfPtr = .ok vm)
    (hAid : selfPtr.allocId = some aid) (hA : ¬ W aid)
    (hB : ∀ b, vm.ptr.allocId = some b → ¬ W b)
    (hN : NoProvBuf m elem ⟨aid, selfPtr.offsetBytes.toNat⟩) :
    NoProvBuf m' elem ⟨aid, selfPtr.offsetBytes.toNat⟩ := by
  let ⟨aid', hAid', hLd, _⟩ := readVecFromRef_parts hR
  rw [hAid] at hAid'
  injection hAid' with hAid'
  rw [← hAid'] at hLd
  let ⟨hFA, hFB⟩ := readVecFromRef_found hR
  refine noProvBuf_framed hFr hN hA (hFA aid hAid) ?_
  intro vp vc vl b hL hb
  rw [hLd] at hL
  injection hL with hL
  injection hL with hL
  injection hL with hvp
  rw [← hvp] at hb
  exact ⟨hB b hb, hFB b hb⟩

/-! ## Part V: `Vec::push` -/

/-- What a successful `ensureVecCapacityOutcome` establishes about the bytes
of the buffer: if the old buffer holds no provenance, neither does the
resulting one. Which buffer the result names is part of
`ensureVecCapacity_inv`. -/
@[expose] def GrowNoProv (m m1 : MemoryState) (v v1 : VecModel) : Prop :=
  (∀ b, v.ptr.allocId = some b → NoProvAt m b) →
    ∀ b, v1.ptr.allocId = some b → NoProvAt m1 b

theorem grow_finish_noProv {m mR m3 m1 : MemoryState} {v v1 : VecModel}
    {newCap size al : Nat} {bs : List AllocByte} (hF1 : FreshV2 mR)
    (hBs : (∀ b, v.ptr.allocId = some b → NoProvAt m b) → NoProvBytes bs)
    (hW : writeBytes (allocMem mR size al) ⟨mR.nextAllocId, 0⟩ al bs =
        .ok m3 ∨ m3 = allocMem mR size al)
    (h : (Except.ok (m3,
        { v with
          ptr := ⟨some mR.nextAllocId, 0, .isize⟩
          cap := UInt64.ofNat newCap }) :
        Except FaultKind (MemoryState × VecModel)) = .ok (m1, v1)) :
    GrowNoProv m m1 v v1 := by
  have hNP : (∀ b, v.ptr.allocId = some b → NoProvAt m b) →
      NoProvAt m3 mR.nextAllocId := by
    intro hO
    cases hW with
    | inl hWr =>
      exact writeBytes_noProvAt hWr (fun _ => hBs hO) (allocMem_noProvAt hF1)
    | inr hEq => subst hEq; exact allocMem_noProvAt hF1
  injection h with h
  injection h with hm hv
  subst hm hv
  intro hO b hb
  injection hb with hb
  rw [← hb]
  exact hNP hO

/-- A successful `ensureVecCapacityOutcome` establishes `GrowNoProv`. -/
theorem ensureVecCapacity_bytes {m m1 : MemoryState} {lay : LayoutData}
    {v v1 : VecModel} {minCap : Nat} (hFresh : FreshV2 m)
    (h : ensureVecCapacityOutcome m lay v minCap = some (.ok (m1, v1))) :
    GrowNoProv m m1 v v1 := by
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
        exact fun hO => hO
    | false =>
      rw [iteF _ hZ] at h
      cases hB : Nat.ble minCap v.cap.toNat with
      | true =>
        rw [iteT _ hB] at h
        injection h with h
        injection h with h
        injection h with hm hv
        subst hm hv
        exact fun hO => hO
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
              exact grow_finish_noProv (bs := []) hFresh (fun _ => True.intro)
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
                exact grow_finish_noProv (bs := []) hFresh
                  (fun _ => True.intro) (.inr rfl) h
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
                  let ⟨_, _, hFrs⟩ := deallocateStack_inv hD
                  exact grow_finish_noProv (bs := []) (hFrs hFresh)
                    (fun _ => True.intro) (.inr rfl) h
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
                have hBs : (∀ b, v.ptr.allocId = some b → NoProvAt m b) →
                    NoProvBytes oldBytes :=
                  fun hO => readBytes_noProv hR (hO aid hp)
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
                    exact grow_finish_noProv hFresh hBs (.inl hWr) h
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
                    let ⟨_, _, hFrs⟩ := deallocateStack_inv hD
                    cases hWr : writeBytes (allocMem mR (newCap * lay.size)
                        lay.alignLog2) ⟨mR.nextAllocId, 0⟩ lay.alignLog2
                        oldBytes with
                    | error k => rw [hWr] at h; cases h
                    | ok m3 =>
                      rw [hWr] at h
                      exact grow_finish_noProv (hFrs hFresh) hBs (.inl hWr) h

/-- The last step of `Vec::push`, writing the grown handle back, leaves the
buffer provenance-free when that buffer is provenance-free beforehand and is
not the handle's allocation. -/
theorem push_tail_noProv {m2 m' : MemoryState} {elem : MirTy}
    {selfPtr : PtrVal} {vm v1 : VecModel} {aid : AllocId}
    (hAid : selfPtr.allocId = some aid) (hElem : vm.elem = elem)
    (hE1 : v1.elem = vm.elem)
    (h : writeVecToRef m2 selfPtr
      { elem := v1.elem, ptr := v1.ptr, cap := v1.cap,
        len := UInt64.ofNat (vm.len.toNat + 1) } = .ok m')
    (hB : ∀ b, v1.ptr.allocId = some b → b ≠ aid ∧ NoProvAt m2 b) :
    NoProvBuf m' elem ⟨aid, selfPtr.offsetBytes.toNat⟩ := by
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
    intro vp vc vl b a hL hb hF
    rw [hLoad, hDec] at hL
    injection hL with hL
    injection hL with hL
    injection hL with hvp
    rw [← hvp] at hb
    let ⟨hNe, hNP⟩ := hB b hb
    exact writeBytes_noProvAt hWr (fun hEq => absurd hEq hNe) hNP a hF

/-- `Vec::push` keeps the buffer provenance-free when the pushed value's
encoding is, whether it writes in place or reallocates. -/
theorem push_noProv {m m' : MemoryState} {elem : MirTy} {selfPtr : PtrVal}
    {v r : Val} {aid : AllocId}
    (h : evalVecPushOutcome m elem selfPtr v = .ok r m')
    (hV : ∀ E, encodeValV2 profileV2TargetEndian elem v = .ok E →
      NoProvBytes E)
    (hFresh : FreshV2 m) (hAid : selfPtr.allocId = some aid)
    (hN : NoProvBuf m elem ⟨aid, selfPtr.offsetBytes.toNat⟩) :
    NoProvBuf m' elem ⟨aid, selfPtr.offsetBytes.toNat⟩ := by
  unfold evalVecPushOutcome at h
  cases hC : (!checkValV2 v elem) with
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
        cases hE : encodeValV2 profileV2TargetEndian elem v with
        | error k => rw [hE] at h; cases h
        | ok valBytes =>
          rw [hE] at h
          dsimp only at h
          let ⟨aid0, hAid0, hLd, _⟩ := readVecFromRef_parts hR
          rw [hAid] at hAid0
          injection hAid0 with hAid0
          rw [← hAid0] at hLd
          let ⟨_, hElem⟩ := readVecFromRef_inv hR
          let ⟨a0, hA0⟩ := loadIndirectV2_found hLd
          have hLt : aid < m.nextAllocId := hFresh aid a0 hA0
          have hO : ∀ b, vm.ptr.allocId = some b → NoProvAt m b :=
            fun b hb a hF => hN _ _ _ b a hLd hb hF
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
                let ⟨hE1, _, _, _, _, hGP⟩ := ensureVecCapacity_inv hFresh hEn
                have hGN := ensureVecCapacity_bytes hFresh hEn hO
                have hNe : ∀ b, v1.ptr.allocId = some b → b ≠ aid := by
                  intro b hb hEq
                  cases hGP with
                  | inl hSame =>
                    rw [hSame, hEq] at hb
                    have hNone := noProv_vec_load hA0 (hO aid hb a0 hA0) hLd
                    rw [hb] at hNone
                    cases hNone
                  | inr hNew =>
                    let ⟨b', hb', hLe, _⟩ := hNew
                    rw [hb, hEq] at hb'
                    injection hb' with hb'
                    rw [← hb'] at hLe
                    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hLt hLe)
                cases hZ : Nat.beq lay.size 0 with
                | true =>
                  rw [iteT _ hZ] at h
                  dsimp only at h
                  exact push_tail_noProv hAid hElem hE1
                    (unitOutcomeOfExcept_ok h).2
                    (fun b hb => ⟨hNe b hb, hGN b hb⟩)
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
                      exact push_tail_noProv hAid hElem hE1
                        (unitOutcomeOfExcept_ok h).2 (fun b hb =>
                        ⟨hNe b hb,
                          writeBytes_noProvAt hW (fun _ => hV valBytes hE)
                            (hGN b hb)⟩)

/-- `push_noProv` for a successful `Vec::push` call. -/
theorem vecPush_noProv {m m' : MemoryState} {elem valTy dstTy : MirTy}
    {selfPtr : PtrVal} {v r : Val} {aid : AllocId}
    (h : execCoreCallOpWithMemOutcome m .vecPush
      [(.ref .mut (.vec elem), .ptr selfPtr), (valTy, v)] dstTy =
      .ok r m')
    (hV : ∀ E, encodeValV2 profileV2TargetEndian elem v = .ok E →
      NoProvBytes E)
    (hFresh : FreshV2 m) (hAid : selfPtr.allocId = some aid)
    (hN : NoProvBuf m elem ⟨aid, selfPtr.offsetBytes.toNat⟩) :
    NoProvBuf m' elem ⟨aid, selfPtr.offsetBytes.toNat⟩ :=
  push_noProv (vecPush_eval h).2 hV hFresh hAid hN

/-! ## Part VI: Intra-Allocation Framing -/

theorem take_append_prefix (R : List AllocByte) :
    ∀ (L : List AllocByte) (s o : Nat), s ≤ o → o ≤ L.length →
      (L.take o ++ R).take s = L.take s
  | _, 0, _, _, _ => rfl
  | [], _ + 1, 0, hs, _ => absurd hs (Nat.not_succ_le_zero _)
  | [], _ + 1, _ + 1, _, ho => absurd ho (Nat.not_succ_le_zero _)
  | _ :: _, _ + 1, 0, hs, _ => absurd hs (Nat.not_succ_le_zero _)
  | x :: xs, k + 1, j + 1, hs, ho =>
    congrArg (x :: ·) (take_append_prefix R xs k j
      (Nat.le_of_succ_le_succ hs) (Nat.le_of_succ_le_succ ho))

theorem drop_take_append_prefix (R : List AllocByte) :
    ∀ (L : List AllocByte) (o' s o : Nat), o' + s ≤ o → o ≤ L.length →
      ((L.take o ++ R).drop o').take s = (L.drop o').take s
  | L, 0, s, o, h, ho =>
    take_append_prefix R L s o (Nat.le_trans (Nat.le_add_left s 0) h) ho
  | [], k + 1, s, _, h, ho => by
    have h2 := Nat.le_trans h ho
    rw [Nat.add_right_comm k 1 s] at h2
    exact absurd h2 (Nat.not_succ_le_zero _)
  | _ :: _, k + 1, s, 0, h, _ => by
    rw [Nat.add_right_comm k 1 s] at h
    exact absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, k + 1, s, j + 1, h, ho => by
    rw [Nat.add_right_comm k 1 s] at h
    exact drop_take_append_prefix R xs k s j (Nat.le_of_succ_le_succ h)
      (Nat.le_of_succ_le_succ ho)

theorem drop_append_len_add (Y : List AllocByte) :
    ∀ (X : List AllocByte) (k : Nat), (X ++ Y).drop (X.length + k) = Y.drop k
  | [], k => congrArg (fun n => Y.drop n) (Nat.zero_add k)
  | x :: xs, k => by
    rw [List.length_cons, Nat.add_right_comm]
    exact drop_append_len_add Y xs k

theorem drop_drop_add :
    ∀ (L : List AllocByte) (a k : Nat), (L.drop a).drop k = L.drop (a + k)
  | L, 0, k => congrArg (fun n => L.drop n) (Nat.zero_add k).symm
  | [], _ + 1, 0 => rfl
  | [], _ + 1, _ + 1 => rfl
  | _ :: xs, j + 1, k => by
    rw [Nat.add_right_comm]
    exact drop_drop_add xs j k

theorem drop_splice_after (L bs : List AllocByte) {o o' : Nat}
    (hO : o ≤ L.length) (h : o + bs.length ≤ o') :
    (L.take o ++ bs ++ L.drop (o + bs.length)).drop o' = L.drop o' := by
  have hX : (L.take o ++ bs).length = o + bs.length := by
    rw [List.length_append, list_len_take_of_le L o hO]
  have hK := drop_append_len_add (L.drop (o + bs.length)) (L.take o ++ bs)
    (o' - (o + bs.length))
  rw [drop_drop_add, hX, Nat.add_sub_of_le h] at hK
  exact hK

/-- A read of `[o', o' + s)` after splicing `bs` at `o` sees the old bytes
when the ranges are disjoint. -/
theorem splice_slice_disjoint (L bs : List AllocByte) {o o' s : Nat}
    (hO : o ≤ L.length) (hD : o' + s ≤ o ∨ o + bs.length ≤ o') :
    ((L.take o ++ bs ++ L.drop (o + bs.length)).drop o').take s =
      (L.drop o').take s := by
  cases hD with
  | inl h =>
    rw [List.append_assoc]
    exact drop_take_append_prefix _ L o' s o h hO
  | inr h => rw [drop_splice_after L bs hO h]

theorem writeBytes_nil {m m' : MemoryState} {place : MemPlace} {al : Nat}
    {bs : List AllocByte} (hZ : Nat.beq bs.length 0 = true)
    (h : writeBytes m place al bs = .ok m') : m' = m := by
  unfold writeBytes at h
  cases hF : findAllocation place.allocId m.allocations with
  | none => rw [hF] at h; cases h
  | some a =>
    rw [hF] at h
    dsimp only at h
    rw [iteT _ hZ] at h
    cases hA : (!isAligned a place.offset al) with
    | true => rw [iteT _ hA] at h; cases h
    | false =>
      rw [iteF _ hA] at h
      injection h with h
      exact h.symm

/-- `readBytes` gives the same result on two memories whose allocations at
`place` agree on alignment, liveness, length and the bytes read. -/
theorem readBytes_alloc_congr {m m' : MemoryState} {place : MemPlace}
    {s al : Nat} {a a' : Allocation}
    (hF : findAllocation place.allocId m.allocations = some a)
    (hF' : findAllocation place.allocId m'.allocations = some a')
    (hAl : a'.alignLog2 = a.alignLog2) (hLive : a'.live = a.live)
    (hLen : a'.bytes.length = a.bytes.length)
    (hB : (a'.bytes.drop place.offset).take s =
      (a.bytes.drop place.offset).take s) :
    readBytes m' place s al = readBytes m place s al := by
  unfold readBytes isInBounds isAligned
  rw [hF, hF']
  dsimp only
  rw [hAl, hLive, hLen, hB]

/-- A successful `writeBytes` to `[o, o + bs.length)` of allocation `b` leaves
a read of a disjoint range `[o', o' + s)` of `b` unchanged. -/
theorem writeBytes_readBytes_disjoint {m m' : MemoryState} {b : AllocId}
    {o o' al al' s : Nat} {bs : List AllocByte}
    (h : writeBytes m ⟨b, o⟩ al bs = .ok m')
    (hD : o' + s ≤ o ∨ o + bs.length ≤ o') :
    readBytes m' ⟨b, o'⟩ s al' = readBytes m ⟨b, o'⟩ s al' := by
  cases hZ : Nat.beq bs.length 0 with
  | true => rw [writeBytes_nil hZ h]
  | false =>
    let ⟨_, _, _, _, hW⟩ := writeBytes_inv h
    let ⟨a, hF, _, _, hInB, _, hF'⟩ := hW hZ
    have hLe : o + bs.length ≤ a.bytes.length := Nat.le_of_ble_eq_true hInB
    have hO : o ≤ a.bytes.length := Nat.le_trans (Nat.le_add_right _ _) hLe
    exact readBytes_alloc_congr hF hF' rfl rfl (splice_len hLe)
      (splice_slice_disjoint a.bytes bs hO hD)

/-- A successful `writeBytes` to `[o, o + bs.length)` of
allocation `b` leaves a load from a disjoint range of `b` unchanged. -/
theorem writeBytes_load_disjoint {m m' : MemoryState} {b : AllocId}
    {o o' al : Nat} {bs : List AllocByte} {ty : MirTy}
    (h : writeBytes m ⟨b, o⟩ al bs = .ok m')
    (hD : ∀ lay, layoutOfTyV2 ty = some lay →
      o' + lay.size ≤ o ∨ o + bs.length ≤ o') :
    loadIndirectV2 m' ty ⟨b, o'⟩ = loadIndirectV2 m ty ⟨b, o'⟩ := by
  unfold loadIndirectV2
  cases hL : layoutOfTyV2 ty with
  | none => rfl
  | some lay =>
    dsimp only
    rw [writeBytes_readBytes_disjoint h (hD lay hL)]

/-- `writeBytes_load_disjoint` for a `storeIndirectV2`, whose written range
is that of the encoding `E` of the stored value. -/
theorem storeIndirectV2_load_disjoint {m m' : MemoryState} {b : AllocId}
    {o o' : Nat} {ty0 ty : MirTy} {v : Val}
    (h : storeIndirectV2 m ty0 ⟨b, o⟩ v = .ok m')
    (hD : ∀ lay E, layoutOfTyV2 ty = some lay →
      encodeValV2 profileV2TargetEndian ty0 v = .ok E →
      o' + lay.size ≤ o ∨ o + E.length ≤ o') :
    loadIndirectV2 m' ty ⟨b, o'⟩ = loadIndirectV2 m ty ⟨b, o'⟩ := by
  unfold storeIndirectV2 at h
  cases hL0 : layoutOfTyV2 ty0 with
  | none => rw [hL0] at h; cases h
  | some lay0 =>
    rw [hL0] at h
    dsimp only at h
    cases hE : encodeValV2 profileV2TargetEndian ty0 v with
    | error k => rw [hE] at h; cases h
    | ok E =>
      rw [hE] at h
      dsimp only at h
      exact writeBytes_load_disjoint h (fun lay hL => hD lay E hL hE)

/-- `storeIndirectV2_load_disjoint` for a store of a `Vec` handle, which
covers 24 bytes. -/
theorem storeIndirectV2_vec_load_disjoint {m m' : MemoryState}
    {b : AllocId} {o o' : Nat} {elem ty : MirTy} {p : PtrVal}
    {c l : UInt64}
    (h : storeIndirectV2 m (.vec elem) ⟨b, o⟩ (.vec p c l) = .ok m')
    (hD : ∀ lay, layoutOfTyV2 ty = some lay →
      o' + lay.size ≤ o ∨ o + 24 ≤ o') :
    loadIndirectV2 m' ty ⟨b, o'⟩ = loadIndirectV2 m ty ⟨b, o'⟩ :=
  storeIndirectV2_load_disjoint h (fun lay _ hL hE => by
    rw [(decode_encode_vec hE).2]
    exact hD lay hL)

end Anneal.VecBytesV2

end
