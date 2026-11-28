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
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Memory
public import Anneal.MirTotal.Ops
public import Anneal.ByteSubLens.Lens
public import Anneal.SepAC.RangeSpan
public import Anneal.Core.SepPCM
public import Anneal.GaloisCodec.Laws
public import Anneal.GaloisCodec.Transmute
public import Anneal.SafeTwin.BiAlign
public import Anneal.RepAlgebra.Core
public import Anneal.RepAlgebra.RoundUp
public import Anneal.RepAlgebra.Dst
public import Anneal.RepAlgebra.SubobjectSpan

public section

/-!
# `Trusted.MirSemantics` Byte-Span, `ByteSubLens`, and `SepAC` Bridge

Bridges `Anneal.RepAlgebra.{Core, RoundUp, Dst, SubobjectSpan}` directly to
`Trusted.MirSemantics`, `Anneal.ByteSubLens.Lens`, `Anneal.SepAC.RangeSpan`,
`Anneal.Core.SepPCM`, and `Anneal.MirTotal.Ops` without modifying
`anneal/trusted/`:

1. **Direct `Trusted.MirSemantics` Alignment and Bounds Bridges:**
   - `symbolicOffsetAlignOk_eq_isAligned` &
     `symbolicOffsetAlignOk_eq_isAlignedComp`: `symbolicOffsetAlignOk` agrees
     definitionally (`rfl`) with `Trusted.MirSemantics.isAligned`.
   - `subobjectContainsRange_zero_eq_isInBounds`: root-subobject containment
     agrees identically with `Trusted.MirSemantics.isInBounds` across all
     offsets and sizes (including zero-sized `sz = 0`).
2. **`SparseAlloc` Coverage (`allocToSparseAlloc`):**
   - Models sparse holes (`none`) vs. present `AllocByte`s (`some b`) via
     `List.foldr` and `@Nat.rec` (`0` `._unsafe_rec`), proving
     `allocCoversRange_toSparseAlloc_eq_isInBounds`,
     `endpoint_bounds_not_storage_coverage`, and `zst_oob_rejected_by_coverage`.
3. **Subobject Lenses (`mkFieldSubLens`), Partial-Overlap Exclusion, and
   `SplitAt` Disjointness:**
   - Connects `subLensContained` to `subobjectContainsRange`, proves
     `byteLensDisjoint` excludes `allocSpansOverlapPartial`, bridges to
     `Anneal.SepAC.ByteRange`, and lifts `DstSplitAtValid ... .mut` to disjoint
     mutable `ByteSubLens` halves (`dstSplitAt_mut_disjoint_byteSubLenses`).
4. **Read-Only `ByteSubGetter` Disjoint-Write Commutation:**
   - Supports `.shared`, `.mut`, and zero-sized `size = 0` reads via
     `readBytesComp`, commuting unconditionally with any disjoint
     `byteSubLensPut` (`byteSubGetterRead_put_disjoint`).
-/

namespace Anneal.RepAlgebra

open Trusted.MirAst Trusted.MirSemantics
open Anneal.MirTotal Anneal.ByteSubLens Anneal.SepAC

/-! ## Part I: Direct `Trusted.MirSemantics` Alignment and Bounds Bridges -/

/-- `symbolicOffsetAlignOk` agrees definitionally (`rfl`) with
`Trusted.MirSemantics.isAligned` (`[]` zero axioms). -/
theorem symbolicOffsetAlignOk_eq_isAligned (a : Allocation)
    (off accessAlignLog2 : Nat) :
    symbolicOffsetAlignOk a.alignLog2 off accessAlignLog2 =
      isAligned a off accessAlignLog2 :=
  rfl

/-- `symbolicOffsetAlignOk` agrees definitionally (`rfl`) with
`Anneal.MirTotal.isAlignedComp` (`[]` zero axioms). -/
theorem symbolicOffsetAlignOk_eq_isAlignedComp (a : Allocation)
    (off accessAlignLog2 : Nat) :
    symbolicOffsetAlignOk a.alignLog2 off accessAlignLog2 =
      isAlignedComp a off accessAlignLog2 :=
  rfl

/-- Root-allocation `subobjectContainsRange 0 a.bytes.length` agrees
identically with `Trusted.MirSemantics.isInBounds` across all `off, sz : Nat`,
including zero-sized `sz = 0` (`[]` zero axioms). -/
theorem subobjectContainsRange_zero_eq_isInBounds (a : Allocation)
    (off sz : Nat) :
    subobjectContainsRange 0 a.bytes.length off sz = isInBounds a off sz := by
  rw [subobjectContainsRange_zero_subobjOff]
  rfl

/-! ## Part II: `SparseAlloc` and `Trusted.MirSemantics.Allocation` Bridge -/

/-- Sparse byte-cell projection reusing `Trusted.MirSemantics.AllocByte`:
`none` represents an unmapped address hole and `some b` a mapped byte cell. -/
structure SparseAlloc where
  extent    : Nat
  alignLog2 : Nat
  cells     : List (Option AllocByte)

/-- Combinator-based `List.foldr` presence lookup (`0` `._unsafe_rec`). -/
@[expose] def cellPresentAt (cells : List (Option AllocByte))
    (idx : Nat) : Bool :=
  (cells.foldr
    (fun hd go i =>
      match i with
      | 0 =>
        match hd with
        | some _ => true
        | none => false
      | j + 1 => go j)
    (fun _ => false)) idx

/-- Structural `@Nat.rec` range-coverage check (`0` `._unsafe_rec`): enforces
`off ≤ a.extent` when `len = 0` and checks every byte in `[off, off + len)` is
mapped when `len > 0`. -/
@[expose] def allocCoversRange (a : SparseAlloc) (off len : Nat) : Bool :=
  (@Nat.rec (fun _ => Nat → Bool)
    (fun curOff => Nat.ble curOff a.extent)
    (fun rem ih curOff =>
      Nat.ble (curOff + (rem + 1)) a.extent &&
      cellPresentAt a.cells curOff &&
      ih (curOff + 1))
    len) off

/-- Embeds a contiguous `Trusted.MirSemantics.Allocation` into `SparseAlloc`
via `List.foldr` (`0` `._unsafe_rec`). -/
@[expose] def allocToSparseAlloc (a : Allocation) : SparseAlloc :=
  { extent := a.bytes.length
    alignLog2 := a.alignLog2
    cells := a.bytes.foldr (fun b acc => some b :: acc) [] }

/-- Zero-length coverage on `allocToSparseAlloc a` reduces definitionally to
`Nat.ble off a.bytes.length` (`[]` zero axioms). -/
theorem allocCoversRange_toSparseAlloc_zero (a : Allocation) (off : Nat) :
    allocCoversRange (allocToSparseAlloc a) off 0 =
      Nat.ble off a.bytes.length :=
  rfl

private theorem cellPresentAt_mapSome :
    ∀ (bs : List AllocByte) (idx : Nat),
      cellPresentAt (bs.foldr (fun b acc => some b :: acc) []) idx =
        Nat.blt idx bs.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, j + 1 => cellPresentAt_mapSome rest j

private theorem allocCoversRange_toSparseAlloc_aux (a : Allocation) :
    ∀ (sz off : Nat),
      allocCoversRange (allocToSparseAlloc a) off sz =
        Nat.ble (off + sz) a.bytes.length
  | 0, off => by
    rw [Nat.add_zero]
    rfl
  | rem + 1, off => by
    change
      (Nat.ble (off + (rem + 1)) a.bytes.length &&
        cellPresentAt (a.bytes.foldr (fun b acc => some b :: acc) []) off &&
        allocCoversRange (allocToSparseAlloc a) (off + 1) rem) =
      Nat.ble (off + (rem + 1)) a.bytes.length
    rw [cellPresentAt_mapSome a.bytes off,
      allocCoversRange_toSparseAlloc_aux a rem (off + 1)]
    have hAddEq : (off + 1) + rem = off + (rem + 1) := by
      rw [Nat.succ_add, Nat.add_succ]
    rw [hAddEq]
    cases hB : Nat.ble (off + (rem + 1)) a.bytes.length with
    | false => rfl
    | true =>
      have hLe : off + (rem + 1) ≤ a.bytes.length :=
        (natBle_iff_le _ _).mp hB
      have hOffSucc : off + 1 ≤ a.bytes.length :=
        Nat.le_trans
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rem)) off) hLe
      have hBlt : Nat.blt off a.bytes.length = true :=
        (natBlt_iff_lt off a.bytes.length).mpr hOffSucc
      rw [hBlt]
      rfl

/-- Unconditional equivalence (`∀ off sz : Nat`, including ZST `sz = 0`, `[]`
zero axioms): `allocCoversRange` on `allocToSparseAlloc a` agrees identically
with `Anneal.MirTotal.isInBoundsComp a off sz`. -/
theorem allocCoversRange_toSparseAlloc_eq_isInBoundsComp (a : Allocation)
    (off sz : Nat) :
    allocCoversRange (allocToSparseAlloc a) off sz =
      isInBoundsComp a off sz :=
  allocCoversRange_toSparseAlloc_aux a sz off

/-- Unconditional equivalence (`∀ off sz : Nat`, including ZST `sz = 0`, `[]`
zero axioms): `allocCoversRange` on `allocToSparseAlloc a` agrees identically
with `Trusted.MirSemantics.isInBounds a off sz`. -/
theorem allocCoversRange_toSparseAlloc_eq_isInBounds (a : Allocation)
    (off sz : Nat) :
    allocCoversRange (allocToSparseAlloc a) off sz = isInBounds a off sz :=
  allocCoversRange_toSparseAlloc_aux a sz off

/-- Sample sparse allocation with an unmapped hole (`none`) at offset `2`. -/
@[expose] def sparseHoleAlloc : SparseAlloc :=
  ⟨4, 2, [some (.init 10 none), some .uninit, none, some (.init 20 none)]⟩

/-- Sample dense allocation matching `sparseHoleAlloc`'s extent. -/
@[expose] def denseSampleAlloc : SparseAlloc :=
  ⟨4, 2,
   [some (.init 10 none), some .uninit, some .uninit, some (.init 20 none)]⟩

/-- Negative control (`[]` zero axioms): endpoint bounds `0 + 4 ≤ extent` do
not imply storage coverage when an allocation contains a sparse hole. -/
theorem endpoint_bounds_not_storage_coverage :
    0 + 4 ≤ sparseHoleAlloc.extent ∧
    allocCoversRange sparseHoleAlloc 0 4 = false ∧
    allocCoversRange denseSampleAlloc 0 4 = true :=
  ⟨Nat.le_refl 4, rfl, rfl⟩

/-- ZST boundary check (`[]` zero axioms): `len = 0` accepts `off = extent`
(one-past-the-end pointer range) and rejects `off > extent`. -/
theorem zst_oob_rejected_by_coverage :
    allocCoversRange denseSampleAlloc 4 0 = true ∧
    allocCoversRange denseSampleAlloc 5 0 = false :=
  ⟨rfl, rfl⟩

/-! ## Part III: `ByteSubLens`, `SepAC`, Partial Overlap, and `SplitAt` -/

/-- Projects a contiguous subobject at relative offset `off` and width `span`
inside parent `(allocId, baseOff)` into an `Anneal.ByteSubLens.ByteSubLens`. -/
@[expose] def mkFieldSubLens (allocId : AllocId)
    (baseOff accessAlignLog2 off span : Nat) : ByteSubLens :=
  ⟨allocId, baseOff + off, span, accessAlignLog2⟩

/-- Converts an `Anneal.ByteSubLens.ByteSubLens` to an
`Anneal.SepAC.ByteRange`. -/
@[expose] def byteSubLensToSepByteRange (L : ByteSubLens) :
    Anneal.SepAC.ByteRange :=
  ⟨L.allocId, L.offset, L.size⟩

/-- Converts an `Anneal.ByteSubLens.ByteSubLens` to an
`Anneal.Core.ByteRange`. -/
@[expose] def byteSubLensToCoreByteRange (L : ByteSubLens) :
    Anneal.Core.ByteRange :=
  ⟨L.allocId, L.offset, L.size⟩

/-- Exact boolean disjointness equivalence (`[]` zero axioms) between
`Anneal.ByteSubLens.byteLensDisjoint` and `Anneal.SepAC.rangeDisjointBool`. -/
theorem byteLensDisjoint_eq_rangeDisjointBool (L1 L2 : ByteSubLens) :
    byteLensDisjoint L1 L2 =
      rangeDisjointBool
        (byteSubLensToSepByteRange L1)
        (byteSubLensToSepByteRange L2) :=
  (Bool.or_assoc (!Nat.beq L1.allocId L2.allocId)
    (Nat.ble (L1.offset + L1.size) L2.offset)
    (Nat.ble (L2.offset + L2.size) L1.offset)).symm

/-- Logical disjointness bridge (`[]` zero axioms) to
`Anneal.SepAC.RangeDisjoint`. -/
theorem byteLensDisjoint_iff_rangeDisjoint (L1 L2 : ByteSubLens) :
    byteLensDisjoint L1 L2 = true ↔
      RangeDisjoint
        (byteSubLensToSepByteRange L1)
        (byteSubLensToSepByteRange L2) := by
  rw [byteLensDisjoint_eq_rangeDisjointBool]
  exact rangeDisjointBool_iff _ _

/-- Any positive-size contiguous field fitting in `[0, parentSpan]` is
hierarchically contained in the parent `ByteSubLens` (`[]` zero axioms). -/
theorem mkFieldSubLens_contained (allocId : AllocId)
    (baseOff parentSpan parentAlignLog2 accessAlignLog2 off span : Nat)
    (hPos : 0 < span) (hFit : off + span ≤ parentSpan) :
    subLensContained
      (mkFieldSubLens allocId baseOff accessAlignLog2 off span)
      ⟨allocId, baseOff, parentSpan, parentAlignLog2⟩ = true := by
  dsimp only [subLensContained, mkFieldSubLens]
  rw [natBeq_refl allocId, (natBlt_iff_lt 0 span).mpr hPos,
    (natBle_iff_le baseOff (baseOff + off)).mpr (Nat.le_add_right baseOff off)]
  have hEnd : baseOff + off + span ≤ baseOff + parentSpan := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hFit baseOff
  rw [(natBle_iff_le _ _).mpr hEnd]
  rfl

/-- `subLensContained child parent = true` implies matching `allocId`s and
that `subobjectContainsRange` holds for `child` inside `parent` (`[]` zero
axioms). -/
theorem subobjectContainsRange_of_subLensContained
    {child parent : ByteSubLens}
    (h : subLensContained child parent = true) :
    child.allocId = parent.allocId ∧
      subobjectContainsRange
        parent.offset parent.size child.offset child.size = true := by
  dsimp only [subLensContained] at h
  cases hId : Nat.beq child.allocId parent.allocId with
  | false => rw [hId] at h; exact Bool.noConfusion h
  | true =>
    rw [hId] at h
    cases hPos : Nat.blt 0 child.size with
    | false => rw [hPos] at h; exact Bool.noConfusion h
    | true =>
      rw [hPos] at h
      exact ⟨natEq_of_beq hId, h⟩

/-- Disjoint `ByteSubLens`es never overlap partially (`[]` zero axioms). -/
theorem allocSpansOverlapPartial_false_of_byteLensDisjoint
    {L1 L2 : ByteSubLens} (hDisj : byteLensDisjoint L1 L2 = true) :
    allocSpansOverlapPartial
      L1.allocId L1.offset L1.size L2.allocId L2.offset L2.size = false := by
  unfold allocSpansOverlapPartial
  cases hId : Nat.beq L1.allocId L2.allocId with
  | false => rfl
  | true =>
    dsimp only [byteLensDisjoint, rangesDisjoint] at hDisj
    rw [hId] at hDisj
    change (Nat.ble (L1.offset + L1.size) L2.offset ||
      Nat.ble (L2.offset + L2.size) L1.offset) = true at hDisj
    unfold spansOverlapPartial spansIntersect spansDisjoint
    rw [Bool.or_assoc (Nat.beq L1.size 0 || Nat.beq L2.size 0), hDisj]
    cases (Nat.beq L1.size 0 || Nat.beq L2.size 0) <;> rfl

/-- Two sibling fields projected from the same parent with disjoint relative
spans yield disjoint `ByteSubLens`es (`[]` zero axioms). -/
theorem mkFieldSubLens_disjoint_of_rangesDisjoint (allocId : AllocId)
    (baseOff al1 al2 off1 span1 off2 span2 : Nat)
    (hDisj : rangesDisjoint off1 span1 off2 span2 = true) :
    byteLensDisjoint
      (mkFieldSubLens allocId baseOff al1 off1 span1)
      (mkFieldSubLens allocId baseOff al2 off2 span2) = true := by
  dsimp only [byteLensDisjoint, mkFieldSubLens, rangesDisjoint]
  dsimp only [rangesDisjoint] at hDisj
  rw [natBeq_refl allocId]
  cases hLeft : Nat.ble (off1 + span1) off2 with
  | true =>
    have hLe : off1 + span1 ≤ off2 := (natBle_iff_le _ _).mp hLeft
    have hShift : baseOff + off1 + span1 ≤ baseOff + off2 := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left hLe baseOff
    rw [(natBle_iff_le _ _).mpr hShift]
    rfl
  | false =>
    rw [hLeft] at hDisj
    have hLe : off2 + span2 ≤ off1 := (natBle_iff_le _ _).mp hDisj
    have hShift : baseOff + off2 + span2 ≤ baseOff + off1 := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left hLe baseOff
    rw [(natBle_iff_le _ _).mpr hShift]
    cases Nat.ble (baseOff + off1 + span1) (baseOff + off2) <;> rfl

/-- Mutable `DstSplitAtValid` yields disjoint `ByteSubLens` halves with zero
partial overlap (`[]` zero axioms). -/
theorem dstSplitAt_mut_disjoint_byteSubLenses {s : TrailingSliceSpec}
    {elemAlignLog2 : Nat} {isImmutable : Bool} {totalElems l_len : Nat}
    (hSplit :
      DstSplitAtValid s elemAlignLog2 isImmutable .mut totalElems l_len)
    (allocId : AllocId) (baseOff : Nat) :
    let leftLens :=
      mkFieldSubLens allocId baseOff s.outerAlignLog2 0
        (splitAtPrefixExtent s l_len)
    let rightLens :=
      mkFieldSubLens allocId baseOff elemAlignLog2
        (splitAtSuffixOffset s l_len)
        (splitAtSuffixExtent s totalElems l_len)
    byteLensDisjoint leftLens rightLens = true ∧
      allocSpansOverlapPartial
        leftLens.allocId leftLens.offset leftLens.size
        rightLens.allocId rightLens.offset rightLens.size = false := by
  have hLe := dstSplitAt_mut_disjoint hSplit
  have hDisj :
      byteLensDisjoint
        (mkFieldSubLens allocId baseOff s.outerAlignLog2 0
          (splitAtPrefixExtent s l_len))
        (mkFieldSubLens allocId baseOff elemAlignLog2
          (splitAtSuffixOffset s l_len)
          (splitAtSuffixExtent s totalElems l_len)) = true := by
    apply mkFieldSubLens_disjoint_of_rangesDisjoint
    dsimp only [rangesDisjoint]
    rw [Nat.zero_add, (natBle_iff_le _ _).mpr hLe]
    rfl
  exact ⟨hDisj, allocSpansOverlapPartial_false_of_byteLensDisjoint hDisj⟩

/-- Monotonicity of `isAlignedComp` in the required alignment exponent
(`[]` zero axioms). -/
theorem isAlignedComp_mono_le (a : Allocation) (off : Nat) {e₁ e₂ : Nat}
    (hLe : e₁ ≤ e₂) (hAligned : isAlignedComp a off e₂ = true) :
    isAlignedComp a off e₁ = true := by
  dsimp only [isAlignedComp] at hAligned
  dsimp only [isAlignedComp]
  cases hAl : Nat.ble e₂ a.alignLog2 with
  | false =>
    rw [hAl] at hAligned
    exact Bool.noConfusion hAligned
  | true =>
    rw [hAl] at hAligned
    have hAlLe : e₂ ≤ a.alignLog2 := (natBle_iff_le e₂ a.alignLog2).mp hAl
    have hAl1 : Nat.ble e₁ a.alignLog2 = true :=
      (natBle_iff_le e₁ a.alignLog2).mpr (Nat.le_trans hLe hAlLe)
    have hMod2 : Nat.mod off (Nat.pow 2 e₂) = 0 := natEq_of_beq hAligned
    have hDvd2 : IsDvd (Nat.pow 2 e₂) off := isDvd_of_natMod_eq_zero hMod2
    have hDvd1 : IsDvd (Nat.pow 2 e₁) off :=
      isDvd_trans (isDvd_pow2_of_le hLe) hDvd2
    have hMod1 : Nat.mod off (Nat.pow 2 e₁) = 0 :=
      natMod_eq_zero_of_isDvd hDvd1
    rw [hAl1, hMod1]
    rfl

/-! ## Part IV: Read-Only `ByteSubGetter` and Disjoint Write Commutation -/

/-- Read-only sub-allocation byte getter supporting `.shared`, `.mut`, and
zero-sized `size = 0` aligned places via `Anneal.MirTotal.readBytesComp`. -/
structure ByteSubGetter where
  allocId   : AllocId
  offset    : Nat
  size      : Nat
  alignLog2 : Nat

/-- Demotes a mutable `ByteSubLens` to a read-only `ByteSubGetter`. -/
@[expose] def ByteSubGetter.ofSubLens (L : ByteSubLens) : ByteSubGetter :=
  ⟨L.allocId, L.offset, L.size, L.alignLog2⟩

/-- Extracts the `ByteSubLens` footprint of a `ByteSubGetter`. -/
@[expose] def ByteSubGetter.toSubLens (G : ByteSubGetter) : ByteSubLens :=
  ⟨G.allocId, G.offset, G.size, G.alignLog2⟩

/-- Computable read-only byte-slice read backed by
`Anneal.MirTotal.readBytesComp` (`0` `noncomputable`, `0` `._unsafe_rec`). -/
@[expose] def byteSubGetterRead (G : ByteSubGetter) (m : MemoryState) :
    Option (List AllocByte) :=
  match readBytesComp m ⟨G.allocId, G.offset⟩ G.size G.alignLog2 with
  | .ok bs => some bs
  | .error _ => none

/-- Exact agreement between `byteSubGetterRead` and
`Trusted.MirSemantics.readBytes` (`[]` zero axioms). -/
theorem byteSubGetterRead_eq_mir (G : ByteSubGetter) (m : MemoryState) :
    byteSubGetterRead G m =
      match readBytes m ⟨G.allocId, G.offset⟩ G.size G.alignLog2 with
      | .ok bs => some bs
      | .error _ => none := by
  dsimp only [byteSubGetterRead]
  rw [readBytesComp_eq]

/-- `byteSubGetterRead` succeeds on live, in-bounds, aligned `.shared`
allocations (`[]` zero axioms). -/
theorem byteSubGetterRead_shared_ok (G : ByteSubGetter) (m : MemoryState)
    (a : Allocation)
    (hFind : findAllocationComp G.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hBounds : isInBoundsComp a G.offset G.size = true)
    (hAlign : isAlignedComp a G.offset G.alignLog2 = true) :
    byteSubGetterRead G m = some ((a.bytes.drop G.offset).take G.size) := by
  dsimp only [byteSubGetterRead, readBytesComp]
  rw [hFind]
  dsimp only
  cases hZero : Nat.beq G.size 0 with
  | true =>
    have hSz0 : G.size = 0 := natEq_of_beq hZero
    rw [hSz0, hAlign]
    rfl
  | false =>
    rw [hLive, hBounds, hAlign]
    rfl

/-- `byteSubGetterRead` succeeds with `some []` on any aligned zero-sized
(`size = 0`) place in an existing allocation (`[]` zero axioms). -/
theorem byteSubGetterRead_zst_ok (aid off alignLog2 : Nat) (m : MemoryState)
    (a : Allocation)
    (hFind : findAllocationComp aid m.allocations = some a)
    (hAlign : isAlignedComp a off alignLog2 = true) :
    byteSubGetterRead ⟨aid, off, 0, alignLog2⟩ m = some [] := by
  dsimp only [byteSubGetterRead, readBytesComp]
  rw [hFind]
  dsimp only
  rw [hAlign]
  rfl

private theorem listTake_len_of_le {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => False.elim (Nat.not_succ_le_zero _ h)
  | n + 1, _ :: tl, h =>
    congrArg Nat.succ (listTake_len_of_le n tl (Nat.le_of_succ_le_succ h))

private theorem listDrop_len {α : Type} :
    ∀ (n : Nat) (xs : List α), (xs.drop n).length = xs.length - n
  | 0, _ => rfl
  | n + 1, [] => by
    change 0 = 0 - (n + 1)
    rw [Nat.zero_sub]
  | n + 1, _ :: tl => by
    change (tl.drop n).length = (tl.length + 1) - (n + 1)
    rw [Nat.succ_sub_succ, listDrop_len n tl]

private theorem listSplice_len {α : Type} (off : Nat) (mid xs : List α)
    (h : off + mid.length ≤ xs.length) :
    (xs.take off ++ mid ++ xs.drop (off + mid.length)).length = xs.length := by
  have hOff : off ≤ xs.length :=
    Nat.le_trans (Nat.le_add_right off mid.length) h
  rw [List.length_append, List.length_append, listTake_len_of_le off xs hOff,
    listDrop_len (off + mid.length) xs, natSub_add_cancel h]

private theorem listDrop_nil_mb {α : Type} :
    ∀ n : Nat, ([] : List α).drop n = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem listDrop_add_mb {α : Type} :
    ∀ (a b : Nat) (xs : List α), (xs.drop a).drop b = xs.drop (a + b)
  | 0, _, _ => by
    rw [Nat.zero_add]
    rfl
  | a + 1, b, [] => by
    change ([] : List α).drop b = ([] : List α).drop (a + 1 + b)
    rw [listDrop_nil_mb, listDrop_nil_mb]
  | a + 1, b, _ :: tl => by
    rw [Nat.succ_add]
    exact listDrop_add_mb a b tl

private theorem listDrop_append_ge_mb {α : Type} :
    ∀ (xs ys : List α) (n : Nat),
      xs.length ≤ n → (xs ++ ys).drop n = ys.drop (n - xs.length)
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: tl, ys, n + 1, h => by
    change (tl ++ ys).drop n = ys.drop ((n + 1) - (tl.length + 1))
    rw [Nat.succ_sub_succ]
    exact listDrop_append_ge_mb tl ys n (Nat.le_of_succ_le_succ h)

private theorem listTake_append_exact_mb {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).take xs.length = xs
  | [], _ => rfl
  | hd :: tl, ys => congrArg (List.cons hd) (listTake_append_exact_mb tl ys)

private theorem listTake_take_le_mb {α : Type} :
    ∀ (a b : Nat) (xs : List α), a ≤ b → (xs.take b).take a = xs.take a
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, _ + 1, [], _ => rfl
  | a + 1, b + 1, hd :: tl, h =>
    congrArg (List.cons hd)
      (listTake_take_le_mb a b tl (Nat.le_of_succ_le_succ h))

private theorem listDrop_take_comm_le_mb {α : Type} :
    ∀ (off sz n : Nat) (xs : List α),
      off + sz ≤ n → ((xs.take n).drop off).take sz = (xs.drop off).take sz
  | 0, sz, n, xs, h => by
    rw [Nat.zero_add] at h
    exact listTake_take_le_mb sz n xs h
  | off + 1, _, 0, _, h => by
    rw [Nat.succ_add] at h
    exact False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, _, _ + 1, [], _ => rfl
  | off + 1, sz, n + 1, _ :: tl, h => by
    rw [Nat.succ_add] at h
    exact listDrop_take_comm_le_mb off sz n tl (Nat.le_of_succ_le_succ h)

private theorem listTake_append_of_len_mb {α : Type} (n : Nat)
    (xs ys : List α) (h : xs.length = n) : (xs ++ ys).take n = xs := by
  subst h
  exact listTake_append_exact_mb xs ys

private theorem listDrop_take_splice_disjoint_mb {α : Type}
    (off1 off2 sz2 : Nat) (mid1 xs : List α)
    (h1 : off1 + mid1.length ≤ xs.length)
    (hDisj : (Nat.ble (off1 + mid1.length) off2 ||
      Nat.ble (off2 + sz2) off1) = true) :
    ((xs.take off1 ++ mid1 ++ xs.drop (off1 + mid1.length)).drop off2).take
      sz2 = (xs.drop off2).take sz2 := by
  have hOff1 : off1 ≤ xs.length :=
    Nat.le_trans (Nat.le_add_right off1 mid1.length) h1
  have hPreLen : (xs.take off1 ++ mid1).length = off1 + mid1.length := by
    rw [List.length_append, listTake_len_of_le off1 xs hOff1]
  cases hLeft : Nat.ble (off1 + mid1.length) off2 with
  | true =>
    have hGe : (xs.take off1 ++ mid1).length ≤ off2 := by
      rw [hPreLen]
      exact (natBle_iff_le _ _).mp hLeft
    rw [listDrop_append_ge_mb (xs.take off1 ++ mid1)
          (xs.drop (off1 + mid1.length)) off2 hGe,
        hPreLen, listDrop_add_mb (off1 + mid1.length) _ xs,
        natSub_add_cancel ((natBle_iff_le _ _).mp hLeft)]
  | false =>
    rw [hLeft] at hDisj
    have hRight : off2 + sz2 ≤ off1 := (natBle_iff_le _ _).mp hDisj
    have hTakeLen : (xs.take off1).length = off1 :=
      listTake_len_of_le off1 xs hOff1
    rw [List.append_assoc]
    have hSubTake :
        (xs.take off1 ++ (mid1 ++ xs.drop (off1 + mid1.length))).take off1 =
          xs.take off1 :=
      listTake_append_of_len_mb off1 (xs.take off1) _ hTakeLen
    rw [← listDrop_take_comm_le_mb off2 sz2 off1
          (xs.take off1 ++ (mid1 ++ xs.drop (off1 + mid1.length))) hRight,
        hSubTake]
    exact listDrop_take_comm_le_mb off2 sz2 off1 xs hRight

private theorem bor_false_split {a b : Bool} (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a with
  | true => exact Bool.noConfusion h
  | false => exact ⟨rfl, h⟩

private theorem band_true_split {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

private theorem ite_bool_true_mb {α : Type} {b : Bool} {t e : α}
    (hb : b = true) : (if b then t else e) = t := by
  subst hb
  rfl

private theorem ite_bool_false_mb {α : Type} {b : Bool} {t e : α}
    (hb : b = false) : (if b then t else e) = e := by
  subst hb
  rfl

/-- Disjoint-write commutation for read-only `ByteSubGetter` (`[propext]` only):
any `byteSubLensPut L_mut` on a disjoint mutable lens
(`byteLensDisjoint L_mut G.toSubLens = true`) leaves `byteSubGetterRead G`
unchanged across `.shared`, `.mut`, and zero-sized `size = 0` places. -/
theorem byteSubGetterRead_put_disjoint (L_mut : ByteSubLens) (G : ByteSubGetter)
    (m m' : MemoryState) (bs : List AllocByte)
    (hDisj : byteLensDisjoint L_mut G.toSubLens = true)
    (hPut : byteSubLensPut L_mut m bs = some m') :
    byteSubGetterRead G m' = byteSubGetterRead G m := by
  dsimp only [byteSubLensPut] at hPut
  cases hConj : (Nat.blt 0 L_mut.size && Nat.beq bs.length L_mut.size) with
  | false => rw [hConj] at hPut; nomatch hPut
  | true =>
    rw [hConj] at hPut
    dsimp only at hPut
    have hConjParts := band_true_split hConj
    have hPos : 0 < L_mut.size := (natBlt_iff_lt 0 L_mut.size).mp hConjParts.1
    have hLenEq : bs.length = L_mut.size := natEq_of_beq hConjParts.2
    have hBsNz : Nat.beq bs.length 0 = false := by
      rw [hLenEq]
      cases hSz : L_mut.size with
      | zero => rw [hSz] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
      | succ _ => rfl
    dsimp only [writeBytesComp] at hPut
    cases hFind : findAllocationComp L_mut.allocId m.allocations with
    | none => rw [hFind] at hPut; nomatch hPut
    | some a =>
      rw [hFind] at hPut
      dsimp only at hPut
      rw [hBsNz, ite_bool_false_mb rfl] at hPut
      cases hGuard : (!a.live || !isInBoundsComp a L_mut.offset bs.length ||
          !isAlignedComp a L_mut.offset L_mut.alignLog2) with
      | true => rw [ite_bool_true_mb hGuard] at hPut; nomatch hPut
      | false =>
        rw [ite_bool_false_mb hGuard] at hPut
        have hG1 := bor_false_split hGuard
        have hG2 := bor_false_split hG1.1
        have hBoundsBs : isInBoundsComp a L_mut.offset bs.length = true := by
          cases hb : isInBoundsComp a L_mut.offset bs.length with
          | true => rfl
          | false => rw [hb] at hG2; exact Bool.noConfusion hG2.2
        have hAllocId : a.allocId = L_mut.allocId :=
          findAllocationComp_allocId L_mut.allocId m.allocations a hFind
        let bytes1 :=
          a.bytes.take L_mut.offset ++ bs ++
            a.bytes.drop (L_mut.offset + bs.length)
        let a1 : Allocation := { a with bytes := bytes1 }
        have hM' :
            m' = { m with
              allocations := replaceAllocationComp a1 m.allocations } :=
          @Mutability.casesOn
            (fun mu =>
              (match match mu with
                | .shared => Except.error FaultKind.undefined
                | .mut =>
                  Except.ok { m with
                    allocations := replaceAllocationComp
                      (Allocation.mk a.allocId a.alignLog2 mu bytes1 a.live)
                      m.allocations } with
                | .ok mx => some mx
                | .error _ => none) = some m' →
              m' = { m with
                allocations := replaceAllocationComp
                  (Allocation.mk a.allocId a.alignLog2 mu bytes1 a.live)
                  m.allocations })
            a.mutability
            (fun hBad => by nomatch hBad)
            (fun hOk => by injection hOk with hEq; exact hEq.symm)
            hPut
        dsimp only [byteSubGetterRead, readBytesComp]
        cases hIdEq : Nat.beq L_mut.allocId G.allocId with
        | false =>
          have hNeId : Nat.beq a1.allocId G.allocId = false := by
            dsimp only [a1]
            rw [hAllocId]
            exact hIdEq
          have hFindG :
              findAllocationComp G.allocId m'.allocations =
                findAllocationComp G.allocId m.allocations := by
            rw [hM']
            exact findAllocationComp_replace_ne G.allocId m.allocations a1 hNeId
          rw [hFindG]
        | true =>
          have hIdG : L_mut.allocId = G.allocId := natEq_of_beq hIdEq
          have hDisjRange :
              rangesDisjoint L_mut.offset L_mut.size G.offset G.size =
                true := by
            dsimp only [byteLensDisjoint, ByteSubGetter.toSubLens] at hDisj
            rw [hIdEq] at hDisj
            exact hDisj
          have hFind1' :
              findAllocationComp G.allocId m'.allocations = some a1 := by
            rw [← hIdG, hM']
            dsimp only
            rw [← hAllocId]
            exact findAllocationComp_replace_same m.allocations a a1
              (by rw [hAllocId]; exact hFind) rfl
          have hFindOrig :
              findAllocationComp G.allocId m.allocations = some a := by
            rw [← hIdG]
            exact hFind
          rw [hFind1', hFindOrig]
          dsimp only
          cases hZeroG : Nat.beq G.size 0 with
          | true => rfl
          | false =>
            have hBoundsLe : L_mut.offset + bs.length ≤ a.bytes.length :=
              (natBle_iff_le _ _).mp hBoundsBs
            have hLenBytes1 : bytes1.length = a.bytes.length :=
              listSplice_len L_mut.offset bs a.bytes hBoundsLe
            have hInBG :
                isInBoundsComp a1 G.offset G.size =
                  isInBoundsComp a G.offset G.size := by
              dsimp only [isInBoundsComp, a1]
              rw [hLenBytes1]
            rw [hInBG]
            have hAlEq :
                isAlignedComp a1 G.offset G.alignLog2 =
                  isAlignedComp a G.offset G.alignLog2 := rfl
            have hLiveEq : a1.live = a.live := rfl
            rw [hAlEq, hLiveEq]
            cases (!a.live || !isInBoundsComp a G.offset G.size ||
                !isAlignedComp a G.offset G.alignLog2) with
            | true => rfl
            | false =>
              dsimp only [a1]
              have hDisjBs :
                  (Nat.ble (L_mut.offset + bs.length) G.offset ||
                    Nat.ble (G.offset + G.size) L_mut.offset) = true := by
                rw [hLenEq]
                exact hDisjRange
              rw [listDrop_take_splice_disjoint_mb L_mut.offset G.offset G.size
                bs a.bytes hBoundsLe hDisjBs]

/-- Sample `1`-aligned (`#[repr(C, packed)]`) `9`-byte mutable allocation. -/
@[expose] def packedOuterAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := List.replicate 9 (.init 0 none)
    live := true }

/-- Sample `MemoryState` containing `packedOuterAlloc`. -/
@[expose] def packedOuterMem : MemoryState :=
  { nextAllocId := 2, allocations := [packedOuterAlloc] }

/-- Packed field guard (`[]` zero axioms): accessing a `4`-byte field at offset
`1` inside a `1`-aligned packed allocation is in bounds (`allocCoversRange` and
`isInBounds` hold), fails `isAligned` and `byteSubLensGet` under
aligned `accessAlignLog2 = 2` (`&mut u32`), and succeeds under unaligned
`accessAlignLog2 = 0` (`ptr::read_unaligned`). -/
theorem packed_field_forbids_aligned_ref_yet_allows_unaligned :
    allocCoversRange (allocToSparseAlloc packedOuterAlloc) 1 4 = true ∧
    isInBounds packedOuterAlloc 1 4 = true ∧
    isAligned packedOuterAlloc 1 2 = false ∧
    isAligned packedOuterAlloc 1 0 = true ∧
    byteSubLensGet (mkFieldSubLens 1 0 2 1 4) packedOuterMem = none ∧
    byteSubLensGet (mkFieldSubLens 1 0 0 1 4) packedOuterMem =
      some (List.replicate 4 (.init 0 none)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part V: `GaloisCodec` and `SafeTwin` Representation Bridges -/

/-- Lifts a fixed-size `Anneal.GaloisCodec.ByteCodec V` to its spatial
`Geometry Empty` without duplicating codec or validity machinery. -/
@[expose] def codecGeometry {V : Type}
    (c : Anneal.GaloisCodec.ByteCodec V) (alignLog2 : Nat) : Geometry Empty :=
  sizedGeometry c.byteSize alignLog2

/-- Equal-size `CodecIntoBytes` source and `CodecFromBytes` target yield both
`Anneal.GaloisCodec.CodecTransmuteTotal` and matching `codecGeometry` extents
(`[]` zero axioms). -/
theorem codecTransmute_and_geometry_extent {A B : Type}
    (ca : Anneal.GaloisCodec.ByteCodec A)
    (cb : Anneal.GaloisCodec.ByteCodec B)
    (alA alB : Nat)
    (hSize : ca.byteSize = cb.byteSize)
    (hIB : Anneal.GaloisCodec.CodecIntoBytes ca)
    (hFB : Anneal.GaloisCodec.CodecFromBytes cb) :
    Anneal.GaloisCodec.CodecTransmuteTotal ca cb ∧
      (codecGeometry ca alA).extent = (codecGeometry cb alB).extent :=
  ⟨Anneal.GaloisCodec.transmute_total_of_intoBytes_fromBytes hSize hIB hFB,
   hSize⟩

/-- Connects `Anneal.SafeTwin.iterSteps` stride-`n` address progression
directly to `arrayGeometry` element byte offsets (`[]` zero axioms). -/
theorem safeTwin_iterSteps_elemOffset (elemSize : Nat) :
    ∀ (n baseOff : Nat),
      Anneal.SafeTwin.iterSteps (fun off => off + elemSize) n baseOff =
        baseOff + n * elemSize
  | 0, baseOff => by
    rw [Nat.zero_mul, Nat.add_zero]
    rfl
  | n + 1, baseOff => by
    change Anneal.SafeTwin.iterSteps (fun off => off + elemSize) n
        (baseOff + elemSize) = baseOff + (n + 1) * elemSize
    rw [safeTwin_iterSteps_elemOffset elemSize n (baseOff + elemSize),
      Nat.add_assoc baseOff elemSize (n * elemSize),
      Nat.add_comm elemSize (n * elemSize),
      ← Nat.succ_mul n elemSize]

end Anneal.RepAlgebra

end
