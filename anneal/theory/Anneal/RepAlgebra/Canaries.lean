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
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Memory
public import Anneal.MirTotal.Ops
public import Anneal.ByteSubLens.Lens
public import Anneal.SepAC.RangeSpan
public import Anneal.RepAlgebra

public section

/-!
# Positive and Negative Oracle Canaries (`Anneal.RepAlgebra.Canaries`)

Decoupled canary suite exercising all five layout, alignment, subobject-bounds,
partial-overlap, zero-sized-type, and pointer-cast failure modes alongside
first-customer `zerocopy::DstLayout` and `zerocopy::SplitAt` witnesses:

1. **`canary_stack_bump16_alignment_oracle`:**
   Refutes concrete bump-16 address checks (`4096 % 8 == 0`) on an under-aligned
   `1`-byte stack local (`declAlignLog2 = 0`) accessed at `8`-byte alignment
   (`accessAlignLog2 = 3`), pairing the failure with an explicit ABI-legal
   concrete counterexample (`misalignedBaseWitness 0 0 3 = 1`) and positive
   `alignas(8)` local alignment across all `8`-byte-aligned base addresses.
2. **`canary_projected_subobject_bounds_oracle`:**
   Rejects projected place accesses crossing subobject bounds (`[0, 16)` read
   through `[0, 8)` field subobject or `[4, 12)` underflowing `[8, 16)`), while
   accepting contained disjoint field accesses (`mkFieldSubLens`).
3. **`canary_packed_scalar_partial_overlap_oracle`:**
   Detects partial byte overlap (`[0, 8)` vs. `[4, 12)` sharing byte `4` and
   differing on byte `0`) on packed-struct scalar assignments while accepting
   exact self-assignment (`[0, 8)` vs. `[0, 8)`), disjoint spans, and `0`-byte
   ZST spans.
4. **`canary_zst_one_past_end_and_arith_oracle`:**
   Distinguishes valid one-past-the-end pointer range
   (`subobjectContainsRange` returns `true`) from illegal one-past-the-end ZST
   dereference (`strictDerefInSubobject` returns `false`), rejects out-of-bounds
   ZST element offsets (`arrayOffsetInBounds 4 0 0 100 = none`), and enforces
   `ValidGeometry` `off = 0` at `extent = 0`.
5. **`canary_ptrCast_alignment_oracle`:**
   Rejects misaligned pointer casts (`(int32_t *)(c + 1)` and `(int32_t *)&c[0]`
   on a `1`-byte-aligned local at bump address `4096`), while admitting aligned
   provenance casts, `char *` (`targetAlignLog2 = 0`) casts, and `NULL` casts.
6. **`canary_zerocopy_dstLayout_and_splitAt`:**
   Verifies `zerocopy/src/layout.rs` (`Foo` and nested packed `Outer`) and
   `zerocopy/src/split_at.rs` (`Packet<[u8]>` at `l_len = 4` vs. `l_len = 3` and
   `U32TailU32`) end to end, including disjoint mutable `ByteSubLens`es and
   commuting `ByteSubGetter` reads.

All definitions are computable (`0` `noncomputable`, `0` `._unsafe_rec`), and
every theorem compiles using at most `[propext]`.
-/

namespace Anneal.RepAlgebra.Canaries

open Trusted.MirAst Trusted.MirSemantics
open Anneal.MirTotal Anneal.ByteSubLens Anneal.SepAC Anneal.RepAlgebra

/-! ## Canary 1: Under-Aligned Stack Local vs. Concrete Bump-16 Base Address -/

/-- `1`-byte-aligned `16`-byte stack allocation (`uint8_t buf[16]`). -/
@[expose] def underAlignedStackAlloc : Allocation :=
  { allocId := 10
    alignLog2 := 0
    mutability := .mut
    bytes := List.replicate 16 (.init 0 none)
    live := true }

/-- `8`-byte-aligned `16`-byte stack allocation (`alignas(8) uint8_t buf[16]`).
-/
@[expose] def aligned8StackAlloc : Allocation :=
  { allocId := 11
    alignLog2 := 3
    mutability := .mut
    bytes := List.replicate 16 (.init 0 none)
    live := true }

/-- Oracle 1 (`[]` zero axioms): concrete bump-16 placement at `4096` hides an
over-aligned `8`-byte access to a `1`-byte-aligned local
(`concreteAddrAligned 4096 3 = true`), whereas
`symbolicOffsetAlignOk 0 0 3 = false` and `Trusted.MirSemantics.isAligned`
reject it, backed by explicit ABI-legal counterexample
`misalignedBaseWitness 0 0 3 = 1`. Conversely, an `8`-byte-aligned local
(`declAlignLog2 = 3`) satisfies alignment across all `8`-byte-aligned base
addresses. -/
theorem canary_stack_bump16_alignment_oracle :
    concreteAddrAligned (4096 + 0) 3 = true ∧
    symbolicOffsetAlignOk 0 0 3 = false ∧
    isAligned underAlignedStackAlloc 0 3 = false ∧
    misalignedBaseWitness 0 0 3 = 1 ∧
    IsDvd (Nat.pow 2 0) (misalignedBaseWitness 0 0 3) ∧
    concreteAddrAligned (misalignedBaseWitness 0 0 3 + 0) 3 = false ∧
    symbolicOffsetAlignOk 0 5 0 = true ∧
    symbolicOffsetAlignOk 3 0 3 = true ∧
    symbolicOffsetAlignOk 3 8 3 = true ∧
    isAligned aligned8StackAlloc 8 3 = true ∧
    (∀ baseAddr : Nat,
      IsDvd (Nat.pow 2 3) baseAddr →
      IsDvd (Nat.pow 2 3) (baseAddr + 8)) := by
  have hRefute := misalignedBaseWitness_refutes (declAlignLog2 := 0)
    (relOff := 0) (accessAlignLog2 := 3) rfl
  have hAllBases :=
    (symbolicOffsetAlignOk_iff_all_aligned_bases 3 8 3).mp rfl
  exact ⟨rfl, rfl, rfl, rfl, hRefute.1, hRefute.2, rfl, rfl, rfl, rfl,
    hAllBases⟩

/-! ## Canary 2: Projected Place Crossing Subobject Bounds -/

/-- Oracle 2 (`[]` zero axioms): models `struct TA` with two `int32_t[2]`
fields (`extent = 16`, field `a` at `[0, 8)`, field `b` at `[8, 16)`):
- Negative: reading/writing `16` bytes at `0` fits the whole allocation
  (`subobjectContainsRange 0 16 0 16 = true`) yet crosses `a`'s subobject
  bounds (`subobjectContainsRange 0 8 0 16 = false`,
  `resolvedPlaceMatchesAccess 4 2 16 2 = false`), and `[4, 12)` underflows `b`'s
  start (`subobjectContainsRange 8 8 4 8 = false`).
- Positive: `a[0]` (`[0, 4)`) and `a[1]` (`[4, 8)`) stay inside `[0, 8)` and
  form contained, disjoint `ByteSubLens`es. -/
theorem canary_projected_subobject_bounds_oracle :
    subobjectContainsRange 0 16 0 16 = true ∧
    subobjectContainsRange 0 8 0 16 = false ∧
    resolvedPlaceMatchesAccess 4 2 16 2 = false ∧
    subobjectContainsRange 8 8 4 8 = false ∧
    subobjectContainsRange 0 8 0 4 = true ∧
    subobjectContainsRange 0 8 4 4 = true ∧
    resolvedPlaceMatchesAccess 4 2 4 2 = true ∧
    subLensContained (mkFieldSubLens 1 0 2 0 4) ⟨1, 0, 8, 2⟩ = true ∧
    subLensContained (mkFieldSubLens 1 0 2 4 4) ⟨1, 0, 8, 2⟩ = true ∧
    byteLensDisjoint
      (mkFieldSubLens 1 0 2 0 4) (mkFieldSubLens 1 0 2 4 4) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Canary 3: Packed-Struct Scalar Partial Overlap vs. Exact/Disjoint -/

/-- Oracle 3 (`[]` zero axioms): models `uint8_t buf[12]` reinterpreted via
packed `Q { uint64_t x; uint32_t tail; }` (`x` at `[0, 8)`) and packed
`R { uint32_t head; uint64_t y; }` (`y` at `[4, 12)`):
- Negative: scalar `uint64_t` assignment `[0, 8) := [4, 12)` flags
  `spansOverlapPartial 0 8 4 8 = true` and
  `allocSpansOverlapPartial 1 0 8 1 4 8 = true` (sharing byte `4` while
  differing on byte `0`).
- Positive: exact self-assignment `[0, 8) := [0, 8)`, disjoint `[0, 4)` vs.
  `[4, 12)`, distinct allocations, and `0`-byte ZST spans all evaluate to
  `false`. -/
theorem canary_packed_scalar_partial_overlap_oracle :
    spansOverlapPartial 0 8 4 8 = true ∧
    allocSpansOverlapPartial 1 0 8 1 4 8 = true ∧
    (inByteSpan 0 8 4 ∧ inByteSpan 4 8 4) ∧
    (inByteSpan 0 8 0 ∧ ¬ inByteSpan 4 8 0) ∧
    spansExactMatch 0 8 0 8 = true ∧
    spansOverlapPartial 0 8 0 8 = false ∧
    spansOverlapPartial 0 4 4 8 = false ∧
    allocSpansOverlapPartial 1 0 8 2 4 8 = false ∧
    spansOverlapPartial 4 0 0 8 = false := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨(natBle_iff_le 0 4).mp rfl, (natBlt_iff_lt 4 8).mp rfl⟩,
           ⟨(natBle_iff_le 4 4).mp rfl, (natBlt_iff_lt 4 12).mp rfl⟩⟩
  · refine ⟨⟨Nat.zero_le 0, (natBlt_iff_lt 0 8).mp rfl⟩, fun ⟨hGe4, _⟩ => ?_⟩
    exact Nat.not_succ_le_zero 3 hGe4

/-! ## Canary 4: Zero-Sized One-Past-The-End Deref and Pointer Arithmetic -/

/-- Invalid ZST geometry placing a field at offset `1` inside `extent = 0`. -/
@[expose] def invalidZstGeom : Geometry Unit :=
  { extent := 0, alignLog2 := 0, offsetOf := fun _ => some 1 }

/-- Valid ZST geometry placing a field at offset `0` inside `extent = 0`. -/
@[expose] def validZstGeom : Geometry Unit :=
  { extent := 0, alignLog2 := 0, offsetOf := fun _ => some 0 }

/-- Oracle 4 (`[]` zero axioms):
- Negative: at one-past-the-end offset `4` of `[0, 4)` (or offset `0` of empty
  `[0, 0)`), `subobjectContainsRange` allows forming the pointer (`true`), while
  `strictDerefInSubobject` rejects dereferencing it (`false`); out-of-bounds
  offset `5` fails `subobjectContainsRange`,
  `arrayOffsetInBounds 4 0 0 100 = none` and
  `arrayOffsetInBounds 4 0 0 (Int.negSucc 0) = none` block out-of-bounds
  element steps despite `elemSize = 0`, and `¬ ValidGeometry invalidZstGeom`
  rejects positive offsets in `extent = 0`.
- Positive: ZST field at offset `0` inside `[0, 4)` passes
  `strictDerefInSubobject`, `arrayOffsetInBounds 4 0 0 4 = some 0` allows
  one-past-the-end pointer formation while `elemDerefIndexInBounds 4 4 = false`
  and `elemDerefIndexInBounds 4 3 = true` guard dereference, and
  `ValidGeometry validZstGeom` holds. -/
theorem canary_zst_one_past_end_and_arith_oracle :
    subobjectContainsRange 0 4 4 0 = true ∧
    strictDerefInSubobject 0 4 4 0 = false ∧
    subobjectContainsRange 0 0 0 0 = true ∧
    strictDerefInSubobject 0 0 0 0 = false ∧
    subobjectContainsRange 0 4 5 0 = false ∧
    allocCoversRange denseSampleAlloc 5 0 = false ∧
    arrayOffsetInBounds 4 0 0 100 = none ∧
    arrayOffsetInBounds 4 0 0 (Int.negSucc 0) = none ∧
    ¬ ValidGeometry invalidZstGeom ∧
    strictDerefInSubobject 0 4 0 0 = true ∧
    byteSubGetterRead ⟨1, 0, 0, 0⟩ packedOuterMem = some [] ∧
    arrayOffsetInBounds 4 0 0 4 = some 0 ∧
    elemDerefIndexInBounds 4 4 = false ∧
    elemDerefIndexInBounds 4 3 = true ∧
    ValidGeometry validZstGeom := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
    rfl, rfl, rfl, rfl, rfl, ⟨fun _ off h => ?_⟩⟩
  · exact not_validGeometry_zst_pos_offset (d := ()) rfl rfl
  · injection h with hEq
    subst hEq
    exact Nat.zero_le 0

/-! ## Canary 5: Symbolic `ptrCast` Target Alignment Oracle -/

/-- Oracle 5 (`[]` zero axioms):
- Negative: casting `c + 1` (`declAlignLog2 = 2, relOff = 1`) to `int32_t *`
  (`targetAlignLog2 = 2`) fails (`ptrCastValid = false`); casting `&c[0]` on a
  `1`-byte-aligned stack local (`declAlignLog2 = 0, relOff = 0`) at concrete
  bump address `4096` to `int32_t *` also fails (`concreteAddrAligned 4096 2`
  is `true` yet `ptrCastValid (some (0, 0)) 4096 2 = false`); and casting an
  unverified provenance-free non-null address to `int32_t *` fails closed.
- Positive: aligned provenance cast `(some (2, 4)) -> targetAlignLog2 = 2`,
  `char *` casts (`targetAlignLog2 = 0`), and `NULL` casts (`none, 0`) all
  succeed. -/
theorem canary_ptrCast_alignment_oracle :
    ptrCastOffsetAligned 2 1 2 = false ∧
    ptrCastValid (some (2, 1)) 4097 2 = false ∧
    concreteAddrAligned 4096 2 = true ∧
    ptrCastOffsetAligned 0 0 2 = false ∧
    ptrCastValid (some (0, 0)) 4096 2 = false ∧
    ptrCastValid none 4096 2 = false ∧
    ptrCastValid (some (2, 4)) 4100 2 = true ∧
    ptrCastValid (some (0, 3)) 4099 0 = true ∧
    ptrCastValid none 4099 0 = true ∧
    ptrCastValid none 0 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Canary 6: First-Customer `zerocopy` `DstLayout` and `SplitAt` -/

/-- `#[repr(C, align(2))] struct Foo { header: u16, tag: u8, tail: [u8] }`
from `zerocopy/src/layout.rs:159-168`: `offset = 3`, `sizeBase = 2`,
`sizeAlign = 2`, `sizePhase = 1`. -/
@[expose] def zerocopyFooSpec : TrailingSliceSpec :=
  { outerAlignLog2 := 1
    offset := 3
    elemSize := 1
    sizeBase := 2
    sizeAlignLog2 := 1
    sizePhase := 1 }

/-- `#[repr(C, align(2))] struct Packet { length: u16, body: [u8] }` from
`zerocopy/src/split_at.rs:599-629`: `offset = 2`, `sizeBase = 2`,
`sizeAlign = 2`, `sizePhase = 0`. -/
@[expose] def zerocopyPacketSpec : TrailingSliceSpec :=
  { outerAlignLog2 := 1
    offset := 2
    elemSize := 1
    sizeBase := 2
    sizeAlignLog2 := 1
    sizePhase := 0 }

/-- `#[repr(C)] struct U32TailU32 { hdr: u32, tail: [u32] }`: statically zero
dynamic padding across all element counts `n`. -/
@[expose] def u32TailU32Spec : TrailingSliceSpec :=
  { outerAlignLog2 := 2
    offset := 4
    elemSize := 4
    sizeBase := 4
    sizeAlignLog2 := 2
    sizePhase := 0 }

theorem zerocopyFooSpec_valid : ValidTrailingSliceSpec zerocopyFooSpec :=
  ⟨Nat.zero_lt_succ 0, Nat.le_refl 1, Nat.succ_lt_succ (Nat.zero_lt_succ 0),
   isDvd_refl 2, Nat.le_refl 3⟩

theorem zerocopyPacketSpec_valid : ValidTrailingSliceSpec zerocopyPacketSpec :=
  ⟨Nat.zero_lt_succ 0, Nat.le_refl 1, Nat.zero_lt_succ 1,
   isDvd_refl 2, Nat.le_refl 2⟩

theorem u32TailU32Spec_valid : ValidTrailingSliceSpec u32TailU32Spec :=
  ⟨Nat.zero_lt_succ 3, Nat.le_refl 2, Nat.zero_lt_succ 3,
   isDvd_refl 4, Nat.le_refl 4⟩

theorem u32TailU32Spec_zero_padding (n : Nat) :
    paddingForElems u32TailU32Spec n = 0 := by
  unfold paddingForElems evalTrailingSliceSize u32TailU32Spec
    TrailingSliceSpec.sizeAlign
  dsimp only
  rw [Nat.zero_add]
  have hDvd : IsDvd 4 (n * 4) := ⟨n, Nat.mul_comm n 4⟩
  rw [alignUp_eq_self_of_dvd (Nat.zero_lt_succ 3) hDvd, Nat.sub_self]

/-- Sample `12`-byte `2`-aligned mutable `MemoryState` backing a `9`-byte-body
`Packet<[u8]>` (`evalTrailingSliceSize zerocopyPacketSpec 9 = 12`). -/
@[expose] def zerocopyPacketMem : MemoryState :=
  { nextAllocId := 2
    allocations :=
      [ { allocId := 1
          alignLog2 := 1
          mutability := .mut
          bytes := List.replicate 12 (.init 5 none)
          live := true } ] }

/-- First-customer `zerocopy` `DstLayout` & `SplitAt` canary (`[propext]` only):
- `Foo` (`zerocopy/src/layout.rs:159-168`): `evalTrailingSliceSize = 4` at `0`
  elements (`1` trailing padding byte), `0` padding at `1` element, and
  cancelled `padding_for_elems` agreement across all `elems : Nat`.
- `Packet<[u8]>` (`zerocopy/src/split_at.rs:599-629`, `totalElems = 9`):
  - `l_len = 4` passes `via_runtime_check` for `.mut`, producing disjoint
    `ByteSubLens` halves `[0, 6)` and `[6, 11)` (`allocSpansOverlapPartial` is
    `false`) whose `byteSubGetterRead` commutes with `byteSubLensPut`;
  - `l_len = 3` has `paddingForElems = 1`, partially overlaps `[0, 6)` and
    `[5, 11)` (`spansOverlapPartial 0 6 5 6 = true`), refutes `.mut`
    `DstSplitAtValid`, and succeeds on `.shared` via `via_immutable`.
- `U32TailU32` (`via_no_dynamic_padding`) and nested `#[repr(C, packed)] Outer`
  (`nested_packed_dst_eq_trailing_slice_layout`). -/
theorem canary_zerocopy_dstLayout_and_splitAt :
    evalTrailingSliceSize zerocopyFooSpec 0 = 4 ∧
    paddingForElems zerocopyFooSpec 0 = 1 ∧
    paddingForElems zerocopyFooSpec 1 = 0 ∧
    (∀ elems : Nat,
      paddingForElems zerocopyFooSpec elems =
        zerocopyPaddingForElems zerocopyFooSpec elems) ∧
    DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 4 ∧
    paddingForElems zerocopyPacketSpec 3 = 1 ∧
    spansOverlapPartial
      0 (splitAtPrefixExtent zerocopyPacketSpec 3)
      (splitAtSuffixOffset zerocopyPacketSpec 3)
      (splitAtSuffixExtent zerocopyPacketSpec 9 3) = true ∧
    ¬ DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 3 ∧
    DstSplitAtValid zerocopyPacketSpec 0 true .shared 9 3 ∧
    (∀ totalElems l_len : Nat, l_len ≤ totalElems →
      DstSplitAtValid u32TailU32Spec 2 true .mut totalElems l_len) ∧
    (∀ elems : Nat,
      evalOuterPackedRecursive elems =
        evalTrailingSliceSize outerPackedTrailingSpec elems) ∧
    (∀ m' : MemoryState,
      byteSubLensPut (mkFieldSubLens 1 0 1 0 6) zerocopyPacketMem
        (List.replicate 6 (.init 9 none)) = some m' →
      byteSubGetterRead ⟨1, 6, 5, 0⟩ m' =
        byteSubGetterRead ⟨1, 6, 5, 0⟩ zerocopyPacketMem) := by
  have hSplit4 : DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 4 :=
    dstSplitAt_via_runtime_check zerocopyPacketSpec 0 true .mut 9 4
      zerocopyPacketSpec_valid ((natBle_iff_le 4 9).mp rfl)
      (isDvd_one_left 2) (isDvd_one_left 1) (Nat.zero_le 1) rfl
  have hNoMut3 : ¬ DstSplitAtValid zerocopyPacketSpec 0 true .mut 9 3 := by
    intro hBad
    have hDisj := dstSplitAt_mut_disjoint hBad
    have hPad0 :=
      (splitAt_disjoint_iff_padding_zero zerocopyPacketSpec
        zerocopyPacketSpec_valid 3).mp hDisj
    change (1 : Nat) = 0 at hPad0
    exact Nat.noConfusion hPad0
  have hImm3 : DstSplitAtValid zerocopyPacketSpec 0 true .shared 9 3 :=
    dstSplitAt_via_immutable zerocopyPacketSpec 0 true 9 3
      zerocopyPacketSpec_valid ((natBle_iff_le 3 9).mp rfl)
      (isDvd_one_left 2) (isDvd_one_left 1) (Nat.zero_le 1) rfl
  have hNoDyn :
      ∀ totalElems l_len : Nat, l_len ≤ totalElems →
        DstSplitAtValid u32TailU32Spec 2 true .mut totalElems l_len :=
    fun totalElems l_len hLen =>
      dstSplitAt_via_no_dynamic_padding u32TailU32Spec 2 true .mut
        totalElems l_len u32TailU32Spec_valid hLen
        (isDvd_refl 4) (isDvd_refl 4) (Nat.le_refl 2)
        u32TailU32Spec_zero_padding
  refine ⟨rfl, rfl, rfl,
    paddingForElems_eq_zerocopyPaddingForElems zerocopyFooSpec
      zerocopyFooSpec_valid,
    hSplit4, rfl, rfl, hNoMut3, hImm3, hNoDyn,
    nested_packed_dst_eq_trailing_slice_layout,
    fun m' hPut =>
      byteSubGetterRead_put_disjoint (mkFieldSubLens 1 0 1 0 6)
        ⟨1, 6, 5, 0⟩ zerocopyPacketMem m' _ rfl hPut⟩

end Anneal.RepAlgebra.Canaries

end
