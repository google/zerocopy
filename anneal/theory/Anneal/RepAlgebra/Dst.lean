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
public import Init.SimpLemmas
public import Anneal.RepAlgebra.Core
public import Anneal.RepAlgebra.RoundUp

public section

/-!
# Dynamic-Size Types, `DstLayoutSpec`, and `SplitAt` Geometry (`Dst`)

Computable evaluators and zero-axiom (`[]`) layout theorems for
`zerocopy::DstLayout`, `zerocopy::TrailingSliceLayout`, `zerocopy::SplitAt`,
and `dyn Trait` vtable geometry:

1. **Trailing-slice DST layout (`TrailingSliceSpec`, `ValidTrailingSliceSpec`,
   `DstLayoutSpec`):**
   - `validTrailingSlice_contains_slice`: `s.offset + elems * s.elemSize` is at
     most `evalTrailingSliceSize s elems` across all `elems : Nat`, ensuring
     `paddingForElems` (`TrailingSliceLayout::padding_for_elems`) never
     underflows.
   - `paddingForElems_eq_cancelled_formula`: proves exact agreement with
     `zerocopy`'s `(size_base + size_phase - offset) + rounding_padding`
     cancelled formula (`zerocopy/src/layout.rs`).
   - `outerAlign_dvd_evalTrailingSliceSize`: proves `s.outerAlign` divides
     `evalTrailingSliceSize s elems` (`CastType::Suffix` alignment).
   - `nested_packed_dst_eq_trailing_slice_layout`: universal equivalence for
     `#[repr(C, packed)] Outer` wrapping an aligned inner DST.
2. **`zerocopy::SplitAt` prefix/suffix geometry (`DstSplitAtValid`):**
   - Proves prefix containment, suffix containment, suffix element alignment,
     the exact `paddingForElems = 0` disjointness characterization, and all
     four `zerocopy/src/split_at.rs` soundness arms (`via_no_dynamic_padding`,
     `via_runtime_check`, `via_into_bytes`, and `via_immutable`).
3. **C flexible-array-member separation, uninhabited geometry, and `dyn Trait`
   vtable alignment propagation (`ValidatedVtableGeom`).**

All definitions are computable (`0` `noncomputable`, `0` `._unsafe_rec`), and
every theorem compiles with zero axioms (`[]`).
-/

namespace Anneal.RepAlgebra

/-! ## Part I: `DstLayoutSpec` and `TrailingSliceSpec` Evaluators -/

/-- Full `zerocopy::DstLayout` descriptor (`zerocopy/src/layout.rs:34-42`)
field-for-field: `layout` encodes `(align, size_info)` (`SizeInfo::Sized` vs.
`SizeInfo::SliceDst`, `zerocopy/src/layout.rs:47-50`), paired with
`staticallyShallowUnpadded` (`DstLayout::statically_shallow_unpadded`,
`zerocopy/src/layout.rs:41`). -/
structure DstFullLayoutSpec where
  layout                    : DstLayoutSpec
  staticallyShallowUnpadded : Bool

/-- `g.alignBytes = 2^g.alignLog2` is strictly positive (`[]` zero axioms). -/
theorem geom_alignBytes_pos {D : Type} (g : Geometry D) : 0 < g.alignBytes :=
  pow2_pos g.alignLog2

/-- Computable size evaluator for `TrailingSliceSpec` at `elems` trailing
elements (`zerocopy/src/layout.rs:193, 439-441`, `0` `._unsafe_rec`). -/
@[expose] def evalTrailingSliceSize (s : TrailingSliceSpec) (elems : Nat) :
    Nat :=
  s.sizeBase + alignUp (s.sizePhase + elems * s.elemSize) s.sizeAlign

/-- Trailing padding bytes beyond `s.offset + elems * s.elemSize`, matching
`TrailingSliceLayout::padding_for_elems`'s postcondition specification
(`zerocopy/src/layout.rs:352-359`). -/
@[expose] def paddingForElems (s : TrailingSliceSpec) (elems : Nat) : Nat :=
  evalTrailingSliceSize s elems - (s.offset + elems * s.elemSize)

/-- Exact modular reduction body of
`zerocopy::TrailingSliceLayout::padding_for_elems`
(`zerocopy/src/layout.rs:360-415`): reduces `elem_size` and
`elems * elem_remainder` modulo `size_align` before computing `rounding_padding`
and adding `size_base + size_phase - offset`. -/
@[expose] def zerocopyPaddingForElems (s : TrailingSliceSpec) (elems : Nat) :
    Nat :=
  let elemRemainder := Nat.mod s.elemSize s.sizeAlign
  let trailingRemainder := Nat.mod (elems * elemRemainder) s.sizeAlign
  let roundingInput := s.sizePhase + trailingRemainder
  let roundingPadding := alignUp roundingInput s.sizeAlign - roundingInput
  (s.sizeBase + s.sizePhase - s.offset) + roundingPadding

/-- Computable total extent evaluator for `DstLayoutSpec`. -/
@[expose] def evalDstExtent (d : DstLayoutSpec) (elems : Nat) : Nat :=
  match d with
  | .sized size _ => size
  | .sliceDst s => evalTrailingSliceSize s elems

/-- Outer alignment exponent (`alignLog2`) of a `DstLayoutSpec`. -/
@[expose] def evalDstAlignLog2 (d : DstLayoutSpec) : Nat :=
  match d with
  | .sized _ alignLog2 => alignLog2
  | .sliceDst s => s.outerAlignLog2

/-- Under `ValidTrailingSliceSpec s`, the trailing slice
`[offset, offset + elems * elemSize)` fits inside `evalTrailingSliceSize` at
`elems` for every `elems : Nat` (`[]` zero axioms), guaranteeing
`paddingForElems` never underflows. -/
theorem validTrailingSlice_contains_slice (s : TrailingSliceSpec)
    (hs : ValidTrailingSliceSpec s) (elems : Nat) :
    s.offset + elems * s.elemSize ≤ evalTrailingSliceSize s elems := by
  unfold evalTrailingSliceSize
  have hPos : 0 < s.sizeAlign := pow2_pos s.sizeAlignLog2
  have hGe :
      s.sizePhase + elems * s.elemSize ≤
        alignUp (s.sizePhase + elems * s.elemSize) s.sizeAlign :=
    alignUp_ge hPos
  have hBase :
      s.sizeBase + (s.sizePhase + elems * s.elemSize) ≤
        s.sizeBase + alignUp (s.sizePhase + elems * s.elemSize) s.sizeAlign :=
    Nat.add_le_add_left hGe s.sizeBase
  have hOff :
      s.offset + elems * s.elemSize ≤
        (s.sizeBase + s.sizePhase) + elems * s.elemSize :=
    Nat.add_le_add_right hs.offsetBounded (elems * s.elemSize)
  rw [Nat.add_assoc] at hOff
  exact Nat.le_trans hOff hBase

/-- Exact extent decomposition adding `paddingForElems` to
`offset + elems * elemSize` under `ValidTrailingSliceSpec` (`[]` axioms). -/
theorem evalTrailingSliceSize_sub_add_cancel (s : TrailingSliceSpec)
    (hs : ValidTrailingSliceSpec s) (elems : Nat) :
    s.offset + elems * s.elemSize + paddingForElems s elems =
      evalTrailingSliceSize s elems :=
  natSub_add_cancel (validTrailingSlice_contains_slice s hs elems)

private theorem natSub_eq_of_eq_add {a b c : Nat} (h : a = b + c) :
    a - b = c := by
  rw [h, Nat.add_comm b c]
  exact natAdd_sub_cancel c b

/-- Exact agreement with `zerocopy::TrailingSliceLayout::padding_for_elems`
(`zerocopy/src/layout.rs`, `[]` zero axioms): cancelling `elems * elemSize`
before subtraction computes `(sizeBase + sizePhase - offset)` plus
`roundingPadding` without underflow. -/
theorem paddingForElems_eq_cancelled_formula (s : TrailingSliceSpec)
    (hs : ValidTrailingSliceSpec s) (elems : Nat) :
    let rawTail := s.sizePhase + elems * s.elemSize
    let roundingPadding := alignUp rawTail s.sizeAlign - rawTail
    paddingForElems s elems =
      (s.sizeBase + s.sizePhase - s.offset) + roundingPadding := by
  dsimp only [paddingForElems, evalTrailingSliceSize]
  let rawTail := s.sizePhase + elems * s.elemSize
  let rounded := alignUp rawTail s.sizeAlign
  have hRawLe : rawTail ≤ rounded := alignUp_ge (pow2_pos s.sizeAlignLog2)
  have hRoundEq : rawTail + (rounded - rawTail) = rounded :=
    natSub_add_cancel hRawLe
  have hOffEq :
      s.offset + (s.sizeBase + s.sizePhase - s.offset) =
        s.sizeBase + s.sizePhase :=
    natSub_add_cancel hs.offsetBounded
  refine natSub_eq_of_eq_add ?_
  change s.sizeBase + rounded =
    (s.offset + elems * s.elemSize) +
      ((s.sizeBase + s.sizePhase - s.offset) + (rounded - rawTail))
  have hRearrange :
      (s.offset + elems * s.elemSize) +
          ((s.sizeBase + s.sizePhase - s.offset) + (rounded - rawTail)) =
        (s.offset + (s.sizeBase + s.sizePhase - s.offset)) +
          (elems * s.elemSize + (rounded - rawTail)) := by
    rw [Nat.add_assoc s.offset (elems * s.elemSize),
      ← Nat.add_assoc (elems * s.elemSize)
        (s.sizeBase + s.sizePhase - s.offset) (rounded - rawTail),
      Nat.add_comm (elems * s.elemSize) (s.sizeBase + s.sizePhase - s.offset),
      Nat.add_assoc (s.sizeBase + s.sizePhase - s.offset)
        (elems * s.elemSize) (rounded - rawTail),
      ← Nat.add_assoc s.offset]
  rw [hRearrange, hOffEq, Nat.add_assoc s.sizeBase s.sizePhase,
    ← Nat.add_assoc s.sizePhase (elems * s.elemSize) (rounded - rawTail)]
  change s.sizeBase + rounded = s.sizeBase + (rawTail + (rounded - rawTail))
  rw [hRoundEq]

private theorem alignUp_padding_add_mul_right (x c a : Nat) (ha : 0 < a) :
    alignUp (x + c * a) a - (x + c * a) = alignUp x a - x := by
  have hShift : alignUp (x + c * a) a = c * a + alignUp x a := by
    rw [Nat.add_comm x (c * a)]
    exact alignUp_add_mul_left x c a ha
  have hCancel : x + (alignUp x a - x) = alignUp x a :=
    natSub_add_cancel (alignUp_ge ha)
  rw [hShift]
  refine natSub_eq_of_eq_add ?_
  rw [Nat.add_comm x (c * a), Nat.add_assoc (c * a) x (alignUp x a - x),
    hCancel]

/-- Exact agreement with `zerocopy::TrailingSliceLayout::padding_for_elems`
(`zerocopy/src/layout.rs:360-415`, `[]` zero axioms): reducing `elem_size` and
`elems * elem_remainder` modulo `size_align` before computing `rounding_padding`
and adding `size_base + size_phase - offset` equals `paddingForElems s elems`
without subtraction underflow. -/
theorem paddingForElems_eq_zerocopyPaddingForElems (s : TrailingSliceSpec)
    (hs : ValidTrailingSliceSpec s) (elems : Nat) :
    paddingForElems s elems = zerocopyPaddingForElems s elems := by
  rw [paddingForElems_eq_cancelled_formula s hs elems]
  dsimp only [zerocopyPaddingForElems]
  let a := s.sizeAlign
  have ha : 0 < a := pow2_pos s.sizeAlignLog2
  let qe := Nat.div s.elemSize a
  let re := Nat.mod s.elemSize a
  have hElemEq : s.elemSize = re + qe * a := by
    have hDiv := natDiv_add_mod s.elemSize a
    change a * qe + re = s.elemSize at hDiv
    rw [← hDiv, Nat.mul_comm a qe, Nat.add_comm (qe * a) re]
  have hProdEq : elems * s.elemSize = elems * re + (elems * qe) * a := by
    rw [hElemEq, Nat.mul_add, ← Nat.mul_assoc elems qe a]
  let qt := Nat.div (elems * re) a
  let rt := Nat.mod (elems * re) a
  have hRemEq : elems * re = rt + qt * a := by
    have hDiv := natDiv_add_mod (elems * re) a
    change a * qt + rt = elems * re at hDiv
    rw [← hDiv, Nat.mul_comm a qt, Nat.add_comm (qt * a) rt]
  have hDecomp :
      s.sizePhase + elems * s.elemSize =
        (s.sizePhase + rt) + (qt + elems * qe) * a := by
    rw [hProdEq, hRemEq, Nat.add_assoc rt (qt * a) ((elems * qe) * a),
      ← Nat.add_mul qt (elems * qe) a,
      ← Nat.add_assoc s.sizePhase rt ((qt + elems * qe) * a)]
  have hPadEq :
      alignUp (s.sizePhase + elems * s.elemSize) a -
          (s.sizePhase + elems * s.elemSize) =
        alignUp (s.sizePhase + rt) a - (s.sizePhase + rt) := by
    rw [hDecomp]
    exact alignUp_padding_add_mul_right (s.sizePhase + rt) (qt + elems * qe) a
      ha
  change (s.sizeBase + s.sizePhase - s.offset) +
      (alignUp (s.sizePhase + elems * s.elemSize) a -
        (s.sizePhase + elems * s.elemSize)) =
    (s.sizeBase + s.sizePhase - s.offset) +
      (alignUp (s.sizePhase + rt) a - (s.sizePhase + rt))
  rw [hPadEq]

/-- Outer alignment divisibility (`[]` zero axioms): under
`ValidTrailingSliceSpec s`, `s.outerAlign` divides
`evalTrailingSliceSize s elems` for every `elems : Nat`. -/
theorem outerAlign_dvd_evalTrailingSliceSize (s : TrailingSliceSpec)
    (hs : ValidTrailingSliceSpec s) (elems : Nat) :
    IsDvd s.outerAlign (evalTrailingSliceSize s elems) := by
  unfold evalTrailingSliceSize
  have hOuterDivSize : IsDvd s.outerAlign s.sizeAlign :=
    isDvd_pow2_of_le hs.outerLeSizeAlign
  have hSizeDivRound :
      IsDvd s.sizeAlign
        (alignUp (s.sizePhase + elems * s.elemSize) s.sizeAlign) :=
    alignUp_dvd (s.sizePhase + elems * s.elemSize) s.sizeAlign
  exact isDvd_add hs.outerDivBase (isDvd_trans hOuterDivSize hSizeDivRound)

/-- `evalTrailingSliceSize` is monotone in `elems` (`[]` zero axioms). -/
theorem evalTrailingSliceSize_mono (s : TrailingSliceSpec)
    {e₁ e₂ : Nat} (hLe : e₁ ≤ e₂) :
    evalTrailingSliceSize s e₁ ≤ evalTrailingSliceSize s e₂ := by
  unfold evalTrailingSliceSize
  have hMul : e₁ * s.elemSize ≤ e₂ * s.elemSize :=
    Nat.mul_le_mul_right s.elemSize hLe
  have hAdd : s.sizePhase + e₁ * s.elemSize ≤ s.sizePhase + e₂ * s.elemSize :=
    Nat.add_le_add_left hMul s.sizePhase
  exact Nat.add_le_add_left (alignUp_mono hAdd) s.sizeBase

/-! ## Part II: `zerocopy::SplitAt` Prefix/Suffix Geometry Splitting -/

/-- Aliasing mode of a `zerocopy::SplitAt` operation (`&T` vs. `&mut T`). -/
inductive SplitAliasing where
  | shared
  | mut

/-- Byte extent of the left DST prefix `[0, splitAtPrefixExtent s l_len)` when
splitting `s` at element index `l_len`. -/
@[expose] def splitAtPrefixExtent (s : TrailingSliceSpec) (l_len : Nat) : Nat :=
  evalTrailingSliceSize s l_len

/-- Relative byte offset where the right trailing slice begins when splitting
`s` at element index `l_len`. -/
@[expose] def splitAtSuffixOffset (s : TrailingSliceSpec) (l_len : Nat) : Nat :=
  s.offset + l_len * s.elemSize

/-- Byte extent of the right trailing slice `[splitAtSuffixOffset, ...)` when
splitting `totalElems` elements at `l_len`. -/
@[expose] def splitAtSuffixExtent (s : TrailingSliceSpec)
    (totalElems l_len : Nat) : Nat :=
  (totalElems - l_len) * s.elemSize

/-- Left DST prefix fits inside total DST extent whenever `l_len ≤ totalElems`
(`[]` zero axioms). -/
theorem splitAt_prefix_fits_total (s : TrailingSliceSpec)
    {l_len totalElems : Nat} (hLen : l_len ≤ totalElems) :
    splitAtPrefixExtent s l_len ≤ evalTrailingSliceSize s totalElems :=
  evalTrailingSliceSize_mono s hLen

/-- Right trailing-slice suffix fits inside total DST extent whenever
`ValidTrailingSliceSpec s` and `l_len ≤ totalElems` (`[]` zero axioms). -/
theorem splitAt_suffix_fits_total (s : TrailingSliceSpec)
    (hs : ValidTrailingSliceSpec s) {l_len totalElems : Nat}
    (hLen : l_len ≤ totalElems) :
    splitAtSuffixOffset s l_len + splitAtSuffixExtent s totalElems l_len ≤
      evalTrailingSliceSize s totalElems := by
  unfold splitAtSuffixOffset splitAtSuffixExtent
  rw [Nat.add_assoc, ← Nat.add_mul, natSub_add_cancel hLen]
  exact validTrailingSlice_contains_slice s hs totalElems

/-- Right suffix start offset is aligned to `2^elemAlignLog2` when `s.offset`
and `s.elemSize` are multiples of `2^elemAlignLog2` (`[]` zero axioms). -/
theorem splitAt_suffix_offset_aligned (s : TrailingSliceSpec)
    (elemAlignLog2 l_len : Nat)
    (hOffAl : IsDvd (Nat.pow 2 elemAlignLog2) s.offset)
    (hStrAl : IsDvd (Nat.pow 2 elemAlignLog2) s.elemSize) :
    IsDvd (Nat.pow 2 elemAlignLog2) (splitAtSuffixOffset s l_len) :=
  isDvd_add hOffAl (isDvd_mul_left l_len hStrAl)

/-- Exact disjointness condition (`[]` zero axioms): under
`ValidTrailingSliceSpec s`, the left DST prefix ends at or before the right
slice start iff `paddingForElems s l_len = 0`. -/
theorem splitAt_disjoint_iff_padding_zero (s : TrailingSliceSpec)
    (hs : ValidTrailingSliceSpec s) (l_len : Nat) :
    splitAtPrefixExtent s l_len ≤ splitAtSuffixOffset s l_len ↔
      paddingForElems s l_len = 0 := by
  unfold splitAtPrefixExtent splitAtSuffixOffset
  have hDecomp := evalTrailingSliceSize_sub_add_cancel s hs l_len
  constructor
  · intro hLe
    have hGe := validTrailingSlice_contains_slice s hs l_len
    have hEq :
        evalTrailingSliceSize s l_len = s.offset + l_len * s.elemSize :=
      Nat.le_antisymm hLe hGe
    have hPad :
        (s.offset + l_len * s.elemSize) + paddingForElems s l_len =
          (s.offset + l_len * s.elemSize) + 0 := by
      rw [Nat.add_zero, hDecomp]
      exact hEq
    exact Nat.le_antisymm
      (natLe_of_add_le_add_left (Nat.le_of_eq hPad))
      (Nat.zero_le _)
  · intro hPad0
    rw [hPad0, Nat.add_zero] at hDecomp
    exact Nat.le_of_eq hDecomp.symm

/-- Pure geometry soundness contract for `zerocopy/src/split_at.rs` splitting a
slice-tail DST `s` at `l_len ≤ totalElems`. -/
structure DstSplitAtValid (s : TrailingSliceSpec) (elemAlignLog2 : Nat)
    (isImmutable : Bool) (aliasing : SplitAliasing)
    (totalElems l_len : Nat) : Prop where
  validTail      : ValidTrailingSliceSpec s
  lenBounded     : l_len ≤ totalElems
  offsetAligned  : IsDvd (Nat.pow 2 elemAlignLog2) s.offset
  strideAligned  : IsDvd (Nat.pow 2 elemAlignLog2) s.elemSize
  elemAlignBound : elemAlignLog2 ≤ s.outerAlignLog2
  disjointOrImm  :
    splitAtPrefixExtent s l_len ≤ splitAtSuffixOffset s l_len ∨
      (aliasing = .shared ∧ isImmutable = true)

/-- `split_at.rs` Arm 1 (`via_no_dynamic_padding`, `[]` zero axioms): static
absence of dynamic trailing padding justifies both `.shared` and `.mut` splits
at every `l_len ≤ totalElems`. -/
theorem dstSplitAt_via_no_dynamic_padding (s : TrailingSliceSpec)
    (elemAlignLog2 : Nat) (isImmutable : Bool) (aliasing : SplitAliasing)
    (totalElems l_len : Nat)
    (hs : ValidTrailingSliceSpec s) (hLen : l_len ≤ totalElems)
    (hOffAl : IsDvd (Nat.pow 2 elemAlignLog2) s.offset)
    (hStrAl : IsDvd (Nat.pow 2 elemAlignLog2) s.elemSize)
    (hAlBnd : elemAlignLog2 ≤ s.outerAlignLog2)
    (hNoDynPad : ∀ n : Nat, paddingForElems s n = 0) :
    DstSplitAtValid s elemAlignLog2 isImmutable aliasing totalElems l_len :=
  ⟨hs, hLen, hOffAl, hStrAl, hAlBnd,
   Or.inl ((splitAt_disjoint_iff_padding_zero s hs l_len).mpr
     (hNoDynPad l_len))⟩

/-- `split_at.rs` Arm 2 (`via_runtime_check`, `[]` zero axioms): a passing
runtime check `Nat.beq (paddingForElems s l_len) 0 = true` justifies both
`.shared` and `.mut` splits. -/
theorem dstSplitAt_via_runtime_check (s : TrailingSliceSpec)
    (elemAlignLog2 : Nat) (isImmutable : Bool) (aliasing : SplitAliasing)
    (totalElems l_len : Nat)
    (hs : ValidTrailingSliceSpec s) (hLen : l_len ≤ totalElems)
    (hOffAl : IsDvd (Nat.pow 2 elemAlignLog2) s.offset)
    (hStrAl : IsDvd (Nat.pow 2 elemAlignLog2) s.elemSize)
    (hAlBnd : elemAlignLog2 ≤ s.outerAlignLog2)
    (hCheck : Nat.beq (paddingForElems s l_len) 0 = true) :
    DstSplitAtValid s elemAlignLog2 isImmutable aliasing totalElems l_len :=
  ⟨hs, hLen, hOffAl, hStrAl, hAlBnd,
   Or.inl ((splitAt_disjoint_iff_padding_zero s hs l_len).mpr
     (natEq_of_beq hCheck))⟩

/-- `split_at.rs` Arm 3 (`via_into_bytes`, `[]` zero axioms): structural
unpaddedness (`IntoBytes` implies `paddingForElems s l_len = 0`) justifies both
`.shared` and `.mut` splits. -/
theorem dstSplitAt_via_into_bytes (s : TrailingSliceSpec)
    (elemAlignLog2 : Nat) (isImmutable unpaddedAtSplit : Bool)
    (aliasing : SplitAliasing) (totalElems l_len : Nat)
    (hs : ValidTrailingSliceSpec s) (hLen : l_len ≤ totalElems)
    (hOffAl : IsDvd (Nat.pow 2 elemAlignLog2) s.offset)
    (hStrAl : IsDvd (Nat.pow 2 elemAlignLog2) s.elemSize)
    (hAlBnd : elemAlignLog2 ≤ s.outerAlignLog2)
    (hIntoBytesUnpad : unpaddedAtSplit = true)
    (hPadSound : unpaddedAtSplit = true → paddingForElems s l_len = 0) :
    DstSplitAtValid s elemAlignLog2 isImmutable aliasing totalElems l_len :=
  ⟨hs, hLen, hOffAl, hStrAl, hAlBnd,
   Or.inl ((splitAt_disjoint_iff_padding_zero s hs l_len).mpr
     (hPadSound hIntoBytesUnpad))⟩

/-- `split_at.rs` Arm 4 (`via_immutable`, `[]` zero axioms): shared borrows of
an `Immutable` DST support splitting even when trailing padding overlaps the
right slice. -/
theorem dstSplitAt_via_immutable (s : TrailingSliceSpec)
    (elemAlignLog2 : Nat) (isImmutable : Bool) (totalElems l_len : Nat)
    (hs : ValidTrailingSliceSpec s) (hLen : l_len ≤ totalElems)
    (hOffAl : IsDvd (Nat.pow 2 elemAlignLog2) s.offset)
    (hStrAl : IsDvd (Nat.pow 2 elemAlignLog2) s.elemSize)
    (hAlBnd : elemAlignLog2 ≤ s.outerAlignLog2)
    (hImm : isImmutable = true) :
    DstSplitAtValid s elemAlignLog2 isImmutable .shared totalElems l_len :=
  ⟨hs, hLen, hOffAl, hStrAl, hAlBnd, Or.inr ⟨rfl, hImm⟩⟩

/-- Mutable `DstSplitAtValid` unconditionally implies prefix/suffix
non-overlap `splitAtPrefixExtent s l_len ≤ splitAtSuffixOffset s l_len`
(`[]` zero axioms). -/
theorem dstSplitAt_mut_disjoint {s : TrailingSliceSpec}
    {elemAlignLog2 : Nat} {isImmutable : Bool} {totalElems l_len : Nat}
    (h : DstSplitAtValid s elemAlignLog2 isImmutable .mut totalElems l_len) :
    splitAtPrefixExtent s l_len ≤ splitAtSuffixOffset s l_len := by
  cases h.disjointOrImm with
  | inl hDisj => exact hDisj
  | inr hBad => nomatch hBad.1

/-! ## Part III: Nested Packed DST, C FAM Separation, and `dyn Trait` -/

/-- Recursive extent of `#[repr(C)] struct Inner { a: u32, b: u8, s: [u8] }`. -/
@[expose] def evalInnerDstExtent (elems : Nat) : Nat :=
  alignUp (5 + elems * 1) 4

/-- Recursive extent of `#[repr(C, packed)] struct Outer` wrapping `Inner`. -/
@[expose] def evalOuterPackedRecursive (elems : Nat) : Nat :=
  alignUp (1 + evalInnerDstExtent elems) 1

/-- Closed-form `TrailingSliceSpec` for nested packed `Outer`. -/
@[expose] def outerPackedTrailingSpec : TrailingSliceSpec :=
  { outerAlignLog2 := 0
    offset := 6
    elemSize := 1
    sizeBase := 5
    sizeAlignLog2 := 2
    sizePhase := 1 }

/-- Well-formedness of `outerPackedTrailingSpec` (`[]` zero axioms). -/
theorem outerPackedTrailingSpec_valid :
    ValidTrailingSliceSpec outerPackedTrailingSpec :=
  ⟨Nat.zero_lt_succ 0, Nat.zero_le 2,
   Nat.succ_lt_succ (Nat.zero_lt_succ 2),
   isDvd_one_left 5, Nat.le_refl 6⟩

/-- Universal equivalence (`∀ elems : Nat`, `[]` zero axioms): recursive nested
packed DST layout agrees identically with `evalTrailingSliceSize` on
`outerPackedTrailingSpec`. -/
theorem nested_packed_dst_eq_trailing_slice_layout (elems : Nat) :
    evalOuterPackedRecursive elems =
      evalTrailingSliceSize outerPackedTrailingSpec elems := by
  unfold evalOuterPackedRecursive evalInnerDstExtent evalTrailingSliceSize
    outerPackedTrailingSpec TrailingSliceSpec.sizeAlign
  rw [alignUp_one_right]
  have hSplit : 5 + elems * 1 = 1 * 4 + (1 + elems * 1) := by
    have h41 : (5 : Nat) = 4 + 1 := rfl
    rw [h41, Nat.add_assoc 4 1 (elems * 1), Nat.one_mul]
  change 1 + alignUp (5 + elems * 1) 4 = 5 + alignUp (1 + elems * 1) 4
  rw [hSplit, alignUp_add_mul_left (1 + elems * 1) 1 4 (Nat.zero_lt_succ 3)]
  change 1 + (4 + alignUp (1 + elems * 1) 4) = 5 + alignUp (1 + elems * 1) 4
  rw [← Nat.add_assoc]

/-- Designators for a header + flexible-array-member or trailing-slice struct.
-/
inductive FamDesig where
  | hdr
  | famElem (idx : Nat)

/-- C flexible-array-member geometry `{ u32 hdr; u8 fam[]; }` at `n` elements:
extent `4 + n` is not rounded up to a multiple of `4`. -/
@[expose] def cFamGeom (n : Nat) : Geometry FamDesig :=
  { extent := 4 + n
    alignLog2 := 2
    offsetOf := fun d =>
      match d with
      | .hdr => some 0
      | .famElem i => if Nat.blt i n then some (4 + i) else none }

/-- Rust slice DST geometry `{ hdr: u32, fam: [u8] }` at `n` elements:
extent `alignUp (4 + n) 4` is rounded up to a multiple of `4`. -/
@[expose] def rustSliceDstGeom (n : Nat) : Geometry FamDesig :=
  { extent := alignUp (4 + n) 4
    alignLog2 := 2
    offsetOf := fun d =>
      match d with
      | .hdr => some 0
      | .famElem i => if Nat.blt i n then some (4 + i) else none }

/-- C flexible-array-member extent `5` satisfies `ValidGeometry` without
satisfying `IsDvd 4 5`, whereas Rust slice DST geometry satisfies
`RustTypeValidGeometry` under `TargetStorageSpec` (`[]` zero axioms). -/
theorem c_fam_extent_not_align_multiple (ts : TargetStorageSpec)
    (hMax : 8 ≤ ts.typeMaxUnits) (hAl : 2 ≤ ts.maxAlignLog2) :
    ValidGeometry (cFamGeom 1) ∧
    ¬ IsDvd (cFamGeom 1).alignBytes (cFamGeom 1).extent ∧
    RustTypeValidGeometry ts.typeMaxUnits ts.maxAlignLog2
      (rustSliceDstGeom 1) := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · intro d off h
    cases d with
    | hdr =>
      injection h with heq
      subst heq
      exact Nat.zero_le 5
    | famElem i =>
      dsimp only [cFamGeom] at h
      cases hlt : Nat.blt i 1 with
      | false => rw [hlt] at h; nomatch h
      | true =>
        rw [hlt] at h
        injection h with heq
        subst heq
        have hi : i < 1 := (natBlt_iff_lt i 1).mp hlt
        exact Nat.add_le_add_left (Nat.le_of_lt hi) 4
  · intro ⟨k, hk⟩
    change 5 = 4 * k at hk
    cases k with
    | zero => nomatch hk
    | succ k1 =>
      cases k1 with
      | zero => nomatch hk
      | succ k2 =>
        have hge : 4 * 2 ≤ 4 * (k2 + 2) :=
          Nat.mul_le_mul_left 4 (Nat.le_add_left 2 k2)
        rw [← hk] at hge
        have hlt : 5 < 8 := Nat.succ_lt_succ (Nat.succ_lt_succ
          (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ
            (Nat.zero_lt_succ 2)))))
        exact Nat.not_le_of_lt hlt hge
  · refine ⟨⟨?_⟩, alignUp_dvd 5 4, hMax, hAl⟩
    intro d off h
    cases d with
    | hdr =>
      injection h with heq
      subst heq
      exact Nat.zero_le _
    | famElem i =>
      dsimp only [rustSliceDstGeom] at h
      cases hlt : Nat.blt i 1 with
      | false => rw [hlt] at h; nomatch h
      | true =>
        rw [hlt] at h
        injection h with heq
        subst heq
        have hi : i < 1 := (natBlt_iff_lt i 1).mp hlt
        have hle5 : 4 + i ≤ 5 := Nat.add_le_add_left (Nat.le_of_lt hi) 4
        exact Nat.le_trans hle5 (alignUp_ge (Nat.zero_lt_succ 3))

/-- Value-independent geometry for uninhabited `!` / `Empty`: zero extent,
alignment `2^0 = 1`, empty designator map. -/
@[expose] def neverGeom : Geometry Empty :=
  sizedGeometry 0 0

/-- Uninhabited sized types satisfy `RustTypeValidGeometry` under any
`TargetStorageSpec` without fabricating values (`[]` zero axioms). -/
theorem uninhabited_sized_has_geometry (ts : TargetStorageSpec) :
    RustTypeValidGeometry ts.typeMaxUnits ts.maxAlignLog2 neverGeom :=
  ⟨sizedGeometry_valid 0 0, isDvd_zero 1,
   Nat.zero_le ts.typeMaxUnits, Nat.zero_le ts.maxAlignLog2⟩

/-- Effective tail alignment exponent after applying an optional
`#[repr(packed(N))]` cap (`packedCap?`). -/
@[expose] def effectiveTailAlignLog2 (packedCap? : Option Nat)
    (tailAlignLog2 : Nat) : Nat :=
  match packedCap? with
  | none => tailAlignLog2
  | some cap => natMin cap tailAlignLog2

/-- Dynamic outer alignment exponent of a struct with prefix alignment
`2^prefixAlignLog2`, optional packed cap `packedCap?`, and `dyn Trait` tail
witness `vt`. -/
@[expose] def dynTraitOuterAlignLog2 (prefixAlignLog2 : Nat)
    (packedCap? : Option Nat) (vt : ValidatedVtableGeom) : Nat :=
  natMax prefixAlignLog2 (effectiveTailAlignLog2 packedCap? vt.alignLog2)

/-- Designators for a prefix + `dyn Trait` tail DST. -/
inductive DynTraitDesig where
  | prefixField
  | dynTail

/-- Pure geometry evaluation for a `dyn Trait` DST. -/
@[expose] def evalDynTraitGeom (prefixSize prefixAlignLog2 : Nat)
    (packedCap? : Option Nat) (vt : ValidatedVtableGeom) :
    Geometry DynTraitDesig :=
  let tailAlignLog2 := effectiveTailAlignLog2 packedCap? vt.alignLog2
  let tailOff := alignUp prefixSize (Nat.pow 2 tailAlignLog2)
  let outerAlignLog2 := dynTraitOuterAlignLog2 prefixAlignLog2 packedCap? vt
  let totalExtent := alignUp (tailOff + vt.size) (Nat.pow 2 outerAlignLog2)
  { extent := totalExtent
    alignLog2 := outerAlignLog2
    offsetOf := fun d =>
      match d with
      | .prefixField => some 0
      | .dynTail => some tailOff }

/-- `evalDynTraitGeom` satisfies `RustAllocValidGeometry ts` whenever the
resulting extent fits in `ts.allocMaxUnits` and `ValidVtableGeom ts vt` holds
(`[]` zero axioms). -/
theorem evalDynTraitGeom_rustAllocValid (ts : TargetStorageSpec)
    (prefixSize prefixAlignLog2 : Nat) (packedCap? : Option Nat)
    (vt : ValidatedVtableGeom)
    (hPrefix : prefixAlignLog2 ≤ ts.maxAlignLog2)
    (hVt : ValidVtableGeom ts vt)
    (hSize :
      (evalDynTraitGeom prefixSize prefixAlignLog2 packedCap? vt).extent ≤
        ts.allocMaxUnits) :
    RustAllocValidGeometry ts
      (evalDynTraitGeom prefixSize prefixAlignLog2 packedCap? vt) := by
  have hTailLe :
      effectiveTailAlignLog2 packedCap? vt.alignLog2 ≤ vt.alignLog2 := by
    cases packedCap? with
    | none => exact Nat.le_refl vt.alignLog2
    | some cap => exact natMin_le_right cap vt.alignLog2
  have hOuterLe :
      dynTraitOuterAlignLog2 prefixAlignLog2 packedCap? vt ≤
        ts.maxAlignLog2 :=
    natMax_le_of_le hPrefix (Nat.le_trans hTailLe hVt.2.2)
  refine ⟨⟨?_⟩, alignUp_dvd _ _, hSize, hOuterLe⟩
  intro d off hOff
  cases d with
  | prefixField =>
    injection hOff with hEq
    subst hEq
    exact Nat.zero_le _
  | dynTail =>
    injection hOff with hEq
    subst hEq
    dsimp only [evalDynTraitGeom]
    exact Nat.le_trans (Nat.le_add_right _ _)
      (alignUp_ge
        (pow2_pos (dynTraitOuterAlignLog2 prefixAlignLog2 packedCap? vt)))

end Anneal.RepAlgebra

end
