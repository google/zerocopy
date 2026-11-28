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
public import Init.SimpLemmas
public import Anneal.RepAlgebra.Core
public import Anneal.RepAlgebra.RoundUp

public section

/-!
# Subobject Bounds, Partial-Overlap Checkers, and `ptrCast` Alignment

Total, computable (`0` `noncomputable`, `0` `._unsafe_rec`), zero-axiom (`[]`)
checkers and soundness/completeness theorems for subobject range containment,
zero-sized dereference and pointer-arithmetic bounds, partial byte-span
overlap, and symbolic `ptrCast` target alignment:

1. **Subobject containment and ZST dereference/pointer bounds:**
   - `subobjectContainsRange`: enforces `subobjOff ≤ baseOff` and
     `baseOff + accessSize ≤ subobjOff + subobjExtent` uniformly across
     `accessSize > 0` and zero-sized `accessSize = 0` places.
   - `strictDerefInSubobject`: agrees with `subobjectContainsRange` for all
     `accessSize > 0`, while rejecting one-past-the-end dereferences at
     `baseOff = subobjOff + subobjExtent` when `accessSize = 0`.
   - `arrayOffsetInBounds` & `elemDerefIndexInBounds`: check signed element
     indices against `0 .. elemCount` before multiplying by `elemSize`, so
     zero-sized elements (`elemSize = 0`) never erase out-of-bounds offsets.
2. **Type-independent partial-overlap checker (`spansOverlapPartial`):**
   - Evaluates partial byte overlap across scalars, packed records, and arrays,
     matching `!(aEnd ≤ bStart ∨ bEnd ≤ aStart)` conjoined with
     `!(aStart = bStart ∧ aSize = bSize)` for all positive-size spans while
     returning `false` on empty `0`-byte spans
     (`spansOverlapPartial_iff_shared_and_distinct`).
3. **Symbolic `ptrCast` target alignment (`ptrCastOffsetAligned`,
   `ptrCastValid`):**
   - Enforces `symbolicOffsetAlignOk` on provenance-bearing pointers while
     admitting null pointers and `1`-byte-aligned character pointer casts.
-/

namespace Anneal.RepAlgebra

/-! ## Part I: Subobject Range Containment and ZST Deref/Offset Guards -/

/-- Total, computable subobject range-containment check (`0` `._unsafe_rec`):
checks `[baseOff, baseOff + accessSize]` lies within
`[subobjOff, subobjOff + subobjExtent]`, enforcing both `subobjOff ≤ baseOff`
and `baseOff ≤ subobjOff + subobjExtent` at zero-sized `accessSize = 0`. -/
@[expose] def subobjectContainsRange
    (subobjOff subobjExtent baseOff accessSize : Nat) : Bool :=
  Nat.ble subobjOff baseOff &&
    Nat.ble (baseOff + accessSize) (subobjOff + subobjExtent)

/-- Checks that a statement's requested `(accessSize, accessAlignLog2)` agrees
with the resolved projected place's `(resolvedExtent, resolvedAlignLog2)`. -/
@[expose] def resolvedPlaceMatchesAccess
    (resolvedExtent resolvedAlignLog2 accessSize accessAlignLog2 : Nat) :
    Bool :=
  Nat.beq resolvedExtent accessSize &&
    Nat.beq resolvedAlignLog2 accessAlignLog2

/-- At root `subobjOff = 0`, `subobjectContainsRange` reduces to
`Nat.ble (baseOff + accessSize) subobjExtent` (`[]` zero axioms). -/
theorem subobjectContainsRange_zero_subobjOff
    (subobjExtent baseOff accessSize : Nat) :
    subobjectContainsRange 0 subobjExtent baseOff accessSize =
      Nat.ble (baseOff + accessSize) subobjExtent := by
  unfold subobjectContainsRange
  rw [Nat.zero_add]
  rfl

/-- Logical characterization of `subobjectContainsRange` (`[]` zero axioms). -/
theorem subobjectContainsRange_iff
    (subobjOff subobjExtent baseOff accessSize : Nat) :
    subobjectContainsRange subobjOff subobjExtent baseOff accessSize = true ↔
      subobjOff ≤ baseOff ∧
        baseOff + accessSize ≤ subobjOff + subobjExtent := by
  unfold subobjectContainsRange
  cases hLo : Nat.ble subobjOff baseOff with
  | false =>
    refine ⟨fun h => Bool.noConfusion h, fun ⟨hLe, _⟩ => ?_⟩
    have hT := (natBle_iff_le subobjOff baseOff).mpr hLe
    rw [hLo] at hT
    exact Bool.noConfusion hT
  | true =>
    have hLeLo : subobjOff ≤ baseOff :=
      (natBle_iff_le subobjOff baseOff).mp hLo
    exact ⟨fun hHi => ⟨hLeLo, (natBle_iff_le _ _).mp hHi⟩,
           fun ⟨_, hLeHi⟩ => (natBle_iff_le _ _).mpr hLeHi⟩

/-- Uniform ZST characterization (`[]` zero axioms): at `accessSize = 0`,
`subobjectContainsRange` enforces `subobjOff ≤ baseOff` and
`baseOff ≤ subobjOff + subobjExtent`. -/
theorem subobjectContainsRange_zst_iff
    (subobjOff subobjExtent baseOff : Nat) :
    subobjectContainsRange subobjOff subobjExtent baseOff 0 = true ↔
      subobjOff ≤ baseOff ∧ baseOff ≤ subobjOff + subobjExtent := by
  have h := subobjectContainsRange_iff subobjOff subobjExtent baseOff 0
  rw [Nat.add_zero] at h
  exact h

/-- Transitivity of nested subobject containment (`[]` zero axioms). -/
theorem subobjectContainsRange_trans
    {outerOff outerExt midOff midExt baseOff accessSz : Nat}
    (hOuter : subobjectContainsRange outerOff outerExt midOff midExt = true)
    (hInner : subobjectContainsRange midOff midExt baseOff accessSz = true) :
    subobjectContainsRange outerOff outerExt baseOff accessSz = true := by
  have ⟨hLo1, hHi1⟩ := (subobjectContainsRange_iff _ _ _ _).mp hOuter
  have ⟨hLo2, hHi2⟩ := (subobjectContainsRange_iff _ _ _ _).mp hInner
  exact (subobjectContainsRange_iff _ _ _ _).mpr
    ⟨Nat.le_trans hLo1 hLo2, Nat.le_trans hHi2 hHi1⟩

/-- Dereference containment check rejecting one-past-the-end pointers even when
`accessSize = 0`: requires `subobjectContainsRange` and
`baseOff < subobjOff + subobjExtent`. -/
@[expose] def strictDerefInSubobject
    (subobjOff subobjExtent baseOff accessSize : Nat) : Bool :=
  subobjectContainsRange subobjOff subobjExtent baseOff accessSize &&
    Nat.blt baseOff (subobjOff + subobjExtent)

/-- For positive `accessSize`, `strictDerefInSubobject` equals
`subobjectContainsRange` identically (`[]` zero axioms). -/
theorem strictDerefInSubobject_eq_of_pos
    (subobjOff subobjExtent baseOff : Nat) {accessSize : Nat}
    (hPos : 0 < accessSize) :
    strictDerefInSubobject subobjOff subobjExtent baseOff accessSize =
      subobjectContainsRange subobjOff subobjExtent baseOff accessSize := by
  unfold strictDerefInSubobject
  cases hSub :
      subobjectContainsRange subobjOff subobjExtent baseOff accessSize with
  | false => rfl
  | true =>
    have ⟨_, hHi⟩ := (subobjectContainsRange_iff _ _ _ _).mp hSub
    have hLt : baseOff < subobjOff + subobjExtent := by
      have hStep : baseOff + 1 ≤ baseOff + accessSize :=
        Nat.add_le_add_left hPos baseOff
      exact Nat.le_trans hStep hHi
    rw [(natBlt_iff_lt baseOff (subobjOff + subobjExtent)).mpr hLt]
    rfl

/-- `strictDerefInSubobject` unconditionally rejects one-past-the-end pointers
`baseOff = subobjOff + subobjExtent` across all `accessSize : Nat`, including
zero-sized `accessSize = 0` (`[]` zero axioms). -/
theorem strictDerefInSubobject_rejects_one_past_end
    (subobjOff subobjExtent accessSize : Nat) :
    strictDerefInSubobject
      subobjOff subobjExtent (subobjOff + subobjExtent) accessSize = false := by
  unfold strictDerefInSubobject
  cases hBlt :
      Nat.blt (subobjOff + subobjExtent) (subobjOff + subobjExtent) with
  | false =>
    cases subobjectContainsRange
      subobjOff subobjExtent (subobjOff + subobjExtent) accessSize <;> rfl
  | true =>
    have hLt := (natBlt_iff_lt _ _).mp hBlt
    exact False.elim (Nat.lt_irrefl _ hLt)

/-- Element-count-aware pointer-arithmetic offset evaluator: checks
`0 ≤ curIdx + delta ≤ elemCount` in element space before multiplying by
`elemSize`, preventing `delta * 0 = 0` from masking out-of-bounds offsets on
zero-sized element types. -/
@[expose] def arrayOffsetInBounds
    (elemCount elemSize curIdx : Nat) (delta : Int) : Option Nat :=
  match Int.ofNat curIdx + delta with
  | .ofNat newIdx =>
    if Nat.ble newIdx elemCount then
      some (newIdx * elemSize)
    else
      none
  | .negSucc _ => none

/-- Element-index dereference check (`idx < elemCount`), rejecting the
one-past-the-end index `idx = elemCount`. -/
@[expose] def elemDerefIndexInBounds (elemCount idx : Nat) : Bool :=
  Nat.blt idx elemCount

/-- Any offset returned by `arrayOffsetInBounds` lies within
`[0, elemCount * elemSize]` (`[]` zero axioms). -/
theorem arrayOffsetInBounds_in_subobject
    {elemCount elemSize curIdx byteOff : Nat} {delta : Int}
    (h : arrayOffsetInBounds elemCount elemSize curIdx delta = some byteOff) :
    subobjectContainsRange 0 (elemCount * elemSize) byteOff 0 = true := by
  unfold arrayOffsetInBounds at h
  cases hSum : Int.ofNat curIdx + delta with
  | negSucc _ =>
    rw [hSum] at h
    nomatch h
  | ofNat newIdx =>
    rw [hSum] at h
    dsimp only at h
    cases hBle : Nat.ble newIdx elemCount with
    | false =>
      rw [hBle] at h
      nomatch h
    | true =>
      rw [hBle] at h
      injection h with hEq
      subst hEq
      have hLe : newIdx ≤ elemCount :=
        (natBle_iff_le newIdx elemCount).mp hBle
      have hMul : newIdx * elemSize ≤ elemCount * elemSize :=
        Nat.mul_le_mul_right elemSize hLe
      exact (subobjectContainsRange_zst_iff 0 (elemCount * elemSize) _).mpr
        ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hMul⟩

/-! ## Part II: Byte-Span Intersection and Partial-Overlap Checker -/

/-- Set-theoretic membership of byte offset `off` in `[start, start + size)`. -/
@[expose] def inByteSpan (start size off : Nat) : Prop :=
  start ≤ off ∧ off < start + size

/-- Two byte spans in the same allocation are disjoint when either has size `0`
or one ends at or before the other starts (`0` `._unsafe_rec`). -/
@[expose] def spansDisjoint (aStart aSize bStart bSize : Nat) : Bool :=
  Nat.beq aSize 0 || Nat.beq bSize 0 ||
    Nat.ble (aStart + aSize) bStart || Nat.ble (bStart + bSize) aStart

/-- Two byte spans share at least one byte iff they are not `spansDisjoint`. -/
@[expose] def spansIntersect (aStart aSize bStart bSize : Nat) : Bool :=
  !spansDisjoint aStart aSize bStart bSize

/-- Two byte spans coincide identically (`aStart = bStart ∧ aSize = bSize`). -/
@[expose] def spansExactMatch (aStart aSize bStart bSize : Nat) : Bool :=
  Nat.beq aStart bStart && Nat.beq aSize bSize

/-- Partial-overlap checker across scalars, packed records, and arrays: returns
`true` iff `[aStart, aStart + aSize)` and `[bStart, bStart + bSize)` share at
least one byte without coinciding identically. -/
@[expose] def spansOverlapPartial (aStart aSize bStart bSize : Nat) : Bool :=
  spansIntersect aStart aSize bStart bSize &&
    !spansExactMatch aStart aSize bStart bSize

/-- Multi-allocation partial-overlap checker (`aAlloc == bAlloc` and
`spansOverlapPartial`). -/
@[expose] def allocSpansOverlapPartial
    (aAlloc aStart aSize bAlloc bStart bSize : Nat) : Bool :=
  Nat.beq aAlloc bAlloc && spansOverlapPartial aStart aSize bStart bSize

private theorem natBeq_zero_false_of_pos_span {n : Nat} (h : 0 < n) :
    Nat.beq n 0 = false := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ _ => rfl

/-- On all positive-size spans (`0 < aSize`, `0 < bSize`),
`spansOverlapPartial` reduces to `!(aEnd ≤ bStart || bEnd ≤ aStart)` conjoined
with `!(aStart == bStart && aSize == bSize)` (`[]` zero axioms). -/
theorem spansOverlapPartial_pos_eq {aStart aSize bStart bSize : Nat}
    (ha : 0 < aSize) (hb : 0 < bSize) :
    spansOverlapPartial aStart aSize bStart bSize =
      (!(Nat.ble (aStart + aSize) bStart ||
         Nat.ble (bStart + bSize) aStart) &&
       !(Nat.beq aStart bStart && Nat.beq aSize bSize)) := by
  unfold spansOverlapPartial spansIntersect spansDisjoint spansExactMatch
  rw [natBeq_zero_false_of_pos_span ha, natBeq_zero_false_of_pos_span hb]
  rfl

/-- Exact self-assignment never triggers `spansOverlapPartial` (`[]` axioms). -/
theorem spansOverlapPartial_self_false (start size : Nat) :
    spansOverlapPartial start size start size = false := by
  unfold spansOverlapPartial spansExactMatch
  rw [natBeq_refl start, natBeq_refl size]
  cases spansIntersect start size start size <;> rfl

/-- Zero-sized left span never triggers `spansOverlapPartial` (`[]` axioms). -/
theorem spansOverlapPartial_zst_left (aStart bStart bSize : Nat) :
    spansOverlapPartial aStart 0 bStart bSize = false := by
  unfold spansOverlapPartial spansIntersect spansDisjoint
  rfl

/-- Zero-sized right span never triggers `spansOverlapPartial` (`[]` axioms). -/
theorem spansOverlapPartial_zst_right (aStart aSize bStart : Nat) :
    spansOverlapPartial aStart aSize bStart 0 = false := by
  unfold spansOverlapPartial spansIntersect spansDisjoint
  cases Nat.beq aSize 0 <;> rfl

private theorem bor_comm_bool (x y : Bool) : (x || y) = (y || x) := by
  cases x <;> cases y <;> rfl

private theorem natBeq_symm_span :
    ∀ (a b : Nat), Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => natBeq_symm_span a b

/-- Symmetry of `spansOverlapPartial` (`[]` zero axioms). -/
theorem spansOverlapPartial_symm (aStart aSize bStart bSize : Nat) :
    spansOverlapPartial aStart aSize bStart bSize =
      spansOverlapPartial bStart bSize aStart aSize := by
  unfold spansOverlapPartial spansIntersect spansDisjoint spansExactMatch
  have hOr1 :
      (Nat.beq aSize 0 || Nat.beq bSize 0) =
        (Nat.beq bSize 0 || Nat.beq aSize 0) :=
    bor_comm_bool _ _
  have hOr2 :
      (Nat.ble (aStart + aSize) bStart || Nat.ble (bStart + bSize) aStart) =
        (Nat.ble (bStart + bSize) aStart || Nat.ble (aStart + aSize) bStart) :=
    bor_comm_bool _ _
  rw [Bool.or_assoc (Nat.beq aSize 0 || Nat.beq bSize 0),
    Bool.or_assoc (Nat.beq bSize 0 || Nat.beq aSize 0),
    hOr1, hOr2, natBeq_symm_span aStart bStart, natBeq_symm_span aSize bSize]

private theorem pos_of_beq_zero_false :
    ∀ {n : Nat}, Nat.beq n 0 = false → 0 < n
  | 0, h => Bool.noConfusion h
  | _ + 1, _ => Nat.zero_lt_succ _

private theorem bor_eq_false_iff (x y : Bool) :
    (x || y) = false ↔ x = false ∧ y = false := by
  cases x with
  | true =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨h, _⟩ => Bool.noConfusion h⟩
  | false => exact ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩

/-- Set-theoretic soundness and completeness of `spansIntersect` (`[]` zero
axioms): `spansIntersect` is `true` iff the two byte intervals share at least
one concrete byte offset. -/
theorem spansIntersect_iff_exists_shared_byte
    (aStart aSize bStart bSize : Nat) :
    spansIntersect aStart aSize bStart bSize = true ↔
      ∃ off : Nat,
        inByteSpan aStart aSize off ∧ inByteSpan bStart bSize off := by
  unfold spansIntersect
  constructor
  · intro hNotDisj
    cases hDisj : spansDisjoint aStart aSize bStart bSize with
    | true =>
      rw [hDisj] at hNotDisj
      exact Bool.noConfusion hNotDisj
    | false =>
      unfold spansDisjoint at hDisj
      have ⟨h123, h4⟩ := (bor_eq_false_iff _ _).mp hDisj
      have ⟨h12, h3⟩ := (bor_eq_false_iff _ _).mp h123
      have ⟨h1, h2⟩ := (bor_eq_false_iff _ _).mp h12
      have haPos : 0 < aSize := pos_of_beq_zero_false h1
      have hbPos : 0 < bSize := pos_of_beq_zero_false h2
      have hBltA : bStart < aStart + aSize := natLt_of_ble_false h3
      have hAltB : aStart < bStart + bSize := natLt_of_ble_false h4
      refine ⟨natMax aStart bStart, ⟨natMax_ge_left _ _, ?_⟩,
        ⟨natMax_ge_right _ _, ?_⟩⟩
      · unfold natMax
        cases Nat.ble aStart bStart with
        | true => exact hBltA
        | false =>
          have h1Le : aStart + 1 ≤ aStart + aSize :=
            Nat.add_le_add_left haPos aStart
          exact h1Le
      · unfold natMax
        cases Nat.ble aStart bStart with
        | true =>
          have h1Le : bStart + 1 ≤ bStart + bSize :=
            Nat.add_le_add_left hbPos bStart
          exact h1Le
        | false => exact hAltB
  · intro ⟨off, ⟨haLo, haHi⟩, ⟨hbLo, hbHi⟩⟩
    cases hDisj : spansDisjoint aStart aSize bStart bSize with
    | false => rfl
    | true =>
      unfold spansDisjoint at hDisj
      cases hA0 : Nat.beq aSize 0 with
      | true =>
        have haEq0 := natEq_of_beq hA0
        rw [haEq0, Nat.add_zero] at haHi
        exact False.elim (Nat.not_le_of_lt haHi haLo)
      | false =>
        rw [hA0] at hDisj
        cases hB0 : Nat.beq bSize 0 with
        | true =>
          have hbEq0 := natEq_of_beq hB0
          rw [hbEq0, Nat.add_zero] at hbHi
          exact False.elim (Nat.not_le_of_lt hbHi hbLo)
        | false =>
          rw [hB0] at hDisj
          cases hAB : Nat.ble (aStart + aSize) bStart with
          | true =>
            have hLe := (natBle_iff_le _ _).mp hAB
            have hContra : off < off :=
              Nat.lt_of_lt_of_le haHi (Nat.le_trans hLe hbLo)
            exact False.elim (Nat.lt_irrefl off hContra)
          | false =>
            rw [hAB] at hDisj
            have hLe := (natBle_iff_le _ _).mp hDisj
            have hContra : off < off :=
              Nat.lt_of_lt_of_le hbHi (Nat.le_trans hLe haLo)
            exact False.elim (Nat.lt_irrefl off hContra)

/-- Set-theoretic soundness and completeness of `spansOverlapPartial` (`[]`
zero axioms): returns `true` iff the two byte spans share at least one byte and
differ on at least one byte. -/
theorem spansOverlapPartial_iff_shared_and_distinct
    (aStart aSize bStart bSize : Nat) :
    spansOverlapPartial aStart aSize bStart bSize = true ↔
      (∃ off : Nat,
        inByteSpan aStart aSize off ∧ inByteSpan bStart bSize off) ∧
      (∃ off : Nat,
        ¬ (inByteSpan aStart aSize off ↔ inByteSpan bStart bSize off)) := by
  unfold spansOverlapPartial
  constructor
  · intro hBoth
    cases hInt : spansIntersect aStart aSize bStart bSize with
    | false =>
      rw [hInt] at hBoth
      exact Bool.noConfusion hBoth
    | true =>
      rw [hInt] at hBoth
      have hShared := (spansIntersect_iff_exists_shared_byte _ _ _ _).mp hInt
      let ⟨shOff, ⟨hShA1, hShA2⟩, ⟨hShB1, hShB2⟩⟩ := hShared
      have haPos : 0 < aSize := by
        cases aSize with
        | zero =>
          rw [Nat.add_zero] at hShA2
          exact False.elim (Nat.not_le_of_lt hShA2 hShA1)
        | succ _ => exact Nat.zero_lt_succ _
      have hbPos : 0 < bSize := by
        cases bSize with
        | zero =>
          rw [Nat.add_zero] at hShB2
          exact False.elim (Nat.not_le_of_lt hShB2 hShB1)
        | succ _ => exact Nat.zero_lt_succ _
      refine ⟨hShared, ?_⟩
      cases hEx : spansExactMatch aStart aSize bStart bSize with
      | true =>
        rw [hEx] at hBoth
        exact Bool.noConfusion hBoth
      | false =>
        unfold spansExactMatch at hEx
        cases hSt : Nat.beq aStart bStart with
        | false =>
          cases Nat.lt_or_ge aStart bStart with
          | inl hLt =>
            refine ⟨aStart, fun hIff => ?_⟩
            have hInA : inByteSpan aStart aSize aStart :=
              ⟨Nat.le_refl aStart, Nat.add_le_add_left haPos aStart⟩
            exact Nat.not_le_of_lt hLt (hIff.mp hInA).1
          | inr hGe =>
            cases Nat.lt_or_ge bStart aStart with
            | inl hLtB =>
              refine ⟨bStart, fun hIff => ?_⟩
              have hInB : inByteSpan bStart bSize bStart :=
                ⟨Nat.le_refl bStart, Nat.add_le_add_left hbPos bStart⟩
              exact Nat.not_le_of_lt hLtB (hIff.mpr hInB).1
            | inr hLeB =>
              have hEqSt := Nat.le_antisymm hLeB hGe
              rw [natBeq_of_eq hEqSt] at hSt
              exact Bool.noConfusion hSt
        | true =>
          rw [hSt] at hEx
          have hEqSt := natEq_of_beq hSt
          subst hEqSt
          cases Nat.lt_or_ge aSize bSize with
          | inl hSzLt =>
            refine ⟨aStart + aSize, fun hIff => ?_⟩
            have hInB : inByteSpan aStart bSize (aStart + aSize) :=
              ⟨Nat.le_add_right aStart aSize,
               Nat.add_lt_add_left hSzLt aStart⟩
            exact Nat.lt_irrefl _ (hIff.mpr hInB).2
          | inr hSzGe =>
            cases Nat.lt_or_ge bSize aSize with
            | inl hSzLtB =>
              refine ⟨aStart + bSize, fun hIff => ?_⟩
              have hInA : inByteSpan aStart aSize (aStart + bSize) :=
                ⟨Nat.le_add_right aStart bSize,
                 Nat.add_lt_add_left hSzLtB aStart⟩
              exact Nat.lt_irrefl _ (hIff.mp hInA).2
            | inr hSzLeB =>
              have hEqSz := Nat.le_antisymm hSzLeB hSzGe
              rw [natBeq_of_eq hEqSz] at hEx
              exact Bool.noConfusion hEx
  · intro ⟨hShared, ⟨diffOff, hDiff⟩⟩
    have hInt : spansIntersect aStart aSize bStart bSize = true :=
      (spansIntersect_iff_exists_shared_byte _ _ _ _).mpr hShared
    rw [hInt]
    cases hEx : spansExactMatch aStart aSize bStart bSize with
    | false => rfl
    | true =>
      unfold spansExactMatch at hEx
      cases hSt : Nat.beq aStart bStart with
      | false =>
        rw [hSt] at hEx
        exact Bool.noConfusion hEx
      | true =>
        rw [hSt] at hEx
        have hEqSt := natEq_of_beq hSt
        have hEqSz := natEq_of_beq hEx
        subst hEqSt
        subst hEqSz
        exact False.elim (hDiff Iff.rfl)

/-! ## Part III: Symbolic `ptrCast` Target Alignment Check -/

/-- Symbolic alignment check for casting a provenance-bearing pointer with
declaration alignment `2^declAlignLog2` and relative byte offset `relOff` to a
target pointee type of alignment `2^targetAlignLog2`. -/
@[expose] def ptrCastOffsetAligned
    (declAlignLog2 relOff targetAlignLog2 : Nat) : Bool :=
  symbolicOffsetAlignOk declAlignLog2 relOff targetAlignLog2

/-- Full `ptrCast` target-alignment oracle:
- For provenance-bearing pointers `some (declAlignLog2, relOff)`, enforces
  `ptrCastOffsetAligned` (rejecting both misaligned offsets and over-aligned
  casts of under-aligned stack locals).
- For provenance-free pointers `none`, admits null (`rawAddr = 0`) and
  `1`-byte-aligned character pointer casts (`targetAlignLog2 = 0`), failing
  closed on unverified non-null integer-derived addresses. -/
@[expose] def ptrCastValid
    (ptrProv? : Option (Nat × Nat)) (rawAddr targetAlignLog2 : Nat) : Bool :=
  match ptrProv? with
  | some (declAlignLog2, relOff) =>
    ptrCastOffsetAligned declAlignLog2 relOff targetAlignLog2
  | none =>
    Nat.beq rawAddr 0 || Nat.beq targetAlignLog2 0

/-- Null pointer casts are valid at every `targetAlignLog2` (`[]` axioms). -/
theorem ptrCastValid_null (targetAlignLog2 : Nat) :
    ptrCastValid none 0 targetAlignLog2 = true :=
  rfl

/-- Casting any provenance-bearing pointer to a `1`-byte-aligned character
pointer (`targetAlignLog2 = 0`) always succeeds (`[]` zero axioms). -/
theorem ptrCastOffsetAligned_byte_target (declAlignLog2 relOff : Nat) :
    ptrCastOffsetAligned declAlignLog2 relOff 0 = true := by
  unfold ptrCastOffsetAligned symbolicOffsetAlignOk symbolicDeclAlignOk
  have hMod : Nat.mod relOff 1 = 0 :=
    natMod_eq_zero_of_isDvd (isDvd_one_left relOff)
  change (Nat.ble 0 declAlignLog2 && Nat.beq (Nat.mod relOff 1) 0) = true
  rw [(natBle_iff_le 0 declAlignLog2).mpr (Nat.zero_le declAlignLog2),
    natBeq_of_eq hMod]
  rfl

/-- `ptrCastValid` on a provenance-bearing pointer succeeds iff
`baseAddr + relOff` is `2^targetAlignLog2`-aligned across all
`2^declAlignLog2`-aligned base addresses (`[]` zero axioms). -/
theorem ptrCastValid_prov_iff_all_bases
    (declAlignLog2 relOff rawAddr targetAlignLog2 : Nat) :
    ptrCastValid (some (declAlignLog2, relOff)) rawAddr targetAlignLog2 =
        true ↔
      ∀ baseAddr : Nat,
        IsDvd (Nat.pow 2 declAlignLog2) baseAddr →
        IsDvd (Nat.pow 2 targetAlignLog2) (baseAddr + relOff) :=
  symbolicOffsetAlignOk_iff_all_aligned_bases
    declAlignLog2 relOff targetAlignLog2

end Anneal.RepAlgebra

end
