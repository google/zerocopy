-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic

@[expose] public section

/-!
# Declarative Object-Geometry and Target Storage Contracts (`Core`)

Temporary theory-side copy of `Trusted.Layout` (M2). When M2 lands, these
become `abbrev`s of `Trusted.Layout.*` (with `TargetEndian` aliased to
`Trusted.MirAst.TargetEndian`) and are deleted.

1. **Declarative divisibility and alignment rounding (`IsDvd`, `IsRoundUp`):**
   Algorithm-neutral relational contracts paired with computable `alignUp`
   equivalence proofs in `Anneal.RepAlgebra.RoundUp`.
2. **Explicit target storage parameters (`TargetStorageSpec`):**
   Supplies `storageUnitBits`, `pointerBits`, `endian`, `allocMaxUnits`,
   `typeMaxUnits`, `maxAlignLog2`, and `stackHeadroomBytes` without hardcoded
   endianness or pointer-width constants.
3. **Universal object-geometry carrier (`Geometry D`, `GeometryEvalResult`):**
   Proof-free `{ extent, alignLog2, offsetOf }` carrier where positive
   power-of-two alignment (`2^alignLog2`) holds by construction, keeping pure
   spatial placement separate from byte-role validity and interior mutability.
4. **First-customer `zerocopy` DST layout descriptors (`TrailingSliceSpec`,
   `ValidTrailingSliceSpec`, `DstLayoutSpec`, `ValidatedVtableGeom`):**
   Field-for-field descriptors matching `zerocopy/src/layout.rs` lines `34-50`,
   `65`, and `153-207`.
-/

namespace Anneal.RepAlgebra

/-- Constructive divisibility predicate `∃ k, b = a * k`. -/
def IsDvd (a b : Nat) : Prop :=
  ∃ k : Nat, b = a * k

/-- Declarative least-aligned-multiple contract: `r` is the smallest multiple
of positive `a` satisfying `n ≤ r`. -/
structure IsRoundUp (n a r : Nat) : Prop where
  alignPos : 0 < a
  dvd      : IsDvd a r
  ge       : n ≤ r
  minimal  : ∀ m : Nat, IsDvd a m → n ≤ m → r ≤ m

/-- Byte order of multi-byte integers in memory (temporary copy of M2
`Trusted.MirAst.TargetEndian`). -/
inductive TargetEndian where
  | little
  | big

/-- Explicit target storage and ABI ceiling parameters consulted by layout,
allocation, and stack checks (`allocMaxUnits` and `pointerBits` come solely
from `TargetStorageSpec`). -/
structure TargetStorageSpec where
  storageUnitBits    : Nat
  pointerBits        : Nat
  endian             : TargetEndian
  allocMaxUnits      : Nat
  typeMaxUnits       : Nat
  maxAlignLog2       : Nat
  stackHeadroomBytes : Nat

/-- Universal proof-free object-geometry output parameterized over subobject
designator type `D`. Alignment in storage units is `2^alignLog2`, which is
strictly positive by construction. -/
structure Geometry (D : Type) where
  extent    : Nat
  alignLog2 : Nat
  offsetOf  : D → Option Nat

/-- Alignment in storage units (`2^g.alignLog2 > 0` by construction). -/
def Geometry.alignBytes {D : Type} (g : Geometry D) : Nat :=
  Nat.pow 2 g.alignLog2

/-- Explicit 3-way layout-evaluation result distinguishing arithmetic size
overflow from unsupported constructs. -/
inductive GeometryEvalResult (α : Type) where
  | ok (val : α)
  | sizeOverflow
  | unsupportedConstruct

/-- Universal object-geometry well-formedness: every addressable designator
offset lies within `[0, g.extent]` uniformly across positive-size (`extent > 0`)
and zero-sized (`extent = 0`) objects. -/
structure ValidGeometry {D : Type} (g : Geometry D) : Prop where
  offsetsInBounds : ∀ (d : D) (off : Nat),
    g.offsetOf d = some off → off ≤ g.extent

/-- Rust type-level geometry invariant refining `ValidGeometry`: extent is a
multiple of `2^alignLog2`, bounded by `typeMaxUnits`, with bounded alignment
exponent `alignLog2 ≤ maxAlignLog2`. -/
structure RustTypeValidGeometry {D : Type}
    (typeMaxUnits maxAlignLog2 : Nat) (g : Geometry D) : Prop
    extends ValidGeometry g where
  alignDivSize : IsDvd g.alignBytes g.extent
  sizeBounded  : g.extent ≤ typeMaxUnits
  alignBounded : g.alignLog2 ≤ maxAlignLog2

/-- Rust live-allocation geometry invariant (`ts.allocMaxUnits` and
`ts.maxAlignLog2` from `TargetStorageSpec`). -/
def RustAllocValidGeometry {D : Type}
    (ts : TargetStorageSpec) (g : Geometry D) : Prop :=
  RustTypeValidGeometry ts.allocMaxUnits ts.maxAlignLog2 g

/-- Pure vtable geometry payload for `dyn Trait` unsized tails. -/
structure ValidatedVtableGeom where
  size      : Nat
  alignLog2 : Nat

/-- Well-formedness of a `dyn Trait` vtable geometry witness under `ts`. -/
def ValidVtableGeom (ts : TargetStorageSpec)
    (vt : ValidatedVtableGeom) : Prop :=
  IsDvd (Nat.pow 2 vt.alignLog2) vt.size ∧
    vt.size ≤ ts.allocMaxUnits ∧
    vt.alignLog2 ≤ ts.maxAlignLog2

/-- `zerocopy::TrailingSliceLayout` descriptor (`zerocopy/src/layout.rs` lines
`34-42`, `65`, and `153-207`), pairing `DstLayout::align` (`2^outerAlignLog2`)
with `offset`, `elem_size`, `size_base`, and `size_rounding_align_and_phase`
decoded into `(2^sizeAlignLog2, sizePhase)`. -/
structure TrailingSliceSpec where
  outerAlignLog2 : Nat
  offset         : Nat
  elemSize       : Nat
  sizeBase       : Nat
  sizeAlignLog2  : Nat
  sizePhase      : Nat

/-- Trailing-slice rounding alignment in storage units (`2^s.sizeAlignLog2`). -/
def TrailingSliceSpec.sizeAlign (s : TrailingSliceSpec) : Nat :=
  Nat.pow 2 s.sizeAlignLog2

/-- Outer DST alignment in storage units (`2^s.outerAlignLog2`). -/
def TrailingSliceSpec.outerAlign (s : TrailingSliceSpec) : Nat :=
  Nat.pow 2 s.outerAlignLog2

/-- Declarative well-formedness of a `TrailingSliceSpec`
(`zerocopy/src/layout.rs:75, 180-206`), guaranteeing suffix-cast alignment
preservation and underflow-free `padding_for_elems` across all element counts.
-/
structure ValidTrailingSliceSpec (s : TrailingSliceSpec) : Prop where
  elemSizePos      : 0 < s.elemSize
  outerLeSizeAlign : s.outerAlignLog2 ≤ s.sizeAlignLog2
  phaseLtAlign     : s.sizePhase < s.sizeAlign
  outerDivBase     : IsDvd s.outerAlign s.sizeBase
  offsetBounded    : s.offset ≤ s.sizeBase + s.sizePhase

/-- Unified `zerocopy::DstLayout` size/alignment specification
(`zerocopy/src/layout.rs:34-50`) covering `SizeInfo::Sized` and
`SizeInfo::SliceDst`. -/
inductive DstLayoutSpec where
  | sized (size : Nat) (alignLog2 : Nat)
  | sliceDst (spec : TrailingSliceSpec)

/-- Lift a plain `(size, alignLog2)` pair into an address-space-neutral
`Geometry Empty` carrying no subobject designators. -/
def sizedGeometry (size alignLog2 : Nat) : Geometry Empty :=
  { extent := size
    alignLog2 := alignLog2
    offsetOf := fun e => Empty.elim e }

/-- Erase subobject designators from any `Geometry D`, retaining its root
extent and alignment exponent as a `Geometry Empty`. -/
def Geometry.eraseDesignators {D : Type} (g : Geometry D) : Geometry Empty :=
  sizedGeometry g.extent g.alignLog2

/-- Unified pointer metadata carried by thin vs. wide pointers (`none` for thin
pointers, `sliceLen len` for slice tails, and `vtable vt` for `dyn Trait`). -/
inductive PtrMeta where
  | none
  | sliceLen (len : Nat)
  | vtable (vt : ValidatedVtableGeom)

/-- Subobject designator for struct fields (0-based source declaration index).
-/
abbrev FieldIdx := Nat

/-- Subobject designator for fixed-array and dynamically-sized slice elements
(0-based element index). -/
abbrev ArrayElemIdx := Nat

/-- Non-recursive total list lookup via `List.foldr` (`0` `._unsafe_rec`). -/
def listGet? {α : Type} (xs : List α) (idx : Nat) : Option α :=
  List.foldr
    (fun x rest i =>
      match i with
      | 0 => some x
      | n + 1 => rest n)
    (fun _ => none)
    xs idx

/-- Subobject byte span of a single struct field: offset, byte size, and
required alignment exponent (`2^alignLog2`). -/
structure StructFieldSpan where
  offset    : Nat
  size      : Nat
  alignLog2 : Nat

/-- Project a list of `StructFieldSpan` values to raw `(offset, size)` pairs
via `List.foldr` (`0` `._unsafe_rec`). -/
def structFieldNatSpans (spans : List StructFieldSpan) : List (Nat × Nat) :=
  List.foldr (fun sp acc => (sp.offset, sp.size) :: acc) [] spans

/-- Return `true` when `(offset, size)` span `a` is disjoint from every span in
`xs`, ignoring zero-sized spans (`0` `._unsafe_rec`). -/
def natSpanDisjointWith (a : Nat × Nat) (xs : List (Nat × Nat)) : Bool :=
  List.foldr
    (fun b acc =>
      (Nat.beq a.2 0 || Nat.beq b.2 0 ||
        Nat.ble (a.1 + a.2) b.1 ||
        Nat.ble (b.1 + b.2) a.1) && acc)
    true xs

/-- Pairwise disjointness of all non-zero-sized `(offset, size)` spans in `xs`
via `List.foldr` (`0` `._unsafe_rec`). -/
def natSpansPairwiseDisjoint (xs : List (Nat × Nat)) : Bool :=
  (List.foldr
    (fun a acc => (natSpanDisjointWith a acc.2 && acc.1, a :: acc.2))
    (true, []) xs).1

/-- Declarative well-formedness of struct field spans inside an object of
extent `extent` and alignment `2^alignLog2`:
1. Every field offset satisfies `sp.offset ≤ extent` (explicitly enforcing
   in-bounds placement for zero-sized fields) and
   `sp.offset + sp.size ≤ extent`.
2. Every field alignment satisfies `sp.alignLog2 ≤ alignLog2` and divides
   `sp.offset` (`IsDvd (2^sp.alignLog2) sp.offset`).
3. All non-zero-sized field spans are pairwise disjoint. -/
structure ValidStructFieldSpans (extent alignLog2 : Nat)
    (spans : List StructFieldSpan) : Prop where
  fieldValid : ∀ (i : FieldIdx) (sp : StructFieldSpan),
    listGet? spans i = some sp →
      sp.offset ≤ extent ∧
      sp.offset + sp.size ≤ extent ∧
      sp.alignLog2 ≤ alignLog2 ∧
      IsDvd (Nat.pow 2 sp.alignLog2) sp.offset
  pairwiseDisjoint :
    natSpansPairwiseDisjoint (structFieldNatSpans spans) = true

/-- Build a `Geometry FieldIdx` for a struct from its total byte `size`,
alignment exponent `alignLog2`, and declaration-order `fieldOffsets`. -/
def structGeometry (size alignLog2 : Nat)
    (fieldOffsets : List Nat) : Geometry FieldIdx :=
  { extent := size
    alignLog2 := alignLog2
    offsetOf := listGet? fieldOffsets }

/-- Build a `Geometry ArrayElemIdx` for a contiguous `[T; len]` array or `[T]`
slice of `len` elements with element size `elemSize` and alignment exponent
`elemAlignLog2`. -/
def arrayGeometry (elemSize elemAlignLog2 len : Nat) :
    Geometry ArrayElemIdx :=
  { extent := len * elemSize
    alignLog2 := elemAlignLog2
    offsetOf := fun idx =>
      if Nat.blt idx len then some (idx * elemSize) else none }

end Anneal.RepAlgebra

end
