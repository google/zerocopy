-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-!
# `TrailingSliceLayout::size_for_elems_unchecked`

Specifies the `unsafe fn`
`layout::TrailingSliceLayout::size_for_elems_unchecked` (body `0`) of
unmodified `zerocopy/src/layout.rs`, verified under `UnitTheoremV2` together
with the three safe functions it reaches:
`layout::TrailingSliceLayout::padding_for_elems` (body `1`),
`layout::RoundingAlignAndPhase::components` (body `2`), and
`util::padding_needed_for` (body `3`).

`size_for_elems_unchecked(self, elems)` computes the size of the object that
the layout describes for `elems` trailing slice elements:

```text
let trailing_size = elems.unchecked_mul(self.elem_size);
let trailing_end = self.offset.unchecked_add(trailing_size);
trailing_end.unchecked_add(self.padding_for_elems(elems))
```

Overflow in any of the three unchecked operations is undefined behavior.

Over the natural numbers, with `(size_align, size_phase)` the alignment and
phase that `self.size_rounding_align_and_phase` encodes as
`size_align + size_phase`, the trailing slice ends at
`offset + elems * elem_size` and the complete object has size

```text
size_base + round_up(size_phase + elems * elem_size, size_align)
```

The function's `# Safety` section requires that the trailing slice's byte
range `offset..offset + elems * elem_size` be representable in `usize` and
contained within the complete object size, which must also fit in `usize`.
`safeCall` states this requirement and `safetyPre` imposes it on body `0`.
On every valid entry that meets it, body `0` is proved well-formed, so none of
the unchecked operations overflows, and is proved to return exactly the
complete object size, with caller memory unchanged, as its unique terminal
outcome.

The function's `kani::requires` and `kani::ensures` clauses state this
contract in terms of `TrailingSliceLayout::size_for_elems`, which is
documented to return the complete object size when that size fits in `usize`.
This unit does not capture `size_for_elems`, so the specification instead
states the object size by the formula above, which is the one that the
`TrailingSliceLayout` type documents.

The three safe functions are proved well-formed on every valid entry.
-/

/-- On entry `q`, body `defId` is well-formed, returns `out`, and has no other
terminal outcome. -/
def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

/-- `usize::MAX + 1` on the 64-bit target. -/
def usizeModulus : Nat := 18446744073709551616

/-- The `usize` value `n`. -/
def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- `x` rounded up to the next multiple of `a`, over the natural numbers. -/
def roundUp (x a : Nat) : Nat := (x + (a - 1)) / a * a

/-- The `TrailingSliceLayout` value with fields `offset`, `elem_size`,
`size_base`, and `size_rounding_align_and_phase` in declaration order. The last
field is a `RoundingAlignAndPhase`, a wrapper around the nonzero integer
`encoded`. -/
def trailingSliceLayoutVal (offset elemSize sizeBase encoded : Nat) : Val :=
  .tuple [usizeVal offset, usizeVal elemSize, usizeVal sizeBase,
    .tuple [usizeVal encoded]]

def sizeForElemsUncheckedIdentity : String :=
  "rust-path-v1::layout::TrailingSliceLayout::size_for_elems_unchecked"

def paddingForElemsIdentity : String :=
  "rust-path-v1::layout::TrailingSliceLayout::padding_for_elems"

def componentsIdentity : String :=
  "rust-path-v1::layout::RoundingAlignAndPhase::components"

def paddingNeededForIdentity : String :=
  "rust-path-v1::util::padding_needed_for"

/-- Entry `q` passes the `TrailingSliceLayout` with fields `offset`,
`elem_size`, and `size_base`, and the element count `elems`. The layout's
nonzero `size_rounding_align_and_phase` is `2^k + phase` for the alignment
`2^k` and phase `phase < 2^k` that `RoundingAlignAndPhase` encodes. -/
def entryArgs (q : Query) (offset elemSize sizeBase elems k phase : Nat) :
    Prop :=
  offset < usizeModulus ∧ elemSize < usizeModulus ∧
  sizeBase < usizeModulus ∧ elems < usizeModulus ∧
  phase < Nat.pow 2 k ∧ Nat.pow 2 k + phase < usizeModulus ∧
  q.args = [trailingSliceLayoutVal offset elemSize sizeBase
    (Nat.pow 2 k + phase), usizeVal elems]

/-- The `# Safety` requirement of `size_for_elems_unchecked`, where `padding`
is the number of bytes between the end of the trailing slice and the end of
the complete object. In order, the conjuncts state that:

1. the trailing slice's size `elems * elem_size` fits in `usize`, so
   `unchecked_mul` does not overflow;
2. the trailing slice's end `offset + elems * elem_size` fits in `usize`, so
   the first `unchecked_add` does not overflow;
3. the complete object ends `padding` bytes after the trailing slice, so it
   contains the trailing slice; and
4. the complete object's size fits in `usize`, so the second `unchecked_add`,
   which adds the trailing padding that `padding_for_elems` returns to the
   trailing slice's end, does not overflow.

Conjuncts 3 and 4 imply conjuncts 1 and 2. All four are stated because each
of conjuncts 1, 2, and 4 rules out overflow in one unchecked operation. -/
def safeCall (offset elemSize sizeBase elems k phase padding : Nat) : Prop :=
  elems * elemSize < usizeModulus ∧
  offset + elems * elemSize < usizeModulus ∧
  offset + elems * elemSize + padding =
    sizeBase + roundUp (phase + elems * elemSize) (Nat.pow 2 k) ∧
  offset + elems * elemSize + padding < usizeModulus

/-- Entry `q` of `size_for_elems_unchecked` meets the function's `# Safety`
requirement. -/
def sizeForElemsUncheckedSafety (q : Query) : Prop :=
  ∃ offset elemSize sizeBase elems k phase padding : Nat,
    entryArgs q offset elemSize sizeBase elems k phase ∧
    safeCall offset elemSize sizeBase elems k phase padding

/-- `size_for_elems_unchecked` is the only `unsafe` body, and its callers must
meet `sizeForElemsUncheckedSafety`. The other three bodies are safe functions:
`BodyVerifiedV2` requires them to be well-formed on every valid entry and
never consults their safety precondition. -/
def safetyPre (identity : String) (q : Query) : Prop :=
  if identity = sizeForElemsUncheckedIdentity then
    sizeForElemsUncheckedSafety q
  else
    True

/-- Body `defId` is the safe function `identity`. -/
def safeBody (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body => body.identity = identity ∧ body.isUnsafe = false

/-- Body `0` is the `unsafe` function `size_for_elems_unchecked`. Every valid
entry `q` passes a `TrailingSliceLayout` and an element count, as `entryArgs`
describes. Whenever those arguments meet `safeCall` with trailing padding
`padding`, the body returns

```text
offset + elems * elem_size + padding
    = size_base + round_up(phase + elems * elem_size, 2^k)
```

which is the complete object size, and leaves caller memory unchanged. -/
def sizeForElemsUncheckedPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = sizeForElemsUncheckedIdentity ∧ body.isUnsafe = true ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      (∃ offset elemSize sizeBase elems k phase : Nat,
        entryArgs q offset elemSize sizeBase elems k phase) ∧
      ∀ offset elemSize sizeBase elems k phase padding : Nat,
        entryArgs q offset elemSize sizeBase elems k phase →
        safeCall offset elemSize sizeBase elems k phase padding →
        returnsExactly p 0 q
          (.returned ⟨usizeVal (offset + elems * elemSize + padding),
            q.callerMem⟩)

def property (p : Program) : Prop :=
  sizeForElemsUncheckedPost p ∧
  safeBody p 1 paddingForElemsIdentity ∧
  safeBody p 2 componentsIdentity ∧
  safeBody p 3 paddingNeededForIdentity

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
