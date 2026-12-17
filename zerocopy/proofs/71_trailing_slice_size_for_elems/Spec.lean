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
# `TrailingSliceLayout::size_for_elems`

Specifies the safe function `layout::TrailingSliceLayout::size_for_elems`
(body `0`) of unmodified `zerocopy/src/layout.rs`, verified under
`UnitTheoremV2` together with the five safe functions it reaches:
`layout::TrailingSliceLayout::padding_for_elems` (body `1`),
`layout::RoundingAlignAndPhase::components` (body `2`),
`util::padding_needed_for` (body `3`),
`layout::TrailingSliceLayout::max_trailing_bytes` (body `4`), and
`util::round_down_to_next_multiple_of_alignment` (body `5`).

`size_for_elems(self, elems)` computes the size of the object that the layout
describes for `elems` trailing slice elements, or `None` if that size is not
representable in `usize`:

```text
let max_trailing_bytes = self.max_trailing_bytes(usize::MAX)?;
let trailing_size = self.elem_size.checked_mul(elems)?;
if trailing_size > max_trailing_bytes { return None; }
let trailing_end = self.offset.wrapping_add(trailing_size);
Some(trailing_end.wrapping_add(self.padding_for_elems(elems)))
```

Over the natural numbers, with `(size_align, size_phase)` the alignment and
phase that `self.size_rounding_align_and_phase` encodes as
`size_align + size_phase`, the complete object has size

```text
size_base + round_up(size_phase + elems * elem_size, size_align)
```

The function's `kani::ensures` clause states that it returns
`elems.checked_mul(self.elem_size).and_then(|bytes|
proofs::slice_dst_size_for_trailing_bytes(self, bytes))`. That model adds
`size_phase`, the padding to `size_align`, and `size_base` to the trailing byte
count with checked arithmetic. Each partial sum is at most the complete object
size, so the model returns `Some` of the complete object size exactly when that
size is at most `usize::MAX`, and `None` otherwise. `sizeForElemsResult` states
this result directly. On every valid entry, body `0` is proved well-formed and
to return exactly that result, with caller memory unchanged, as its unique
terminal outcome.

Body `0` passes `&self` to `max_trailing_bytes`, so body `4` takes a reference
into caller memory. The five safe callees are proved well-formed on every valid
entry, including, for body `4`, every valid reference argument.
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

/-- The `Option<usize>` value `o`. -/
def optUsizeVal : Option Nat → Val
  | none => .optionVal none
  | some n => .optionVal (some (usizeVal n))

/-- `x` rounded up to the next multiple of `a`, over the natural numbers. -/
def roundUp (x a : Nat) : Nat := (x + (a - 1)) / a * a

/-- The `TrailingSliceLayout` value with fields `offset`, `elem_size`,
`size_base`, and `size_rounding_align_and_phase` in declaration order. The last
field is a `RoundingAlignAndPhase`, a wrapper around the nonzero integer
`encoded`. -/
def trailingSliceLayoutVal (offset elemSize sizeBase encoded : Nat) : Val :=
  .tuple [usizeVal offset, usizeVal elemSize, usizeVal sizeBase,
    .tuple [usizeVal encoded]]

/-- The complete object size, over the natural numbers, of a layout with
`size_base` `sizeBase`, element size `elemSize`, rounding alignment `2^k`, and
rounding phase `phase`, for `elems` trailing elements. -/
def objectSize (elemSize sizeBase elems k phase : Nat) : Nat :=
  sizeBase + roundUp (phase + elems * elemSize) (Nat.pow 2 k)

/-- The result that the `kani::ensures` clause of `size_for_elems` specifies:
the complete object size if it fits in `usize`, and `None` otherwise. -/
def sizeForElemsResult (elemSize sizeBase elems k phase : Nat) : Option Nat :=
  if objectSize elemSize sizeBase elems k phase < usizeModulus then
    some (objectSize elemSize sizeBase elems k phase)
  else
    none

def sizeForElemsIdentity : String :=
  "rust-path-v1::layout::TrailingSliceLayout::size_for_elems"

def paddingForElemsIdentity : String :=
  "rust-path-v1::layout::TrailingSliceLayout::padding_for_elems"

def componentsIdentity : String :=
  "rust-path-v1::layout::RoundingAlignAndPhase::components"

def paddingNeededForIdentity : String :=
  "rust-path-v1::util::padding_needed_for"

def maxTrailingBytesIdentity : String :=
  "rust-path-v1::layout::TrailingSliceLayout::max_trailing_bytes"

def roundDownIdentity : String :=
  "rust-path-v1::util::round_down_to_next_multiple_of_alignment"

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

/-- All six bodies are safe functions, so `BodyVerifiedV2` requires each to be
well-formed on every valid entry and never consults this precondition. -/
def safetyPre (_identity : String) (_q : Query) : Prop := True

/-- Body `defId` is the safe function `identity`. -/
def safeBody (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body => body.identity = identity ∧ body.isUnsafe = false

/-- Body `0` is the safe function `size_for_elems`. Every valid entry `q`
passes a `TrailingSliceLayout` and an element count, as `entryArgs` describes,
and the body returns `sizeForElemsResult` for those arguments, leaving caller
memory unchanged. -/
def sizeForElemsPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = sizeForElemsIdentity ∧ body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      (∃ offset elemSize sizeBase elems k phase : Nat,
        entryArgs q offset elemSize sizeBase elems k phase) ∧
      ∀ offset elemSize sizeBase elems k phase : Nat,
        entryArgs q offset elemSize sizeBase elems k phase →
        returnsExactly p 0 q
          (.returned ⟨optUsizeVal
            (sizeForElemsResult elemSize sizeBase elems k phase),
            q.callerMem⟩)

def property (p : Program) : Prop :=
  sizeForElemsPost p ∧
  safeBody p 1 paddingForElemsIdentity ∧
  safeBody p 2 componentsIdentity ∧
  safeBody p 3 paddingNeededForIdentity ∧
  safeBody p 4 maxTrailingBytesIdentity ∧
  safeBody p 5 roundDownIdentity

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
