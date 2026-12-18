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
# `TrailingSliceLayout::padding_for_elems`

Specifies `layout::TrailingSliceLayout::padding_for_elems` (body `0`) of
unmodified `zerocopy/src/layout.rs`, verified under `UnitTheoremV2` together
with its two callees `layout::RoundingAlignAndPhase::components` (body `1`)
and `util::padding_needed_for` (body `2`).

`padding_for_elems(self, elems)` returns the difference between the complete
object size and the end of the trailing slice for `elems` elements, modulo
`usize::MAX + 1`. Over the natural numbers, with `(size_align, size_phase)`
the alignment and phase that `self.size_rounding_align_and_phase` encodes as
`size_align + size_phase`, the object size is

```text
size_base + round_up(size_phase + elems * elem_size, size_align)
```

and the trailing slice ends at `offset + elems * elem_size`. This is the
contract that the `kani::ensures` clause of `padding_for_elems` states with
wrapping arithmetic: `size_align` is a power of two and so divides
`usize::MAX + 1`, which makes the wrapping computation congruent to this one.

All three bodies are safe functions and are proved well-formed on every valid
entry. `padding_for_elems` is proved to return exactly this value, with caller
memory unchanged, as its unique terminal outcome on every valid entry.
-/

/-- All three bodies are safe functions, so `BodyVerifiedV2` never consults
the safety precondition. -/
def safetyPre (_identity : String) (_q : Query) : Prop := True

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

def paddingForElemsIdentity : String :=
  "rust-path-v1::layout::TrailingSliceLayout::padding_for_elems"

def componentsIdentity : String :=
  "rust-path-v1::layout::RoundingAlignAndPhase::components"

def paddingNeededForIdentity : String :=
  "rust-path-v1::util::padding_needed_for"

/-- Body `defId` is the safe function `identity`. -/
def safeBody (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body => body.identity = identity ∧ body.isUnsafe = false

/-- Body `0` is the safe function `padding_for_elems`. Every valid entry
passes a `TrailingSliceLayout` and an element count `elems`. The layout's
nonzero `size_rounding_align_and_phase` is `2^k + phase` for the unique
alignment `2^k` and phase `phase < 2^k` that `RoundingAlignAndPhase` encodes.
On that entry the body returns the unique `padding < 2^64` with

```text
padding + (offset + elems * elem_size)
    ≡ size_base + round_up(phase + elems * elem_size, 2^k)  (mod 2^64)
```

and leaves caller memory unchanged. -/
def paddingForElemsPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = paddingForElemsIdentity ∧ body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ offset elemSize sizeBase elems k phase padding : Nat,
        offset < usizeModulus ∧ elemSize < usizeModulus ∧
        sizeBase < usizeModulus ∧ elems < usizeModulus ∧
        phase < Nat.pow 2 k ∧ Nat.pow 2 k + phase < usizeModulus ∧
        q.args = [trailingSliceLayoutVal offset elemSize sizeBase
          (Nat.pow 2 k + phase), usizeVal elems] ∧
        padding < usizeModulus ∧
        (padding + (offset + elems * elemSize)) % usizeModulus =
          (sizeBase + roundUp (phase + elems * elemSize) (Nat.pow 2 k)) %
            usizeModulus ∧
        returnsExactly p 0 q (.returned ⟨usizeVal padding, q.callerMem⟩)

def property (p : Program) : Prop :=
  paddingForElemsPost p ∧
  safeBody p 1 componentsIdentity ∧
  safeBody p 2 paddingNeededForIdentity

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
