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
# `TrailingSliceLayout::advance` under `--panic abort`

Specifies the safe function `layout::TrailingSliceLayout::advance` (body `0`)
of unmodified `zerocopy/src/layout.rs`, verified under `panic = "abort"`
together with the three safe functions it calls:
`layout::RoundingAlignAndPhase::components` (body `1`),
`util::round_down_to_next_multiple_of_alignment` (body `2`), and
`layout::RoundingAlignAndPhase::new` (body `3`).

A `TrailingSliceLayout` has fields `offset`, `elem_size`, `size_base`, and
`size_rounding_align_and_phase`. The last field is a `RoundingAlignAndPhase`,
a nonzero integer that encodes the alignment `2^k` and the phase `phase < 2^k`
as `2^k + phase`. Every nonzero `usize` is such an encoding, for exactly one
`k` and `phase`. For a trailing slice of `elems` elements, the layout
describes an object of size

```text
size_base + round_up(phase + elems * elem_size, 2^k)
```

`advance(self, bytes, elem_size)` adds `bytes` to the phase, moves the whole
multiples of `2^k` of the sum into the base, and replaces the element size. In
`usize` arithmetic it computes

```text
phase_capacity = (usize::MAX - size_base) | (2^k - 1)
if bytes > phase_capacity - phase { return None }
advanced_phase = phase + bytes
Some(TrailingSliceLayout {
    offset,
    elem_size,  // the argument
    size_base: size_base + round_down(advanced_phase, 2^k),
    size_rounding_align_and_phase:
        RoundingAlignAndPhase::new(2^k, advanced_phase & (2^k - 1)),
})
```

The function's `kani::ensures` contract is stated in terms of
`size_offset() = round_down(size_base, 2^k) | phase`, which `sizeOffset`
writes as a sum because the two terms have disjoint set bits. Let
`target = sizeOffset size_base k phase + bytes` over the natural numbers. The
contract says that `advance` returns `None` exactly when `target` does not fit
in `usize`, and otherwise returns a layout with the same `offset` and
alignment, the new `elem_size`, the size offset `target`, and a `size_base`
congruent to the original modulo `2^k` (the contract's
`size_base & (align - 1)`).

`advancePost` states this contract and strengthens it: on every valid entry,
body `0` is proved to have exactly one terminal outcome, a `return` with
caller memory unchanged, so it never aborts. If `target` fits in `usize`, it
returns `Some` of the layout with

```text
size_base' = size_base + round_down(phase + bytes, 2^k)
phase'     = (phase + bytes) mod 2^k
```

which `advancedBase` and `advancedPhase` define, and which are proved to meet
the contract. Otherwise it returns `None`.

The callees have their own specifications:

- `componentsPost`: `components` returns `(2^k, phase)` for the encoding
  `2^k + phase`. Its `const_unreachable!()` arm, a panic under `--panic abort`,
  is never reached.
- `roundDownPost`: `round_down_to_next_multiple_of_alignment(n, align)`
  returns `n & !(align - 1)` on every valid entry. Its `debug_assert!` is
  compiled out, so it never panics.
- `roundingNewPost`: `RoundingAlignAndPhase::new(align, phase)` returns
  `RoundingAlignAndPhase(align + phase)` when `align` is a power of two and
  `phase < align`, and otherwise cleanly aborts on a failed `const_assert!`.
  `advance` calls it only with a power-of-two alignment and a phase below it.

All four bodies are safe (`isUnsafe = false`), pinned to their exact
`rust-path-v1` identities and argument counts, and proved well-formed on all
valid entries (`BodyVerifiedV2` via `UnitTheoremV2`).
-/

/-- On entry `q`, body `defId` has `out` as its unique terminal behavior. -/
def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

/-- On entry `q`, body `defId` cleanly aborts with caller memory unchanged as
its unique terminal behavior. -/
def abortsExactly (p : Program) (defId : DefId) (q : Query) : Prop :=
  returnsExactly p defId q (TerminalOut.aborted q.callerMem)

/-- All four bodies are safe functions, so `BodyVerifiedV2` never consults
the safety precondition. -/
def safetyPre (_identity : String) (_q : Query) : Prop := True

/-- `usize::MAX + 1` on the 64-bit target. -/
def usizeModulus : Nat := 18446744073709551616

/-- The `usize` value `n`. -/
def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- Mathematical characterization of a 64-bit `usize` power of two (`2^k` with
`0 ≤ k < 64`). -/
def isPowerOfTwoUsize (n : Nat) : Prop :=
  ∃ k : Nat, k < 64 ∧ n = Nat.pow 2 k

/-- `x` rounded down to a multiple of `a`, over the natural numbers. -/
def roundDown (x a : Nat) : Nat := x / a * a

/-- The `TrailingSliceLayout` value with fields `offset`, `elem_size`,
`size_base`, and `size_rounding_align_and_phase` in declaration order, where
the last field wraps the nonzero integer `encoded`. -/
def trailingSliceLayoutVal (offset elemSize sizeBase encoded : Nat) : Val :=
  .tuple [usizeVal offset, usizeVal elemSize, usizeVal sizeBase,
    .tuple [usizeVal encoded]]

/-- `Some(v)` of type `Option<TrailingSliceLayout>`. -/
def someVal (v : Val) : Val := .adtVal 1 (.tuple [v])

/-- `None` of type `Option<TrailingSliceLayout>`. -/
def noneVal : Val := .adtVal 0 (.tuple [])

/-- `TrailingSliceLayout::size_offset` of a layout with base `sizeBase`,
alignment `2^k`, and phase `phase < 2^k`: `round_down(size_base, 2^k) | phase`,
written as a sum because the two terms have disjoint set bits. -/
def sizeOffset (sizeBase k phase : Nat) : Nat :=
  roundDown sizeBase (Nat.pow 2 k) + phase

/-- The phase of the advanced layout: `(phase + bytes) mod 2^k`. -/
def advancedPhase (k phase bytes : Nat) : Nat :=
  (phase + bytes) % Nat.pow 2 k

/-- The base of the advanced layout: the whole multiples of `2^k` in
`phase + bytes` move into the base. -/
def advancedBase (sizeBase k phase bytes : Nat) : Nat :=
  sizeBase + roundDown (phase + bytes) (Nat.pow 2 k)

def advanceIdentity : String :=
  "rust-path-v1::layout::TrailingSliceLayout::advance"

def componentsIdentity : String :=
  "rust-path-v1::layout::RoundingAlignAndPhase::components"

def roundDownIdentity : String :=
  "rust-path-v1::util::round_down_to_next_multiple_of_alignment"

def roundingNewIdentity : String :=
  "rust-path-v1::layout::RoundingAlignAndPhase::new"

/-- Entry `q` of `advance` passes the `TrailingSliceLayout` with fields
`offset`, `elem_size`, and `size_base` and the encoding `2^k + phase` of its
alignment `2^k` and phase `phase < 2^k`, followed by `bytes` and the
replacement element size `newElemSize`. -/
def entryArgs (q : Query)
    (offset elemSize sizeBase k phase bytes newElemSize : Nat) : Prop :=
  offset < usizeModulus ∧ elemSize < usizeModulus ∧
  sizeBase < usizeModulus ∧ phase < Nat.pow 2 k ∧
  Nat.pow 2 k + phase < usizeModulus ∧ bytes < usizeModulus ∧
  newElemSize < usizeModulus ∧
  q.args = [trailingSliceLayoutVal offset elemSize sizeBase
    (Nat.pow 2 k + phase), usizeVal bytes, usizeVal newElemSize]

/-- Body `0` is `advance`. On every valid entry, which `entryArgs` describes,
let `target = sizeOffset sizeBase k phase + bytes`:

- if `target` fits in `usize`, the advanced base and phase satisfy the Kani
  contract (the base fits in `usize`, the phase is below `2^k`, so the
  alignment is unchanged, the size offset is `target`, and the base is
  congruent to `sizeBase` modulo `2^k`), and the body returns exactly
  `Some(TrailingSliceLayout { offset, elem_size: newElemSize, size_base:
  advancedBase, size_rounding_align_and_phase: 2^k + advancedPhase })` with
  caller memory unchanged;
- otherwise, it returns exactly `None` with caller memory unchanged.

In both cases `returnsExactly` rules out every other terminal outcome,
including an abort. -/
def advancePost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = advanceIdentity ∧ body.isUnsafe = false ∧
    body.argumentCount = 3 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      (∃ offset elemSize sizeBase k phase bytes newElemSize : Nat,
        entryArgs q offset elemSize sizeBase k phase bytes newElemSize) ∧
      ∀ offset elemSize sizeBase k phase bytes newElemSize : Nat,
        entryArgs q offset elemSize sizeBase k phase bytes newElemSize →
        (sizeOffset sizeBase k phase + bytes < usizeModulus →
          advancedBase sizeBase k phase bytes < usizeModulus ∧
          advancedPhase k phase bytes < Nat.pow 2 k ∧
          sizeOffset (advancedBase sizeBase k phase bytes) k
            (advancedPhase k phase bytes) =
            sizeOffset sizeBase k phase + bytes ∧
          advancedBase sizeBase k phase bytes % Nat.pow 2 k =
            sizeBase % Nat.pow 2 k ∧
          returnsExactly p 0 q
            (.returned ⟨someVal (trailingSliceLayoutVal offset newElemSize
              (advancedBase sizeBase k phase bytes)
              (Nat.pow 2 k + advancedPhase k phase bytes)), q.callerMem⟩)) ∧
        (usizeModulus ≤ sizeOffset sizeBase k phase + bytes →
          returnsExactly p 0 q (.returned ⟨noneVal, q.callerMem⟩))

/-- Entry `q` of `components` passes the encoding `2^k + phase` of the
alignment `2^k` and the phase `phase < 2^k`. -/
def componentsArgs (q : Query) (k phase : Nat) : Prop :=
  phase < Nat.pow 2 k ∧ Nat.pow 2 k + phase < usizeModulus ∧
  q.args = [.tuple [usizeVal (Nat.pow 2 k + phase)]]

/-- Body `1` is `components`. Every valid entry passes an encoding
`2^k + phase`, and the body returns exactly `(2^k, phase)` with caller memory
unchanged. -/
def componentsPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    body.identity = componentsIdentity ∧ body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      (∃ k phase : Nat, componentsArgs q k phase) ∧
      ∀ k phase : Nat, componentsArgs q k phase →
        returnsExactly p 1 q
          (.returned ⟨.tuple [usizeVal (Nat.pow 2 k), usizeVal phase],
            q.callerMem⟩)

/-- Body `2` is `round_down_to_next_multiple_of_alignment`. On every valid
entry `(n, align)` it returns exactly `n & !(align - 1)` in 64-bit arithmetic
with caller memory unchanged. -/
def roundDownPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 2 with
  | none => False
  | some body =>
    body.identity = roundDownIdentity ∧ body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.scalar n, .scalar align] =>
        returnsExactly p 2 q
          (.returned ⟨usizeVal (Nat.land n.bits.toNat
            (usizeModulus - 1 - (align.bits.toNat - 1))), q.callerMem⟩)
      | _ => False

/-- Body `3` is `RoundingAlignAndPhase::new`. When `align` is a power of two
and `phase < align`, `align | phase = align + phase`, the sum is nonzero and
fits in `usize`, and the body returns exactly
`RoundingAlignAndPhase(align + phase)` with caller memory unchanged.
Otherwise it cleanly aborts with caller memory unchanged. -/
def roundingNewPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 3 with
  | none => False
  | some body =>
    body.identity = roundingNewIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.scalar align, .scalar phase] =>
        (isPowerOfTwoUsize align.bits.toNat ∧
          phase.bits.toNat < align.bits.toNat →
          let encoded := align.bits.toNat + phase.bits.toNat
          Nat.lor align.bits.toNat phase.bits.toNat = encoded ∧
          0 < encoded ∧
          encoded < Nat.pow 2 64 ∧
          returnsExactly p 3 q
            (TerminalOut.returned
              ⟨.tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 encoded⟩],
               q.callerMem⟩)) ∧
        (¬ (isPowerOfTwoUsize align.bits.toNat ∧
          phase.bits.toNat < align.bits.toNat) →
          abortsExactly p 3 q)
      | _ => False

def property (p : Program) : Prop :=
  p.panicStrategy = .abort ∧
  p.hasLocalPanicHandler = false ∧
  advancePost p ∧
  componentsPost p ∧
  roundDownPost p ∧
  roundingNewPost p

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
