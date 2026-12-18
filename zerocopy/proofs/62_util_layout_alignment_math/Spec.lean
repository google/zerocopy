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
# Layout Alignment Math Helpers

Specifies four safe `const fn` helpers in unmodified `zerocopy/src/util/mod.rs`,
verified under `UnitTheoremV2` on the 64-bit target:

- `util::padding_needed_for(len: usize, align: NonZeroUsize) -> usize` (body
  `0`) returns `!(len.wrapping_sub(1)) & (align.get() - 1)` on every valid
  entry. When `align` is a power of two, that value is the padding
  `(align - len % align) % align` and satisfies the function's Kani contract
  (`PaddingContract`).
- `util::round_down_to_next_multiple_of_alignment(n: usize, align:
  NonZeroUsize) -> usize` (body `1`) returns `n & !(align.get() - 1)` on every
  valid entry. When `align` is a power of two, that value is
  `n / align * align` and satisfies the function's Kani contract
  (`RoundDownContract`). The capture compiles `debug_assert!` to a branch on
  the constant `false`, so the function does not panic on any valid entry.
- `util::max(a: NonZeroUsize, b: NonZeroUsize) -> NonZeroUsize` (body `2`)
  returns `b` if `a < b` and `a` otherwise.
- `util::min(a: NonZeroUsize, b: NonZeroUsize) -> NonZeroUsize` (body `3`)
  returns `b` if `a > b` and `a` otherwise.

Every body is pinned to its identity, safety, and argument count, and each
stated return value, with caller memory unchanged, is the unique terminal
outcome of every valid entry.

A valid `usize` or `NonZeroUsize` argument is a scalar `sv` whose payload
`sv.bits.toNat` is its value, which is below `usizeModulus` and, for
`NonZeroUsize`, nonzero (`ValidEntryArgsV2`).
-/

def paddingNeededForIdentity : String :=
  "rust-path-v1::util::padding_needed_for"

def roundDownIdentity : String :=
  "rust-path-v1::util::round_down_to_next_multiple_of_alignment"

def maxIdentity : String := "rust-path-v1::util::max"

def minIdentity : String := "rust-path-v1::util::min"

/-- All four bodies are safe functions, so `BodyVerifiedV2` never consults the
safety precondition. -/
def safetyPre (_identity : String) (_q : Query) : Prop := True

/-- On entry `q`, body `defId` is well-formed, returns `out`, and has no other
terminal outcome. -/
def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

/-- `usize::MAX + 1` on the 64-bit target (`2 ^ 64`). -/
def usizeModulus : Nat := 18446744073709551616

/-- The `usize` value `n`. -/
def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- `x.wrapping_sub(1)` for `x : usize`. -/
def wrappingSubOne (x : Nat) : Nat :=
  (x + (usizeModulus - 1)) % usizeModulus

/-- `!x` for `x : usize`. -/
def usizeNot (x : Nat) : Nat := usizeModulus - 1 - x

/-- `!(len.wrapping_sub(1)) & (align - 1)`, the expression that
`padding_needed_for(len, align)` evaluates. -/
def paddingNeededFor (len align : Nat) : Nat :=
  Nat.land (usizeNot (wrappingSubOne len)) (align - 1)

/-- `n & !(align - 1)`, the expression that
`round_down_to_next_multiple_of_alignment(n, align)` evaluates. -/
def roundDown (n align : Nat) : Nat :=
  Nat.land n (usizeNot (align - 1))

/-- `align.is_power_of_two()`. -/
def IsPowerOfTwo (align : Nat) : Prop := ∃ k : Nat, align = Nat.pow 2 k

/-- The Kani contract of `padding_needed_for` for the result `pad`, plus its
closed form. In order: `pad < align` (`kani::ensures(|&p| p < align.get())`);
`len + pad` is a multiple of `align`; so is its wrapping sum
(`kani::ensures(|&p| len.wrapping_add(p) % align.get() == 0)`); and `pad` is
the distance from `len` up to the next multiple of `align`. -/
def PaddingContract (len align pad : Nat) : Prop :=
  pad < align ∧
  (len + pad) % align = 0 ∧
  ((len + pad) % usizeModulus) % align = 0 ∧
  pad = (align - len % align) % align

/-- The Kani contract of `round_down_to_next_multiple_of_alignment` for the
result `m`, plus its closed form. In order: `m <= n && m % align.get() == 0`;
`m` is the largest such multiple, since the next one exceeds `n` (the
`checked_add` clause, stated without overflow and as a difference); and `m` is
`n` rounded down to a multiple of `align`. -/
def RoundDownContract (n align m : Nat) : Prop :=
  m ≤ n ∧
  m % align = 0 ∧
  n < m + align ∧
  n - m < align ∧
  m = n / align * align

/-- Body `0` is the safe function `util::padding_needed_for`. -/
def paddingNeededForPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = paddingNeededForIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.scalar len, .scalar align] =>
        returnsExactly p 0 q (.returned
          ⟨usizeVal (paddingNeededFor len.bits.toNat align.bits.toNat),
           q.callerMem⟩) ∧
        (IsPowerOfTwo align.bits.toNat →
          PaddingContract len.bits.toNat align.bits.toNat
            (paddingNeededFor len.bits.toNat align.bits.toNat))
      | _ => False

/-- Body `1` is the safe function
`util::round_down_to_next_multiple_of_alignment`. -/
def roundDownPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    body.identity = roundDownIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.scalar n, .scalar align] =>
        returnsExactly p 1 q (.returned
          ⟨usizeVal (roundDown n.bits.toNat align.bits.toNat),
           q.callerMem⟩) ∧
        (IsPowerOfTwo align.bits.toNat →
          RoundDownContract n.bits.toNat align.bits.toNat
            (roundDown n.bits.toNat align.bits.toNat))
      | _ => False

/-- Body `2` is the safe function `util::max`. -/
def maxPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 2 with
  | none => False
  | some body =>
    body.identity = maxIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.scalar a, .scalar b] =>
        returnsExactly p 2 q (.returned
          ⟨.scalar (if a.bits.toNat < b.bits.toNat then b else a),
           q.callerMem⟩)
      | _ => False

/-- Body `3` is the safe function `util::min`. -/
def minPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 3 with
  | none => False
  | some body =>
    body.identity = minIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.scalar a, .scalar b] =>
        returnsExactly p 3 q (.returned
          ⟨.scalar (if a.bits.toNat > b.bits.toNat then b else a),
           q.callerMem⟩)
      | _ => False

def property (p : Program) : Prop :=
  paddingNeededForPost p ∧ roundDownPost p ∧ maxPost p ∧ minPost p

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
