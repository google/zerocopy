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
# `RoundingAlignAndPhase` Codec Methods (`components` and `align`)

Specifies `RoundingAlignAndPhase::components` (`body_0`, safe) and
`RoundingAlignAndPhase::align` (`body_1`, safe) in `zerocopy/src/layout.rs`,
matching their Kani contracts (`layout.rs:100-147`) under `UnitTheoremV2` with
exact return values (`returnsExactly`) and caller memory preserved:

1. **`RoundingAlignAndPhase::components(self)`:** For every valid entry
   `self = RoundingAlignAndPhase(enc)` (`1 ≤ enc < 2^64`), returns `(align, phase)`
   where `align = 2^k` (`k < 64`), `phase < align`, and `align + phase = enc`.
   Also establishes the round-trip inverse of `RoundingAlignAndPhase::new`'s
   bitwise-OR encoding (`align | phase = align + phase` and
   `components(RoundingAlignAndPhase(align | phase)) = (align, phase)`).
2. **`RoundingAlignAndPhase::align(self)`:** For every valid entry
   `self = RoundingAlignAndPhase(enc)` (`1 ≤ enc < 2^64`), returns `align` where
   `align = 2^k` (`k < 64`), `align ≤ enc`, and `enc - align < align`, agreeing
   with `components(self).0` on every encoded `(align, phase)`.
-/

def componentsIdentity : String :=
  "rust-path-v1::layout::RoundingAlignAndPhase::components"

def alignIdentity : String :=
  "rust-path-v1::layout::RoundingAlignAndPhase::align"

/-- Both `components` and `align` are safe functions, so `BodyVerifiedV2`
proves `WellFormedV2` on every valid entry without consulting `safetyPre`. -/
def safetyPre (_identity : String) (_q : Query) : Prop := True

/-- On entry `q`, body `defId` is well-formed, returns `out`, and has no other
terminal outcome. -/
def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

/-- A 64-bit `usize` (or `NonZeroUsize`) scalar value. -/
def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- `a` is a representable 64-bit power of two (`2^k` with `k < 64`). -/
def isPowerOfTwo64 (a : Nat) : Prop :=
  ∃ k : Nat, k < 64 ∧ a = Nat.pow 2 k

/-- Functional specification of `RoundingAlignAndPhase::components` (`body_0`):
matches the Kani postcondition (`layout.rs:100-103`) on all valid entries and
proves round-trip recovery of `(align, phase)` from `align | phase`. -/
def componentsSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = componentsIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    (∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.tuple [.scalar encSv]] =>
        ∃ align phase : Nat,
          isPowerOfTwo64 align ∧
          phase < align ∧
          align + phase = encSv.bits.toNat ∧
          returnsExactly p 0 q
            (.returned ⟨.tuple [usizeVal align, usizeVal phase], q.callerMem⟩)
      | _ => False) ∧
    (∀ (align phase : Nat) (q : Query),
      isPowerOfTwo64 align →
      phase < align →
      Nat.lor align phase = align + phase ∧
      (ValidEntryArgsV2 body q →
        q.args = [.tuple [usizeVal (Nat.lor align phase)]] →
        returnsExactly p 0 q
          (.returned ⟨.tuple [usizeVal align, usizeVal phase], q.callerMem⟩)))

/-- Functional specification of `RoundingAlignAndPhase::align` (`body_1`):
matches the Kani postcondition (`layout.rs:134-137`) on all valid entries and
proves exact recovery of `align` from `align | phase`. -/
def alignSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    body.identity = alignIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    (∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.tuple [.scalar encSv]] =>
        ∃ align : Nat,
          isPowerOfTwo64 align ∧
          align ≤ encSv.bits.toNat ∧
          encSv.bits.toNat - align < align ∧
          returnsExactly p 1 q
            (.returned ⟨usizeVal align, q.callerMem⟩)
      | _ => False) ∧
    (∀ (align phase : Nat) (q : Query),
      isPowerOfTwo64 align →
      phase < align →
      ValidEntryArgsV2 body q →
      q.args = [.tuple [usizeVal (Nat.lor align phase)]] →
      returnsExactly p 1 q
        (.returned ⟨usizeVal align, q.callerMem⟩))

def property (p : Program) : Prop :=
  componentsSpec p ∧ alignSpec p

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
