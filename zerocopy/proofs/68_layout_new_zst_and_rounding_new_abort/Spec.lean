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
# `RoundingAlignAndPhase::new` and `DstLayout::new_zst` under `--panic abort`

Specifies two safe panicking Profile v2 functions in unmodified
`zerocopy/src/layout.rs`, verified under `panic = "abort"`:

- `layout::RoundingAlignAndPhase::new` (`body_0`, `layout.rs:77`):
  - When `align` is a power of two (`∃ k < 64, align = 2^k`) and
    `phase < align`, `align | phase = align + phase`, `0 < align + phase < 2^64`,
    and the function returns `RoundingAlignAndPhase(align + phase)` with caller
    memory unchanged (`returnsExactly`);
  - Otherwise, cleanly aborts with caller memory unchanged (`abortsExactly`).
- `layout::DstLayout::new_zst` (`body_1`, `layout.rs:974`):
  - When `repr_align = None` (variant `0`), returns
    `DstLayout { align: 1, size_info: SizeInfo::Sized { size: 0 }, statically_shallow_unpadded: true }`
    with caller memory unchanged (`returnsExactly`);
  - When `repr_align = Some(a)` (variant `1`) and `a` is a power of two, returns
    `DstLayout { align: a, size_info: SizeInfo::Sized { size: 0 }, statically_shallow_unpadded: true }`
    with caller memory unchanged (`returnsExactly`);
  - When `repr_align = Some(a)` and `a` is not a power of two, cleanly aborts
    with caller memory unchanged (`abortsExactly`).

Both bodies are safe (`isUnsafe = false`), pinned to their exact `rust-path-v1`
identities and argument counts, and proved well-formed on all valid entries
(`BodyVerifiedV2` via `UnitTheoremV2`).
-/

def roundingNewIdentity : String :=
  "rust-path-v1::layout::RoundingAlignAndPhase::new"

def dstLayoutNewZstIdentity : String :=
  "rust-path-v1::layout::DstLayout::new_zst"

/-- Both bodies are safe functions, so `BodyVerifiedV2` never consults the
safety precondition. -/
def safetyPre (_identity : String) (_q : Query) : Prop := True

/-- Mathematical characterization of a 64-bit `usize` power of two (`2^k` with
`0 ≤ k < 64`). -/
def isPowerOfTwoUsize (n : Nat) : Prop :=
  ∃ k : Nat, k < 64 ∧ n = Nat.pow 2 k

/-- On entry `q`, body `defId` has `out` as its unique terminal behavior. -/
def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

/-- On entry `q`, body `defId` cleanly aborts with caller memory unchanged as
its unique terminal behavior. -/
def abortsExactly (p : Program) (defId : DefId) (q : Query) : Prop :=
  returnsExactly p defId q (TerminalOut.aborted q.callerMem)

/-- `SizeInfo::Sized { size: 0 }` value in Profile v2. -/
def sizedZeroVal : Val :=
  .adtVal 0 (.tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩])

/-- `DstLayout { align, size_info: SizeInfo::Sized { size: 0 }, statically_shallow_unpadded: true }`. -/
def zstDstLayoutVal (align : ScalarVal) : Val :=
  .tuple [.scalar align, sizedZeroVal, .bool true]

/-- `DstLayout::MIN_ALIGN` (`NonZeroUsize(1)`). -/
def minAlignScalar : ScalarVal :=
  ⟨.isize, false, BitVec.ofNat 128 1⟩

def roundingNewPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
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
          returnsExactly p 0 q
            (TerminalOut.returned
              ⟨.tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 encoded⟩],
               q.callerMem⟩)) ∧
        (¬ (isPowerOfTwoUsize align.bits.toNat ∧
          phase.bits.toNat < align.bits.toNat) →
          abortsExactly p 0 q)
      | _ => False

def dstLayoutNewZstPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    body.identity = dstLayoutNewZstIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.adtVal 0 (.tuple [])] =>
        returnsExactly p 1 q
          (TerminalOut.returned ⟨zstDstLayoutVal minAlignScalar, q.callerMem⟩)
      | [.adtVal 1 (.tuple [.scalar align])] =>
        (isPowerOfTwoUsize align.bits.toNat →
          returnsExactly p 1 q
            (TerminalOut.returned ⟨zstDstLayoutVal align, q.callerMem⟩)) ∧
        (¬ isPowerOfTwoUsize align.bits.toNat →
          abortsExactly p 1 q)
      | _ => False

def property (p : Program) : Prop :=
  p.panicStrategy = .abort ∧
  p.hasLocalPanicHandler = false ∧
  roundingNewPost p ∧
  dstLayoutNewZstPost p

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
