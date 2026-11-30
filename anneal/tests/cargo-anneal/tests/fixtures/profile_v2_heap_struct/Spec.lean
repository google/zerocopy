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

/-- `Hash(pub [u8; 32])`, whose `rustc` layout is 32 bytes with alignment 1
and its only field at offset 0. -/
def hashTy : MirTy :=
  .struct_ ⟨3736682287, 32, 0, [0]⟩ [.array (.int .i8 false) 32]

/-- The `Box<[Hash]>` field type. -/
def boxedHashesTy : MirTy := .box (.slice hashTy)

/-- The `usize` value `n`. -/
noncomputable def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 n)⟩

/-- `hash_count(&self)` (`self.hashes.len()`) for a struct whose
`hashes: Box<[Hash]>` field sits at byte offset `off`: the call never faults
and returns the length of the boxed slice read from that field, leaving
caller memory unchanged. -/
def hashCountPost (off : Nat) (idx : Nat) (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies idx with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr self] =>
        ∃ (aid : AllocId) (data : PtrVal) (len : UInt64),
          self.allocId = some aid ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) boxedHashesTy
            ⟨aid, self.offsetBytes.toNat + off⟩ =
            .ok (some (.boxPtr data (some len))) ∧
          WellFormedV2 (entryProgForBody p idx) q ∧
          BehaviorV2 (entryProgForBody p idx) q
            (TerminalOut.returned ⟨usizeVal len.toNat, q.callerMem⟩)
      | _ => False

/-- `Verifier::hashes(&self)` (`&self.hashes`) never faults and returns a
`&[Hash]` with the data pointer and length of the boxed slice in the
`hashes` field (byte offset 0), leaving caller memory unchanged. -/
def verifierHashesPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr self] =>
        ∃ (aid : AllocId) (data : PtrVal) (len : UInt64),
          self.allocId = some aid ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) boxedHashesTy
            ⟨aid, self.offsetBytes.toNat⟩ =
            .ok (some (.boxPtr data (some len))) ∧
          WellFormedV2 (entryProgForBody p 1) q ∧
          BehaviorV2 (entryProgForBody p 1) q
            (TerminalOut.returned ⟨.slicePtr data len, q.callerMem⟩)
      | _ => False

/-- `ReadSized::read_size(&self)` never faults and returns the `usize` stored
in the `read_size` field, which `rustc` places at byte offset 16 (after the
`hashes` box) when it reorders the fields of `ReadSized`, leaving caller
memory unchanged. -/
def readSizePost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 2 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr self] =>
        ∃ (aid : AllocId) (v : Val),
          self.allocId = some aid ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .isize false)
            ⟨aid, self.offsetBytes.toNat + 16⟩ = .ok (some v) ∧
          WellFormedV2 (entryProgForBody p 2) q ∧
          BehaviorV2 (entryProgForBody p 2) q
            (TerminalOut.returned ⟨v, q.callerMem⟩)
      | _ => False

/-- The derived `<Hash as Clone>::clone(&self)` (`*self`, since `Hash` is
`Copy`) never faults and returns the `Hash` behind the reference, leaving
caller memory unchanged. -/
def hashClonePost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 4 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr self] =>
        ∃ (aid : AllocId) (v : Val),
          self.allocId = some aid ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) hashTy
            ⟨aid, self.offsetBytes.toNat⟩ = .ok (some v) ∧
          WellFormedV2 (entryProgForBody p 4) q ∧
          BehaviorV2 (entryProgForBody p 4) q
            (TerminalOut.returned ⟨v, q.callerMem⟩)
      | _ => False

/-- Bodies, in capture order: `Verifier::hash_count`, `Verifier::hashes`,
`ReadSized::read_size`, `ReadSized::hash_count`, and `<Hash as Clone>::clone`.
`Verifier`'s only field and `ReadSized`'s `hashes` field both sit at byte
offset 0. -/
def property (p : Program) : Prop :=
  hashCountPost 0 0 p ∧ verifierHashesPost p ∧ readSizePost p ∧
    hashCountPost 0 3 p ∧ hashClonePost p

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
