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

def unitSizeForMetadataUncheckedIdentity : String :=
  "rust-path-v1::<() as PointerMetadata>::size_for_metadata_unchecked"

/-- Safety precondition of `<() as PointerMetadata>::size_for_metadata_unchecked`:
`layout.size_info` must describe a sized type (`SizeInfo::Sized { size }`, variant `0`). -/
def unitSizeForMetadataUncheckedSafety (q : Query) : Prop :=
  match q.args with
  | [.unit, .tuple [.scalar _, .adtVal 0 (.tuple [.scalar _]), .bool _]] => True
  | _ => False

def safetyPre (identity : String) (q : Query) : Prop :=
  if identity = unitSizeForMetadataUncheckedIdentity then
    unitSizeForMetadataUncheckedSafety q
  else
    False

def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

def property (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = unitSizeForMetadataUncheckedIdentity ∧
    body.isUnsafe = true ∧
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      unitSizeForMetadataUncheckedSafety q →
      match q.args with
      | [.unit, .tuple [.scalar _, .adtVal 0 (.tuple [.scalar sz]), .bool _]] =>
        returnsExactly p 0 q (TerminalOut.returned ⟨.scalar sz, q.callerMem⟩)
      | _ => False

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
