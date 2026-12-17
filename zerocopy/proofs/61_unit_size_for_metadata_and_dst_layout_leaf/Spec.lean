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
# `DstLayout` Leaf Methods and `<() as PointerMetadata>::size_for_metadata`

Specifies three safe Profile v2 functions in unmodified `zerocopy/src/`:

- `layout::DstLayout::assume_shallow_unpadded` (`body_0`, `layout.rs:943`):
  for every valid `DstLayout`, returns
  `DstLayout { align: self.align, size_info: self.size_info, statically_shallow_unpadded: true }`
  with caller memory unchanged;
- `layout::DstLayout::requires_static_padding` (`body_1`, `layout.rs:1507`):
  for every valid `DstLayout`, returns `!self.statically_shallow_unpadded`
  with caller memory unchanged;
- `<() as PointerMetadata>::size_for_metadata` (`body_2`, `lib.rs:1031`):
  for every valid `DstLayout`, returns `Some(size)` when
  `layout.size_info = SizeInfo::Sized { size }` (variant `0`) and `None` when
  `layout.size_info = SizeInfo::SliceDst(_)` (variant `1`), with caller memory
  unchanged.

Every body is safe (`isUnsafe = false`), pinned to its exact `rust-path-v1`
identity and argument count, and proved to return its exact output as its
unique terminal behavior (`returnsExactly`).
-/

def assumeShallowUnpaddedIdentity : String :=
  "rust-path-v1::layout::DstLayout::assume_shallow_unpadded"

def requiresStaticPaddingIdentity : String :=
  "rust-path-v1::layout::DstLayout::requires_static_padding"

def unitSizeForMetadataIdentity : String :=
  "rust-path-v1::<() as PointerMetadata>::size_for_metadata"

/-- All three bodies are safe functions, so `BodyVerifiedV2` never consults the
safety precondition. -/
def safetyPre (_identity : String) (_q : Query) : Prop := True

/-- On entry `q`, body `defId` is well-formed, returns `out`, and has no other
terminal outcome. -/
def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

def assumeShallowUnpaddedPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = assumeShallowUnpaddedIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.tuple [.scalar align, sizeInfo, .bool _]] =>
        returnsExactly p 0 q
          (TerminalOut.returned
            ⟨.tuple [.scalar align, sizeInfo, .bool true], q.callerMem⟩)
      | _ => False

def requiresStaticPaddingPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    body.identity = requiresStaticPaddingIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.tuple [.scalar _, _, .bool unpadded]] =>
        returnsExactly p 1 q
          (TerminalOut.returned ⟨.bool (!unpadded), q.callerMem⟩)
      | _ => False

def unitSizeForMetadataPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 2 with
  | none => False
  | some body =>
    body.identity = unitSizeForMetadataIdentity ∧
    body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.unit, .tuple [.scalar _, .adtVal 0 (.tuple [.scalar sz]), .bool _]] =>
        returnsExactly p 2 q
          (TerminalOut.returned ⟨.optionVal (some (.scalar sz)), q.callerMem⟩)
      | [.unit, .tuple [.scalar _, .adtVal 1 _, .bool _]] =>
        returnsExactly p 2 q
          (TerminalOut.returned ⟨.optionVal none, q.callerMem⟩)
      | _ => False

def property (p : Program) : Prop :=
  assumeShallowUnpaddedPost p ∧
  requiresStaticPaddingPost p ∧
  unitSizeForMetadataPost p

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
