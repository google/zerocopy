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

open Trusted.MirAst
open Trusted.MirSemantics

/-!
# Concrete Structs and Array Metadata over Structs

Specifies 25 unmodified items in `zerocopy/src/` under `UnitTheoremV2`, using
Profile v2 struct lowering (`MirTy.struct_`) across zero-sized concrete structs
`error::AllocError` (`error.rs`) and `IdCast`, `AsBytesCast`, and
`CastToUnit` (`pointer::cast`, `pointer/mod.rs`):

- Roots (`3` non-generic trait methods):
  `<error::AllocError as core::cmp::Eq>::assert_fields_are_eq`,
  `<error::AllocError as core::cmp::PartialEq>::eq`, and
  `<pointer::cast::IdCast as core::default::Default>::default`.
- Array `KnownLayout::pointer_to_metadata` (`7` instantiations):
  `[AllocError; {2, 4}]`, `[AsBytesCast; {2, 3}]`, `[CastToUnit; {2, 4}]`, and
  `[IdCast; 3]`.
- `swap` (`lib.rs`, `3` instantiations):
  `(AllocError, IdCast)`, `(AllocError, u32)`, and `(IdCast, Order)`.
- `util::macro_util::must_use` (`12` instantiations):
  `&AllocError`, `&mut AllocError`, `&mut IdCast`, `&IdCast`,
  `(AllocError, u8)`, `(IdCast, bool)`, `[AllocError; 2]`, `[IdCast; 3]`,
  `AllocError`, `AsBytesCast`, `CastToUnit`, and `IdCast`.

Each item is proved well-formed (`BodyVerifiedV2`) and functionally specified
with caller memory returned unchanged as its sole terminal behavior.
-/

/-- All 25 items are safe functions, so `BodyVerifiedV2` never consults the
safety precondition. -/
def safetyPre (_ : String) (_ : Query) : Prop := True

/-- Profile v2 struct type for `error::AllocError` (`error.rs`). -/
def allocErrorTy : MirTy := .struct_ ⟨2280454966, 0, 0, []⟩ []

/-- Profile v2 struct type for `pointer::cast::IdCast` (`pointer/mod.rs`). -/
def idCastTy : MirTy := .struct_ ⟨1017051871, 0, 0, []⟩ []

/-- On entry `q`, body `defId` is well-formed and returns `retVal` with caller
memory unchanged as its unique terminal outcome. -/
def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (retVal : Val) : Prop :=
  let out : TerminalOut := .returned ⟨retVal, q.callerMem⟩
  BehaviorV2 (entryProgForBody p defId) q out ∧
    SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

/-- Body `defId` is `ident` returning `()`. -/
def unitBodyPost (p : Program) (defId : DefId) (ident : String) : Prop :=
  ∃ body : Body,
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = ident ∧
    body.locals.head? = some .unit ∧
    ∀ q : Query,
      ValidEntryArgsV2 body q →
      returnsExactly p defId q .unit

/-- Body `defId` is 2-argument `ident` returning constant boolean `expected`. -/
def constBoolEqBodyPost (p : Program) (defId : DefId) (ident : String)
    (expected : Bool) : Prop :=
  ∃ body : Body,
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = ident ∧
    body.argumentCount = 2 ∧
    body.locals.head? = some .bool ∧
    ∀ q : Query,
      ValidEntryArgsV2 body q →
      returnsExactly p defId q (.bool expected)

/-- Body `defId` is 0-argument `ident` returning an empty-struct value. -/
def defaultZeroStructBodyPost (p : Program) (defId : DefId) (ident : String)
    (structTy : MirTy) : Prop :=
  ∃ body : Body,
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = ident ∧
    body.argumentCount = 0 ∧
    body.locals.head? = some structTy ∧
    ∀ q : Query,
      ValidEntryArgsV2 body q →
      returnsExactly p defId q (.tuple [])

/-- Body `defId` is `swap` (`ident`), swapping its 2-tuple argument. -/
def swapBodyPost (p : Program) (defId : DefId) (ident : String) : Prop :=
  ∃ body : Body,
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = ident ∧
    body.argumentCount = 1 ∧
    ∀ q : Query,
      ValidEntryArgsV2 body q →
      ∃ a b : Val,
        q.args = [.tuple [a, b]] ∧
        returnsExactly p defId q (.tuple [b, a])

/-- Body `defId` is an identity function (`ident`) on 1 argument. -/
def identityBodyPost (p : Program) (defId : DefId) (ident : String) : Prop :=
  ∃ body : Body,
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = ident ∧
    body.argumentCount = 1 ∧
    ∀ q : Query,
      ValidEntryArgsV2 body q →
      ∃ arg : Val,
        q.args = [arg] ∧
        returnsExactly p defId q arg

def ptrMetaId (ty : String) : String :=
  Trusted.MirAst.stringAppend
    (Trusted.MirAst.stringAppend "rust-path-v1::_::<impl KnownLayout for " ty)
    ">::pointer_to_metadata"

def mustUseId (ty : String) : String :=
  Trusted.MirAst.stringAppend
    (Trusted.MirAst.stringAppend "rust-path-v1::util::macro_util::must_use::<" ty)
    ">"

def ptrMetaPosts (p : Program) : DefId → List String → Prop
  | _, [] => True
  | defId, ty :: rest =>
    unitBodyPost p defId (ptrMetaId ty) ∧ ptrMetaPosts p (defId + 1) rest

def mustUsePosts (p : Program) : DefId → List String → Prop
  | _, [] => True
  | defId, ty :: rest =>
    identityBodyPost p defId (mustUseId ty) ∧ mustUsePosts p (defId + 1) rest

def ptrMetaTypes : List String :=
  [ "[error::AllocError; 2]"
  , "[error::AllocError; 4]"
  , "[pointer::cast::AsBytesCast; 2]"
  , "[pointer::cast::AsBytesCast; 3]"
  , "[pointer::cast::CastToUnit; 2]"
  , "[pointer::cast::CastToUnit; 4]"
  , "[pointer::cast::IdCast; 3]"
  ]

def mustUseTypes : List String :=
  [ "&error::AllocError"
  , "&mut error::AllocError"
  , "&mut pointer::cast::IdCast"
  , "&pointer::cast::IdCast"
  , "(error::AllocError, u8)"
  , "(pointer::cast::IdCast, bool)"
  , "[error::AllocError; 2]"
  , "[pointer::cast::IdCast; 3]"
  , "error::AllocError"
  , "pointer::cast::AsBytesCast"
  , "pointer::cast::CastToUnit"
  , "pointer::cast::IdCast"
  ]

def property (p : Program) : Prop :=
  unitBodyPost p 0
    "rust-path-v1::<error::AllocError as core::cmp::Eq>::assert_fields_are_eq" ∧
  constBoolEqBodyPost p 1
    "rust-path-v1::<error::AllocError as core::cmp::PartialEq>::eq"
    true ∧
  defaultZeroStructBodyPost p 2
    "rust-path-v1::<pointer::cast::IdCast as core::default::Default>::default"
    idCastTy ∧
  ptrMetaPosts p 3 ptrMetaTypes ∧
  swapBodyPost p 10
    "rust-path-v1::swap::<error::AllocError, pointer::cast::IdCast>" ∧
  swapBodyPost p 11
    "rust-path-v1::swap::<error::AllocError, u32>" ∧
  swapBodyPost p 12
    "rust-path-v1::swap::<pointer::cast::IdCast, byteorder::Order>" ∧
  mustUsePosts p 13 mustUseTypes

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
