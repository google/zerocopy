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

def safetyPre (_identity : String) (_q : Query) : Prop := True

def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

def identityBodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ v : Val, q.args = [v] ∧
        returnsExactly p defId q (.returned ⟨v, q.callerMem⟩)

def mustUseId (tyName : String) : String :=
  stringAppend (stringAppend "rust-path-v1::util::macro_util::must_use::<"
    tyName) ">"

def mustUseTypes : List String :=
  [ "&[u16]"
  , "&mut [u32]"
  , "(byteorder::Order, layout::CastType)"
  , "[byteorder::Order; 4]"
  , "byteorder::Order"
  , "core::option::Option<u16>"
  , "core::option::Option<u8>"
  , "core::option::Option<usize>"
  , "error::AllocError"
  , "i128"
  , "i16"
  , "i32"
  , "i64"
  , "isize"
  , "layout::CastType"
  , "pointer::cast::IdCast"
  , "u128"
  , "u16"
  ]

def identityPosts (p : Program) : DefId → List String → Prop
  | _, [] => True
  | defId, ty :: rest =>
    identityBodyPost p defId (mustUseId ty) ∧ identityPosts p (defId + 1) rest

def property (p : Program) : Prop :=
  identityPosts p 0 mustUseTypes

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
