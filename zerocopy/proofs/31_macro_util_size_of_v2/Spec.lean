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

def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

def sizeOfBodyPost (p : Program) (defId : DefId) (identity : String)
    (n : Nat) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 0 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      returnsExactly p defId q (.returned ⟨usizeVal n, q.callerMem⟩)

def sizeOfId (tyName : String) : String :=
  stringAppend
    (stringAppend "rust-path-v1::util::macro_util::__size_of::size_of::<" tyName)
    ">"

def sizeOfCases : List (String × Nat) :=
  [ ("&[u8]", 16)
  , ("&mut [u8]", 16)
  , ("&mut u32", 8)
  , ("&u8", 8)
  , ("()", 0)
  , ("*const [u8]", 16)
  , ("*const u8", 8)
  , ("*mut [u32]", 16)
  , ("*mut u32", 8)
  , ("[[u8; 2]; 3]", 6)
  , ("[u32; 4]", 16)
  , ("[u8; 0]", 0)
  , ("[u8; 4]", 4)
  , ("bool", 1)
  , ("byteorder::Order", 1)
  , ("char", 4)
  , ("core::cmp::Ordering", 1)
  , ("core::option::Option<bool>", 1)
  , ("core::option::Option<u16>", 4)
  , ("core::option::Option<u32>", 8)
  , ("core::option::Option<u8>", 2)
  , ("error::AllocError", 0)
  , ("i128", 16)
  , ("i16", 2)
  , ("i32", 4)
  , ("i64", 8)
  , ("i8", 1)
  , ("isize", 8)
  , ("layout::CastType", 1)
  , ("pointer::cast::IdCast", 0)
  , ("u128", 16)
  , ("u16", 2)
  , ("u32", 4)
  , ("u64", 8)
  , ("u8", 1)
  , ("usize", 8)
  ]

def sizeOfPosts (p : Program) : DefId → List (String × Nat) → Prop
  | _, [] => True
  | defId, (ty, n) :: rest =>
    sizeOfBodyPost p defId (sizeOfId ty) n ∧ sizeOfPosts p (defId + 1) rest

def property (p : Program) : Prop :=
  sizeOfPosts p 0 sizeOfCases

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
