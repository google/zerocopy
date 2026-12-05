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

def unitBodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      returnsExactly p defId q (.returned ⟨.unit, q.callerMem⟩)

def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

def isizeMax : Nat := 9223372036854775807
def usizeMax : Nat := 18446744073709551615

def maxTrailingSliceLen : Option Nat → Nat
  | none => 0
  | some 0 => usizeMax
  | some elemSize => isizeMax / elemSize

def constBodyPost (p : Program) (defId : DefId) (identity : String)
    (n : Nat) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 0 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      returnsExactly p defId q (.returned ⟨usizeVal n, q.callerMem⟩)

def ptrMetaId (arrTy : String) : String :=
  stringAppend
    (stringAppend "rust-path-v1::_::<impl KnownLayout for " arrTy)
    ">::pointer_to_metadata"

def maxLenId (tyName : String) : String :=
  stringAppend (stringAppend "rust-path-v1::maximum_trailing_slice_len::<"
    tyName) ">"

def ptrMetaTypes : List String :=
  [ "[error::AllocError; 4]"
  , "[i16; 4]"
  , "[i64; 2]"
  , "[i8; 8]"
  , "[pointer::cast::IdCast; 2]"
  , "[u128; 1]"
  , "[u16; 2]"
  , "[u32; 8]"
  , "[u64; 2]"
  , "[u8; 8]"
  ]

def maxLenCases : List (String × Option Nat) :=
  [ ("*mut u32", none)
  , ("[()]", some 0)
  , ("[bool]", some 1)
  , ("[char]", some 4)
  , ("[i16]", some 2)
  , ("[i64]", some 8)
  , ("[i8]", some 1)
  , ("[u128]", some 16)
  , ("[u16]", some 2)
  , ("[u32]", some 4)
  , ("[u64]", some 8)
  , ("[u8]", some 1)
  ]

def ptrMetaPosts (p : Program) : DefId → List String → Prop
  | _, [] => True
  | defId, arrTy :: rest =>
    unitBodyPost p defId (ptrMetaId arrTy) ∧ ptrMetaPosts p (defId + 1) rest

def maxLenPosts (p : Program) : DefId → List (String × Option Nat) → Prop
  | _, [] => True
  | defId, (ty, elemSize) :: rest =>
    constBodyPost p defId (maxLenId ty) (maxTrailingSliceLen elemSize) ∧
    maxLenPosts p (defId + 1) rest

def property (p : Program) : Prop :=
  ptrMetaPosts p 0 ptrMetaTypes ∧ maxLenPosts p 10 maxLenCases

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
