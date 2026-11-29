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
# Array `KnownLayout` Metadata and Trailing-Slice Length Bounds

Specifies 24 monomorphizations of two generic layout and metadata operations in
unmodified `zerocopy/src/lib.rs`, selected with `scope.instantiations` and
verified under `UnitTheoremV2`:

- `_::<impl KnownLayout for [T; N]>::pointer_to_metadata` (`12` instantiations
  in bodies `0..11`), taking `*mut [T; N]` and returning `()`. These cover
  `core::cmp::Ordering` arrays (`MirTy.ordering`), fieldless-enum arrays
  (`byteorder::Order`, `layout::CastType`), zero-length arrays (`N = 0`),
  `bool`, `char`, `()`, `i32`, `usize`, and nested multi-dimensional arrays
  (`[[u8; 2]; 2]`, `[[error::AllocError; 2]; 3]`).
- `maximum_trailing_slice_len::<T>() -> usize` (`12` instantiations in bodies
  `12..23`), returning the associated constant `T::MAX_LEN` computed from
  `T::LAYOUT`: `0` for sized types (`*const u8`), `usize::MAX` for slices of
  zero-sized structs (`[error::AllocError]`, `[pointer::cast::IdCast]`), and
  `isize::MAX / elemSize` for slices of `Order`, `CastType`, `Ordering`, `i32`,
  `isize`, `usize`, `(error::AllocError, u8)`, `(byteorder::Order, u32)`, and
  `[byteorder::Order; 2]`.

All instantiations are disjoint from all existing units in `zerocopy/proofs/`.
Every body is pinned to its identity and proved safe with exact return value
and caller memory preserved as its unique terminal outcome on every valid entry.
-/

/-- All 24 bodies are safe functions, so `BodyVerifiedV2` never consults the
safety precondition. -/
def safetyPre (_identity : String) (_q : Query) : Prop := True

/-- On entry `q`, body `defId` is well-formed, returns `out`, and has no other
terminal outcome. -/
def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

/-- Body `defId` is the safe 1-argument function `identity`, returning `()` with
caller memory unchanged on every valid entry. -/
def unitBodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      returnsExactly p defId q (.returned ⟨.unit, q.callerMem⟩)

/-- The `usize` value `n`. -/
def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- `isize::MAX` on the 64-bit target, which is `DstLayout::MAX_SIZE`. -/
def isizeMax : Nat := 9223372036854775807

/-- `usize::MAX` on the 64-bit target. -/
def usizeMax : Nat := 18446744073709551615

/-- Maximum trailing-slice element count for `T`, given by the trailing
element size (`some elemSize` for bare slice types `[E]` with zero
trailing-slice offset, matching `validate_cast_and_convert_metadata(align,`
`isize::MAX, Prefix)`, or `none` for sized types): `0` for a sized type,
`usize::MAX` for zero-sized elements, and `isize::MAX / elemSize` otherwise. -/
def maxTrailingSliceLen : Option Nat → Nat
  | none => 0
  | some 0 => usizeMax
  | some elemSize => isizeMax / elemSize

/-- Body `defId` is the safe 0-argument function `identity`, returning `usize`
`n` with caller memory unchanged on every valid entry. -/
def constBodyPost (p : Program) (defId : DefId) (identity : String)
    (n : Nat) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 0 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      returnsExactly p defId q (.returned ⟨usizeVal n, q.callerMem⟩)

/-- Identity of `_::<impl KnownLayout for arrTy>::pointer_to_metadata`. -/
def ptrMetaId (arrTy : String) : String :=
  stringAppend
    (stringAppend "rust-path-v1::_::<impl KnownLayout for " arrTy)
    ">::pointer_to_metadata"

/-- Identity of `maximum_trailing_slice_len::<tyName>`. -/
def maxLenId (tyName : String) : String :=
  stringAppend (stringAppend "rust-path-v1::maximum_trailing_slice_len::<"
    tyName) ">"

/-- Array types of bodies `0..11` in capture order. -/
def ptrMetaTypes : List String :=
  [ "[(); 3]"
  , "[[error::AllocError; 2]; 3]"
  , "[[u8; 2]; 2]"
  , "[bool; 4]"
  , "[byteorder::Order; 0]"
  , "[byteorder::Order; 2]"
  , "[char; 2]"
  , "[core::cmp::Ordering; 0]"
  , "[core::cmp::Ordering; 3]"
  , "[i32; 2]"
  , "[layout::CastType; 2]"
  , "[usize; 4]"
  ]

/-- Type arguments and trailing element sizes of bodies `12..23` in capture
order. -/
def maxLenCases : List (String × Option Nat) :=
  [ ("*const u8", none)
  , ("[(byteorder::Order, u32)]", some 8)
  , ("[(error::AllocError, u8)]", some 1)
  , ("[[byteorder::Order; 2]]", some 2)
  , ("[byteorder::Order]", some 1)
  , ("[core::cmp::Ordering]", some 1)
  , ("[error::AllocError]", some 0)
  , ("[i32]", some 4)
  , ("[isize]", some 8)
  , ("[layout::CastType]", some 1)
  , ("[pointer::cast::IdCast]", some 0)
  , ("[usize]", some 8)
  ]

/-- Bodies `defId, defId + 1, ...` are `pointer_to_metadata` for `arrTys`. -/
def ptrMetaPosts (p : Program) : DefId → List String → Prop
  | _, [] => True
  | defId, arrTy :: rest =>
    unitBodyPost p defId (ptrMetaId arrTy) ∧ ptrMetaPosts p (defId + 1) rest

/-- Bodies `defId, defId + 1, ...` are `maximum_trailing_slice_len` at
`cases`. -/
def maxLenPosts (p : Program) : DefId → List (String × Option Nat) → Prop
  | _, [] => True
  | defId, (ty, elemSize) :: rest =>
    constBodyPost p defId (maxLenId ty) (maxTrailingSliceLen elemSize) ∧
    maxLenPosts p (defId + 1) rest

def property (p : Program) : Prop :=
  ptrMetaPosts p 0 ptrMetaTypes ∧ maxLenPosts p 12 maxLenCases

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
