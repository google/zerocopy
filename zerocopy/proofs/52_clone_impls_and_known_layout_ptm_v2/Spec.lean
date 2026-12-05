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

def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

def castParamsInnerLayout : AdtEnumLayout :=
  { id := 345276340, size := 24, alignLog2 := 3,
    discrWidth := .isize, discrSigned := true, discriminants := [0, 1, 2],
    tagOffset := 0, tagWidth := .i64, tagSigned := false,
    tagValidStart := 0, tagValidEnd := 2,
    encoding := .direct }

def castParamsInnerVariants : List MirTy :=
  [ .struct_ { id := 1471271152, size := 24, alignLog2 := 3, fieldOffsets := [8, 16] } [.int .isize false, .int .isize false],
    .struct_ { id := 2267310940, size := 24, alignLog2 := 3, fieldOffsets := [8] } [.int .isize false],
    .struct_ { id := 1417844950, size := 24, alignLog2 := 3, fieldOffsets := [] } [] ]

def castParamsInnerTy : MirTy :=
  .adtEnum castParamsInnerLayout castParamsInnerVariants

noncomputable def derefAdtEntry (q : Query) (ty : MirTy) (v : Val) : Option Val :=
  match v with
  | .ptr p =>
    match p.allocId with
    | some aid =>
      match loadIndirectV2 (entryMemoryWithCaller q.callerMem) ty ⟨aid, p.offsetBytes.toNat⟩ with
      | .ok r => r
      | .error _ => none
    | none => none
  | _ => none

def adtCloneBodyPost (p : Program) (defId : DefId) (identity : String)
    (ty : MirTy) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧ body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [self] =>
        ∃ v : Val, derefAdtEntry q ty self = some v ∧
          returnsExactly p defId q (.returned ⟨v, q.callerMem⟩)
      | _ => False

def unitMetaBodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      returnsExactly p defId q (.returned ⟨.unit, q.callerMem⟩)

def usizeConstBodyPost (p : Program) (defId : DefId) (identity : String)
    (expected : Nat) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 0 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      returnsExactly p defId q (.returned ⟨usizeVal expected, q.callerMem⟩)

def property (p : Program) : Prop :=
  adtCloneBodyPost p 0 "rust-path-v1::<<layout::cast_from::CastFrom<Dst> as pointer::cast::Project<Src, Dst>>::project::CastParamsInner as core::clone::Clone>::clone" castParamsInnerTy ∧
  unitMetaBodyPost p 1 "rust-path-v1::_::<impl KnownLayout for [[bool; 2]; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 2 "rust-path-v1::_::<impl KnownLayout for [[byteorder::Order; 2]; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 3 "rust-path-v1::_::<impl KnownLayout for [[core::ops::range::Range<u8>; 2]; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 4 "rust-path-v1::_::<impl KnownLayout for [byteorder::Order; 1]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 5 "rust-path-v1::_::<impl KnownLayout for [byteorder::Order; 8]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 6 "rust-path-v1::_::<impl KnownLayout for [core::cmp::Ordering; 1]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 7 "rust-path-v1::_::<impl KnownLayout for [core::cmp::Ordering; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 8 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<byteorder::Order>; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 9 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<u16>; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 10 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<u32>; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 11 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeFrom<u16>; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 12 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeTo<u16>; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 13 "rust-path-v1::_::<impl KnownLayout for [error::AllocError; 1]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 14 "rust-path-v1::_::<impl KnownLayout for [error::AllocError; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 15 "rust-path-v1::_::<impl KnownLayout for [error::AllocError; 3]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 16 "rust-path-v1::_::<impl KnownLayout for [layout::CastType; 0]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 17 "rust-path-v1::_::<impl KnownLayout for [layout::CastType; 1]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 18 "rust-path-v1::_::<impl KnownLayout for [layout::CastType; 8]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 19 "rust-path-v1::_::<impl KnownLayout for [pointer::cast::IdCast; 0]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 20 "rust-path-v1::_::<impl KnownLayout for [pointer::cast::IdCast; 1]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 21 "rust-path-v1::_::<impl KnownLayout for [pointer::cast::IdCast; 3]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 22 "rust-path-v1::_::<impl KnownLayout for [u8; 2]>::pointer_to_metadata" ∧
  usizeConstBodyPost p 23 "rust-path-v1::util::macro_util::__size_of::size_of::<(byteorder::Order, layout::CastType, bool)>" 3 ∧
  usizeConstBodyPost p 24 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [bool]>" 16 ∧
  usizeConstBodyPost p 25 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [byteorder::Order]>" 16 ∧
  usizeConstBodyPost p 26 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [char]>" 16 ∧
  usizeConstBodyPost p 27 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [core::cmp::Ordering]>" 16 ∧
  usizeConstBodyPost p 28 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [layout::CastType]>" 16 ∧
  usizeConstBodyPost p 29 "rust-path-v1::util::macro_util::__size_of::size_of::<*const core::ops::range::Range<u8>>" 8 ∧
  usizeConstBodyPost p 30 "rust-path-v1::util::macro_util::__size_of::size_of::<*const core::ops::range::RangeFrom<u16>>" 8 ∧
  usizeConstBodyPost p 31 "rust-path-v1::util::macro_util::__size_of::size_of::<*const core::ops::range::RangeTo<u16>>" 8 ∧
  usizeConstBodyPost p 32 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut [bool]>" 16 ∧
  usizeConstBodyPost p 33 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut [char]>" 16 ∧
  usizeConstBodyPost p 34 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut [core::cmp::Ordering]>" 16 ∧
  usizeConstBodyPost p 35 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut core::ops::range::Range<u8>>" 8 ∧
  usizeConstBodyPost p 36 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut core::ops::range::RangeFrom<u16>>" 8 ∧
  usizeConstBodyPost p 37 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut core::ops::range::RangeTo<u16>>" 8 ∧
  usizeConstBodyPost p 38 "rust-path-v1::util::macro_util::__size_of::size_of::<[[u16; 2]; 4]>" 16 ∧
  usizeConstBodyPost p 39 "rust-path-v1::util::macro_util::__size_of::size_of::<[[u8; 4]; 3]>" 12 ∧
  usizeConstBodyPost p 40 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::cmp::Ordering; 4]>" 4 ∧
  usizeConstBodyPost p 41 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::Range<byteorder::Order>; 2]>" 4 ∧
  usizeConstBodyPost p 42 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::Range<u32>; 2]>" 16 ∧
  usizeConstBodyPost p 43 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::Range<u64>; 2]>" 32 ∧
  usizeConstBodyPost p 44 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeFrom<u32>; 2]>" 8 ∧
  usizeConstBodyPost p 45 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeTo<u32>; 2]>" 8 ∧
  usizeConstBodyPost p 46 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::option::Option<u32>; 2]>" 16 ∧
  usizeConstBodyPost p 47 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::option::Option<u8>; 4]>" 8 ∧
  usizeConstBodyPost p 48 "rust-path-v1::util::macro_util::__size_of::size_of::<[error::AllocError; 4]>" 0 ∧
  usizeConstBodyPost p 49 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<u64>>>" 24 ∧
  usizeConstBodyPost p 50 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<byteorder::Order>>>" 1 ∧
  usizeConstBodyPost p 51 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<i8>>>" 2 ∧
  usizeConstBodyPost p 52 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<layout::CastType>>>" 1 ∧
  usizeConstBodyPost p 53 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<u64>>>" 16 ∧
  usizeConstBodyPost p 54 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<byteorder::Order>>>" 1 ∧
  usizeConstBodyPost p 55 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<i8>>>" 2 ∧
  usizeConstBodyPost p 56 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<layout::CastType>>>" 1 ∧
  usizeConstBodyPost p 57 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<u64>>>" 16

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
