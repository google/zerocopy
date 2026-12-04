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
  unitMetaBodyPost p 0 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<byteorder::Order>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 1 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<u16>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 2 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<u32>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 3 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::Range<u8>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 4 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeFrom<byteorder::Order>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 5 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeFrom<u16>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 6 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeFrom<u32>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 7 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeFrom<u8>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 8 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeTo<byteorder::Order>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 9 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeTo<u16>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 10 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeTo<u32>; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 11 "rust-path-v1::_::<impl KnownLayout for [core::ops::range::RangeTo<u8>; 2]>::pointer_to_metadata" ∧
  usizeConstBodyPost p 12 "rust-path-v1::util::macro_util::__size_of::size_of::<&core::cmp::Ordering>" 8 ∧
  usizeConstBodyPost p 13 "rust-path-v1::util::macro_util::__size_of::size_of::<&layout::CastType>" 8 ∧
  usizeConstBodyPost p 14 "rust-path-v1::util::macro_util::__size_of::size_of::<&mut byteorder::Order>" 8 ∧
  usizeConstBodyPost p 15 "rust-path-v1::util::macro_util::__size_of::size_of::<&mut core::cmp::Ordering>" 8 ∧
  usizeConstBodyPost p 16 "rust-path-v1::util::macro_util::__size_of::size_of::<&mut error::AllocError>" 8 ∧
  usizeConstBodyPost p 17 "rust-path-v1::util::macro_util::__size_of::size_of::<&mut pointer::cast::IdCast>" 8 ∧
  usizeConstBodyPost p 18 "rust-path-v1::util::macro_util::__size_of::size_of::<&pointer::cast::IdCast>" 8 ∧
  usizeConstBodyPost p 19 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut byteorder::Order>" 8 ∧
  usizeConstBodyPost p 20 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut core::cmp::Ordering>" 8 ∧
  usizeConstBodyPost p 21 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut error::AllocError>" 8 ∧
  usizeConstBodyPost p 22 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut layout::CastType>" 8 ∧
  usizeConstBodyPost p 23 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut pointer::cast::IdCast>" 8 ∧
  usizeConstBodyPost p 24 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::Range<u16>; 2]>" 8 ∧
  usizeConstBodyPost p 25 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::Range<u8>; 2]>" 4 ∧
  usizeConstBodyPost p 26 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeFrom<u16>; 2]>" 4 ∧
  usizeConstBodyPost p 27 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeFrom<u8>; 2]>" 2 ∧
  usizeConstBodyPost p 28 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeTo<u16>; 2]>" 4 ∧
  usizeConstBodyPost p 29 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::ops::range::RangeTo<u8>; 2]>" 2 ∧
  usizeConstBodyPost p 30 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<byteorder::Order>>" 2 ∧
  usizeConstBodyPost p 31 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<i16>>" 4 ∧
  usizeConstBodyPost p 32 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<i32>>" 8 ∧
  usizeConstBodyPost p 33 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<i8>>" 2 ∧
  usizeConstBodyPost p 34 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<u16>>" 4 ∧
  usizeConstBodyPost p 35 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<u32>>" 8 ∧
  usizeConstBodyPost p 36 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<u64>>" 16 ∧
  usizeConstBodyPost p 37 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::Range<u8>>" 2 ∧
  usizeConstBodyPost p 38 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<bool>>" 1 ∧
  usizeConstBodyPost p 39 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<byteorder::Order>>" 1 ∧
  usizeConstBodyPost p 40 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<char>>" 4 ∧
  usizeConstBodyPost p 41 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<i16>>" 2 ∧
  usizeConstBodyPost p 42 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<i32>>" 4 ∧
  usizeConstBodyPost p 43 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<i64>>" 8 ∧
  usizeConstBodyPost p 44 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<i8>>" 1 ∧
  usizeConstBodyPost p 45 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<layout::CastType>>" 1 ∧
  usizeConstBodyPost p 46 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<u128>>" 16 ∧
  usizeConstBodyPost p 47 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<u32>>" 4 ∧
  usizeConstBodyPost p 48 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<u64>>" 8 ∧
  usizeConstBodyPost p 49 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<bool>>" 1 ∧
  usizeConstBodyPost p 50 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<byteorder::Order>>" 1 ∧
  usizeConstBodyPost p 51 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<char>>" 4 ∧
  usizeConstBodyPost p 52 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<i16>>" 2 ∧
  usizeConstBodyPost p 53 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<i32>>" 4 ∧
  usizeConstBodyPost p 54 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<i64>>" 8 ∧
  usizeConstBodyPost p 55 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<i8>>" 1 ∧
  usizeConstBodyPost p 56 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<layout::CastType>>" 1 ∧
  usizeConstBodyPost p 57 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<u128>>" 16 ∧
  usizeConstBodyPost p 58 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<u32>>" 4 ∧
  usizeConstBodyPost p 59 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<u64>>" 8 ∧
  usizeConstBodyPost p 60 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<byteorder::Order>>>" 2 ∧
  usizeConstBodyPost p 61 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<i16>>>" 6 ∧
  usizeConstBodyPost p 62 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<i32>>>" 12 ∧
  usizeConstBodyPost p 63 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<u16>>>" 6 ∧
  usizeConstBodyPost p 64 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<u32>>>" 12 ∧
  usizeConstBodyPost p 65 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::Range<u8>>>" 3 ∧
  usizeConstBodyPost p 66 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<u16>>>" 4 ∧
  usizeConstBodyPost p 67 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<u32>>>" 8 ∧
  usizeConstBodyPost p 68 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeFrom<u8>>>" 2 ∧
  usizeConstBodyPost p 69 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<u16>>>" 4 ∧
  usizeConstBodyPost p 70 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<u32>>>" 8 ∧
  usizeConstBodyPost p 71 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::ops::range::RangeTo<u8>>>" 2

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
