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
  unitMetaBodyPost p 0 "rust-path-v1::_::<impl KnownLayout for [(); 0]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 1 "rust-path-v1::_::<impl KnownLayout for [(); 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 2 "rust-path-v1::_::<impl KnownLayout for [[bool; 4]; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 3 "rust-path-v1::_::<impl KnownLayout for [[error::AllocError; 3]; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 4 "rust-path-v1::_::<impl KnownLayout for [[pointer::cast::IdCast; 2]; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 5 "rust-path-v1::_::<impl KnownLayout for [[u16; 2]; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 6 "rust-path-v1::_::<impl KnownLayout for [[u32; 2]; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 7 "rust-path-v1::_::<impl KnownLayout for [[u8; 4]; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 8 "rust-path-v1::_::<impl KnownLayout for [bool; 0]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 9 "rust-path-v1::_::<impl KnownLayout for [bool; 1]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 10 "rust-path-v1::_::<impl KnownLayout for [byteorder::Order; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 11 "rust-path-v1::_::<impl KnownLayout for [char; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 12 "rust-path-v1::_::<impl KnownLayout for [core::cmp::Ordering; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 13 "rust-path-v1::_::<impl KnownLayout for [error::AllocError; 0]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 14 "rust-path-v1::_::<impl KnownLayout for [i128; 1]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 15 "rust-path-v1::_::<impl KnownLayout for [i16; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 16 "rust-path-v1::_::<impl KnownLayout for [i32; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 17 "rust-path-v1::_::<impl KnownLayout for [i64; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 18 "rust-path-v1::_::<impl KnownLayout for [i8; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 19 "rust-path-v1::_::<impl KnownLayout for [i8; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 20 "rust-path-v1::_::<impl KnownLayout for [isize; 2]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 21 "rust-path-v1::_::<impl KnownLayout for [isize; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 22 "rust-path-v1::_::<impl KnownLayout for [layout::CastType; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 23 "rust-path-v1::_::<impl KnownLayout for [pointer::cast::IdCast; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 24 "rust-path-v1::_::<impl KnownLayout for [u128; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 25 "rust-path-v1::_::<impl KnownLayout for [u64; 4]>::pointer_to_metadata" ∧
  unitMetaBodyPost p 26 "rust-path-v1::_::<impl KnownLayout for core::option::Option<()>>::pointer_to_metadata" ∧
  usizeConstBodyPost p 27 "rust-path-v1::util::macro_util::__size_of::size_of::<&[error::AllocError]>" 16 ∧
  usizeConstBodyPost p 28 "rust-path-v1::util::macro_util::__size_of::size_of::<&byteorder::Order>" 8 ∧
  usizeConstBodyPost p 29 "rust-path-v1::util::macro_util::__size_of::size_of::<&error::AllocError>" 8 ∧
  usizeConstBodyPost p 30 "rust-path-v1::util::macro_util::__size_of::size_of::<&mut [byteorder::Order]>" 16 ∧
  usizeConstBodyPost p 31 "rust-path-v1::util::macro_util::__size_of::size_of::<&mut layout::CastType>" 8 ∧
  usizeConstBodyPost p 32 "rust-path-v1::util::macro_util::__size_of::size_of::<*const [u32]>" 16 ∧
  usizeConstBodyPost p 33 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut [byteorder::Order]>" 16 ∧
  usizeConstBodyPost p 34 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut [layout::CastType]>" 16 ∧
  usizeConstBodyPost p 35 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut [u16]>" 16 ∧
  usizeConstBodyPost p 36 "rust-path-v1::util::macro_util::__size_of::size_of::<*mut [u8]>" 16 ∧
  usizeConstBodyPost p 37 "rust-path-v1::util::macro_util::__size_of::size_of::<[[u16; 2]; 2]>" 8 ∧
  usizeConstBodyPost p 38 "rust-path-v1::util::macro_util::__size_of::size_of::<[byteorder::Order; 2]>" 2 ∧
  usizeConstBodyPost p 39 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::cmp::Ordering; 3]>" 3 ∧
  usizeConstBodyPost p 40 "rust-path-v1::util::macro_util::__size_of::size_of::<[core::option::Option<u8>; 2]>" 4 ∧
  usizeConstBodyPost p 41 "rust-path-v1::util::macro_util::__size_of::size_of::<[error::AllocError; 3]>" 0 ∧
  usizeConstBodyPost p 42 "rust-path-v1::util::macro_util::__size_of::size_of::<[layout::CastType; 2]>" 2 ∧
  usizeConstBodyPost p 43 "rust-path-v1::util::macro_util::__size_of::size_of::<[pointer::cast::IdCast; 4]>" 0 ∧
  usizeConstBodyPost p 44 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<u16>>" 2 ∧
  usizeConstBodyPost p 45 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<u8>>" 1 ∧
  usizeConstBodyPost p 46 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeFrom<usize>>" 8 ∧
  usizeConstBodyPost p 47 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<u16>>" 2 ∧
  usizeConstBodyPost p 48 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<u8>>" 1 ∧
  usizeConstBodyPost p 49 "rust-path-v1::util::macro_util::__size_of::size_of::<core::ops::range::RangeTo<usize>>" 8

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
