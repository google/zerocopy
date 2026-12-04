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
  unitMetaBodyPost p 0 "rust-path-v1::_::<impl KnownLayout for core::option::Option<bool>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 1 "rust-path-v1::_::<impl KnownLayout for core::option::Option<i128>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 2 "rust-path-v1::_::<impl KnownLayout for core::option::Option<i16>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 3 "rust-path-v1::_::<impl KnownLayout for core::option::Option<i32>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 4 "rust-path-v1::_::<impl KnownLayout for core::option::Option<i64>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 5 "rust-path-v1::_::<impl KnownLayout for core::option::Option<i8>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 6 "rust-path-v1::_::<impl KnownLayout for core::option::Option<isize>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 7 "rust-path-v1::_::<impl KnownLayout for core::option::Option<u128>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 8 "rust-path-v1::_::<impl KnownLayout for core::option::Option<u16>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 9 "rust-path-v1::_::<impl KnownLayout for core::option::Option<u32>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 10 "rust-path-v1::_::<impl KnownLayout for core::option::Option<u64>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 11 "rust-path-v1::_::<impl KnownLayout for core::option::Option<u8>>::pointer_to_metadata" ∧
  unitMetaBodyPost p 12 "rust-path-v1::_::<impl KnownLayout for core::option::Option<usize>>::pointer_to_metadata" ∧
  usizeConstBodyPost p 13 "rust-path-v1::maximum_trailing_slice_len::<[&[u8]]>" 576460752303423487 ∧
  usizeConstBodyPost p 14 "rust-path-v1::maximum_trailing_slice_len::<[&mut [u8]]>" 576460752303423487 ∧
  usizeConstBodyPost p 15 "rust-path-v1::maximum_trailing_slice_len::<[&mut u8]>" 1152921504606846975 ∧
  usizeConstBodyPost p 16 "rust-path-v1::maximum_trailing_slice_len::<[&u8]>" 1152921504606846975 ∧
  usizeConstBodyPost p 17 "rust-path-v1::maximum_trailing_slice_len::<[*const u32]>" 1152921504606846975 ∧
  usizeConstBodyPost p 18 "rust-path-v1::maximum_trailing_slice_len::<[*const u8]>" 1152921504606846975 ∧
  usizeConstBodyPost p 19 "rust-path-v1::maximum_trailing_slice_len::<[*mut u8]>" 1152921504606846975 ∧
  usizeConstBodyPost p 20 "rust-path-v1::maximum_trailing_slice_len::<[[u32; 2]]>" 1152921504606846975 ∧
  usizeConstBodyPost p 21 "rust-path-v1::maximum_trailing_slice_len::<[[u8; 2]]>" 4611686018427387903 ∧
  usizeConstBodyPost p 22 "rust-path-v1::maximum_trailing_slice_len::<[[u8; 4]]>" 2305843009213693951 ∧
  usizeConstBodyPost p 23 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<bool>]>" 9223372036854775807 ∧
  usizeConstBodyPost p 24 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<i32>]>" 1152921504606846975 ∧
  usizeConstBodyPost p 25 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<u16>]>" 2305843009213693951 ∧
  usizeConstBodyPost p 26 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<u32>]>" 1152921504606846975 ∧
  usizeConstBodyPost p 27 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<u8>]>" 4611686018427387903 ∧
  usizeConstBodyPost p 28 "rust-path-v1::util::macro_util::__size_of::size_of::<&str>" 16 ∧
  usizeConstBodyPost p 29 "rust-path-v1::util::macro_util::__size_of::size_of::<[byteorder::Order; 4]>" 4 ∧
  usizeConstBodyPost p 30 "rust-path-v1::util::macro_util::__size_of::size_of::<[layout::CastType; 4]>" 4 ∧
  usizeConstBodyPost p 31 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<()>>" 1 ∧
  usizeConstBodyPost p 32 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<byteorder::Order>>" 1 ∧
  usizeConstBodyPost p 33 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<char>>" 4 ∧
  usizeConstBodyPost p 34 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<core::cmp::Ordering>>" 1 ∧
  usizeConstBodyPost p 35 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<i32>>" 8 ∧
  usizeConstBodyPost p 36 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<layout::CastType>>" 1 ∧
  usizeConstBodyPost p 37 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<u64>>" 16 ∧
  usizeConstBodyPost p 38 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<usize>>" 16

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
