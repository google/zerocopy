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
  usizeConstBodyPost p 0 "rust-path-v1::maximum_trailing_slice_len::<&u8>" 0 ∧
  usizeConstBodyPost p 1 "rust-path-v1::maximum_trailing_slice_len::<*const [u32]>" 0 ∧
  usizeConstBodyPost p 2 "rust-path-v1::maximum_trailing_slice_len::<*mut [u8]>" 0 ∧
  usizeConstBodyPost p 3 "rust-path-v1::maximum_trailing_slice_len::<[&[u16]]>" 576460752303423487 ∧
  usizeConstBodyPost p 4 "rust-path-v1::maximum_trailing_slice_len::<[&mut [u32]]>" 576460752303423487 ∧
  usizeConstBodyPost p 5 "rust-path-v1::maximum_trailing_slice_len::<[&str]>" 576460752303423487 ∧
  usizeConstBodyPost p 6 "rust-path-v1::maximum_trailing_slice_len::<[(); 4]>" 0 ∧
  usizeConstBodyPost p 7 "rust-path-v1::maximum_trailing_slice_len::<[(bool, char, u32)]>" 768614336404564650 ∧
  usizeConstBodyPost p 8 "rust-path-v1::maximum_trailing_slice_len::<[(u8, u16)]>" 2305843009213693951 ∧
  usizeConstBodyPost p 9 "rust-path-v1::maximum_trailing_slice_len::<[(u8, u8)]>" 4611686018427387903 ∧
  usizeConstBodyPost p 10 "rust-path-v1::maximum_trailing_slice_len::<[*const [u8]]>" 576460752303423487 ∧
  usizeConstBodyPost p 11 "rust-path-v1::maximum_trailing_slice_len::<[*mut [u8]]>" 576460752303423487 ∧
  usizeConstBodyPost p 12 "rust-path-v1::maximum_trailing_slice_len::<[*mut u32]>" 1152921504606846975 ∧
  usizeConstBodyPost p 13 "rust-path-v1::maximum_trailing_slice_len::<[[u16; 2]]>" 2305843009213693951 ∧
  usizeConstBodyPost p 14 "rust-path-v1::maximum_trailing_slice_len::<[[u32; 4]]>" 576460752303423487 ∧
  usizeConstBodyPost p 15 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<u8>]>" 9223372036854775807 ∧
  usizeConstBodyPost p 16 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<usize>]>" 1152921504606846975 ∧
  usizeConstBodyPost p 17 "rust-path-v1::maximum_trailing_slice_len::<[core::ops::range::Range<usize>]>" 576460752303423487 ∧
  usizeConstBodyPost p 18 "rust-path-v1::maximum_trailing_slice_len::<[core::ops::range::RangeFrom<usize>]>" 1152921504606846975 ∧
  usizeConstBodyPost p 19 "rust-path-v1::maximum_trailing_slice_len::<[core::ops::range::RangeInclusive<usize>]>" 384307168202282325 ∧
  usizeConstBodyPost p 20 "rust-path-v1::maximum_trailing_slice_len::<[core::ops::range::RangeTo<usize>]>" 1152921504606846975 ∧
  usizeConstBodyPost p 21 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<&mut u8>]>" 1152921504606846975 ∧
  usizeConstBodyPost p 22 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<&u8>]>" 1152921504606846975 ∧
  usizeConstBodyPost p 23 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<()>]>" 9223372036854775807 ∧
  usizeConstBodyPost p 24 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<byteorder::Order>]>" 9223372036854775807 ∧
  usizeConstBodyPost p 25 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::cmp::Ordering>]>" 9223372036854775807 ∧
  usizeConstBodyPost p 26 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<error::AllocError>]>" 9223372036854775807 ∧
  usizeConstBodyPost p 27 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<i128>]>" 288230376151711743 ∧
  usizeConstBodyPost p 28 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<i16>]>" 2305843009213693951 ∧
  usizeConstBodyPost p 29 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<i64>]>" 576460752303423487 ∧
  usizeConstBodyPost p 30 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<i8>]>" 4611686018427387903 ∧
  usizeConstBodyPost p 31 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<isize>]>" 576460752303423487 ∧
  usizeConstBodyPost p 32 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<layout::CastType>]>" 9223372036854775807 ∧
  usizeConstBodyPost p 33 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<pointer::cast::IdCast>]>" 9223372036854775807 ∧
  usizeConstBodyPost p 34 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<u128>]>" 288230376151711743 ∧
  usizeConstBodyPost p 35 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<u64>]>" 576460752303423487 ∧
  usizeConstBodyPost p 36 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<usize>]>" 576460752303423487 ∧
  usizeConstBodyPost p 37 "rust-path-v1::maximum_trailing_slice_len::<u8>" 0 ∧
  usizeConstBodyPost p 38 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<[u8; 2]>>" 3 ∧
  usizeConstBodyPost p 39 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<error::AllocError>>" 1 ∧
  usizeConstBodyPost p 40 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<i128>>" 32 ∧
  usizeConstBodyPost p 41 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<i16>>" 4 ∧
  usizeConstBodyPost p 42 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<i64>>" 16 ∧
  usizeConstBodyPost p 43 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<i8>>" 2 ∧
  usizeConstBodyPost p 44 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<isize>>" 16 ∧
  usizeConstBodyPost p 45 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<pointer::cast::IdCast>>" 1 ∧
  usizeConstBodyPost p 46 "rust-path-v1::util::macro_util::__size_of::size_of::<core::option::Option<u128>>" 32

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
