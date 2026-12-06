-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.BasicAux
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-!
# Extended Trailing-Slice Length Bounds (Profile v1)

Formal Profile v1 specification for 69 additional `--instantiate`
monomorphizations of `maximum_trailing_slice_len::<T>` (`zerocopy/src/lib.rs`),
completing all `LittleEndian` `byteorder` slice bounds, wrapper/cell/`ManuallyDrop`/
`Wrapping`/`PhantomData`/`Option<char>`/`Option<Range<u8>>` slices, tuple slices,
and zero-bound `byteorder` scalar types.
-/

def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

def trailingSliceBoundExtIdentities : List String := [
  "rust-path-v1::maximum_trailing_slice_len::<[(bool, char)]>",
  "rust-path-v1::maximum_trailing_slice_len::<[(byteorder::Order, layout::CastType)]>",
  "rust-path-v1::maximum_trailing_slice_len::<[(u8, u32)]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I128<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I16<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I64<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::Isize<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U128<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::Usize<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<bool>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<byteorder::Order>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<char>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<i32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<layout::CastType>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<bool>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<byteorder::Order>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<char>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<i32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::marker::PhantomData<[u8]>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::marker::PhantomData<u16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::marker::PhantomData<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<bool>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<core::cmp::Ordering>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<i16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<u128>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<bool>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<byteorder::Order>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<char>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<i16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<i16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<i32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<i64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<i8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<u128>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<u16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<char>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<i128>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<i16>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<i8>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<isize>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::ops::range::Range<u8>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<bool>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<char>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<i32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<u128>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<byteorder::Order>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<char>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<error::AllocError>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<i16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<i64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<i8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<u128>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<bool>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<byteorder::Order>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<char>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<i32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<u128>]>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::F32<byteorder::BigEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::F64<byteorder::BigEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::F64<byteorder::LittleEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::I16<byteorder::BigEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::I32<byteorder::BigEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::I32<byteorder::LittleEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::I64<byteorder::BigEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::U128<byteorder::BigEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::U16<byteorder::LittleEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::U32<byteorder::BigEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::U32<byteorder::LittleEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::U64<byteorder::BigEndian>>"
]

def ReturnsTotal (program : Program) (defId : DefId)
    (args : List Val) (ret : Val) : Prop :=
  let entry := entryProgForBody program defId
  let call : Query := { args := args }
  let expected := TerminalOut.returned ⟨ret, ⟨[]⟩⟩
  SatisfiesPost entry call (fun outcome => outcome = expected) ∧
    ¬ Diverges entry call ∧
    Behavior entry call expected

def safetyPrecondition (identity : String) (args : List Val) : Prop :=
  identity ∈ trailingSliceBoundExtIdentities ∧ args = []

def UsizeConstAt (program : Program) (defId : DefId)
    (identity : String) (expected : Nat) : Prop :=
  ∃ b : Body,
    Trusted.MirSemantics.getElem? program.bodies defId = some b ∧
    b.identity = identity ∧
    b.isUnsafe = false ∧
    b.argumentCount = 0 ∧
    ReturnsTotal program defId [] (usizeVal expected)

def CapturedTrailingSliceBoundsExtSpec (program : Program) : Prop :=
  program.bodies.length = 69 ∧
  UsizeConstAt program 0 "rust-path-v1::maximum_trailing_slice_len::<[(bool, char)]>" 1152921504606846975 ∧
  UsizeConstAt program 1 "rust-path-v1::maximum_trailing_slice_len::<[(byteorder::Order, layout::CastType)]>" 4611686018427387903 ∧
  UsizeConstAt program 2 "rust-path-v1::maximum_trailing_slice_len::<[(u8, u32)]>" 1152921504606846975 ∧
  UsizeConstAt program 3 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I128<byteorder::LittleEndian>]>" 576460752303423487 ∧
  UsizeConstAt program 4 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I16<byteorder::LittleEndian>]>" 4611686018427387903 ∧
  UsizeConstAt program 5 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I64<byteorder::LittleEndian>]>" 1152921504606846975 ∧
  UsizeConstAt program 6 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::Isize<byteorder::LittleEndian>]>" 1152921504606846975 ∧
  UsizeConstAt program 7 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U128<byteorder::LittleEndian>]>" 576460752303423487 ∧
  UsizeConstAt program 8 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::Usize<byteorder::LittleEndian>]>" 1152921504606846975 ∧
  UsizeConstAt program 9 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<bool>]>" 9223372036854775807 ∧
  UsizeConstAt program 10 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<byteorder::Order>]>" 9223372036854775807 ∧
  UsizeConstAt program 11 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<char>]>" 2305843009213693951 ∧
  UsizeConstAt program 12 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<i32>]>" 2305843009213693951 ∧
  UsizeConstAt program 13 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<layout::CastType>]>" 9223372036854775807 ∧
  UsizeConstAt program 14 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<bool>]>" 9223372036854775807 ∧
  UsizeConstAt program 15 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<byteorder::Order>]>" 9223372036854775807 ∧
  UsizeConstAt program 16 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<char>]>" 2305843009213693951 ∧
  UsizeConstAt program 17 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<i32>]>" 2305843009213693951 ∧
  UsizeConstAt program 18 "rust-path-v1::maximum_trailing_slice_len::<[core::marker::PhantomData<[u8]>]>" 18446744073709551615 ∧
  UsizeConstAt program 19 "rust-path-v1::maximum_trailing_slice_len::<[core::marker::PhantomData<u16>]>" 18446744073709551615 ∧
  UsizeConstAt program 20 "rust-path-v1::maximum_trailing_slice_len::<[core::marker::PhantomData<u64>]>" 18446744073709551615 ∧
  UsizeConstAt program 21 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<bool>]>" 9223372036854775807 ∧
  UsizeConstAt program 22 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<core::cmp::Ordering>]>" 9223372036854775807 ∧
  UsizeConstAt program 23 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<i16>]>" 4611686018427387903 ∧
  UsizeConstAt program 24 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<u128>]>" 576460752303423487 ∧
  UsizeConstAt program 25 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<bool>]>" 9223372036854775807 ∧
  UsizeConstAt program 26 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<byteorder::Order>]>" 9223372036854775807 ∧
  UsizeConstAt program 27 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<char>]>" 2305843009213693951 ∧
  UsizeConstAt program 28 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<i16>]>" 4611686018427387903 ∧
  UsizeConstAt program 29 "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<i16>]>" 4611686018427387903 ∧
  UsizeConstAt program 30 "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<i32>]>" 2305843009213693951 ∧
  UsizeConstAt program 31 "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<i64>]>" 1152921504606846975 ∧
  UsizeConstAt program 32 "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<i8>]>" 9223372036854775807 ∧
  UsizeConstAt program 33 "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<u128>]>" 576460752303423487 ∧
  UsizeConstAt program 34 "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<u16>]>" 4611686018427387903 ∧
  UsizeConstAt program 35 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<char>]>" 2305843009213693951 ∧
  UsizeConstAt program 36 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<i128>>]>" 576460752303423487 ∧
  UsizeConstAt program 37 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<i16>>]>" 4611686018427387903 ∧
  UsizeConstAt program 38 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<i8>>]>" 9223372036854775807 ∧
  UsizeConstAt program 39 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<isize>>]>" 1152921504606846975 ∧
  UsizeConstAt program 40 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::ops::range::Range<u8>>]>" 3074457345618258602 ∧
  UsizeConstAt program 41 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<bool>]>" 9223372036854775807 ∧
  UsizeConstAt program 42 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<char>]>" 2305843009213693951 ∧
  UsizeConstAt program 43 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<i32>]>" 2305843009213693951 ∧
  UsizeConstAt program 44 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<u128>]>" 576460752303423487 ∧
  UsizeConstAt program 45 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<byteorder::Order>]>" 9223372036854775807 ∧
  UsizeConstAt program 46 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<char>]>" 2305843009213693951 ∧
  UsizeConstAt program 47 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<error::AllocError>]>" 18446744073709551615 ∧
  UsizeConstAt program 48 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<i16>]>" 4611686018427387903 ∧
  UsizeConstAt program 49 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<i64>]>" 1152921504606846975 ∧
  UsizeConstAt program 50 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<i8>]>" 9223372036854775807 ∧
  UsizeConstAt program 51 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<u128>]>" 576460752303423487 ∧
  UsizeConstAt program 52 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<bool>]>" 9223372036854775807 ∧
  UsizeConstAt program 53 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<byteorder::Order>]>" 9223372036854775807 ∧
  UsizeConstAt program 54 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<char>]>" 2305843009213693951 ∧
  UsizeConstAt program 55 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<i32>]>" 2305843009213693951 ∧
  UsizeConstAt program 56 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<u128>]>" 576460752303423487 ∧
  UsizeConstAt program 57 "rust-path-v1::maximum_trailing_slice_len::<byteorder::F32<byteorder::BigEndian>>" 0 ∧
  UsizeConstAt program 58 "rust-path-v1::maximum_trailing_slice_len::<byteorder::F64<byteorder::BigEndian>>" 0 ∧
  UsizeConstAt program 59 "rust-path-v1::maximum_trailing_slice_len::<byteorder::F64<byteorder::LittleEndian>>" 0 ∧
  UsizeConstAt program 60 "rust-path-v1::maximum_trailing_slice_len::<byteorder::I16<byteorder::BigEndian>>" 0 ∧
  UsizeConstAt program 61 "rust-path-v1::maximum_trailing_slice_len::<byteorder::I32<byteorder::BigEndian>>" 0 ∧
  UsizeConstAt program 62 "rust-path-v1::maximum_trailing_slice_len::<byteorder::I32<byteorder::LittleEndian>>" 0 ∧
  UsizeConstAt program 63 "rust-path-v1::maximum_trailing_slice_len::<byteorder::I64<byteorder::BigEndian>>" 0 ∧
  UsizeConstAt program 64 "rust-path-v1::maximum_trailing_slice_len::<byteorder::U128<byteorder::BigEndian>>" 0 ∧
  UsizeConstAt program 65 "rust-path-v1::maximum_trailing_slice_len::<byteorder::U16<byteorder::LittleEndian>>" 0 ∧
  UsizeConstAt program 66 "rust-path-v1::maximum_trailing_slice_len::<byteorder::U32<byteorder::BigEndian>>" 0 ∧
  UsizeConstAt program 67 "rust-path-v1::maximum_trailing_slice_len::<byteorder::U32<byteorder::LittleEndian>>" 0 ∧
  UsizeConstAt program 68 "rust-path-v1::maximum_trailing_slice_len::<byteorder::U64<byteorder::BigEndian>>" 0

noncomputable def specs : Specs :=
  ⟨safetyPrecondition, CapturedTrailingSliceBoundsExtSpec⟩

end Spec
