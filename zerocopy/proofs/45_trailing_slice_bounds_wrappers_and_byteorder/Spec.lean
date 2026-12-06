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
# Trailing-Slice Length Bounds for `byteorder`, Wrappers, Atomics, and `NonZero`

Formal Profile v1 specification for 94 concrete `--instantiate`
monomorphizations of `maximum_trailing_slice_len::<T>` (`zerocopy/src/lib.rs`)
across `byteorder::{U16..Isize,F32,F64}<O>` slices, `wrappers::{Unalign,ReadOnly,MaybeUninit}`,
`core::cell::{Cell,UnsafeCell}`, `ManuallyDrop`, `mem::MaybeUninit`, `Wrapping`,
`PhantomData`, `Atomic<*>`, `NonZero<*>`, `Option<NonZero<*>>`, `Option<ref/ptr>`,
and zero-bound scalar instantiations. Proves safe `usize` total termination
returning each exact CTFE bound.
-/

def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

def trailingSliceBoundIdentities : List String := [
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::F32<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::F32<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::F64<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::F64<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I128<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I16<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I32<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I32<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I64<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::Isize<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U128<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U16<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U16<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U32<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U32<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U64<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U64<byteorder::LittleEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[byteorder::Usize<byteorder::BigEndian>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<u16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<u16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::marker::PhantomData<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::marker::PhantomData<u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<i128>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<i16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<i32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<i64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<i8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<isize>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<u128>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<u16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<&[u8]>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<&mut [u8]>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<&str>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<*const u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<*mut u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<i32>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<i64>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<u128>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<u16>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<u32>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<u64>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<u8>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<usize>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::ptr::non_null::NonNull<u8>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<bool>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<i16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<i32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<i64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<i8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<isize>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<u16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<usize>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<()>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<u16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<()>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<bool>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<byteorder::U32<byteorder::LittleEndian>>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<i32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<u16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<()>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<u16>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<u32>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<u64>]>",
  "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<u8>]>",
  "rust-path-v1::maximum_trailing_slice_len::<byteorder::U16<byteorder::BigEndian>>",
  "rust-path-v1::maximum_trailing_slice_len::<core::num::nonzero::NonZero<u32>>",
  "rust-path-v1::maximum_trailing_slice_len::<wrappers::Unalign<u32>>",
  "rust-path-v1::maximum_trailing_slice_len::<wrappers::read_only_def::ReadOnly<u32>>"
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
  identity ∈ trailingSliceBoundIdentities ∧ args = []

def UsizeConstAt (program : Program) (defId : DefId)
    (identity : String) (expected : Nat) : Prop :=
  ∃ b : Body,
    Trusted.MirSemantics.getElem? program.bodies defId = some b ∧
    b.identity = identity ∧
    b.isUnsafe = false ∧
    b.argumentCount = 0 ∧
    ReturnsTotal program defId [] (usizeVal expected)

def CapturedTrailingSliceBoundsSpec (program : Program) : Prop :=
  program.bodies.length = 94 ∧
  UsizeConstAt program 0 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::F32<byteorder::BigEndian>]>" 2305843009213693951 ∧
  UsizeConstAt program 1 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::F32<byteorder::LittleEndian>]>" 2305843009213693951 ∧
  UsizeConstAt program 2 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::F64<byteorder::BigEndian>]>" 1152921504606846975 ∧
  UsizeConstAt program 3 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::F64<byteorder::LittleEndian>]>" 1152921504606846975 ∧
  UsizeConstAt program 4 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I128<byteorder::BigEndian>]>" 576460752303423487 ∧
  UsizeConstAt program 5 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I16<byteorder::BigEndian>]>" 4611686018427387903 ∧
  UsizeConstAt program 6 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I32<byteorder::BigEndian>]>" 2305843009213693951 ∧
  UsizeConstAt program 7 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I32<byteorder::LittleEndian>]>" 2305843009213693951 ∧
  UsizeConstAt program 8 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::I64<byteorder::BigEndian>]>" 1152921504606846975 ∧
  UsizeConstAt program 9 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::Isize<byteorder::BigEndian>]>" 1152921504606846975 ∧
  UsizeConstAt program 10 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U128<byteorder::BigEndian>]>" 576460752303423487 ∧
  UsizeConstAt program 11 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U16<byteorder::BigEndian>]>" 4611686018427387903 ∧
  UsizeConstAt program 12 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U16<byteorder::LittleEndian>]>" 4611686018427387903 ∧
  UsizeConstAt program 13 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U32<byteorder::BigEndian>]>" 2305843009213693951 ∧
  UsizeConstAt program 14 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U32<byteorder::LittleEndian>]>" 2305843009213693951 ∧
  UsizeConstAt program 15 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U64<byteorder::BigEndian>]>" 1152921504606846975 ∧
  UsizeConstAt program 16 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::U64<byteorder::LittleEndian>]>" 1152921504606846975 ∧
  UsizeConstAt program 17 "rust-path-v1::maximum_trailing_slice_len::<[byteorder::Usize<byteorder::BigEndian>]>" 1152921504606846975 ∧
  UsizeConstAt program 18 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<u16>]>" 4611686018427387903 ∧
  UsizeConstAt program 19 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<u32>]>" 2305843009213693951 ∧
  UsizeConstAt program 20 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<u64>]>" 1152921504606846975 ∧
  UsizeConstAt program 21 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::Cell<u8>]>" 9223372036854775807 ∧
  UsizeConstAt program 22 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<u16>]>" 4611686018427387903 ∧
  UsizeConstAt program 23 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<u32>]>" 2305843009213693951 ∧
  UsizeConstAt program 24 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<u64>]>" 1152921504606846975 ∧
  UsizeConstAt program 25 "rust-path-v1::maximum_trailing_slice_len::<[core::cell::UnsafeCell<u8>]>" 9223372036854775807 ∧
  UsizeConstAt program 26 "rust-path-v1::maximum_trailing_slice_len::<[core::marker::PhantomData<u32>]>" 18446744073709551615 ∧
  UsizeConstAt program 27 "rust-path-v1::maximum_trailing_slice_len::<[core::marker::PhantomData<u8>]>" 18446744073709551615 ∧
  UsizeConstAt program 28 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<u32>]>" 2305843009213693951 ∧
  UsizeConstAt program 29 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<u64>]>" 1152921504606846975 ∧
  UsizeConstAt program 30 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::manually_drop::ManuallyDrop<u8>]>" 9223372036854775807 ∧
  UsizeConstAt program 31 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<u32>]>" 2305843009213693951 ∧
  UsizeConstAt program 32 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<u64>]>" 1152921504606846975 ∧
  UsizeConstAt program 33 "rust-path-v1::maximum_trailing_slice_len::<[core::mem::maybe_uninit::MaybeUninit<u8>]>" 9223372036854775807 ∧
  UsizeConstAt program 34 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<i128>]>" 576460752303423487 ∧
  UsizeConstAt program 35 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<i16>]>" 4611686018427387903 ∧
  UsizeConstAt program 36 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<i32>]>" 2305843009213693951 ∧
  UsizeConstAt program 37 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<i64>]>" 1152921504606846975 ∧
  UsizeConstAt program 38 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<i8>]>" 9223372036854775807 ∧
  UsizeConstAt program 39 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<isize>]>" 1152921504606846975 ∧
  UsizeConstAt program 40 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<u128>]>" 576460752303423487 ∧
  UsizeConstAt program 41 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<u16>]>" 4611686018427387903 ∧
  UsizeConstAt program 42 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<u32>]>" 2305843009213693951 ∧
  UsizeConstAt program 43 "rust-path-v1::maximum_trailing_slice_len::<[core::num::nonzero::NonZero<u64>]>" 1152921504606846975 ∧
  UsizeConstAt program 44 "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<u32>]>" 2305843009213693951 ∧
  UsizeConstAt program 45 "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<u64>]>" 1152921504606846975 ∧
  UsizeConstAt program 46 "rust-path-v1::maximum_trailing_slice_len::<[core::num::wrapping::Wrapping<u8>]>" 9223372036854775807 ∧
  UsizeConstAt program 47 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<&[u8]>]>" 576460752303423487 ∧
  UsizeConstAt program 48 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<&mut [u8]>]>" 576460752303423487 ∧
  UsizeConstAt program 49 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<&str>]>" 576460752303423487 ∧
  UsizeConstAt program 50 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<*const u8>]>" 576460752303423487 ∧
  UsizeConstAt program 51 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<*mut u8>]>" 576460752303423487 ∧
  UsizeConstAt program 52 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<i32>>]>" 2305843009213693951 ∧
  UsizeConstAt program 53 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<i64>>]>" 1152921504606846975 ∧
  UsizeConstAt program 54 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<u128>>]>" 576460752303423487 ∧
  UsizeConstAt program 55 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<u16>>]>" 4611686018427387903 ∧
  UsizeConstAt program 56 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<u32>>]>" 2305843009213693951 ∧
  UsizeConstAt program 57 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<u64>>]>" 1152921504606846975 ∧
  UsizeConstAt program 58 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<u8>>]>" 9223372036854775807 ∧
  UsizeConstAt program 59 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::num::nonzero::NonZero<usize>>]>" 1152921504606846975 ∧
  UsizeConstAt program 60 "rust-path-v1::maximum_trailing_slice_len::<[core::option::Option<core::ptr::non_null::NonNull<u8>>]>" 1152921504606846975 ∧
  UsizeConstAt program 61 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<bool>]>" 9223372036854775807 ∧
  UsizeConstAt program 62 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<i16>]>" 4611686018427387903 ∧
  UsizeConstAt program 63 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<i32>]>" 2305843009213693951 ∧
  UsizeConstAt program 64 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<i64>]>" 1152921504606846975 ∧
  UsizeConstAt program 65 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<i8>]>" 9223372036854775807 ∧
  UsizeConstAt program 66 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<isize>]>" 1152921504606846975 ∧
  UsizeConstAt program 67 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<u16>]>" 4611686018427387903 ∧
  UsizeConstAt program 68 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<u32>]>" 2305843009213693951 ∧
  UsizeConstAt program 69 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<u64>]>" 1152921504606846975 ∧
  UsizeConstAt program 70 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<u8>]>" 9223372036854775807 ∧
  UsizeConstAt program 71 "rust-path-v1::maximum_trailing_slice_len::<[core::sync::atomic::Atomic<usize>]>" 1152921504606846975 ∧
  UsizeConstAt program 72 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<()>]>" 18446744073709551615 ∧
  UsizeConstAt program 73 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<u16>]>" 4611686018427387903 ∧
  UsizeConstAt program 74 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<u32>]>" 2305843009213693951 ∧
  UsizeConstAt program 75 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<u64>]>" 1152921504606846975 ∧
  UsizeConstAt program 76 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::MaybeUninit<u8>]>" 9223372036854775807 ∧
  UsizeConstAt program 77 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<()>]>" 18446744073709551615 ∧
  UsizeConstAt program 78 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<bool>]>" 9223372036854775807 ∧
  UsizeConstAt program 79 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<byteorder::U32<byteorder::LittleEndian>>]>" 2305843009213693951 ∧
  UsizeConstAt program 80 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<i32>]>" 2305843009213693951 ∧
  UsizeConstAt program 81 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<u16>]>" 4611686018427387903 ∧
  UsizeConstAt program 82 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<u32>]>" 2305843009213693951 ∧
  UsizeConstAt program 83 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<u64>]>" 1152921504606846975 ∧
  UsizeConstAt program 84 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::Unalign<u8>]>" 9223372036854775807 ∧
  UsizeConstAt program 85 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<()>]>" 18446744073709551615 ∧
  UsizeConstAt program 86 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<u16>]>" 4611686018427387903 ∧
  UsizeConstAt program 87 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<u32>]>" 2305843009213693951 ∧
  UsizeConstAt program 88 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<u64>]>" 1152921504606846975 ∧
  UsizeConstAt program 89 "rust-path-v1::maximum_trailing_slice_len::<[wrappers::read_only_def::ReadOnly<u8>]>" 9223372036854775807 ∧
  UsizeConstAt program 90 "rust-path-v1::maximum_trailing_slice_len::<byteorder::U16<byteorder::BigEndian>>" 0 ∧
  UsizeConstAt program 91 "rust-path-v1::maximum_trailing_slice_len::<core::num::nonzero::NonZero<u32>>" 0 ∧
  UsizeConstAt program 92 "rust-path-v1::maximum_trailing_slice_len::<wrappers::Unalign<u32>>" 0 ∧
  UsizeConstAt program 93 "rust-path-v1::maximum_trailing_slice_len::<wrappers::read_only_def::ReadOnly<u32>>" 0

noncomputable def specs : Specs :=
  ⟨safetyPrecondition, CapturedTrailingSliceBoundsSpec⟩

end Spec
