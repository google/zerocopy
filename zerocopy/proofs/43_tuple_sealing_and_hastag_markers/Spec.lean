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
# Tuple Sealing (`5..26`-Tuples), `HasTag`, `HasField`, and `ProjectField` Markers

Formal Profile v1 specification for 121 selected MIR trait sealing markers
across `impls::tuples` (`88` remaining `5..26`-tuple `Immutable`, `TryFromBytes`,
`FromZeros`, and `FromBytes` markers plus all `26` `1..26`-tuple `HasTag`
markers), `ManuallyDrop<u8>` (`HasTag` and `HasField`), and `ReadOnly<(u8,)>`
(`HasTag`, `HasField`, and `ProjectField` across `Uninit`, `Initialized`, and
`Safe`). Verifies total `()` return and arbitrary-`MemoryState` preservation
for each sealing sentinel.
-/

def tupleAndTagMarkerIdentities : List String := [
  "rust-path-v1::impls::_::<impl HasField<(), impls::_::value, { crate::STRUCT_VARIANT_ID }, { crate::ident_id!(value) }> for core::mem::manually_drop::ManuallyDrop<u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl HasTag<()> for core::mem::manually_drop::ManuallyDrop<u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasTag<()> for (u8,)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::wrappers::<impl HasField<(), (), -1, 0> for wrappers::read_only_def::ReadOnly<(u8,)>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::wrappers::<impl HasTag<()> for wrappers::read_only_def::ReadOnly<(u8,)>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::wrappers::<impl ProjectField<(), (), (pointer::invariant::Shared, pointer::invariant::Aligned, pointer::invariant::Initialized), -1, 0> for wrappers::read_only_def::ReadOnly<(u8,)>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::wrappers::<impl ProjectField<(), (), (pointer::invariant::Shared, pointer::invariant::Aligned, pointer::invariant::Safe), -1, 0> for wrappers::read_only_def::ReadOnly<(u8,)>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::wrappers::<impl ProjectField<(), (), (pointer::invariant::Shared, pointer::invariant::Aligned, pointer::invariant::Uninit), -1, 0> for wrappers::read_only_def::ReadOnly<(u8,)>>::only_derive_is_allowed_to_implement_this_trait"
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
  identity ∈ tupleAndTagMarkerIdentities ∧ args = []

def UnitMarkerAt (program : Program) (defId : DefId)
    (identity : String) : Prop :=
  ∃ b : Body,
    Trusted.MirSemantics.getElem? program.bodies defId = some b ∧
    b.identity = identity ∧
    b.isUnsafe = false ∧
    b.argumentCount = 0 ∧
    ReturnsTotal program defId [] .unit ∧
    ∀ mem : MemoryState,
      ∃ s₁ : State,
        Step program
          { frames := [⟨defId, 0, 0, [.immediate none], none, none, none⟩],
            callerMem := ⟨[]⟩, mem := mem }
          (.step s₁) ∧
        s₁.mem = mem ∧
        Step program s₁ (.done (.returned ⟨.unit, ⟨[]⟩⟩))

def CapturedTupleAndTagMarkersSpec (program : Program) : Prop :=
  program.bodies.length = tupleAndTagMarkerIdentities.length ∧
  ∀ (defId : DefId) (identity : String),
    Trusted.MirSemantics.getElem? tupleAndTagMarkerIdentities defId = some identity →
    UnitMarkerAt program defId identity

noncomputable def specs : Specs :=
  ⟨safetyPrecondition, CapturedTupleAndTagMarkersSpec⟩

end Spec
