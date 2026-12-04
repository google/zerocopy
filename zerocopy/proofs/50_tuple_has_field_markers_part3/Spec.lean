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
# Tuple `HasField` Trait Sealing Markers (Part 3 of 3)

Formal Profile v1 specification for the remaining 117 selected MIR `HasField`
trait sealing markers across `impls::tuples` (arities 22..26). Verifies total
`()` return and arbitrary-`MemoryState` preservation for each sentinel.
-/

def tupleHasFieldPart3Identities : List String := [
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 0> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 0> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 0> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 0> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 10> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 10> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 10> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 10> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 10> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 11> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 11> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 11> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 11> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 11> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 12> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 12> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 12> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 12> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 12> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 13> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 13> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 13> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 13> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 13> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 14> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 14> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 14> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 14> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 14> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 15> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 15> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 15> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 15> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 15> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 16> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 16> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 16> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 16> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 16> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 17> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 17> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 17> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 17> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 17> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 18> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 18> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 18> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 18> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 18> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 19> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 19> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 19> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 19> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 19> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 1> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 1> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 1> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 1> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 20> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 20> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 20> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 20> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 20> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 21> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 21> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 21> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 21> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 21> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 22> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 22> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 22> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 22> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 23> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 23> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 23> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 24> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 24> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 25> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 2> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 2> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 2> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 2> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 3> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 3> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 3> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 3> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 3> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 4> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 4> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 4> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 4> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 4> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 5> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 5> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 5> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 5> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 5> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 6> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 6> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 6> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 6> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 6> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 7> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 7> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 7> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 7> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 7> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 8> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 8> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 8> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 8> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 8> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 9> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 9> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 9> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 9> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128)>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::tuples::_::<impl HasField<(), (), { crate::STRUCT_VARIANT_ID }, 9> for (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, (), u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128, ())>::only_derive_is_allowed_to_implement_this_trait"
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
  identity ∈ tupleHasFieldPart3Identities ∧ args = []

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

def CapturedTupleHasFieldPart3Spec (program : Program) : Prop :=
  program.bodies.length = tupleHasFieldPart3Identities.length ∧
  ∀ (defId : DefId) (identity : String),
    Trusted.MirSemantics.getElem? tupleHasFieldPart3Identities defId = some identity →
    UnitMarkerAt program defId identity

noncomputable def specs : Specs :=
  ⟨safetyPrecondition, CapturedTupleHasFieldPart3Spec⟩

end Spec
