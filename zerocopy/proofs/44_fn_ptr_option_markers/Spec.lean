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
# Function-Pointer `Option` Trait Sealing Markers

Formal Profile v1 specification for all 156 `Option<[unsafe] [extern "C"] fn(...) -> M>`
trait sealing markers (`Immutable`, `TryFromBytes`, `FromZeros`) across all 4
safety/ABI combinations and all 13 arities (`0..12` parameters) in `impls.rs`.
Verifies total `()` return and arbitrary-`MemoryState` preservation for each sentinel.
-/

def fnPtrOptionMarkerIdentities : List String := [
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl FromZeros for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl Immutable for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe extern \"C\" fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn() -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16, u32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16, u32, u64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16, u32, u64, usize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128) -> u8>>::only_derive_is_allowed_to_implement_this_trait",
  "rust-path-v1::impls::_::<impl TryFromBytes for core::option::Option<unsafe fn(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, u128, i128) -> u8>>::only_derive_is_allowed_to_implement_this_trait"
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
  identity ∈ fnPtrOptionMarkerIdentities ∧ args = []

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

def CapturedFnPtrOptionMarkersSpec (program : Program) : Prop :=
  program.bodies.length = fnPtrOptionMarkerIdentities.length ∧
  ∀ (defId : DefId) (identity : String),
    Trusted.MirSemantics.getElem? fnPtrOptionMarkerIdentities defId = some identity →
    UnitMarkerAt program defId identity

noncomputable def specs : Specs :=
  ⟨safetyPrecondition, CapturedFnPtrOptionMarkersSpec⟩

end Spec
