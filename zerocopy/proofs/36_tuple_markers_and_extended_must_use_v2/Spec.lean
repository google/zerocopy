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

def markerBodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 0 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      BehaviorV2 (entryProgForBody p defId) q (.returned ⟨.unit, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody p defId) q
        (fun o => o = .returned ⟨.unit, q.callerMem⟩)

def identityBodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ v : Val, q.args = [v] ∧
        BehaviorV2 (entryProgForBody p defId) q (.returned ⟨v, q.callerMem⟩) ∧
        SatisfiesPostV2 (entryProgForBody p defId) q
          (fun o => o = .returned ⟨v, q.callerMem⟩)

def property (p : Program) : Prop :=
  markerBodyPost p 0 "rust-path-v1::impls::tuples::_::<impl FromBytes for (i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 1 "rust-path-v1::impls::tuples::_::<impl FromBytes for (u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 2 "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 3 "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 4 "rust-path-v1::impls::tuples::_::<impl FromZeros for (bool, char, usize)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 5 "rust-path-v1::impls::tuples::_::<impl FromZeros for (i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 6 "rust-path-v1::impls::tuples::_::<impl FromZeros for (u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 7 "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 8 "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 9 "rust-path-v1::impls::tuples::_::<impl Immutable for ([u8; 4], u32, usize)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 10 "rust-path-v1::impls::tuples::_::<impl Immutable for (bool, char, usize)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 11 "rust-path-v1::impls::tuples::_::<impl Immutable for (i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 12 "rust-path-v1::impls::tuples::_::<impl Immutable for (u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 13 "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 14 "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 15 "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (bool, char, usize)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 16 "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 17 "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 18 "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait" ∧
  markerBodyPost p 19 "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" ∧
  identityBodyPost p 20 "rust-path-v1::util::macro_util::must_use::<&[u64]>" ∧
  identityBodyPost p 21 "rust-path-v1::util::macro_util::must_use::<&mut [u16]>" ∧
  identityBodyPost p 22 "rust-path-v1::util::macro_util::must_use::<&mut [u64]>" ∧
  identityBodyPost p 23 "rust-path-v1::util::macro_util::must_use::<&mut bool>" ∧
  identityBodyPost p 24 "rust-path-v1::util::macro_util::must_use::<&mut char>" ∧
  identityBodyPost p 25 "rust-path-v1::util::macro_util::must_use::<&mut u32>" ∧
  identityBodyPost p 26 "rust-path-v1::util::macro_util::must_use::<&mut usize>" ∧
  identityBodyPost p 27 "rust-path-v1::util::macro_util::must_use::<(bool, char, usize)>" ∧
  identityBodyPost p 28 "rust-path-v1::util::macro_util::must_use::<(u8, u16, u32)>" ∧
  identityBodyPost p 29 "rust-path-v1::util::macro_util::must_use::<(u8, u16, u32, u64)>" ∧
  identityBodyPost p 30 "rust-path-v1::util::macro_util::must_use::<[bool; 4]>" ∧
  identityBodyPost p 31 "rust-path-v1::util::macro_util::must_use::<[layout::CastType; 2]>" ∧
  identityBodyPost p 32 "rust-path-v1::util::macro_util::must_use::<[u16; 4]>" ∧
  identityBodyPost p 33 "rust-path-v1::util::macro_util::must_use::<[u64; 2]>" ∧
  identityBodyPost p 34 "rust-path-v1::util::macro_util::must_use::<core::option::Option<()>>" ∧
  identityBodyPost p 35 "rust-path-v1::util::macro_util::must_use::<core::option::Option<byteorder::Order>>" ∧
  identityBodyPost p 36 "rust-path-v1::util::macro_util::must_use::<core::option::Option<char>>" ∧
  identityBodyPost p 37 "rust-path-v1::util::macro_util::must_use::<core::option::Option<i32>>" ∧
  identityBodyPost p 38 "rust-path-v1::util::macro_util::must_use::<core::option::Option<layout::CastType>>" ∧
  identityBodyPost p 39 "rust-path-v1::util::macro_util::must_use::<core::option::Option<u64>>"

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
