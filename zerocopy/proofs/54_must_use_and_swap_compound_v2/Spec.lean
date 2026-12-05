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

def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

def identityBodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ v : Val, q.args = [v] ∧
        returnsExactly p defId q (.returned ⟨v, q.callerMem⟩)

def swapBodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ a b : Val, q.args = [.tuple [a, b]] ∧
        returnsExactly p defId q (.returned ⟨.tuple [b, a], q.callerMem⟩)

def property (p : Program) : Prop :=
  swapBodyPost p 0 "rust-path-v1::swap::<&[byteorder::Order; 2], &mut [layout::CastType; 2]>" ∧
  swapBodyPost p 1 "rust-path-v1::swap::<&[core::cmp::Ordering; 2], &mut [error::AllocError; 2]>" ∧
  swapBodyPost p 2 "rust-path-v1::swap::<&[core::ops::range::Range<u8>], &mut [core::ops::range::RangeTo<u8>]>" ∧
  swapBodyPost p 3 "rust-path-v1::swap::<&[error::AllocError; 2], &mut [pointer::cast::IdCast; 2]>" ∧
  swapBodyPost p 4 "rust-path-v1::swap::<&[error::AllocError], &[pointer::cast::IdCast]>" ∧
  swapBodyPost p 5 "rust-path-v1::swap::<&core::ops::range::Range<u8>, &mut core::ops::range::RangeFrom<u16>>" ∧
  swapBodyPost p 6 "rust-path-v1::swap::<&error::AllocError, &pointer::cast::IdCast>" ∧
  swapBodyPost p 7 "rust-path-v1::swap::<&mut [byteorder::Order], &mut [layout::CastType]>" ∧
  swapBodyPost p 8 "rust-path-v1::swap::<&mut [error::AllocError], &mut [core::cmp::Ordering]>" ∧
  swapBodyPost p 9 "rust-path-v1::swap::<&mut error::AllocError, &mut pointer::cast::IdCast>" ∧
  swapBodyPost p 10 "rust-path-v1::swap::<(&[bool], &str), (&mut [u8], u8)>" ∧
  swapBodyPost p 11 "rust-path-v1::swap::<(&[u16], char), (&mut [bool], i32)>" ∧
  swapBodyPost p 12 "rust-path-v1::swap::<(&byteorder::Order, u16), (&mut layout::CastType, bool)>" ∧
  swapBodyPost p 13 "rust-path-v1::swap::<(&error::AllocError, &pointer::cast::IdCast), (&mut error::AllocError, &mut pointer::cast::IdCast)>" ∧
  swapBodyPost p 14 "rust-path-v1::swap::<(&mut [char], u8), (&[bool], core::ops::range::RangeFrom<u8>)>" ∧
  swapBodyPost p 15 "rust-path-v1::swap::<(&str, bool), (&[char], usize)>" ∧
  swapBodyPost p 16 "rust-path-v1::swap::<(&str, core::ops::range::Range<u8>), (&[u8], core::ops::range::RangeTo<u16>)>" ∧
  swapBodyPost p 17 "rust-path-v1::swap::<core::option::Option<&[byteorder::Order]>, core::option::Option<&mut [layout::CastType]>>" ∧
  swapBodyPost p 18 "rust-path-v1::swap::<core::option::Option<&byteorder::Order>, core::option::Option<&mut layout::CastType>>" ∧
  swapBodyPost p 19 "rust-path-v1::swap::<core::option::Option<&error::AllocError>, core::option::Option<&mut pointer::cast::IdCast>>" ∧
  identityBodyPost p 20 "rust-path-v1::util::macro_util::must_use::<&[byteorder::Order]>" ∧
  identityBodyPost p 21 "rust-path-v1::util::macro_util::must_use::<&mut core::ops::range::Range<u8>>" ∧
  identityBodyPost p 22 "rust-path-v1::util::macro_util::must_use::<(&[u8], &[u16])>" ∧
  identityBodyPost p 23 "rust-path-v1::util::macro_util::must_use::<(&mut [u8], &[bool])>" ∧
  identityBodyPost p 24 "rust-path-v1::util::macro_util::must_use::<(byteorder::Order, error::AllocError)>" ∧
  identityBodyPost p 25 "rust-path-v1::util::macro_util::must_use::<(core::cmp::Ordering, layout::CastType)>" ∧
  identityBodyPost p 26 "rust-path-v1::util::macro_util::must_use::<(error::AllocError, [u8; 2])>" ∧
  identityBodyPost p 27 "rust-path-v1::util::macro_util::must_use::<[core::ops::range::Range<u8>; 2]>" ∧
  identityBodyPost p 28 "rust-path-v1::util::macro_util::must_use::<[core::ops::range::RangeFrom<u16>; 2]>" ∧
  identityBodyPost p 29 "rust-path-v1::util::macro_util::must_use::<[core::ops::range::RangeTo<u16>; 2]>" ∧
  identityBodyPost p 30 "rust-path-v1::util::macro_util::must_use::<[pointer::cast::IdCast; 2]>" ∧
  identityBodyPost p 31 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&[bool]>>" ∧
  identityBodyPost p 32 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&error::AllocError>>" ∧
  identityBodyPost p 33 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&layout::CastType>>" ∧
  identityBodyPost p 34 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&mut [bool]>>" ∧
  identityBodyPost p 35 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&mut core::cmp::Ordering>>" ∧
  identityBodyPost p 36 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&mut error::AllocError>>" ∧
  identityBodyPost p 37 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&mut layout::CastType>>" ∧
  identityBodyPost p 38 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&mut pointer::cast::IdCast>>" ∧
  identityBodyPost p 39 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&pointer::cast::IdCast>>"

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
