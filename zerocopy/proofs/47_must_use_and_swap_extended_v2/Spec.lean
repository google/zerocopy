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
  swapBodyPost p 0 "rust-path-v1::swap::<&[bool], &[char]>" ∧
  swapBodyPost p 1 "rust-path-v1::swap::<&[byteorder::Order], &[layout::CastType]>" ∧
  swapBodyPost p 2 "rust-path-v1::swap::<&[u8; 2], &[u16; 2]>" ∧
  swapBodyPost p 3 "rust-path-v1::swap::<&byteorder::Order, &layout::CastType>" ∧
  swapBodyPost p 4 "rust-path-v1::swap::<&mut [bool], &mut [char]>" ∧
  swapBodyPost p 5 "rust-path-v1::swap::<&mut [error::AllocError], &mut [pointer::cast::IdCast]>" ∧
  swapBodyPost p 6 "rust-path-v1::swap::<&mut [layout::CastType], &mut [core::cmp::Ordering]>" ∧
  swapBodyPost p 7 "rust-path-v1::swap::<&mut [u16], &mut [u32]>" ∧
  swapBodyPost p 8 "rust-path-v1::swap::<&mut [u8; 2], &mut [u16; 2]>" ∧
  swapBodyPost p 9 "rust-path-v1::swap::<&mut byteorder::Order, &mut layout::CastType>" ∧
  swapBodyPost p 10 "rust-path-v1::swap::<(bool, char), core::ops::range::RangeTo<u16>>" ∧
  swapBodyPost p 11 "rust-path-v1::swap::<(u8, bool), core::ops::range::RangeFrom<u8>>" ∧
  swapBodyPost p 12 "rust-path-v1::swap::<core::option::Option<&[u8]>, core::option::Option<&str>>" ∧
  swapBodyPost p 13 "rust-path-v1::swap::<core::option::Option<&mut u8>, core::option::Option<&[u16]>>" ∧
  swapBodyPost p 14 "rust-path-v1::swap::<core::option::Option<&u32>, core::option::Option<&mut u16>>" ∧
  identityBodyPost p 15 "rust-path-v1::util::macro_util::must_use::<&[bool]>" ∧
  identityBodyPost p 16 "rust-path-v1::util::macro_util::must_use::<&[char]>" ∧
  identityBodyPost p 17 "rust-path-v1::util::macro_util::must_use::<&core::option::Option<byteorder::Order>>" ∧
  identityBodyPost p 18 "rust-path-v1::util::macro_util::must_use::<&core::option::Option<u8>>" ∧
  identityBodyPost p 19 "rust-path-v1::util::macro_util::must_use::<&error::AllocError>" ∧
  identityBodyPost p 20 "rust-path-v1::util::macro_util::must_use::<&layout::CastType>" ∧
  identityBodyPost p 21 "rust-path-v1::util::macro_util::must_use::<&mut [bool]>" ∧
  identityBodyPost p 22 "rust-path-v1::util::macro_util::must_use::<&mut [char]>" ∧
  identityBodyPost p 23 "rust-path-v1::util::macro_util::must_use::<&mut core::cmp::Ordering>" ∧
  identityBodyPost p 24 "rust-path-v1::util::macro_util::must_use::<&mut core::option::Option<u8>>" ∧
  identityBodyPost p 25 "rust-path-v1::util::macro_util::must_use::<&mut error::AllocError>" ∧
  identityBodyPost p 26 "rust-path-v1::util::macro_util::must_use::<&mut pointer::cast::IdCast>" ∧
  identityBodyPost p 27 "rust-path-v1::util::macro_util::must_use::<&pointer::cast::IdCast>" ∧
  identityBodyPost p 28 "rust-path-v1::util::macro_util::must_use::<(byteorder::Order, u8)>" ∧
  identityBodyPost p 29 "rust-path-v1::util::macro_util::must_use::<(error::AllocError, pointer::cast::IdCast)>" ∧
  identityBodyPost p 30 "rust-path-v1::util::macro_util::must_use::<(layout::CastType, bool)>" ∧
  identityBodyPost p 31 "rust-path-v1::util::macro_util::must_use::<[core::cmp::Ordering; 2]>" ∧
  identityBodyPost p 32 "rust-path-v1::util::macro_util::must_use::<[error::AllocError; 2]>" ∧
  identityBodyPost p 33 "rust-path-v1::util::macro_util::must_use::<[layout::CastType; 4]>" ∧
  identityBodyPost p 34 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&mut [u8]>>"

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
