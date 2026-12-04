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

def property (p : Program) : Prop :=
  identityBodyPost p 0 "rust-path-v1::util::macro_util::must_use::<&[error::AllocError]>" ∧
  identityBodyPost p 1 "rust-path-v1::util::macro_util::must_use::<&byteorder::Order>" ∧
  identityBodyPost p 2 "rust-path-v1::util::macro_util::must_use::<&core::cmp::Ordering>" ∧
  identityBodyPost p 3 "rust-path-v1::util::macro_util::must_use::<&mut [byteorder::Order]>" ∧
  identityBodyPost p 4 "rust-path-v1::util::macro_util::must_use::<&mut [pointer::cast::IdCast]>" ∧
  identityBodyPost p 5 "rust-path-v1::util::macro_util::must_use::<&mut layout::CastType>" ∧
  identityBodyPost p 6 "rust-path-v1::util::macro_util::must_use::<(&u8, &[u16], error::AllocError)>" ∧
  identityBodyPost p 7 "rust-path-v1::util::macro_util::must_use::<([u8; 2], bool, char)>" ∧
  identityBodyPost p 8 "rust-path-v1::util::macro_util::must_use::<*const ()>" ∧
  identityBodyPost p 9 "rust-path-v1::util::macro_util::must_use::<*const [u8]>" ∧
  identityBodyPost p 10 "rust-path-v1::util::macro_util::must_use::<*const u8>" ∧
  identityBodyPost p 11 "rust-path-v1::util::macro_util::must_use::<*mut [byteorder::Order]>" ∧
  identityBodyPost p 12 "rust-path-v1::util::macro_util::must_use::<*mut [u32]>" ∧
  identityBodyPost p 13 "rust-path-v1::util::macro_util::must_use::<*mut u8>" ∧
  identityBodyPost p 14 "rust-path-v1::util::macro_util::must_use::<[byteorder::Order; 2]>" ∧
  identityBodyPost p 15 "rust-path-v1::util::macro_util::must_use::<[error::AllocError; 4]>" ∧
  identityBodyPost p 16 "rust-path-v1::util::macro_util::must_use::<[layout::CastType; 3]>" ∧
  identityBodyPost p 17 "rust-path-v1::util::macro_util::must_use::<[pointer::cast::IdCast; 3]>" ∧
  identityBodyPost p 18 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&[u8]>>" ∧
  identityBodyPost p 19 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&mut u8>>" ∧
  identityBodyPost p 20 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&str>>" ∧
  identityBodyPost p 21 "rust-path-v1::util::macro_util::must_use::<core::option::Option<core::cmp::Ordering>>" ∧
  identityBodyPost p 22 "rust-path-v1::util::macro_util::must_use::<core::option::Option<error::AllocError>>" ∧
  identityBodyPost p 23 "rust-path-v1::util::macro_util::must_use::<core::option::Option<i128>>" ∧
  identityBodyPost p 24 "rust-path-v1::util::macro_util::must_use::<core::option::Option<i16>>" ∧
  identityBodyPost p 25 "rust-path-v1::util::macro_util::must_use::<core::option::Option<i64>>" ∧
  identityBodyPost p 26 "rust-path-v1::util::macro_util::must_use::<core::option::Option<i8>>" ∧
  identityBodyPost p 27 "rust-path-v1::util::macro_util::must_use::<core::option::Option<isize>>" ∧
  identityBodyPost p 28 "rust-path-v1::util::macro_util::must_use::<core::option::Option<pointer::cast::IdCast>>" ∧
  identityBodyPost p 29 "rust-path-v1::util::macro_util::must_use::<core::option::Option<u128>>"

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
