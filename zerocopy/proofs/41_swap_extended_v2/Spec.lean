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
  swapBodyPost p 0 "rust-path-v1::swap::<&mut [u32], &mut [u16]>" ∧
  swapBodyPost p 1 "rust-path-v1::swap::<(&byteorder::Order, &[error::AllocError]), (usize, bool)>" ∧
  swapBodyPost p 2 "rust-path-v1::swap::<(u8, u16), [u8; 4]>" ∧
  swapBodyPost p 3 "rust-path-v1::swap::<[[u8; 2]; 2], core::ops::range::Range<usize>>" ∧
  swapBodyPost p 4 "rust-path-v1::swap::<[u16; 2], (usize, u8)>" ∧
  swapBodyPost p 5 "rust-path-v1::swap::<byteorder::Order, (u8, u16)>" ∧
  swapBodyPost p 6 "rust-path-v1::swap::<core::cmp::Ordering, core::ops::range::RangeTo<usize>>" ∧
  swapBodyPost p 7 "rust-path-v1::swap::<core::ops::range::Range<usize>, byteorder::Order>" ∧
  swapBodyPost p 8 "rust-path-v1::swap::<core::ops::range::RangeFrom<usize>, core::ops::range::RangeTo<usize>>" ∧
  swapBodyPost p 9 "rust-path-v1::swap::<core::option::Option<byteorder::Order>, core::ops::range::RangeTo<usize>>" ∧
  swapBodyPost p 10 "rust-path-v1::swap::<core::option::Option<error::AllocError>, core::option::Option<&[u8]>>" ∧
  swapBodyPost p 11 "rust-path-v1::swap::<core::option::Option<u16>, core::option::Option<isize>>" ∧
  swapBodyPost p 12 "rust-path-v1::swap::<error::AllocError, core::ops::range::RangeTo<usize>>" ∧
  swapBodyPost p 13 "rust-path-v1::swap::<layout::CastType, core::ops::range::Range<usize>>" ∧
  swapBodyPost p 14 "rust-path-v1::swap::<pointer::cast::IdCast, core::ops::range::RangeFrom<usize>>"

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
