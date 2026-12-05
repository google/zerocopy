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
  swapBodyPost p 0 "rust-path-v1::swap::<&[u16], &[u32]>" ∧
  swapBodyPost p 1 "rust-path-v1::swap::<&[u32], &u64>" ∧
  swapBodyPost p 2 "rust-path-v1::swap::<&[u8], &[u8]>" ∧
  swapBodyPost p 3 "rust-path-v1::swap::<&[u8], &mut [u8]>" ∧
  swapBodyPost p 4 "rust-path-v1::swap::<&bool, &char>" ∧
  swapBodyPost p 5 "rust-path-v1::swap::<&mut [u8], &mut [u8]>" ∧
  swapBodyPost p 6 "rust-path-v1::swap::<&mut u8, &mut u32>" ∧
  swapBodyPost p 7 "rust-path-v1::swap::<&str, &[u8]>" ∧
  swapBodyPost p 8 "rust-path-v1::swap::<&str, &str>" ∧
  swapBodyPost p 9 "rust-path-v1::swap::<&u8, &mut u8>" ∧
  swapBodyPost p 10 "rust-path-v1::swap::<&u8, &u32>" ∧
  swapBodyPost p 11 "rust-path-v1::swap::<core::option::Option<&u8>, &[u8]>" ∧
  swapBodyPost p 12 "rust-path-v1::swap::<core::option::Option<bool>, core::option::Option<u8>>" ∧
  swapBodyPost p 13 "rust-path-v1::swap::<core::option::Option<i32>, core::option::Option<i64>>" ∧
  swapBodyPost p 14 "rust-path-v1::swap::<core::option::Option<u16>, core::option::Option<u32>>" ∧
  swapBodyPost p 15 "rust-path-v1::swap::<core::option::Option<usize>, core::option::Option<isize>>"

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
