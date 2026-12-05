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
  swapBodyPost p 0 "rust-path-v1::swap::<&layout::CastType, &mut core::cmp::Ordering>" ∧
  swapBodyPost p 1 "rust-path-v1::swap::<&mut [u8; 4], &mut [u16; 2]>" ∧
  swapBodyPost p 2 "rust-path-v1::swap::<&str, &mut [u8]>" ∧
  swapBodyPost p 3 "rust-path-v1::swap::<*const [u8], *mut [u16]>" ∧
  swapBodyPost p 4 "rust-path-v1::swap::<*const u8, *mut u32>" ∧
  swapBodyPost p 5 "rust-path-v1::swap::<*mut byteorder::Order, *const ()>"

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
