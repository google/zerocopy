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

def vecBuildAndDropIdentity : String := "rust-path-v1::vec_build_and_drop"

def safetyPre (identity : String) (_ : Query) : Prop :=
  if identity = vecBuildAndDropIdentity then True else False

/-- `vec_build_and_drop` never faults and returns `1` with the caller's memory
unchanged: the drop of `v` frees the heap buffer that `with_capacity` allocated,
so no allocation the call created stays visible to the caller. -/
def vecBuildAndDropPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      WellFormedV2 (entryProgForBody p 0) q ∧
      BehaviorV2 (entryProgForBody p 0) q
        (TerminalOut.returned
          ⟨.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 1)⟩,
            q.callerMem⟩)

def property (p : Program) : Prop := vecBuildAndDropPost p

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
