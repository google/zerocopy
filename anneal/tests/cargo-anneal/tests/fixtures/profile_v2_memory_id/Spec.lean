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

/-- `MemoryId::id(&self)` (`self.id`) returns the `u64` stored in the `id`
field, which `rustc` places at byte offset 0 when it reorders the fields
`[namespace, id, parent]` of the 24-byte `MemoryId` to offsets `[16, 0, 8]`,
leaving caller memory unchanged. -/
def memoryIdIdPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr pv] =>
        match pv.allocId with
        | none => False
        | some aid =>
          ∃ v : Val,
            loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .i64 false)
              ⟨aid, pv.offsetBytes.toNat + 0⟩ = .ok (some v) ∧
            BehaviorV2 (entryProgForBody p 0) q
              (TerminalOut.returned ⟨v, q.callerMem⟩)
      | _ => False

def property (p : Program) : Prop := memoryIdIdPost p

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
