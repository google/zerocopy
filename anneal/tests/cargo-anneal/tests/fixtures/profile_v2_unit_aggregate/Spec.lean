-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def specs : SpecsV2 :=
  {
    safety := fun _ _ => True
    property := fun prog =>
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b ∧
          b.identity = "rust-path-v1::make_unit" ∧
          ∀ q, ValidEntryArgsV2 b q →
            BehaviorV2 (entryProgForBody prog 0) q
              (TerminalOut.returned ⟨.unit, q.callerMem⟩)) ∧
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 1 = some b ∧
          b.identity = "rust-path-v1::write_unit" ∧
          ∀ q, ValidEntryArgsV2 b q →
            BehaviorV2 (entryProgForBody prog 1) q
              (TerminalOut.returned ⟨.unit, q.callerMem⟩)) ∧
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 2 = some b ∧
          b.identity = "rust-path-v1::pair_with_unit" ∧
          ∀ q, ValidEntryArgsV2 b q →
            match q.args with
            | [.scalar sv] =>
              BehaviorV2 (entryProgForBody prog 2) q
                (TerminalOut.returned
                  ⟨.tuple [.scalar sv, .unit], q.callerMem⟩)
            | _ => False)
  }

end Spec
