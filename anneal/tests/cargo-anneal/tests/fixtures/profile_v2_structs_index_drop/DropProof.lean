-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected
import Anneal.MirWp
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Inversion Helpers for Scalar Entry Values -/

private theorem checkValV2_scalar_inv {v : Val} {w : IntWidth} {s : Bool}
    (h : checkValV2 v (.int w s) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨w, s, bits⟩ ∧ ScalarVal.wf ⟨w, s, bits⟩ = true := by
  have h1 : checkVal v (.int w s) = true := by
    cases v with
    | scalar sv => unfold checkValV2 at h; exact h
    | bool _ | unit | char _ | ordering _ | tuple _ | enumVal _ _
    | ptr _ | vec _ _ _ | range _ _ | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _ | bytes _ => cases h
    | optionVal o => cases o <;> cases h
    | boxPtr _ o => cases o <;> cases h
  exact let ⟨bits, hv, hTrunc⟩ := checkVal_int_iff.mp h1; ⟨bits, hv, beq_iff_eq.mpr hTrunc⟩

/-! ## Body 0: `first::<u8>` -/

private theorem first_u8_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [x, _] =>
      BehaviorV2 (entryProgForBody Captured.program 0) q
        (TerminalOut.returned ⟨x, q.callerMem⟩)
    | _ => False := by
  let ⟨hCM, hArgs, _, _⟩ := hValid
  cases hList : q.args with
  | nil => rw [hList] at hArgs; cases hArgs
  | cons v0 rest =>
    cases rest with
    | nil =>
      rw [hList] at hArgs
      dsimp only [Captured.body_0, checkArgsMatchV2, List.drop, List.take] at hArgs
      cases hV0 : checkValV2 v0 (.int .i8 false) <;> rw [hV0] at hArgs <;> cases hArgs
    | cons v1 rest2 =>
      cases rest2 with
      | cons _ _ =>
        rw [hList] at hArgs
        dsimp only [Captured.body_0, checkArgsMatchV2, List.drop, List.take] at hArgs
        cases hV0 : checkValV2 v0 (.int .i8 false) <;>
          cases hV1 : checkValV2 v1 (.int .i8 false) <;>
          rw [hV0, hV1] at hArgs <;> cases hArgs
      | nil =>
        rw [hList] at hArgs
        dsimp only [Captured.body_0, checkArgsMatchV2, List.drop, List.take] at hArgs
        cases hV0 : checkValV2 v0 (.int .i8 false) with
        | false => rw [hV0] at hArgs; cases hArgs
        | true =>
          cases hV1 : checkValV2 v1 (.int .i8 false) with
          | false => rw [hV0, hV1] at hArgs; cases hArgs
          | true =>
            let ⟨bits0, hv0, _⟩ := checkValV2_scalar_inv hV0
            let ⟨bits1, hv1, _⟩ := checkValV2_scalar_inv hV1
            subst hv0
            subst hv1
            let expectedOut : TerminalOut :=
              .returned ⟨.scalar ⟨.i8, false, bits0⟩, q.callerMem⟩
            let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
            have hInit : initStateV2 (entryProgForBody Captured.program 0) q =
                .ok (stateV2 (frameV2 0 0 0
                  [.immediate none,
                   .immediate (some (.scalar ⟨.i8, false, bits0⟩)),
                   .immediate (some (.scalar ⟨.i8, false, bits1⟩))])
                  q.callerMem (entryMemoryWithCaller q.callerMem)) := by
              have h := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid
              rw [hList] at h
              exact h
            have hRuns : RunsV2 (entryProgForBody Captured.program 0)
                (fun o => o = expectedOut)
                (stateV2 (frameV2 0 0 0
                  [.immediate none,
                   .immediate (some (.scalar ⟨.i8, false, bits0⟩)),
                   .immediate (some (.scalar ⟨.i8, false, bits1⟩))])
                  q.callerMem (entryMemoryWithCaller q.callerMem)) := by
              -- bb0: _0 = move _1
              apply runsV2_step (by
                apply evalStepV2_assign_local rfl rfl rfl rfl
                · dsimp only [evalRvalueV2, evalOperandToSlotV2]
                  rw [readPlaceV2_move_local rfl rfl (by decide) rfl]
                  rfl
                · exact writePlaceDestV2_immediate_ok hV0 rfl rfl)
              -- bb0 terminator: drop(_2) -> bb1
              apply runsV2_step (by rfl)
              -- bb1: return
              exact runsV2_done
                (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
                  rfl rfl rfl)
                rfl
            exact wellFormed_and_behaviorV2_of_runsV2 hInit hRuns

/-! ## Top-Level Unit Verification Theorem -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      refine ⟨rfl, by decide, ?_⟩
      intro q hValid _
      exact (first_u8_correct q hValid).1
    | succ _ =>
      change none = some body at hBody
      cases hBody
  · intro q hValid
    exact (first_u8_correct q hValid).2

end Proof
