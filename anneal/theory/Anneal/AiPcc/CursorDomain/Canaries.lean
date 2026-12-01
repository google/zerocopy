-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Anneal.AiPcc.BitArith
public import Anneal.AiPcc.Tnum
public import Anneal.AiPcc.WrappedInterval
public import Anneal.AiPcc.ReducedProduct
public import Anneal.AiPcc.CursorDomain

public section

namespace Anneal.AiPcc.CursorDomain.Canaries

open Anneal.AiPcc

/-!
# Canaries for `Anneal.AiPcc.CursorDomain`

Exercises:
1. Concrete 4-step packet-cursor abstract interpretation (`init`,
   `checkAvail(12)`, `advance(12)`, `checkAvail(4)`, `advance(4)`,
   `retract(4)`) discharging slice bounds in $O(1)$ and projecting into
   64-bit `AbsVal`, plus `checkAvailFalse` and `join` branch convergence.
2. Concrete 5-step 32-bit (`maxSteps = 5`) and 10-step 64-bit (`maxSteps = 10`)
   LEB128 varint-loop abstract states proving shift-overflow freedom
   (`shift < 32`, `shift < 64`) and bounded termination (`step ≤ maxSteps`).
3. Pole-B negative canaries verifying that insufficient `remLo` rejects
   `advance`, insufficient `posLo` rejects `retract`, and `step ≥ maxSteps`
   yields `VarintAbs.bot`.
-/

/-! ## Canary 1: 4-Step Packet-Cursor Abstract Interpretation -/

/-- Run the 4-step packet-cursor pipeline: `init(16, 1024)`,
`checkAvailTrue(12)`, `advance(12)`, `checkAvailTrue(4)`, `advance(4)`,
`retract(4)`. -/
@[expose] def packetCursorPipeline : Option CursorAbs :=
  let c0 := CursorAbs.init 16 1024
  let c1 := c0.checkAvailTrue 12
  match c1.advance 12 with
  | none => none
  | some c2 =>
    let c3 := c2.checkAvailTrue 4
    match c3.advance 4 with
    | none => none
    | some c4 => c4.retract 4

/-- Final reduced abstract cursor state produced by `packetCursorPipeline`. -/
@[expose] def packetCursorFinal : CursorAbs :=
  ⟨12, 12, 16, 1024, 4, 1012, false⟩

/-- Kernel-checked evaluation of the 4-step packet-cursor pipeline. -/
theorem canary_packetCursor_eval :
    packetCursorPipeline = some packetCursorFinal := rfl

/-- End-to-end soundness of the 4-step packet-cursor pipeline for every buffer
length `16 ≤ len ≤ 1024`, discharging in-bounds (`12 + 4 ≤ len`) and 64-bit
`AbsVal` projections (`toPosAbsVal`, `toLenAbsVal`, `toRemAbsVal`). -/
theorem canary_packetCursor_sound (len : Nat)
    (hLo : 16 ≤ len) (hHi : len ≤ 1024) :
    packetCursorFinal.denote 12 len ∧
    12 + 4 ≤ len ∧
    (packetCursorFinal.toPosAbsVal 64).denote 64 (some 12) ∧
    (packetCursorFinal.toLenAbsVal 64).denote 64 (some len) ∧
    (packetCursorFinal.toRemAbsVal 64).denote 64 (some (len - 12)) := by
  have h0 : (CursorAbs.init 16 1024).denote 0 len :=
    cursor_init_sound hLo hHi
  have h12 : 12 ≤ len - 0 := by
    rw [Nat.sub_zero]
    exact Nat.le_trans (by decide : 12 ≤ 16) hLo
  have h1 : ((CursorAbs.init 16 1024).checkAvailTrue 12).denote 0 len :=
    cursor_checkAvailTrue_sound h0 h12
  have hAdv1 :
      ((CursorAbs.init 16 1024).checkAvailTrue 12).advance 12 =
        some ⟨12, 12, 16, 1024, 4, 1012, false⟩ := rfl
  have h2 : (⟨12, 12, 16, 1024, 4, 1012, false⟩ : CursorAbs).denote 12 len :=
    (cursor_advance_sound h1 hAdv1).2
  have h4Rem : 4 ≤ len - 12 := h2.2.2.2.2.2.2.1
  have h3 :
      ((⟨12, 12, 16, 1024, 4, 1012, false⟩ : CursorAbs).checkAvailTrue 4).denote
        12 len :=
    cursor_checkAvailTrue_sound h2 h4Rem
  have hAdv2 :
      ((⟨12, 12, 16, 1024, 4, 1012, false⟩ : CursorAbs).checkAvailTrue 4).advance
        4 = some ⟨16, 16, 16, 1024, 0, 1008, false⟩ := rfl
  have h4 : (⟨16, 16, 16, 1024, 0, 1008, false⟩ : CursorAbs).denote 16 len :=
    (cursor_advance_sound h3 hAdv2).2
  have hRet :
      (⟨16, 16, 16, 1024, 0, 1008, false⟩ : CursorAbs).retract 4 =
        some packetCursorFinal := rfl
  have h5 : packetCursorFinal.denote 12 len :=
    (cursor_retract_sound h4 hRet).2.2
  have hInBnd : 12 + 4 ≤ len :=
    cursor_inBounds_of_remLo h5 (Nat.le_refl 4)
  have hAbs := cursor_toAbsVal_all_sound (w := 64) (by decide) h5 (by decide)
  exact ⟨h5, hInBnd, hAbs.1, hAbs.2.1, hAbs.2.2⟩

/-- Branch refinement and `CursorAbs.join` canary: a conditional length check
`len - pos >= 8` refines the false arm to `remHi ≤ 7` and joins cleanly back
with the true arm. -/
theorem canary_cursor_branch_join :
    let c0 := CursorAbs.init 0 64
    let cTrue := c0.checkAvailTrue 8
    let cFalse := c0.checkAvailFalse 8
    let cJoined := CursorAbs.join cTrue cFalse
    cTrue = ⟨0, 0, 8, 64, 8, 64, false⟩ ∧
    cFalse = ⟨0, 0, 0, 7, 0, 7, false⟩ ∧
    CursorAbs.le cTrue cJoined = true ∧
    CursorAbs.le cFalse cJoined = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Canary 2: 5-Step 32-Bit and 10-Step 64-Bit Varint-Loop States -/

/-- Iterate `stepContinuation` `n` times from `v` (`Nat.rec`, zero
`._unsafe_rec`). -/
@[expose] def iterCont (n : Nat) (v : VarintAbs) : VarintAbs :=
  Nat.rec (motive := fun _ => VarintAbs) v (fun _ ih => ih.stepContinuation) n

/-- Joined loop-header invariant over steps `0..k` via `VarintAbs.join`. -/
@[expose] def joinContPrefix (k : Nat) (v : VarintAbs) : VarintAbs :=
  Nat.rec (motive := fun _ => VarintAbs) v
    (fun i ih => VarintAbs.join ih (iterCont (i + 1) v)) k

/-- 32-bit LEB128 loop-header abstract state (`maxSteps = 5`, `step ∈ [0, 4]`,
`shift ∈ [0, 28]`). -/
@[expose] def varint32Header : VarintAbs :=
  joinContPrefix 4 (VarintAbs.init 5)

/-- 64-bit LEB128 loop-header abstract state (`maxSteps = 10`, `step ∈ [0, 9]`,
`shift ∈ [0, 63]`). -/
@[expose] def varint64Header : VarintAbs :=
  joinContPrefix 9 (VarintAbs.init 10)

/-- Concrete evaluation of the 5-step 32-bit and 10-step 64-bit varint-loop
header and terminal states. -/
theorem canary_varint_headers_eval :
    varint32Header = ⟨0, 4, 5, 0, 28, some false, false⟩ ∧
    varint32Header.stepTerminal = ⟨0, 4, 5, 0, 28, some true, false⟩ ∧
    varint64Header = ⟨0, 9, 10, 0, 63, some false, false⟩ ∧
    varint64Header.stepTerminal = ⟨0, 9, 10, 0, 63, some true, false⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every concrete state admitted by `varint32Header` satisfies `step ≤ 5`,
`shift < 32` (shift-overflow free before the final 4-bit chunk), `shift < 35`,
and sound 64-bit `AbsVal` shift projection. -/
theorem canary_varint32_shift_and_termination {step shift : Nat}
    {isDone : Bool} (hv : varint32Header.denote step shift isDone) :
    step ≤ 5 ∧ shift < 32 ∧ shift < 35 ∧
    (varint32Header.toShiftAbsVal 64).denote 64 (some shift) := by
  have hStepMax : step ≤ 5 := varintAbs_steps_le_max hv
  have hStepLt : step < 5 := Nat.lt_of_le_of_lt hv.2.2.2.2.1 (by decide)
  have hShifts := varintAbs_u32_shift_lt_32 rfl hv hStepLt
  have hAbs :=
    varint_toShiftAbsVal_sound (w := 64) (by decide) hv
      (Nat.lt_trans hShifts.1 (by decide))
  exact ⟨hStepMax, hShifts.1, hShifts.2, hAbs⟩

/-- Every concrete state admitted by `varint64Header` satisfies `step ≤ 10`,
`shift < 64` (shift-overflow free before the final 1-bit chunk), `shift < 70`,
and sound 64-bit `AbsVal` shift projection. -/
theorem canary_varint64_shift_and_termination {step shift : Nat}
    {isDone : Bool} (hv : varint64Header.denote step shift isDone) :
    step ≤ 10 ∧ shift < 64 ∧ shift < 70 ∧
    (varint64Header.toShiftAbsVal 64).denote 64 (some shift) := by
  have hStepMax : step ≤ 10 := varintAbs_steps_le_max hv
  have hStepLt : step < 10 := Nat.lt_of_le_of_lt hv.2.2.2.2.1 (by decide)
  have hShifts := varintAbs_u64_shift_lt_64 rfl hv hStepLt
  have hAbs :=
    varint_toShiftAbsVal_sound (w := 64) (by decide) hv
      (Nat.lt_trans hShifts.1 (by decide))
  exact ⟨hStepMax, hShifts.1, hShifts.2, hAbs⟩

/-! ## Canary 3: Pole-B Negative Canaries -/

/-- Pole-B negative canary: insufficient `remLo` rejects `CursorAbs.advance`
(`none`), and insufficient `posLo` rejects `CursorAbs.retract` (`none`). -/
theorem canary_neg_cursor_rejects_oob :
    (CursorAbs.init 8 64).advance 12 = none ∧
    ((CursorAbs.init 0 64).checkAvailFalse 12).advance 12 = none ∧
    (CursorAbs.init 16 64).retract 1 = none ∧
    CursorAbs.bot.advance 0 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Pole-B negative canary: exceeding `maxSteps` (`step ≥ 5` for 32-bit,
`step ≥ 10` for 64-bit) yields `VarintAbs.bot` on both `stepContinuation` and
`stepTerminal`. -/
theorem canary_neg_varint_step_ge_max_bot :
    let v32At5 := iterCont 5 (VarintAbs.init 5)
    let v64At10 := iterCont 10 (VarintAbs.init 10)
    v32At5 = ⟨5, 5, 5, 35, 35, some false, false⟩ ∧
    v32At5.stepContinuation = VarintAbs.bot ∧
    v32At5.stepTerminal = VarintAbs.bot ∧
    v64At10 = ⟨10, 10, 10, 70, 70, some false, false⟩ ∧
    v64At10.stepContinuation = VarintAbs.bot ∧
    v64At10.stepTerminal = VarintAbs.bot :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.AiPcc.CursorDomain.Canaries

end
