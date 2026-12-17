-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.SimpLemmas
import Init.Data.List.Basic
import Expected
import Anneal.MirWp.V2StepShield
import Anneal.MirWp.Scalars
import Anneal.MirWp.Reflection
import Anneal.NatBitwise
import Anneal.InitLemmas

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Shared Plumbing -/

private theorem forall_getElem?_cons {α : Type} {P : Nat → α → Prop}
    {x : α} {xs : List α}
    (hHead : P 0 x)
    (hTail : ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? xs n = some y → P (n + 1) y) :
    ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? (x :: xs) n = some y → P n y
  | 0, y, h => by cases h; exact hHead
  | n + 1, y, h => hTail n y h

private theorem forall_getElem?_nil {α : Type} {P : Nat → α → Prop} :
    ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? ([] : List α) n = some y → P n y
  | _, _, h => by cases h

private theorem returnsExactly_of_runsV2 {defId : DefId} {q : Query}
    {s₀ : State} {out : TerminalOut}
    (hInit : initStateV2 (entryProgForBody Captured.program defId) q = .ok s₀)
    (hRuns : RunsV2 (entryProgForBody Captured.program defId) (fun o => o = out) s₀) :
    WellFormedV2 (entryProgForBody Captured.program defId) q ∧
    Spec.returnsExactly Captured.program defId q out := by
  have hWb := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hWb.1, hWb.2, hWb.1, fun o hBeh => ?_⟩
  exact behaviorV2_eq_of_runsV2 hInit hRuns hBeh

private theorem bool_and_true_inv {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

/-! ## Power-of-Two & Bitwise-OR Arithmetic -/

private theorem countOnesFrom_succ_eq (bits k : Nat) :
    countOnesFrom bits (k + 1) =
      bits % 2 + countOnesFrom (bits / 2) k := by
  change Nat.land bits 1 + countOnesFrom (bits >>> 1) k = _
  rw [Anneal.NatBitwise.land_two_pow_sub_one_eq_mod bits 1,
      Nat.shiftRight_eq_div_pow bits 1]
  rfl

private theorem countOnesFrom_zero : ∀ k : Nat, countOnesFrom 0 k = 0
  | 0 => rfl
  | k + 1 => by
    rw [countOnesFrom_succ_eq, Nat.zero_mod, Nat.zero_div, countOnesFrom_zero k]

private theorem countOnesFrom_one (k : Nat) : countOnesFrom 1 (k + 1) = 1 := by
  rw [countOnesFrom_succ_eq]
  change 1 + countOnesFrom 0 k = 1
  rw [countOnesFrom_zero k]

private theorem nat_div_two_lt_pow {n k : Nat} (hn : n < 2 ^ (k + 1)) :
    n / 2 < 2 ^ k := by
  cases Nat.lt_or_ge (n / 2) (2 ^ k) with
  | inl hlt => exact hlt
  | inr hge =>
    have hmul : 2 * 2 ^ k ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 hge
    have hle : 2 * (n / 2) ≤ n := by
      have h0 : 2 * (n / 2) ≤ 2 * (n / 2) + n % 2 := Nat.le_add_right _ _
      rw [Nat.div_add_mod] at h0
      exact h0
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hn
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hmul hle) hn)

private theorem countOnesFrom_eq_zero_imp_zero :
    ∀ (k n : Nat), n < 2 ^ k → countOnesFrom n k = 0 → n = 0
  | 0, n, hn, _ => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
  | k + 1, n, hn, hC => by
    rw [countOnesFrom_succ_eq] at hC
    have hMod : n % 2 = 0 := (Nat.eq_zero_of_add_eq_zero hC).1
    have hRec : countOnesFrom (n / 2) k = 0 := (Nat.eq_zero_of_add_eq_zero hC).2
    have hDiv : n / 2 = 0 :=
      countOnesFrom_eq_zero_imp_zero k (n / 2) (nat_div_two_lt_pow hn) hRec
    have hSplit := Nat.div_add_mod n 2
    rw [hDiv, hMod] at hSplit
    exact hSplit.symm

private theorem countOnesFrom_two_pow :
    ∀ {k j : Nat}, j < k → countOnesFrom (2 ^ j) k = 1
  | 0, _, h => nomatch h
  | k + 1, 0, _ => countOnesFrom_one k
  | k + 1, j + 1, h => by
    rw [countOnesFrom_succ_eq, Nat.pow_succ, Nat.mul_mod_left,
        Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.zero_add]
    exact countOnesFrom_two_pow (Nat.lt_of_succ_lt_succ h)

private theorem countOnesFrom_eq_one_imp_pow2 :
    ∀ (k n : Nat), n < 2 ^ k → countOnesFrom n k = 1 →
      ∃ j : Nat, j < k ∧ n = 2 ^ j
  | 0, _, _, hC => by cases hC
  | k + 1, n, hn, hC => by
    rw [countOnesFrom_succ_eq] at hC
    have hModLt : n % 2 < 2 := Nat.mod_lt n (by decide : 0 < 2)
    cases hm : n % 2 with
    | zero =>
      rw [hm, Nat.zero_add] at hC
      let ⟨j, hjLt, hDiv⟩ :=
        countOnesFrom_eq_one_imp_pow2 k (n / 2) (nat_div_two_lt_pow hn) hC
      refine ⟨j + 1, Nat.succ_lt_succ hjLt, ?_⟩
      have hSplit := Nat.div_add_mod n 2
      rw [hDiv, hm, Nat.add_zero, Nat.mul_comm, ← Nat.pow_succ] at hSplit
      exact hSplit.symm
    | succ r =>
      cases r with
      | zero =>
        rw [hm] at hC
        have hRec : countOnesFrom (n / 2) k = 0 := by
          have h1 : 1 + countOnesFrom (n / 2) k = 1 + 0 := hC
          exact Nat.add_left_cancel h1
        have hDiv : n / 2 = 0 :=
          countOnesFrom_eq_zero_imp_zero k (n / 2) (nat_div_two_lt_pow hn) hRec
        refine ⟨0, Nat.zero_lt_succ k, ?_⟩
        have hSplit := Nat.div_add_mod n 2
        rw [hDiv, hm] at hSplit
        exact hSplit.symm
      | succ m =>
        rw [hm] at hModLt
        exact False.elim (Nat.not_lt_zero m
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hModLt)))

private theorem countOnesFrom_64_beq_one_iff {n : Nat} (hn : n < Nat.pow 2 64) :
    Nat.beq (countOnesFrom n 64) 1 = true ↔ Spec.isPowerOfTwoUsize n := by
  constructor
  · intro hBeq
    exact countOnesFrom_eq_one_imp_pow2 64 n hn (Nat.eq_of_beq_eq_true hBeq)
  · intro ⟨j, hjLt, hEq⟩
    rw [hEq]
    change Nat.beq (countOnesFrom (2 ^ j) 64) 1 = true
    rw [countOnesFrom_two_pow hjLt]
    rfl

private theorem lor_pow2_eq_add {k phase : Nat} (hPh : phase < Nat.pow 2 k) :
    Nat.lor (Nat.pow 2 k) phase = Nat.pow 2 k + phase := by
  have hLand : Nat.land (Nat.pow 2 k) phase = 0 := by
    apply Anneal.NatBitwise.eq_of_testBit_eq
    intro i
    rw [Anneal.NatBitwise.testBit_land, Anneal.NatBitwise.zero_testBit,
        Anneal.NatBitwise.testBit_two_pow]
    cases hEq : decide (k = i) with
    | false => rw [Bool.false_and]
    | true =>
      have hi : k = i := of_decide_eq_true hEq
      subst hi
      rw [Anneal.NatBitwise.testBit_eq_false_of_lt hPh, Bool.and_false]
  have hSum := Anneal.NatBitwise.lor_add_land (Nat.pow 2 k) phase
  rw [hLand, Nat.add_zero] at hSum
  exact hSum

private theorem pow2_add_lt_64 {k phase : Nat} (hk : k < 64)
    (hPh : phase < Nat.pow 2 k) :
    Nat.pow 2 k + phase < Nat.pow 2 64 := by
  have h1 : 2 ^ k + phase < 2 ^ k + 2 ^ k :=
    Nat.add_lt_add_left hPh _
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
    rw [← Nat.mul_two, ← Nat.pow_succ]
  have h3 : 2 ^ (k + 1) ≤ 2 ^ 64 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le h1 h3

private theorem nat_beq_zero_false_of_pos {n : Nat} (h : 0 < n) :
    Nat.beq n 0 = false := by
  cases n with
  | zero => cases h
  | succ _ => rfl

private theorem decide_int_ofNat_lt_true {a b : Nat} (h : a < b) :
    decide (Int.ofNat a < Int.ofNat b) = true :=
  decide_eq_true ((Anneal.InitLemmas.int_ofNat_lt_iff a b).mpr h)

private theorem decide_int_ofNat_lt_false {a b : Nat} (h : b ≤ a) :
    decide (Int.ofNat a < Int.ofNat b) = false :=
  decide_eq_false (fun hLt =>
    Nat.not_lt_of_ge h ((Anneal.InitLemmas.int_ofNat_lt_iff a b).mp hLt))

/-! ## Scalar & ADT Entry Inversion Helpers -/

private theorem checkValV2_of_checkVal_int {sv : ScalarVal} {w : IntWidth} {s : Bool}
    (h : checkVal (.scalar sv) (.int w s) = true) :
    checkValV2 (.scalar sv) (.int w s) = true := h

private theorem checkVal_usize_inv {v : Val}
    (h : checkValV2 v (.int .isize false) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨.isize, false, bits⟩ ∧
      truncateBits .isize bits = bits ∧
      bits.toNat < Nat.pow 2 64 ∧
      checkVal (.scalar ⟨.isize, false, bits⟩) (.int .isize false) = true := by
  cases v with
  | scalar sv =>
    have hInt : checkVal (.scalar sv) (.int .isize false) = true := h
    let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp hInt
    injection hEq with hSv
    subst hSv
    have hLt : bits.toNat < Nat.pow 2 64 := by
      rw [← hTrunc, toNat_truncateBits]
      exact Nat.mod_lt _ (intWidth_modulus_pos .isize)
    exact ⟨bits, rfl, hTrunc, hLt, hInt⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem checkVal_nonZeroUsize_inv {v : Val}
    (h : checkValV2 v (.nonZero .isize false) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨.isize, false, bits⟩ ∧
      truncateBits .isize bits = bits ∧
      bits.toNat < Nat.pow 2 64 ∧
      Nat.beq bits.toNat 0 = false ∧
      checkVal (.scalar ⟨.isize, false, bits⟩) (.int .isize false) = true ∧
      checkValV2 (.scalar ⟨.isize, false, bits⟩) (.nonZero .isize false) = true := by
  cases v with
  | scalar sv =>
    have hSplit :
        (checkVal (.scalar sv) (.int .isize false) &&
          !Nat.beq sv.bits.toNat 0) = true := h
    let ⟨hInt, hNotZero⟩ := bool_and_true_inv hSplit
    let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp hInt
    injection hEq with hSv
    subst hSv
    have hNz : Nat.beq bits.toNat 0 = false := by
      cases hb : Nat.beq bits.toNat 0 with
      | false => rfl
      | true => rw [hb] at hNotZero; cases hNotZero
    have hLt : bits.toNat < Nat.pow 2 64 := by
      rw [← hTrunc, toNat_truncateBits]
      exact Nat.mod_lt _ (intWidth_modulus_pos .isize)
    exact ⟨bits, rfl, hTrunc, hLt, hNz, hInt, h⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem checkValV2_optionNonZeroUsize_inv {v : Val}
    (h : checkValV2 v Captured.ty_3 = true) :
    v = .adtVal 0 (.tuple []) ∨
    (∃ bits : BitVec 128,
      v = .adtVal 1 (.tuple [.scalar ⟨.isize, false, bits⟩]) ∧
      truncateBits .isize bits = bits ∧
      bits.toNat < Nat.pow 2 64 ∧
      Nat.beq bits.toNat 0 = false ∧
      checkVal (.scalar ⟨.isize, false, bits⟩) (.int .isize false) = true ∧
      checkValV2 (.scalar ⟨.isize, false, bits⟩) (.nonZero .isize false) = true) := by
  cases v with
  | adtVal idx payload =>
    cases idx with
    | zero =>
      dsimp only [checkValV2, Captured.ty_3, checkValV2Nth, Captured.ty_1] at h
      cases payload with
      | tuple fs =>
        cases fs with
        | nil => exact Or.inl rfl
        | cons _ _ => cases h
      | boxPtr _ len => cases len <;> cases h
      | optionVal o => cases o <;> cases h
      | _ => cases h
    | succ idx' =>
      cases idx' with
      | zero =>
        dsimp only [checkValV2, Captured.ty_3, checkValV2Nth, Captured.ty_2] at h
        cases payload with
        | tuple fs =>
          cases fs with
          | nil => cases h
          | cons f0 rest =>
            cases rest with
            | nil =>
              change (checkValV2 f0 (.nonZero .isize false) && true) = true at h
              let ⟨hf0, _⟩ := bool_and_true_inv h
              let ⟨bits, hF0, hTrunc, hLt, hNz, hInt, hNzChk⟩ :=
                checkVal_nonZeroUsize_inv hf0
              subst hF0
              exact Or.inr ⟨bits, rfl, hTrunc, hLt, hNz, hInt, hNzChk⟩
            | cons _ _ =>
              change (checkValV2 f0 (.nonZero .isize false) && false) = true at h
              let ⟨_, hR⟩ := bool_and_true_inv h
              cases hR
        | boxPtr _ len => cases len <;> cases h
        | optionVal o => cases o <;> cases h
        | _ => cases h
      | succ _ =>
        dsimp only [checkValV2, Captured.ty_3, checkValV2Nth] at h
        cases h
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem body0_args_inv {q : Query}
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ alignBits phaseBits : BitVec 128,
      q.args = [.scalar ⟨.isize, false, alignBits⟩,
                .scalar ⟨.isize, false, phaseBits⟩] ∧
      truncateBits .isize alignBits = alignBits ∧
      alignBits.toNat < Nat.pow 2 64 ∧
      Nat.beq alignBits.toNat 0 = false ∧
      checkVal (.scalar ⟨.isize, false, alignBits⟩) (.int .isize false) = true ∧
      checkValV2 (.scalar ⟨.isize, false, alignBits⟩) (.nonZero .isize false) = true ∧
      truncateBits .isize phaseBits = phaseBits ∧
      phaseBits.toNat < Nat.pow 2 64 ∧
      checkVal (.scalar ⟨.isize, false, phaseBits⟩) (.int .isize false) = true := by
  have hMatch :
      checkArgsMatchV2 q.args [.nonZero .isize false, .int .isize false] = true :=
    hValid.2.1
  cases hQ : q.args with
  | nil => rw [hQ] at hMatch; cases hMatch
  | cons a0 rest =>
    rw [hQ] at hMatch
    dsimp only [checkArgsMatchV2] at hMatch
    let ⟨h0, hRest⟩ := bool_and_true_inv hMatch
    let ⟨a1, hR, h1⟩ := checkArgsMatchV2_singleton_inv hRest
    let ⟨ab, hA0, hATr, hALt, hANz, hAInt, hANzChk⟩ := checkVal_nonZeroUsize_inv h0
    let ⟨pb, hA1, hPTr, hPLt, hPInt⟩ := checkVal_usize_inv h1
    subst hR hA0 hA1
    exact ⟨ab, pb, rfl, hATr, hALt, hANz, hAInt, hANzChk, hPTr, hPLt, hPInt⟩

private theorem body1_args_inv {q : Query}
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    q.args = [.adtVal 0 (.tuple [])] ∨
    (∃ alignBits : BitVec 128,
      q.args = [.adtVal 1 (.tuple [.scalar ⟨.isize, false, alignBits⟩])] ∧
      truncateBits .isize alignBits = alignBits ∧
      alignBits.toNat < Nat.pow 2 64 ∧
      Nat.beq alignBits.toNat 0 = false ∧
      checkVal (.scalar ⟨.isize, false, alignBits⟩) (.int .isize false) = true ∧
      checkValV2 (.scalar ⟨.isize, false, alignBits⟩) (.nonZero .isize false) = true) := by
  have hMatch : checkArgsMatchV2 q.args [Captured.ty_3] = true := hValid.2.1
  let ⟨v, hArgs, hChk⟩ := checkArgsMatchV2_singleton_inv hMatch
  cases checkValV2_optionNonZeroUsize_inv hChk with
  | inl hNone =>
    rw [hNone] at hArgs
    exact Or.inl hArgs
  | inr hSome =>
    let ⟨ab, hV, hATr, hALt, hANz, hAInt, hANzChk⟩ := hSome
    rw [hV] at hArgs
    exact Or.inr ⟨ab, hArgs, hATr, hALt, hANz, hAInt, hANzChk⟩

/-! ## Core-Call Contract Evaluation Helpers -/

private theorem execCoreCall_nonZeroGet_usize (m : MemoryState) (sv : ScalarVal)
    (hNz : checkValV2 (.scalar sv) (.nonZero .isize false) = true) :
    execCoreCallWithMemOutcome m (.nonZeroGet .isize false)
      [(.nonZero .isize false, .scalar sv)] (.int .isize false) =
      .ok (.scalar sv) m := by
  change (match (if !checkValV2 (.scalar sv) (.nonZero .isize false) then
      Except.error FaultKind.undefined
    else Except.ok (Val.scalar sv, m)) with
    | Except.ok (v, m') => CoreCallOutcome.ok v m'
    | Except.error k => CoreCallOutcome.fault k) = _
  rw [hNz]
  rfl

private theorem execCoreCall_numIsPowerOfTwo_usize (m : MemoryState)
    (bits : BitVec 128) (hTrunc : truncateBits .isize bits = bits) :
    execCoreCallWithMemOutcome m (.numIsPowerOfTwo .isize)
      [(.int .isize false, .scalar ⟨.isize, false, bits⟩)] .bool =
      .ok (.bool (Nat.beq (countOnesFrom bits.toNat 64) 1)) m := by
  change CoreCallOutcome.ok
    (.bool (Nat.beq (countOnesFrom (truncateBits .isize bits).toNat 64) 1)) m = _
  rw [hTrunc]

private theorem execCoreCall_nonZeroNew_usize_some (m : MemoryState) (sv : ScalarVal)
    (hInt : checkVal (.scalar sv) (.int .isize false) = true)
    (hNz : Nat.beq sv.bits.toNat 0 = false) :
    execCoreCallWithMemOutcome m (.nonZeroNew .isize false)
      [(.int .isize false, .scalar sv)] Captured.ty_3 =
      .ok (.adtVal 1 (.tuple [.scalar sv])) m := by
  change (match (if !checkVal (.scalar sv) (.int .isize false) then
      Except.error FaultKind.undefined
    else if Nat.beq sv.bits.toNat 0 = true then
      Except.ok (Val.adtVal 0 (.tuple []), m)
    else
      Except.ok (Val.adtVal 1 (.tuple [.scalar sv]), m)) with
    | Except.ok (v, m') => CoreCallOutcome.ok v m'
    | Except.error k => CoreCallOutcome.fault k) = _
  rw [hInt, hNz]
  rfl

/-! ## Body 0: `layout::RoundingAlignAndPhase::new` -/

private theorem body0_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    match q.args with
    | [.scalar align, .scalar phase] =>
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      (Spec.isPowerOfTwoUsize align.bits.toNat ∧
        phase.bits.toNat < align.bits.toNat →
        let encoded := align.bits.toNat + phase.bits.toNat
        Nat.lor align.bits.toNat phase.bits.toNat = encoded ∧
        0 < encoded ∧
        encoded < Nat.pow 2 64 ∧
        Spec.returnsExactly Captured.program 0 q
          (TerminalOut.returned
            ⟨.tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 encoded⟩],
             q.callerMem⟩)) ∧
      (¬ (Spec.isPowerOfTwoUsize align.bits.toNat ∧
        phase.bits.toNat < align.bits.toNat) →
        Spec.abortsExactly Captured.program 0 q)
    | _ => False := by
  let ⟨ab, pb, hArgs, hATr, hALt, hANz, hAInt, hANzChk, hPTr, hPLt, hPInt⟩ :=
    body0_args_inv hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let alignSv : ScalarVal := ⟨.isize, false, ab⟩
  let phaseSv : ScalarVal := ⟨.isize, false, pb⟩
  rw [hArgs]
  change WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    (Spec.isPowerOfTwoUsize ab.toNat ∧ pb.toNat < ab.toNat →
      let encoded := ab.toNat + pb.toNat
      Nat.lor ab.toNat pb.toNat = encoded ∧
      0 < encoded ∧
      encoded < Nat.pow 2 64 ∧
      Spec.returnsExactly Captured.program 0 q
        (TerminalOut.returned
          ⟨.tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 encoded⟩],
           q.callerMem⟩)) ∧
    (¬ (Spec.isPowerOfTwoUsize ab.toNat ∧ pb.toNat < ab.toNat) →
      Spec.abortsExactly Captured.program 0 q)
  let p0 : Program := entryProgForBody Captured.program 0
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  let s0 : State :=
    stateV2
      (frameV2 0 0 0
        [.immediate none, .immediate (some (.scalar alignSv)),
         .immediate (some (.scalar phaseSv)),
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
         .dead, .immediate none, .dead, .dead, .immediate none, .dead])
      q.callerMem m0
  have hInit : initStateV2 p0 q = .ok s0 := by
    have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
    rw [hArgs] at hI
    exact hI
  -- Prefix from bb0 stmt 0 through bb2 stmt 0 (after `is_power_of_two` call)
  let isPow : Bool := Nat.beq (countOnesFrom ab.toNat 64) 1
  let sBB2 : State :=
    stateV2
      (frameV2 0 2 0
        [.immediate none, .immediate (some (.scalar alignSv)),
         .immediate (some (.scalar phaseSv)),
         .immediate (some .unit), .immediate (some .unit),
         .immediate (some (.bool isPow)),
         .immediate none, .dead, .dead, .dead, .dead, .dead,
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
         .dead, .immediate none, .dead, .dead, .immediate none, .dead])
      q.callerMem m0
  have hToBB2 : RunsToV2 p0 s0 sBB2 := by
    -- bb0: storageLive 3, 4, 5, 6, 7
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    -- bb0 stmt 5: _7 = copy _1
    apply RunsToV2.step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hANzChk rfl rfl))
    -- bb0 term: coreCall nonZeroGet [move _7] -> _6, goto bb1
    apply RunsToV2.step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_nonZeroGet_usize m0 alignSv hANzChk)
        (writePlaceV2_immediate_ok (checkValV2_of_checkVal_int hAInt) rfl rfl))
    -- bb1 stmt 0: storageDead 7
    apply RunsToV2.step rfl
    -- bb1 term: coreCall numIsPowerOfTwo [move _6] -> _5, goto bb2
    apply RunsToV2.step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_numIsPowerOfTwo_usize m0 ab hATr)
        (writePlaceV2_immediate_ok rfl rfl rfl))
    exact RunsToV2.refl _
  cases hPow : isPow with
  | false =>
    have hNotPow : ¬ Spec.isPowerOfTwoUsize ab.toNat := fun hP => by
      have hT : isPow = true := (countOnesFrom_64_beq_one_iff hALt).mpr hP
      rw [hPow] at hT
      cases hT
    have hRuns : RunsV2 p0 (fun o => o = TerminalOut.aborted q.callerMem) s0 := by
      refine runsToV2_runsV2 hToBB2 ?_
      dsimp only [sBB2]
      rw [hPow]
      -- bb2 term: switchInt _5 (= false) -> bb4
      apply runsV2_step rfl
      -- bb4 stmt 0: storageDead 6
      apply runsV2_step rfl
      -- bb4 stmt 1: storageLive 8
      apply runsV2_step rfl
      -- bb4 term: coreCall panicAbort -> .aborted q.callerMem
      exact runsV2_done
        (evalStepV2_coreCall_panicAbort_rodata_entry_ok (callers := [])
          hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        rfl
    have hRes := returnsExactly_of_runsV2 hInit hRuns
    refine ⟨hRes.1, fun hPre => False.elim (hNotPow hPre.1), fun _ => hRes.2⟩
  | true =>
    have hPowProp : Spec.isPowerOfTwoUsize ab.toNat :=
      (countOnesFrom_64_beq_one_iff hALt).mp hPow
    let ⟨k, hkLt, hAbPow⟩ := hPowProp
    -- Prefix from bb2 (isPow = true) through bb5 stmt 1 (before `BinOp.lt`)
    let sBB5Lt : State :=
      stateV2
        (frameV2 0 5 1
          [.immediate none, .immediate (some (.scalar alignSv)),
           .immediate (some (.scalar phaseSv)),
           .dead, .dead, .dead, .dead, .dead, .dead,
           .immediate (some .unit), .immediate (some .unit), .immediate none,
           .immediate (some (.scalar phaseSv)), .immediate (some (.scalar alignSv)),
           .dead, .dead, .dead, .dead, .dead, .dead, .dead,
           .dead, .immediate none, .dead, .dead, .immediate none, .dead])
        q.callerMem m0
    have hToBB5Lt : RunsToV2 p0 sBB2 sBB5Lt := by
      dsimp only [sBB2]
      rw [hPow]
      -- bb2 term: switchInt _5 (= true) -> bb3
      apply RunsToV2.step rfl
      -- bb3 stmt 0: storageDead 6
      apply RunsToV2.step rfl
      -- bb3 stmt 1: _4 = ()
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      -- bb3 stmt 2, 3: storageDead 5, 4
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      -- bb3 stmt 4: _3 = ()
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      -- bb3 stmt 5: storageDead 3
      apply RunsToV2.step rfl
      -- bb3 stmt 6..9: storageLive 9, 10, 11, 12
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      -- bb3 stmt 10: _12 = copy _2
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok (checkValV2_of_checkVal_int hPInt) rfl rfl))
      -- bb3 stmt 11, 12: storageLive 13, 14
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      -- bb3 stmt 13: _14 = copy _1
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hANzChk rfl rfl))
      -- bb3 term: coreCall nonZeroGet [move _14] -> _13, goto bb5
      apply RunsToV2.step
        (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
          (execCoreCall_nonZeroGet_usize m0 alignSv hANzChk)
          (writePlaceV2_immediate_ok (checkValV2_of_checkVal_int hAInt) rfl rfl))
      -- bb5 stmt 0: storageDead 14
      apply RunsToV2.step rfl
      exact RunsToV2.refl _
    have hDecP : decodeScalar phaseSv = Int.ofNat pb.toNat :=
      decodeScalar_unsigned_of_lt (w := .isize) hPLt
    have hDecA : decodeScalar alignSv = Int.ofNat ab.toNat :=
      decodeScalar_unsigned_of_lt (w := .isize) hALt
    cases Nat.lt_or_ge pb.toNat ab.toNat with
    | inr hGe =>
      have hLtRv :
          evalRvalueV2 Captured.body_0.locals
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some .unit), .immediate (some .unit), .immediate none,
             .immediate (some (.scalar phaseSv)), .immediate (some (.scalar alignSv)),
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .immediate none, .dead, .dead, .immediate none, .dead]
            m0 .bool
            (.binaryOp .lt (.move ⟨12, []⟩) (.move ⟨13, []⟩))
            Captured.body_0.vtables =
          .ok (.bool false,
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some .unit), .immediate (some .unit), .immediate none,
             .immediate none, .immediate none,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .immediate none, .dead, .dead, .immediate none, .dead],
            m0) := by
        change (match evalBinOp .lt (.scalar phaseSv) (.scalar alignSv) with
          | Except.error k => Except.error k
          | Except.ok v => Except.ok (v, _, m0)) = _
        have hBin : evalBinOp .lt (.scalar phaseSv) (.scalar alignSv) = .ok (.bool false) := by
          change Except.ok (Val.bool (decide (decodeScalar phaseSv < decodeScalar alignSv))) = _
          rw [hDecP, hDecA, decide_int_ofNat_lt_false hGe]
        rw [hBin]
        rfl
      have hRuns : RunsV2 p0 (fun o => o = TerminalOut.aborted q.callerMem) s0 := by
        refine runsToV2_runsV2 (runsToV2_trans hToBB2 hToBB5Lt) ?_
        -- bb5 stmt 1: _11 = move _12 < move _13 (= false)
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl hLtRv
            (writePlaceDestV2_immediate_ok rfl rfl rfl))
        -- bb5 term: switchInt _11 (= false) -> bb7
        apply runsV2_step rfl
        -- bb7 stmt 0, 1, 2: storageDead 13, 12; storageLive 15
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb7 term: coreCall panicAbort -> .aborted q.callerMem
        exact runsV2_done
          (evalStepV2_coreCall_panicAbort_rodata_entry_ok (callers := [])
            hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          rfl
      have hRes := returnsExactly_of_runsV2 hInit hRuns
      refine ⟨hRes.1, fun hPre => False.elim (Nat.not_lt_of_ge hGe hPre.2),
              fun _ => hRes.2⟩
    | inl hLt =>
      have hPhLtPow : pb.toNat < Nat.pow 2 k := by rw [← hAbPow]; exact hLt
      have hLorEq : Nat.lor ab.toNat pb.toNat = ab.toNat + pb.toNat := by
        rw [hAbPow]
        exact lor_pow2_eq_add hPhLtPow
      let encoded : Nat := ab.toNat + pb.toNat
      have hEncPos : 0 < encoded := by
        dsimp only [encoded]
        rw [hAbPow]
        exact Nat.lt_of_lt_of_le (Nat.two_pow_pos k) (Nat.le_add_right _ _)
      have hEncLt64 : encoded < Nat.pow 2 64 := by
        dsimp only [encoded]
        rw [hAbPow]
        exact pow2_add_lt_64 hkLt hPhLtPow
      have hEncLt128 : encoded < Nat.pow 2 128 :=
        Nat.lt_trans hEncLt64 (by decide)
      let encBits : BitVec 128 := BitVec.ofNat 128 encoded
      have hEncToNat : encBits.toNat = encoded :=
        Nat.mod_eq_of_lt hEncLt128
      have hEncBitsLt : encBits.toNat < intWidthModulus .isize := by
        rw [hEncToNat]; exact hEncLt64
      let encSv : ScalarVal := ⟨.isize, false, encBits⟩
      have hEncIntChk : checkVal (.scalar encSv) (.int .isize false) = true :=
        checkVal_scalar_of_toNat_lt hEncBitsLt
      have hEncNz : Nat.beq encSv.bits.toNat 0 = false := by
        change Nat.beq encBits.toNat 0 = false
        rw [hEncToNat]
        exact nat_beq_zero_false_of_pos hEncPos
      have hEncNzChk : checkValV2 (.scalar encSv) (.nonZero .isize false) = true := by
        change (checkVal (.scalar encSv) (.int .isize false) &&
          !Nat.beq encSv.bits.toNat 0) = true
        rw [hEncIntChk, hEncNz]
        rfl
      have hOptEncChk :
          checkValV2 (.adtVal 1 (.tuple [.scalar encSv])) Captured.ty_3 = true := by
        change (checkValV2 (.scalar encSv) (.nonZero .isize false) && true) = true
        rw [hEncNzChk]
        rfl
      have hOutChk : checkValV2 (.tuple [.scalar encSv]) Captured.ty_0 = true := by
        change (checkValV2 (.scalar encSv) (.nonZero .isize false) && true) = true
        rw [hEncNzChk]
        rfl
      have hLtRv :
          evalRvalueV2 Captured.body_0.locals
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some .unit), .immediate (some .unit), .immediate none,
             .immediate (some (.scalar phaseSv)), .immediate (some (.scalar alignSv)),
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .immediate none, .dead, .dead, .immediate none, .dead]
            m0 .bool
            (.binaryOp .lt (.move ⟨12, []⟩) (.move ⟨13, []⟩))
            Captured.body_0.vtables =
          .ok (.bool true,
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some .unit), .immediate (some .unit), .immediate none,
             .immediate none, .immediate none,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .immediate none, .dead, .dead, .immediate none, .dead],
            m0) := by
        change (match evalBinOp .lt (.scalar phaseSv) (.scalar alignSv) with
          | Except.error k => Except.error k
          | Except.ok v => Except.ok (v, _, m0)) = _
        have hBin : evalBinOp .lt (.scalar phaseSv) (.scalar alignSv) = .ok (.bool true) := by
          change Except.ok (Val.bool (decide (decodeScalar phaseSv < decodeScalar alignSv))) = _
          rw [hDecP, hDecA, decide_int_ofNat_lt_true hLt]
        rw [hBin]
        rfl
      have hOrBin :
          evalBinOp .bitOr (.scalar alignSv) (.scalar phaseSv) = .ok (.scalar encSv) := by
        have hB := evalBinOp_bitOr_eq .isize false ab pb hALt hPLt
        rw [hLorEq] at hB
        change evalBinOp .bitOr (.scalar alignSv) (.scalar phaseSv) =
          .ok (.scalar ⟨.isize, false, truncateBits .isize encBits⟩) at hB
        rw [truncateBits_of_toNat_lt hEncBitsLt] at hB
        exact hB
      have hOrRv :
          evalRvalueV2 Captured.body_0.locals
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate none, .immediate (some (.scalar alignSv)), .dead,
             .immediate (some (.scalar phaseSv)), .dead, .dead, .immediate none,
             .dead, .dead, .immediate none, .dead]
            m0 (.int .isize false)
            (.binaryOp .bitOr (.move ⟨17, []⟩) (.move ⟨19, []⟩))
            Captured.body_0.vtables =
          .ok (.scalar encSv,
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate none, .immediate none, .dead,
             .immediate none, .dead, .dead, .immediate none,
             .dead, .dead, .immediate none, .dead],
            m0) := by
        change (match evalBinOp .bitOr (.scalar alignSv) (.scalar phaseSv) with
          | Except.error k => Except.error k
          | Except.ok v => Except.ok (v, _, m0)) = _
        rw [hOrBin]
        rfl
      have hAggRv :
          evalRvalueV2 Captured.body_0.locals
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some (.scalar encSv)), .dead, .dead, .dead,
             .immediate (some (.adtVal 1 (.tuple [.scalar encSv]))), .dead,
             .immediate none, .immediate (some (.scalar encSv)),
             .immediate (some (.scalar encSv)), .immediate none, .dead]
            m0 Captured.ty_0
            (.aggregateStruct Captured.ty_0 [.move ⟨24, []⟩])
            Captured.body_0.vtables =
          .ok (.tuple [.scalar encSv],
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some (.scalar encSv)), .dead, .dead, .dead,
             .immediate (some (.adtVal 1 (.tuple [.scalar encSv]))), .dead,
             .immediate none, .immediate (some (.scalar encSv)),
             .immediate none, .immediate none, .dead],
            m0) := by
        change (if (!true || !(checkValV2 (.scalar encSv) (.nonZero .isize false) && true)) = true then
            Except.error FaultKind.unsupported
          else _) = _
        rw [hEncNzChk]
        rfl
      have hRuns :
          RunsV2 p0
            (fun o => o = TerminalOut.returned ⟨.tuple [.scalar encSv], q.callerMem⟩)
            s0 := by
        refine runsToV2_runsV2 (runsToV2_trans hToBB2 hToBB5Lt) ?_
        -- bb5 stmt 1: _11 = move _12 < move _13 (= true)
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl hLtRv
            (writePlaceDestV2_immediate_ok rfl rfl rfl))
        -- bb5 term: switchInt _11 (= true) -> bb6
        apply runsV2_step rfl
        -- bb6 stmt 0, 1: storageDead 13, 12
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb6 stmt 2: _10 = ()
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok rfl rfl rfl))
        -- bb6 stmt 3, 4: storageDead 11, 10
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb6 stmt 5: _9 = ()
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok rfl rfl rfl))
        -- bb6 stmt 6..9: storageDead 9; storageLive 16, 17, 18
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb6 stmt 10: _18 = copy _1
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok hANzChk rfl rfl))
        -- bb6 term: coreCall nonZeroGet [move _18] -> _17, goto bb8
        apply runsV2_step
          (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
            (execCoreCall_nonZeroGet_usize m0 alignSv hANzChk)
            (writePlaceV2_immediate_ok (checkValV2_of_checkVal_int hAInt) rfl rfl))
        -- bb8 stmt 0, 1: storageDead 18; storageLive 19
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb8 stmt 2: _19 = copy _2
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok (checkValV2_of_checkVal_int hPInt) rfl rfl))
        -- bb8 stmt 3: _16 = move _17 | move _19 (= encSv)
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl hOrRv
            (writePlaceDestV2_immediate_ok (checkValV2_of_checkVal_int hEncIntChk) rfl rfl))
        -- bb8 stmt 4..7: storageDead 19, 17; storageLive 20, 21
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb8 stmt 8: _21 = copy _16
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok (checkValV2_of_checkVal_int hEncIntChk) rfl rfl))
        -- bb8 term: coreCall nonZeroNew [move _21] -> _20, goto bb9
        apply runsV2_step
          (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
            (execCoreCall_nonZeroNew_usize_some m0 encSv hEncIntChk hEncNz)
            (writePlaceV2_immediate_ok hOptEncChk rfl rfl))
        -- bb9 stmt 0, 1: storageDead 21; nop
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb9 stmt 2: _22 = discriminant _20 (= 1isize)
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok rfl rfl rfl))
        -- bb9 term: switchInt _22 (= 1) -> bb12
        apply runsV2_step rfl
        -- bb12 stmt 0: storageLive 23
        apply runsV2_step rfl
        -- bb12 stmt 1: _23 = copy _20.downcast(1).0
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok hEncNzChk rfl rfl))
        -- bb12 stmt 2: storageLive 24
        apply runsV2_step rfl
        -- bb12 stmt 3: _24 = copy _23
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok hEncNzChk rfl rfl))
        -- bb12 stmt 4: _0 = aggregateStruct ty_0 [move _24]
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl hAggRv
            (writePlaceDestV2_immediate_ok hOutChk rfl rfl))
        -- bb12 stmt 5..8: storageDead 24, 23, 16, 20
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb12 term: return_
        exact runsV2_done
          (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
            rfl rfl rfl)
          rfl
      have hRes := returnsExactly_of_runsV2 hInit hRuns
      refine ⟨hRes.1,
              fun _ => ⟨hLorEq, hEncPos, hEncLt64, hRes.2⟩,
              fun hNeg => False.elim (hNeg ⟨hPowProp, hLt⟩)⟩

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0
      (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.roundingNewPost Captured.program := by
  refine ⟨⟨rfl, by decide, fun q hValid _ => ?_⟩, ?_⟩
  · have hCor := body0_correct q hValid
    let ⟨_, _, hArgs, _, _, _, _, _, _, _, _⟩ := body0_args_inv hValid
    rw [hArgs] at hCor
    exact hCor.1
  · refine ⟨by decide, rfl, rfl, fun q hValid => ?_⟩
    have hCor := body0_correct q hValid
    let ⟨_, _, hArgs, _, _, _, _, _, _, _, _⟩ := body0_args_inv hValid
    rw [hArgs] at hCor ⊢
    exact hCor.2

/-! ## Body 1: `layout::DstLayout::new_zst` -/

private theorem body1_from_bb4 (cm : CallerMemory) (hCM : validCallerMemory cm = true)
    (argVal : Val) (ab : BitVec 128)
    (hATr : truncateBits .isize ab = ab)
    (hALt : ab.toNat < Nat.pow 2 64)
    (hAInt : checkVal (.scalar ⟨.isize, false, ab⟩) (.int .isize false) = true)
    (hANzChk : checkValV2 (.scalar ⟨.isize, false, ab⟩) (.nonZero .isize false) = true) :
    let p1 := entryProgForBody Captured.program 1
    let alignSv : ScalarVal := ⟨.isize, false, ab⟩
    let s4 :=
      stateV2
        (frameV2 1 4 0
          [.immediate none, .immediate (some argVal),
           .immediate (some (.scalar alignSv)),
           .immediate none, .dead, .dead, .dead, .dead, .dead, .dead,
           .dead, .dead, .dead])
        cm (entryMemoryWithCaller cm)
    (Spec.isPowerOfTwoUsize ab.toNat →
      RunsV2 p1 (fun o => o = TerminalOut.returned ⟨Spec.zstDstLayoutVal alignSv, cm⟩) s4) ∧
    (¬ Spec.isPowerOfTwoUsize ab.toNat →
      RunsV2 p1 (fun o => o = TerminalOut.aborted cm) s4) := by
  let p1 : Program := entryProgForBody Captured.program 1
  let m0 : MemoryState := entryMemoryWithCaller cm
  let alignSv : ScalarVal := ⟨.isize, false, ab⟩
  let isPow : Bool := Nat.beq (countOnesFrom ab.toNat 64) 1
  let sBB6 : State :=
    stateV2
      (frameV2 1 6 0
        [.immediate none, .immediate (some argVal),
         .immediate (some (.scalar alignSv)),
         .immediate none, .dead, .immediate (some .unit), .immediate (some .unit),
         .immediate (some (.bool isPow)), .immediate none, .dead,
         .dead, .dead, .dead])
      cm m0
  have hToBB6 :
      RunsToV2 p1
        (stateV2
          (frameV2 1 4 0
            [.immediate none, .immediate (some argVal),
             .immediate (some (.scalar alignSv)),
             .immediate none, .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .dead, .dead])
          cm m0)
        sBB6 := by
    -- bb4 stmt 0..4: storageLive 5, 6, 7, 8, 9
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    -- bb4 stmt 5: _9 = copy _2
    apply RunsToV2.step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hANzChk rfl rfl))
    -- bb4 term: coreCall nonZeroGet [move _9] -> _8, goto bb5
    apply RunsToV2.step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_nonZeroGet_usize m0 alignSv hANzChk)
        (writePlaceV2_immediate_ok (checkValV2_of_checkVal_int hAInt) rfl rfl))
    -- bb5 stmt 0: storageDead 9
    apply RunsToV2.step rfl
    -- bb5 term: coreCall numIsPowerOfTwo [move _8] -> _7, goto bb6
    apply RunsToV2.step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_numIsPowerOfTwo_usize m0 ab hATr)
        (writePlaceV2_immediate_ok rfl rfl rfl))
    exact RunsToV2.refl _
  constructor
  · intro hPowProp
    have hPow : isPow = true := (countOnesFrom_64_beq_one_iff hALt).mpr hPowProp
    have hOutChk : checkValV2 (Spec.zstDstLayoutVal alignSv) Captured.ty_8 = true := by
      change (checkValV2 (.scalar alignSv) (.nonZero .isize false) &&
        ((true && true) && true)) = true
      rw [hANzChk]
      rfl
    have hAggRv :
        evalRvalueV2 Captured.body_1.locals
          [.immediate none, .immediate (some argVal),
           .immediate (some (.scalar alignSv)),
           .immediate none, .dead, .dead, .dead, .dead, .dead, .dead,
           .dead, .immediate (some (.scalar alignSv)),
           .immediate (some Spec.sizedZeroVal)]
          m0 Captured.ty_8
          (.aggregateStruct Captured.ty_8
            [.move ⟨11, []⟩, .move ⟨12, []⟩,
             .constant ⟨.bool, .scalar (BitVec.ofNat 128 1)⟩])
          Captured.body_1.vtables =
        .ok (Spec.zstDstLayoutVal alignSv,
          [.immediate none, .immediate (some argVal),
           .immediate (some (.scalar alignSv)),
           .immediate none, .dead, .dead, .dead, .dead, .dead, .dead,
           .dead, .immediate none, .immediate none],
          m0) := by
      change (if (!true ||
          !(checkValV2 (.scalar alignSv) (.nonZero .isize false) &&
            ((true && true) && true))) = true then
          Except.error FaultKind.unsupported
        else _) = _
      rw [hANzChk]
      rfl
    refine runsToV2_runsV2 hToBB6 ?_
    dsimp only [sBB6]
    rw [hPow]
    -- bb6 term: switchInt _7 (= true) -> bb7
    apply runsV2_step rfl
    -- bb7 stmt 0: storageDead 8
    apply runsV2_step rfl
    -- bb7 stmt 1: _6 = ()
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok rfl rfl rfl))
    -- bb7 stmt 2, 3: storageDead 7, 6
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb7 stmt 4: _5 = ()
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok rfl rfl rfl))
    -- bb7 stmt 5, 6: storageDead 5; storageLive 11
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb7 stmt 7: _11 = copy _2
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hANzChk rfl rfl))
    -- bb7 stmt 8: storageLive 12
    apply runsV2_step rfl
    -- bb7 stmt 9: _12 = SizeInfo::Sized { size: 0 }
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok rfl rfl rfl))
    -- bb7 stmt 10: _0 = DstLayout { align: move _11, size_info: move _12, statically_shallow_unpadded: true }
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl hAggRv
        (writePlaceDestV2_immediate_ok hOutChk rfl rfl))
    -- bb7 stmt 11..13: storageDead 12, 11, 2
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb7 term: return_
    exact runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl)
      rfl
  · intro hNotPow
    have hPow : isPow = false := by
      cases hb : isPow with
      | false => rfl
      | true => exact False.elim (hNotPow ((countOnesFrom_64_beq_one_iff hALt).mp hb))
    refine runsToV2_runsV2 hToBB6 ?_
    dsimp only [sBB6]
    rw [hPow]
    -- bb6 term: switchInt _7 (= false) -> bb8
    apply runsV2_step rfl
    -- bb8 stmt 0, 1: storageDead 8; storageLive 10
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb8 term: coreCall panicAbort -> .aborted cm
    exact runsV2_done
      (evalStepV2_coreCall_panicAbort_rodata_entry_ok (callers := [])
        hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      rfl

private theorem body1_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    match q.args with
    | [.adtVal 0 (.tuple [])] =>
      WellFormedV2 (entryProgForBody Captured.program 1) q ∧
      Spec.returnsExactly Captured.program 1 q
        (TerminalOut.returned ⟨Spec.zstDstLayoutVal Spec.minAlignScalar, q.callerMem⟩)
    | [.adtVal 1 (.tuple [.scalar align])] =>
      WellFormedV2 (entryProgForBody Captured.program 1) q ∧
      (Spec.isPowerOfTwoUsize align.bits.toNat →
        Spec.returnsExactly Captured.program 1 q
          (TerminalOut.returned ⟨Spec.zstDstLayoutVal align, q.callerMem⟩)) ∧
      (¬ Spec.isPowerOfTwoUsize align.bits.toNat →
        Spec.abortsExactly Captured.program 1 q)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let p1 : Program := entryProgForBody Captured.program 1
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  cases body1_args_inv hValid with
  | inl hArgs =>
    rw [hArgs]
    change WellFormedV2 p1 q ∧
      Spec.returnsExactly Captured.program 1 q
        (TerminalOut.returned ⟨Spec.zstDstLayoutVal Spec.minAlignScalar, q.callerMem⟩)
    have hInit :
        initStateV2 p1 q =
          .ok (stateV2
            (frameV2 1 0 0
              [.immediate none, .immediate (some (.adtVal 0 (.tuple []))),
               .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead,
               .dead, .dead, .dead])
            q.callerMem m0) := by
      have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
      rw [hArgs] at hI
      exact hI
    have hToBB4 :
        RunsToV2 p1
          (stateV2
            (frameV2 1 0 0
              [.immediate none, .immediate (some (.adtVal 0 (.tuple []))),
               .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead,
               .dead, .dead, .dead])
            q.callerMem m0)
          (stateV2
            (frameV2 1 4 0
              [.immediate none, .immediate (some (.adtVal 0 (.tuple []))),
               .immediate (some (.scalar Spec.minAlignScalar)),
               .immediate none, .dead, .dead, .dead, .dead, .dead, .dead,
               .dead, .dead, .dead])
            q.callerMem m0) := by
      -- bb0 stmt 0, 1: storageLive 2; nop
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      -- bb0 stmt 2: _3 = discriminant _1 (= 0isize)
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      -- bb0 term: switchInt _3 (= 0) -> bb2
      apply RunsToV2.step rfl
      -- bb2 stmt 0: _2 = NonZeroUsize(1)
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      -- bb2 term: goto bb4
      apply RunsToV2.step rfl
      exact RunsToV2.refl _
    have h1Pow : Spec.isPowerOfTwoUsize (BitVec.ofNat 128 1).toNat :=
      ⟨0, by decide, rfl⟩
    have hFromBB4 :=
      (body1_from_bb4 q.callerMem hCM (.adtVal 0 (.tuple [])) (BitVec.ofNat 128 1)
        rfl (by decide) rfl rfl).1 h1Pow
    exact returnsExactly_of_runsV2 hInit (runsToV2_runsV2 hToBB4 hFromBB4)
  | inr hSome =>
    let ⟨ab, hArgs, hATr, hALt, _, hAInt, hANzChk⟩ := hSome
    let alignSv : ScalarVal := ⟨.isize, false, ab⟩
    let argVal : Val := .adtVal 1 (.tuple [.scalar alignSv])
    rw [hArgs]
    change WellFormedV2 p1 q ∧
      (Spec.isPowerOfTwoUsize ab.toNat →
        Spec.returnsExactly Captured.program 1 q
          (TerminalOut.returned ⟨Spec.zstDstLayoutVal alignSv, q.callerMem⟩)) ∧
      (¬ Spec.isPowerOfTwoUsize ab.toNat →
        Spec.abortsExactly Captured.program 1 q)
    have hInit :
        initStateV2 p1 q =
          .ok (stateV2
            (frameV2 1 0 0
              [.immediate none, .immediate (some argVal),
               .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead,
               .dead, .dead, .dead])
            q.callerMem m0) := by
      have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
      rw [hArgs] at hI
      exact hI
    have hToBB4 :
        RunsToV2 p1
          (stateV2
            (frameV2 1 0 0
              [.immediate none, .immediate (some argVal),
               .dead, .immediate none, .dead, .dead, .dead, .dead, .dead, .dead,
               .dead, .dead, .dead])
            q.callerMem m0)
          (stateV2
            (frameV2 1 4 0
              [.immediate none, .immediate (some argVal),
               .immediate (some (.scalar alignSv)),
               .immediate none, .dead, .dead, .dead, .dead, .dead, .dead,
               .dead, .dead, .dead])
            q.callerMem m0) := by
      -- bb0 stmt 0, 1: storageLive 2; nop
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      -- bb0 stmt 2: _3 = discriminant _1 (= 1isize)
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      -- bb0 term: switchInt _3 (= 1) -> bb3
      apply RunsToV2.step rfl
      -- bb3 stmt 0: storageLive 4
      apply RunsToV2.step rfl
      -- bb3 stmt 1: _4 = copy _1.downcast(1).0
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hANzChk rfl rfl))
      -- bb3 stmt 2: _2 = copy _4
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hANzChk rfl rfl))
      -- bb3 stmt 3: storageDead 4
      apply RunsToV2.step rfl
      -- bb3 term: goto bb4
      apply RunsToV2.step rfl
      exact RunsToV2.refl _
    have hFromBB4 := body1_from_bb4 q.callerMem hCM argVal ab hATr hALt hAInt hANzChk
    cases hPow : Nat.beq (countOnesFrom ab.toNat 64) 1 with
    | true =>
      have hPowProp : Spec.isPowerOfTwoUsize ab.toNat :=
        (countOnesFrom_64_beq_one_iff hALt).mp hPow
      have hRes :=
        returnsExactly_of_runsV2 hInit (runsToV2_runsV2 hToBB4 (hFromBB4.1 hPowProp))
      exact ⟨hRes.1, fun _ => hRes.2, fun hNeg => False.elim (hNeg hPowProp)⟩
    | false =>
      have hNotPow : ¬ Spec.isPowerOfTwoUsize ab.toNat := fun hP => by
        have hT := (countOnesFrom_64_beq_one_iff hALt).mpr hP
        rw [hPow] at hT
        cases hT
      have hRes :=
        returnsExactly_of_runsV2 hInit (runsToV2_runsV2 hToBB4 (hFromBB4.2 hNotPow))
      exact ⟨hRes.1, fun hP => False.elim (hNotPow hP), fun _ => hRes.2⟩

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1
      (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.dstLayoutNewZstPost Captured.program := by
  refine ⟨⟨rfl, by decide, fun q hValid _ => ?_⟩, ?_⟩
  · have hCor := body1_correct q hValid
    cases body1_args_inv hValid with
    | inl hArgs => rw [hArgs] at hCor; exact hCor.1
    | inr hSome => let ⟨_, hArgs, _, _, _, _, _⟩ := hSome; rw [hArgs] at hCor; exact hCor.1
  · refine ⟨by decide, rfl, rfl, fun q hValid => ?_⟩
    have hCor := body1_correct q hValid
    cases body1_args_inv hValid with
    | inl hArgs => rw [hArgs] at hCor ⊢; exact hCor.2
    | inr hSome => let ⟨_, hArgs, _, _, _, _, _⟩ := hSome; rw [hArgs] at hCor ⊢; exact hCor.2

/-! ## Top-Level Claim -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · exact
      forall_getElem?_cons body0_verified.1 (
      forall_getElem?_cons body1_verified.1 (
      forall_getElem?_nil))
  · exact ⟨rfl, rfl, body0_verified.2, body1_verified.2⟩

end Proof
