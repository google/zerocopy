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
import Init.Data.Nat.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Omega
import Expected
import Anneal.InitLemmas
import Anneal.NatBitwise
import Anneal.MirWp.V2StepShield
import Anneal.MirWp.Scalars
import Anneal.MirWp.Reflection

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Part 1: Power-of-Two Alignment Arithmetic

The bitwise facts are proved from `Anneal.NatBitwise` rather than from core's
`Nat.and_two_pow_sub_one_eq_mod` and `Nat.testBit_two_pow_sub_one`, which
depend on `Classical.choice`. -/

private theorem pow2_pos (k : Nat) : 0 < Nat.pow 2 k :=
  Anneal.InitLemmas.nat_two_pow_pos k

private theorem pow2_le_pow2 {i j : Nat} (h : i ≤ j) : Nat.pow 2 i ≤ Nat.pow 2 j :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

/-- A power of two below `usize::MAX + 1 = 2 ^ 64` has an exponent below `64`. -/
private theorem exp_lt_of_pow2_lt {k : Nat} (h : Nat.pow 2 k < Spec.usizeModulus) :
    k < 64 := by
  cases Nat.lt_or_ge k 64 with
  | inl hLt => exact hLt
  | inr hGe =>
    have hLe : Spec.usizeModulus ≤ Nat.pow 2 k := pow2_le_pow2 hGe
    exact False.elim (Nat.not_lt_of_ge hLe h)

/-- `2 ^ 64 = 2 ^ k * 2 ^ (64 - k)` for `k ≤ 64`. -/
private theorem usizeModulus_split {k : Nat} (hk : k ≤ 64) :
    Spec.usizeModulus = Nat.pow 2 k * Nat.pow 2 (64 - k) := by
  have hPow := Anneal.InitLemmas.nat_pow_add 2 k (64 - k)
  rw [Nat.add_sub_of_le hk] at hPow
  exact hPow

/-- Reducing modulo `a * c` and then modulo `a` is reducing modulo `a`. -/
private theorem mod_mod_of_split {x a c m : Nat} (hm : m = a * c) :
    x % m % a = x % a := by
  rw [hm]
  exact Anneal.InitLemmas.nat_mod_mod_mul_left x a c

/-- `(m - len) % a` pads `len` up to a multiple of `a` when `a` divides `m`. -/
private theorem add_sub_mod_eq_zero {a c len : Nat} (hLen : len ≤ a * c) :
    (len + (a * c - len) % a) % a = 0 := by
  have h1 : (len + (a * c - len) % a) % a = (len + (a * c - len)) % a :=
    Anneal.InitLemmas.nat_add_mod_mod len (a * c - len) a
  rw [h1, Nat.add_sub_of_le hLen]
  exact Nat.mul_mod_right a c

/-- `(a - len % a) % a` pads `len` up to a multiple of `a`. -/
private theorem add_closed_form_mod_eq_zero {a : Nat} (len : Nat) (ha : 0 < a) :
    (len + (a - len % a) % a) % a = 0 := by
  have h1 : (len + (a - len % a) % a) % a = (len + (a - len % a)) % a :=
    Anneal.InitLemmas.nat_add_mod_mod len (a - len % a) a
  have hr : len % a < a := Nat.mod_lt len ha
  have hDM : a * (len / a) + len % a = len := Nat.div_add_mod len a
  have h2 : len + (a - len % a) = a + a * (len / a) := by omega
  rw [h1, h2, Nat.add_mul_mod_self_left]
  exact Nat.mod_self a

private theorem pad_unique_of_le {a x p q : Nat} (hpq : p ≤ q) (hq : q < a)
    (hp0 : (x + p) % a = 0) (hq0 : (x + q) % a = 0) : p = q := by
  have hd : q - p < a := Nat.lt_of_le_of_lt (Nat.sub_le q p) hq
  have hSplit : x + q = (x + p) + (q - p) := by omega
  have h1 : ((x + p) % a + (q - p)) % a = ((x + p) + (q - p)) % a :=
    Anneal.InitLemmas.nat_mod_add_mod (x + p) (q - p) a
  rw [hSplit, ← h1, hp0, Nat.zero_add, Nat.mod_eq_of_lt hd] at hq0
  omega

/-- At most one `p < a` pads `x` up to a multiple of `a`. -/
private theorem pad_unique {a x p q : Nat} (hp : p < a) (hq : q < a)
    (hp0 : (x + p) % a = 0) (hq0 : (x + q) % a = 0) : p = q := by
  cases Nat.le_total p q with
  | inl hle => exact pad_unique_of_le hle hq hp0 hq0
  | inr hle => exact (pad_unique_of_le hle hp hq0 hp0).symm

/-- `!(len.wrapping_sub(1)) & (2 ^ k - 1)` on 64-bit `usize` is
`(2 ^ 64 - len) % 2 ^ k`. -/
private theorem paddingNeededFor_eq_mod {len k : Nat}
    (hLen : len < Spec.usizeModulus) (hk : k ≤ 64) :
    Spec.paddingNeededFor len (Nat.pow 2 k) =
      (Spec.usizeModulus - len) % Nat.pow 2 k := by
  have hLand :
      Spec.paddingNeededFor len (Nat.pow 2 k) =
        Spec.usizeNot (Spec.wrappingSubOne len) % Nat.pow 2 k :=
    Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ k
  rw [hLand]
  cases len with
  | zero =>
    have h0 : Spec.usizeNot (Spec.wrappingSubOne 0) = 0 := by decide
    rw [h0, Nat.zero_mod, Nat.sub_zero, usizeModulus_split hk]
    exact (Nat.mul_mod_right _ _).symm
  | succ n =>
    have h1 : Spec.usizeNot (Spec.wrappingSubOne (n + 1)) =
        Spec.usizeModulus - (n + 1) := by
      unfold Spec.usizeNot Spec.wrappingSubOne Spec.usizeModulus at *
      omega
    rw [h1]

/-- The Kani contract of `padding_needed_for` holds for every power-of-two
alignment representable in `usize`. -/
private theorem paddingContract_of_pow2 {len k : Nat}
    (hLen : len < Spec.usizeModulus) (hk : k ≤ 64) :
    Spec.PaddingContract len (Nat.pow 2 k)
      (Spec.paddingNeededFor len (Nat.pow 2 k)) := by
  have ha : 0 < Nat.pow 2 k := pow2_pos k
  have hSplit := usizeModulus_split hk
  have hLt : (Spec.usizeModulus - len) % Nat.pow 2 k < Nat.pow 2 k :=
    Nat.mod_lt _ ha
  have hZero :
      (len + (Spec.usizeModulus - len) % Nat.pow 2 k) % Nat.pow 2 k = 0 := by
    have hLe : len ≤ Nat.pow 2 k * Nat.pow 2 (64 - k) := by
      rw [← hSplit]
      exact Nat.le_of_lt hLen
    have h := add_sub_mod_eq_zero hLe
    rw [← hSplit] at h
    exact h
  rw [paddingNeededFor_eq_mod hLen hk]
  refine ⟨hLt, hZero, ?_, ?_⟩
  · rw [mod_mod_of_split hSplit]
    exact hZero
  · exact pad_unique hLt (Nat.mod_lt _ ha) hZero
      (add_closed_form_mod_eq_zero len ha)

private theorem shiftRight_eq_div_pow2 (x : Nat) :
    ∀ n : Nat, Nat.shiftRight x n = x / Nat.pow 2 n
  | 0 => by
    change x = x / 1
    exact (Nat.div_one x).symm
  | n + 1 => by
    have hStep : Nat.shiftRight x (n + 1) = Nat.shiftRight x n / 2 := rfl
    rw [hStep, shiftRight_eq_div_pow2 x n, Nat.div_div_eq_div_mul,
        Anneal.InitLemmas.nat_pow_succ]

private theorem shiftLeft_eq_mul_pow2 :
    ∀ n a : Nat, Nat.shiftLeft a n = a * Nat.pow 2 n
  | 0, a => by
    change a = a * 1
    exact (Nat.mul_one a).symm
  | n + 1, a => by
    have hStep : Nat.shiftLeft a (n + 1) = Nat.shiftLeft (2 * a) n := rfl
    rw [hStep, shiftLeft_eq_mul_pow2 n (2 * a), Anneal.InitLemmas.nat_pow_succ,
        Nat.mul_comm 2 a, Nat.mul_assoc, Nat.mul_comm 2 (Nat.pow 2 n)]

/-- Bit `i` of the 64-bit mask `!(2 ^ k - 1) = 2 ^ 64 - 2 ^ k` is set exactly
when `k ≤ i < 64`. -/
private theorem testBit_hiMask {k : Nat} (hk : k ≤ 64) (i : Nat) :
    Nat.testBit (Spec.usizeModulus - Nat.pow 2 k) i =
      (decide (k ≤ i) && decide (i < 64)) := by
  have hEq : Spec.usizeModulus - Nat.pow 2 k =
      Nat.shiftLeft (Nat.pow 2 (64 - k) - 1) k := by
    rw [shiftLeft_eq_mul_pow2, Nat.sub_one_mul, usizeModulus_split hk,
        Nat.mul_comm (Nat.pow 2 k)]
  rw [hEq, Anneal.NatBitwise.testBit_shiftLeft,
      Anneal.NatBitwise.testBit_two_pow_sub_one]
  cases Nat.lt_or_ge i k with
  | inl hLt =>
    rw [decide_eq_false (Nat.not_le_of_gt hLt), Bool.false_and, Bool.false_and]
  | inr hGe =>
    cases Nat.lt_or_ge i 64 with
    | inl h64 =>
      rw [decide_eq_true (by omega : i - k < 64 - k), decide_eq_true h64]
    | inr h64 =>
      rw [decide_eq_false (by omega : ¬ i - k < 64 - k),
          decide_eq_false (Nat.not_lt_of_ge h64)]

/-- `n & !(2 ^ k - 1)` on 64-bit `usize` is `n / 2 ^ k * 2 ^ k`. -/
private theorem roundDown_eq {n k : Nat}
    (hn : n < Spec.usizeModulus) (hk : k ≤ 64) :
    Spec.roundDown n (Nat.pow 2 k) = n / Nat.pow 2 k * Nat.pow 2 k := by
  have ha : 0 < Nat.pow 2 k := pow2_pos k
  have hMask : Spec.usizeNot (Nat.pow 2 k - 1) =
      Spec.usizeModulus - Nat.pow 2 k := by
    unfold Spec.usizeNot
    omega
  have hUnfold : Spec.roundDown n (Nat.pow 2 k) =
      Nat.land n (Spec.usizeModulus - Nat.pow 2 k) := by
    unfold Spec.roundDown
    rw [hMask]
  rw [hUnfold]
  apply Anneal.NatBitwise.eq_of_testBit_eq
  intro i
  rw [Anneal.NatBitwise.testBit_land, testBit_hiMask hk,
      ← shiftLeft_eq_mul_pow2, Anneal.NatBitwise.testBit_shiftLeft,
      ← shiftRight_eq_div_pow2, Anneal.NatBitwise.testBit_shiftRight]
  cases Nat.lt_or_ge i k with
  | inl hLt =>
    rw [decide_eq_false (Nat.not_le_of_gt hLt), Bool.false_and, Bool.false_and,
        Bool.and_false]
  | inr hGe =>
    rw [decide_eq_true hGe, Bool.true_and, Bool.true_and, Nat.sub_add_cancel hGe]
    cases Nat.lt_or_ge i 64 with
    | inl h64 => rw [decide_eq_true h64, Bool.and_true]
    | inr h64 =>
      have hnPow : n < Nat.pow 2 i := Nat.lt_of_lt_of_le hn (pow2_le_pow2 h64)
      rw [Anneal.NatBitwise.testBit_eq_false_of_lt hnPow, Bool.false_and]

/-- The Kani contract of `round_down_to_next_multiple_of_alignment` holds for
every power-of-two alignment representable in `usize`. -/
private theorem roundDownContract_of_pow2 {n k : Nat}
    (hn : n < Spec.usizeModulus) (hk : k ≤ 64) :
    Spec.RoundDownContract n (Nat.pow 2 k)
      (Spec.roundDown n (Nat.pow 2 k)) := by
  have ha : 0 < Nat.pow 2 k := pow2_pos k
  have hDM : Nat.pow 2 k * (n / Nat.pow 2 k) + n % Nat.pow 2 k = n :=
    Nat.div_add_mod n (Nat.pow 2 k)
  have hr : n % Nat.pow 2 k < Nat.pow 2 k := Nat.mod_lt n ha
  have hComm : n / Nat.pow 2 k * Nat.pow 2 k =
      Nat.pow 2 k * (n / Nat.pow 2 k) := Nat.mul_comm _ _
  rw [roundDown_eq hn hk]
  refine ⟨?_, Nat.mul_mod_left _ _, ?_, ?_, rfl⟩
  · omega
  · omega
  · omega

/-! ## Part 2: Shared Plumbing and Scalar Evaluation -/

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

private theorem usizeModulus_lt_pow128 : Spec.usizeModulus < Nat.pow 2 128 := by
  decide

private theorem toNat_ofNat_of_lt {n : Nat} (h : n < Spec.usizeModulus) :
    (BitVec.ofNat 128 n).toNat = n :=
  Nat.mod_eq_of_lt (Nat.lt_trans h usizeModulus_lt_pow128)

private theorem wrappingSubOne_lt (x : Nat) :
    Spec.wrappingSubOne x < Spec.usizeModulus :=
  Nat.mod_lt _ (by decide)

private theorem usizeNot_lt (x : Nat) : Spec.usizeNot x < Spec.usizeModulus := by
  unfold Spec.usizeNot Spec.usizeModulus
  omega

/-- `x.wrapping_sub(1)` is `x - 1` for nonzero `x`. -/
private theorem wrappingSubOne_of_pos {x : Nat} (hPos : 0 < x)
    (hLt : x < Spec.usizeModulus) : Spec.wrappingSubOne x = x - 1 := by
  unfold Spec.wrappingSubOne Spec.usizeModulus at *
  omega

/-- `Spec.usizeVal n` is a valid `usize` for every `n` below `2 ^ 64`. -/
private theorem checkValV2_usizeVal {n : Nat} (h : n < Spec.usizeModulus) :
    checkValV2 (Spec.usizeVal n) (.int .isize false) = true := by
  have hLt : (BitVec.ofNat 128 n).toNat < intWidthModulus .isize := by
    rw [toNat_ofNat_of_lt h]
    exact h
  exact checkVal_scalar_of_toNat_lt hLt

/-- Wrapping `x - 1` on `usize`, which is how both `align.get() - 1` (overflow
checks are off in the capture) and `len.wrapping_sub(1)` evaluate. -/
private theorem evalBinOp_sub_one {b : BitVec 128}
    (hb : b.toNat < Spec.usizeModulus) :
    evalBinOp .sub (.scalar ⟨.isize, false, b⟩)
        (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩) =
      .ok (Spec.usizeVal (Spec.wrappingSubOne b.toNat)) :=
  evalBinOp_sub_unsigned_eq .isize hb (by decide)

/-- Bitwise `!x` on `usize`. -/
private theorem evalUnOp_not_usize {n : Nat} (h : n < Spec.usizeModulus) :
    evalUnOp .not (Spec.usizeVal n) = .ok (Spec.usizeVal (Spec.usizeNot n)) := by
  have hToNat := toNat_ofNat_of_lt h
  have hDec : decodeScalar ⟨.isize, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
    rw [decodeScalar_unsigned_of_lt (w := .isize) (by rw [hToNat]; exact h), hToNat]
  change (match truncateScalar .isize false
      (intNot (decodeScalar ⟨.isize, false, BitVec.ofNat 128 n⟩)) with
    | Except.ok (res, _) => Except.ok (Val.scalar res)
    | Except.error k => Except.error k) = _
  rw [hDec]
  change (match truncateScalar .isize false (Int.negSucc n) with
    | Except.ok (res, _) => Except.ok (Val.scalar res)
    | Except.error k => Except.error k) = _
  rw [truncateScalar_unsigned_eq]
  apply congrArg Except.ok
  apply congrArg (fun bv => Val.scalar ⟨.isize, false, bv⟩)
  apply bitVec_eq_of_toNat_eq
  rw [truncateBits_bvOfInt_negSucc_toNat, toNat_ofNat_of_lt (usizeNot_lt n)]
  change Spec.usizeModulus - (n % Spec.usizeModulus + 1) = Spec.usizeModulus - 1 - n
  rw [Nat.mod_eq_of_lt h]
  omega

/-- Bitwise `x & y` on `usize`. -/
private theorem evalBinOp_bitAnd_usize {b₁ b₂ : BitVec 128}
    (h₁ : b₁.toNat < Spec.usizeModulus) (h₂ : b₂.toNat < Spec.usizeModulus) :
    evalBinOp .bitAnd (.scalar ⟨.isize, false, b₁⟩) (.scalar ⟨.isize, false, b₂⟩) =
      .ok (Spec.usizeVal (Nat.land b₁.toNat b₂.toNat)) := by
  have hLand : Nat.land b₁.toNat b₂.toNat < Spec.usizeModulus :=
    Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left _ _) h₁
  have hTrunc :
      truncateBits .isize (BitVec.ofNat 128 (Nat.land b₁.toNat b₂.toNat)) =
        BitVec.ofNat 128 (Nat.land b₁.toNat b₂.toNat) :=
    truncateBits_of_toNat_lt (by rw [toNat_ofNat_of_lt hLand]; exact hLand)
  rw [evalBinOp_bitAnd_eq .isize false b₁ b₂ h₁ h₂, hTrunc]
  rfl

/-- Unsigned `x < y` on `usize`. -/
private theorem evalBinOp_lt_usize {b₁ b₂ : BitVec 128}
    (h₁ : b₁.toNat < Spec.usizeModulus) (h₂ : b₂.toNat < Spec.usizeModulus) :
    evalBinOp .lt (.scalar ⟨.isize, false, b₁⟩) (.scalar ⟨.isize, false, b₂⟩) =
      .ok (.bool (decide (b₁.toNat < b₂.toNat))) := by
  change Except.ok (Val.bool (decide
    (decodeScalar ⟨.isize, false, b₁⟩ < decodeScalar ⟨.isize, false, b₂⟩))) = _
  rw [decodeScalar_unsigned_of_lt (w := .isize) h₁,
      decodeScalar_unsigned_of_lt (w := .isize) h₂]
  cases Nat.lt_or_ge b₁.toNat b₂.toNat with
  | inl hLt =>
    rw [decide_eq_true hLt,
        decide_eq_true ((Anneal.InitLemmas.int_ofNat_lt_iff _ _).mpr hLt)]
  | inr hGe =>
    rw [decide_eq_false (Nat.not_lt_of_ge hGe),
        decide_eq_false (fun hLt => Nat.not_lt_of_ge hGe
          ((Anneal.InitLemmas.int_ofNat_lt_iff _ _).mp hLt))]

/-- Unsigned `x > y` on `usize`. -/
private theorem evalBinOp_gt_usize {b₁ b₂ : BitVec 128}
    (h₁ : b₁.toNat < Spec.usizeModulus) (h₂ : b₂.toNat < Spec.usizeModulus) :
    evalBinOp .gt (.scalar ⟨.isize, false, b₁⟩) (.scalar ⟨.isize, false, b₂⟩) =
      .ok (.bool (decide (b₁.toNat > b₂.toNat))) := by
  change Except.ok (Val.bool (decide
    (decodeScalar ⟨.isize, false, b₁⟩ > decodeScalar ⟨.isize, false, b₂⟩))) = _
  rw [decodeScalar_unsigned_of_lt (w := .isize) h₁,
      decodeScalar_unsigned_of_lt (w := .isize) h₂]
  cases Nat.lt_or_ge b₂.toNat b₁.toNat with
  | inl hLt =>
    rw [decide_eq_true (show b₁.toNat > b₂.toNat from hLt),
        decide_eq_true (show Int.ofNat b₁.toNat > Int.ofNat b₂.toNat from
          (Anneal.InitLemmas.int_ofNat_lt_iff _ _).mpr hLt)]
  | inr hGe =>
    rw [decide_eq_false (show ¬ b₁.toNat > b₂.toNat from Nat.not_lt_of_ge hGe),
        decide_eq_false (show ¬ Int.ofNat b₁.toNat > Int.ofNat b₂.toNat from
          fun hLt => Nat.not_lt_of_ge hGe
            ((Anneal.InitLemmas.int_ofNat_lt_iff _ _).mp hLt))]

/-- `NonZeroUsize::get` returns its argument. -/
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

/-- Bitwise `x & y` on `usize` when both operands are computed values. -/
private theorem evalBinOp_bitAnd_usizeVal {x y : Nat}
    (hx : x < Spec.usizeModulus) (hy : y < Spec.usizeModulus) :
    evalBinOp .bitAnd (Spec.usizeVal x) (Spec.usizeVal y) =
      .ok (Spec.usizeVal (Nat.land x y)) := by
  have h := evalBinOp_bitAnd_usize (b₁ := BitVec.ofNat 128 x) (b₂ := BitVec.ofNat 128 y)
    (by rw [toNat_ofNat_of_lt hx]; exact hx) (by rw [toNat_ofNat_of_lt hy]; exact hy)
  rw [toNat_ofNat_of_lt hx, toNat_ofNat_of_lt hy] at h
  exact h

/-- Bitwise `x & y` on `usize` when `x` is an entry argument and `y` is a
computed value. -/
private theorem evalBinOp_bitAnd_arg_usizeVal {b : BitVec 128} {y : Nat}
    (hb : b.toNat < Spec.usizeModulus) (hy : y < Spec.usizeModulus) :
    evalBinOp .bitAnd (.scalar ⟨.isize, false, b⟩) (Spec.usizeVal y) =
      .ok (Spec.usizeVal (Nat.land b.toNat y)) := by
  have h := evalBinOp_bitAnd_usize (b₁ := b) (b₂ := BitVec.ofNat 128 y)
    hb (by rw [toNat_ofNat_of_lt hy]; exact hy)
  rw [toNat_ofNat_of_lt hy] at h
  exact h

/-! ## Part 3: Entry Argument Inversion -/

/-- A valid `usize` argument is a scalar below `2 ^ 64`. -/
private theorem checkValV2_usize_inv {v : Val}
    (h : checkValV2 v (.int .isize false) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨.isize, false, bits⟩ ∧
      bits.toNat < Spec.usizeModulus ∧
      checkValV2 (.scalar ⟨.isize, false, bits⟩) (.int .isize false) = true := by
  cases v with
  | scalar sv =>
    have hInt : checkVal (.scalar sv) (.int .isize false) = true := h
    let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp hInt
    injection hEq with hSv
    subst hSv
    have hLt : bits.toNat < Spec.usizeModulus := by
      rw [← hTrunc, toNat_truncateBits]
      exact Nat.mod_lt _ (intWidth_modulus_pos .isize)
    exact ⟨bits, rfl, hLt, hInt⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

/-- A valid `NonZeroUsize` argument is a nonzero scalar below `2 ^ 64`. -/
private theorem checkValV2_nonZeroUsize_inv {v : Val}
    (h : checkValV2 v (.nonZero .isize false) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨.isize, false, bits⟩ ∧
      bits.toNat < Spec.usizeModulus ∧
      0 < bits.toNat ∧
      checkValV2 (.scalar ⟨.isize, false, bits⟩) (.int .isize false) = true ∧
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
    have hPos : 0 < bits.toNat := by
      cases hb : bits.toNat with
      | zero =>
        have hNz : (!Nat.beq bits.toNat 0) = true := hNotZero
        rw [hb] at hNz
        cases hNz
      | succ _ => exact Nat.zero_lt_succ _
    have hLt : bits.toNat < Spec.usizeModulus := by
      rw [← hTrunc, toNat_truncateBits]
      exact Nat.mod_lt _ (intWidth_modulus_pos .isize)
    exact ⟨bits, rfl, hLt, hPos, hInt, h⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

/-- Valid `(usize, NonZeroUsize)` entry arguments. -/
private theorem usize_nonZero_args_inv {args : List Val}
    (h : checkArgsMatchV2 args [.int .isize false, .nonZero .isize false] = true) :
    ∃ xb ab : BitVec 128,
      args = [.scalar ⟨.isize, false, xb⟩, .scalar ⟨.isize, false, ab⟩] ∧
      xb.toNat < Spec.usizeModulus ∧
      checkValV2 (.scalar ⟨.isize, false, xb⟩) (.int .isize false) = true ∧
      ab.toNat < Spec.usizeModulus ∧
      0 < ab.toNat ∧
      checkValV2 (.scalar ⟨.isize, false, ab⟩) (.int .isize false) = true ∧
      checkValV2 (.scalar ⟨.isize, false, ab⟩) (.nonZero .isize false) = true := by
  let ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv h
  let ⟨xb, hV0, hXLt, hXInt⟩ := checkValV2_usize_inv h0
  let ⟨ab, hV1, hALt, hAPos, hAInt, hANz⟩ := checkValV2_nonZeroUsize_inv h1
  subst hV0 hV1
  exact ⟨xb, ab, hArgs, hXLt, hXInt, hALt, hAPos, hAInt, hANz⟩

/-- Valid `(NonZeroUsize, NonZeroUsize)` entry arguments. -/
private theorem nonZero_nonZero_args_inv {args : List Val}
    (h : checkArgsMatchV2 args [.nonZero .isize false, .nonZero .isize false] = true) :
    ∃ ab bb : BitVec 128,
      args = [.scalar ⟨.isize, false, ab⟩, .scalar ⟨.isize, false, bb⟩] ∧
      ab.toNat < Spec.usizeModulus ∧
      checkValV2 (.scalar ⟨.isize, false, ab⟩) (.int .isize false) = true ∧
      checkValV2 (.scalar ⟨.isize, false, ab⟩) (.nonZero .isize false) = true ∧
      bb.toNat < Spec.usizeModulus ∧
      checkValV2 (.scalar ⟨.isize, false, bb⟩) (.int .isize false) = true ∧
      checkValV2 (.scalar ⟨.isize, false, bb⟩) (.nonZero .isize false) = true := by
  let ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv h
  let ⟨ab, hV0, hALt, _, hAInt, hANz⟩ := checkValV2_nonZeroUsize_inv h0
  let ⟨bb, hV1, hBLt, _, hBInt, hBNz⟩ := checkValV2_nonZeroUsize_inv h1
  subst hV0 hV1
  exact ⟨ab, bb, hArgs, hALt, hAInt, hANz, hBLt, hBInt, hBNz⟩


/-! ## Part 4: `util::padding_needed_for` (`body_0`) -/

private theorem body0_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    match q.args with
    | [.scalar len, .scalar align] =>
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      Spec.returnsExactly Captured.program 0 q (.returned
        ⟨Spec.usizeVal (Spec.paddingNeededFor len.bits.toNat align.bits.toNat),
         q.callerMem⟩) ∧
      (Spec.IsPowerOfTwo align.bits.toNat →
        Spec.PaddingContract len.bits.toNat align.bits.toNat
          (Spec.paddingNeededFor len.bits.toNat align.bits.toNat))
    | _ => False := by
  let ⟨lb, ab, hArgs, hLLt, hLInt, hALt, hAPos, hAInt, hANz⟩ :=
    usize_nonZero_args_inv hValid.2.1
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let lenSv : ScalarVal := ⟨.isize, false, lb⟩
  let alignSv : ScalarVal := ⟨.isize, false, ab⟩
  rw [hArgs]
  change WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    Spec.returnsExactly Captured.program 0 q (.returned
      ⟨Spec.usizeVal (Spec.paddingNeededFor lb.toNat ab.toNat), q.callerMem⟩) ∧
    (Spec.IsPowerOfTwo ab.toNat →
      Spec.PaddingContract lb.toNat ab.toNat
        (Spec.paddingNeededFor lb.toNat ab.toNat))
  let p0 : Program := entryProgForBody Captured.program 0
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  let s0 : State :=
    stateV2
      (frameV2 0 0 0
        [.immediate none, .immediate (some (.scalar lenSv)),
         .immediate (some (.scalar alignSv)),
         .dead, .dead, .dead, .dead, .dead, .dead, .dead])
      q.callerMem m0
  have hInit : initStateV2 p0 q = .ok s0 := by
    have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
    rw [hArgs] at hI
    exact hI
  -- `mask = align.get() - 1`
  have hMaskLt : ab.toNat - 1 < Spec.usizeModulus :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hALt
  have hMask :
      evalBinOp .sub (.scalar alignSv)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩) =
        .ok (Spec.usizeVal (ab.toNat - 1)) := by
    rw [evalBinOp_sub_one hALt, wrappingSubOne_of_pos hAPos hALt]
  -- `len.wrapping_sub(1)`
  have hWrap :
      evalBinOp .sub (.scalar lenSv)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩) =
        .ok (Spec.usizeVal (Spec.wrappingSubOne lb.toNat)) :=
    evalBinOp_sub_one hLLt
  -- `!(len.wrapping_sub(1))`
  have hNot :
      evalUnOp .not (Spec.usizeVal (Spec.wrappingSubOne lb.toNat)) =
        .ok (Spec.usizeVal (Spec.usizeNot (Spec.wrappingSubOne lb.toNat))) :=
    evalUnOp_not_usize (wrappingSubOne_lt _)
  -- `!(len.wrapping_sub(1)) & mask`
  have hAnd :
      evalBinOp .bitAnd
          (Spec.usizeVal (Spec.usizeNot (Spec.wrappingSubOne lb.toNat)))
          (Spec.usizeVal (ab.toNat - 1)) =
        .ok (Spec.usizeVal (Spec.paddingNeededFor lb.toNat ab.toNat)) :=
    evalBinOp_bitAnd_usizeVal (usizeNot_lt _) hMaskLt
  have hPadLt : Spec.paddingNeededFor lb.toNat ab.toNat < Spec.usizeModulus :=
    Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right _ _) hMaskLt
  have hRuns : RunsV2 p0
      (fun o => o = TerminalOut.returned
        ⟨Spec.usizeVal (Spec.paddingNeededFor lb.toNat ab.toNat), q.callerMem⟩)
      s0 := by
    -- bb0: storageLive 3, 4, 5
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb0 stmt 3: _5 = copy _2
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hANz rfl rfl))
    -- bb0 term: coreCall nonZeroGet [move _5] -> _4, goto bb1
    apply runsV2_step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_nonZeroGet_usize m0 alignSv hANz)
        (writePlaceV2_immediate_ok hAInt rfl rfl))
    -- bb1 stmt 0: storageDead 5
    apply runsV2_step rfl
    -- bb1 stmt 1: _3 = move _4 - 1
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalBinOp .sub (.scalar alignSv)
              (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩) with
            | Except.error k => Except.error k
            | Except.ok v => Except.ok (v, _, m0)) = _
          rw [hMask])
        (writePlaceDestV2_immediate_ok (checkValV2_usizeVal hMaskLt) rfl rfl))
    -- bb1: storageDead 4; storageLive 6, 7, 8
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb1 stmt 6: _8 = copy _1
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hLInt rfl rfl))
    -- bb1 term: sysrootCall wrappingSub [move _8, 1] -> _7, goto bb2
    apply runsV2_step
      (evalStepV2_sysrootNum_ok (op := ⟨.wrappingSub, .isize, false⟩)
        rfl rfl rfl rfl rfl rfl hWrap
        (writePlaceV2_immediate_ok
          (checkValV2_usizeVal (wrappingSubOne_lt _)) rfl rfl))
    -- bb2 stmt 0: storageDead 8
    apply runsV2_step rfl
    -- bb2 stmt 1: _6 = !move _7
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalUnOp .not
              (Spec.usizeVal (Spec.wrappingSubOne lb.toNat)) with
            | Except.error k => Except.error k
            | Except.ok v => Except.ok (v, _, m0)) = _
          rw [hNot])
        (writePlaceDestV2_immediate_ok (checkValV2_usizeVal (usizeNot_lt _)) rfl rfl))
    -- bb2: storageDead 7; storageLive 9
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb2 stmt 4: _9 = copy _3
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (checkValV2_usizeVal hMaskLt) rfl rfl))
    -- bb2 stmt 5: _0 = move _6 & move _9
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalBinOp .bitAnd
              (Spec.usizeVal (Spec.usizeNot (Spec.wrappingSubOne lb.toNat)))
              (Spec.usizeVal (ab.toNat - 1)) with
            | Except.error k => Except.error k
            | Except.ok v => Except.ok (v, _, m0)) = _
          rw [hAnd])
        (writePlaceDestV2_immediate_ok (checkValV2_usizeVal hPadLt) rfl rfl))
    -- bb2: storageDead 9, 6, 3
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb2 term: return_
    exact runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl)
      rfl
  have hRes := returnsExactly_of_runsV2 hInit hRuns
  refine ⟨hRes.1, hRes.2, fun hPow => ?_⟩
  let ⟨k, hk⟩ := hPow
  have hk64 : k < 64 := exp_lt_of_pow2_lt (by rw [← hk]; exact hALt)
  rw [hk]
  exact paddingContract_of_pow2 hLLt (Nat.le_of_lt hk64)

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0
      (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.paddingNeededForPost Captured.program := by
  refine ⟨⟨rfl, by decide, fun q hValid _ => ?_⟩, ?_⟩
  · have hCor := body0_correct q hValid
    let ⟨_, _, hArgs, _⟩ := usize_nonZero_args_inv hValid.2.1
    rw [hArgs] at hCor
    exact hCor.1
  · refine ⟨by decide, rfl, rfl, fun q hValid => ?_⟩
    have hCor := body0_correct q hValid
    let ⟨_, _, hArgs, _⟩ := usize_nonZero_args_inv hValid.2.1
    rw [hArgs] at hCor ⊢
    exact hCor.2

/-! ## Part 5: `util::round_down_to_next_multiple_of_alignment` (`body_1`) -/

private theorem body1_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    match q.args with
    | [.scalar n, .scalar align] =>
      WellFormedV2 (entryProgForBody Captured.program 1) q ∧
      Spec.returnsExactly Captured.program 1 q (.returned
        ⟨Spec.usizeVal (Spec.roundDown n.bits.toNat align.bits.toNat),
         q.callerMem⟩) ∧
      (Spec.IsPowerOfTwo align.bits.toNat →
        Spec.RoundDownContract n.bits.toNat align.bits.toNat
          (Spec.roundDown n.bits.toNat align.bits.toNat))
    | _ => False := by
  let ⟨nb, ab, hArgs, hNLt, hNInt, hALt, hAPos, hAInt, hANz⟩ :=
    usize_nonZero_args_inv hValid.2.1
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let nSv : ScalarVal := ⟨.isize, false, nb⟩
  let alignSv : ScalarVal := ⟨.isize, false, ab⟩
  rw [hArgs]
  change WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    Spec.returnsExactly Captured.program 1 q (.returned
      ⟨Spec.usizeVal (Spec.roundDown nb.toNat ab.toNat), q.callerMem⟩) ∧
    (Spec.IsPowerOfTwo ab.toNat →
      Spec.RoundDownContract nb.toNat ab.toNat
        (Spec.roundDown nb.toNat ab.toNat))
  let p1 : Program := entryProgForBody Captured.program 1
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  let s0 : State :=
    stateV2
      (frameV2 1 0 0
        [.immediate none, .immediate (some (.scalar nSv)),
         .immediate (some (.scalar alignSv)),
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
         .dead, .dead, .dead])
      q.callerMem m0
  have hInit : initStateV2 p1 q = .ok s0 := by
    have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
    rw [hArgs] at hI
    exact hI
  -- `align - 1`
  have hSubLt : ab.toNat - 1 < Spec.usizeModulus :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hALt
  have hSub :
      evalBinOp .sub (.scalar alignSv)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩) =
        .ok (Spec.usizeVal (ab.toNat - 1)) := by
    rw [evalBinOp_sub_one hALt, wrappingSubOne_of_pos hAPos hALt]
  -- `mask = !(align - 1)`
  have hNot :
      evalUnOp .not (Spec.usizeVal (ab.toNat - 1)) =
        .ok (Spec.usizeVal (Spec.usizeNot (ab.toNat - 1))) :=
    evalUnOp_not_usize hSubLt
  -- `n & mask`
  have hAnd :
      evalBinOp .bitAnd (.scalar nSv)
          (Spec.usizeVal (Spec.usizeNot (ab.toNat - 1))) =
        .ok (Spec.usizeVal (Spec.roundDown nb.toNat ab.toNat)) :=
    evalBinOp_bitAnd_arg_usizeVal hNLt (usizeNot_lt _)
  have hDownLt : Spec.roundDown nb.toNat ab.toNat < Spec.usizeModulus :=
    Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left _ _) hNLt
  have hRuns : RunsV2 p1
      (fun o => o = TerminalOut.returned
        ⟨Spec.usizeVal (Spec.roundDown nb.toNat ab.toNat), q.callerMem⟩)
      s0 := by
    -- bb0: storageLive 3, 4
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb0 stmt 2: _4 = copy _2
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hANz rfl rfl))
    -- bb0 term: coreCall nonZeroGet [move _4] -> _3, goto bb1
    apply runsV2_step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_nonZeroGet_usize m0 alignSv hANz)
        (writePlaceV2_immediate_ok hAInt rfl rfl))
    -- bb1: storageDead 4; storageLive 5, 6
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb1 stmt 3: _6 = const false (`cfg!(debug_assertions)`)
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok rfl rfl rfl))
    -- bb1 term: switchInt _6 (= false) -> bb6, skipping the `debug_assert!`
    apply runsV2_step rfl
    -- bb6 stmt 0: _5 = ()
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok rfl rfl rfl))
    -- bb6 term: goto bb7
    apply runsV2_step rfl
    -- bb7: storageDead 6, 5; storageLive 11, 12, 13
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb7 stmt 5: _13 = copy _3
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hAInt rfl rfl))
    -- bb7 stmt 6: _12 = move _13 - 1
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalBinOp .sub (.scalar alignSv)
              (.scalar ⟨.isize, false, BitVec.ofNat 128 1⟩) with
            | Except.error k => Except.error k
            | Except.ok v => Except.ok (v, _, m0)) = _
          rw [hSub])
        (writePlaceDestV2_immediate_ok (checkValV2_usizeVal hSubLt) rfl rfl))
    -- bb7 stmt 7: storageDead 13
    apply runsV2_step rfl
    -- bb7 stmt 8: _11 = !move _12
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalUnOp .not (Spec.usizeVal (ab.toNat - 1)) with
            | Except.error k => Except.error k
            | Except.ok v => Except.ok (v, _, m0)) = _
          rw [hNot])
        (writePlaceDestV2_immediate_ok (checkValV2_usizeVal (usizeNot_lt _)) rfl rfl))
    -- bb7: storageDead 12; storageLive 14
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb7 stmt 11: _14 = copy _1
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hNInt rfl rfl))
    -- bb7 stmt 12: storageLive 15
    apply runsV2_step rfl
    -- bb7 stmt 13: _15 = copy _11
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (checkValV2_usizeVal (usizeNot_lt _)) rfl rfl))
    -- bb7 stmt 14: _0 = move _14 & move _15
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalBinOp .bitAnd (.scalar nSv)
              (Spec.usizeVal (Spec.usizeNot (ab.toNat - 1))) with
            | Except.error k => Except.error k
            | Except.ok v => Except.ok (v, _, m0)) = _
          rw [hAnd])
        (writePlaceDestV2_immediate_ok (checkValV2_usizeVal hDownLt) rfl rfl))
    -- bb7: storageDead 15, 14, 11, 3
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb7 term: return_
    exact runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl)
      rfl
  have hRes := returnsExactly_of_runsV2 hInit hRuns
  refine ⟨hRes.1, hRes.2, fun hPow => ?_⟩
  let ⟨k, hk⟩ := hPow
  have hk64 : k < 64 := exp_lt_of_pow2_lt (by rw [← hk]; exact hALt)
  rw [hk]
  exact roundDownContract_of_pow2 hNLt (Nat.le_of_lt hk64)

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1
      (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.roundDownPost Captured.program := by
  refine ⟨⟨rfl, by decide, fun q hValid _ => ?_⟩, ?_⟩
  · have hCor := body1_correct q hValid
    let ⟨_, _, hArgs, _⟩ := usize_nonZero_args_inv hValid.2.1
    rw [hArgs] at hCor
    exact hCor.1
  · refine ⟨by decide, rfl, rfl, fun q hValid => ?_⟩
    have hCor := body1_correct q hValid
    let ⟨_, _, hArgs, _⟩ := usize_nonZero_args_inv hValid.2.1
    rw [hArgs] at hCor ⊢
    exact hCor.2

/-! ## Part 6: `util::max` (`body_2`) -/

private theorem body2_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    match q.args with
    | [.scalar a, .scalar b] =>
      WellFormedV2 (entryProgForBody Captured.program 2) q ∧
      Spec.returnsExactly Captured.program 2 q (.returned
        ⟨.scalar (if a.bits.toNat < b.bits.toNat then b else a), q.callerMem⟩)
    | _ => False := by
  let ⟨ab, bb, hArgs, hALt, hAInt, hANz, hBLt, hBInt, hBNz⟩ :=
    nonZero_nonZero_args_inv hValid.2.1
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let aSv : ScalarVal := ⟨.isize, false, ab⟩
  let bSv : ScalarVal := ⟨.isize, false, bb⟩
  rw [hArgs]
  change WellFormedV2 (entryProgForBody Captured.program 2) q ∧
    Spec.returnsExactly Captured.program 2 q (.returned
      ⟨.scalar (if ab.toNat < bb.toNat then bSv else aSv), q.callerMem⟩)
  let p : Program := entryProgForBody Captured.program 2
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  let s0 : State :=
    stateV2
      (frameV2 2 0 0
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)), .dead, .dead, .dead, .dead, .dead])
      q.callerMem m0
  have hInit : initStateV2 p q = .ok s0 := by
    have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
    rw [hArgs] at hI
    exact hI
  -- The run for either outcome `c` of the comparison `a.get() < b.get()`.
  have hGen : ∀ (c : Bool) (res : ScalarVal),
      evalBinOp .lt (.scalar aSv) (.scalar bSv) = .ok (.bool c) →
      res = (match c with | true => bSv | false => aSv) →
      RunsV2 p (fun o => o = TerminalOut.returned ⟨.scalar res, q.callerMem⟩) s0 := by
    intro c res hCmp hRes
    -- bb0: storageLive 3, 4, 5
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb0 stmt 3: _5 = copy _1
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hANz rfl rfl))
    -- bb0 term: coreCall nonZeroGet [move _5] -> _4, goto bb1
    apply runsV2_step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_nonZeroGet_usize m0 aSv hANz)
        (writePlaceV2_immediate_ok hAInt rfl rfl))
    -- bb1: storageDead 5; storageLive 6, 7
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb1 stmt 3: _7 = copy _2
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hBNz rfl rfl))
    -- bb1 term: coreCall nonZeroGet [move _7] -> _6, goto bb2
    apply runsV2_step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_nonZeroGet_usize m0 bSv hBNz)
        (writePlaceV2_immediate_ok hBInt rfl rfl))
    -- bb2 stmt 0: storageDead 7
    apply runsV2_step rfl
    -- bb2 stmt 1: _3 = move _4 < move _6
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalBinOp .lt (.scalar aSv) (.scalar bSv) with
            | Except.error k => Except.error k
            | Except.ok v => Except.ok (v, _, m0)) = _
          rw [hCmp])
        (writePlaceDestV2_immediate_ok rfl rfl rfl))
    cases c with
    | true =>
      subst hRes
      -- bb2 term: switchInt _3 (= true) -> bb3
      apply runsV2_step rfl
      -- bb3: storageDead 6, 4
      apply runsV2_step rfl
      apply runsV2_step rfl
      -- bb3 stmt 2: _0 = copy _2
      apply runsV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hBNz rfl rfl))
      -- bb3 term: goto bb5
      apply runsV2_step rfl
      -- bb5 stmt 0: storageDead 3
      apply runsV2_step rfl
      -- bb5 term: return_
      exact runsV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl)
        rfl
    | false =>
      subst hRes
      -- bb2 term: switchInt _3 (= false) -> bb4
      apply runsV2_step rfl
      -- bb4: storageDead 6, 4
      apply runsV2_step rfl
      apply runsV2_step rfl
      -- bb4 stmt 2: _0 = copy _1
      apply runsV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hANz rfl rfl))
      -- bb4 term: goto bb5
      apply runsV2_step rfl
      -- bb5 stmt 0: storageDead 3
      apply runsV2_step rfl
      -- bb5 term: return_
      exact runsV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl)
        rfl
  have hCmp := evalBinOp_lt_usize hALt hBLt
  cases Nat.lt_or_ge ab.toNat bb.toNat with
  | inl hLt =>
    rw [decide_eq_true hLt] at hCmp
    rw [Anneal.InitLemmas.ite_true_of hLt]
    exact returnsExactly_of_runsV2 hInit (hGen true bSv hCmp rfl)
  | inr hGe =>
    rw [decide_eq_false (Nat.not_lt_of_ge hGe)] at hCmp
    rw [Anneal.InitLemmas.ite_false_of (Nat.not_lt_of_ge hGe)]
    exact returnsExactly_of_runsV2 hInit (hGen false aSv hCmp rfl)

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2
      (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.maxPost Captured.program := by
  refine ⟨⟨rfl, by decide, fun q hValid _ => ?_⟩, ?_⟩
  · have hCor := body2_correct q hValid
    let ⟨_, _, hArgs, _⟩ := nonZero_nonZero_args_inv hValid.2.1
    rw [hArgs] at hCor
    exact hCor.1
  · refine ⟨by decide, rfl, rfl, fun q hValid => ?_⟩
    have hCor := body2_correct q hValid
    let ⟨_, _, hArgs, _⟩ := nonZero_nonZero_args_inv hValid.2.1
    rw [hArgs] at hCor ⊢
    exact hCor.2

/-! ## Part 7: `util::min` (`body_3`) -/

private theorem body3_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    match q.args with
    | [.scalar a, .scalar b] =>
      WellFormedV2 (entryProgForBody Captured.program 3) q ∧
      Spec.returnsExactly Captured.program 3 q (.returned
        ⟨.scalar (if a.bits.toNat > b.bits.toNat then b else a), q.callerMem⟩)
    | _ => False := by
  let ⟨ab, bb, hArgs, hALt, hAInt, hANz, hBLt, hBInt, hBNz⟩ :=
    nonZero_nonZero_args_inv hValid.2.1
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let aSv : ScalarVal := ⟨.isize, false, ab⟩
  let bSv : ScalarVal := ⟨.isize, false, bb⟩
  rw [hArgs]
  change WellFormedV2 (entryProgForBody Captured.program 3) q ∧
    Spec.returnsExactly Captured.program 3 q (.returned
      ⟨.scalar (if ab.toNat > bb.toNat then bSv else aSv), q.callerMem⟩)
  let p : Program := entryProgForBody Captured.program 3
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  let ctx : BodyCtx := ⟨Captured.program, 3, Captured.body_3⟩
  let s0 : State :=
    stateV2
      (frameV2 3 0 0
        [.immediate none, .immediate (some (.scalar aSv)),
         .immediate (some (.scalar bSv)), .dead, .dead, .dead, .dead, .dead])
      q.callerMem m0
  have hInit : initStateV2 p q = .ok s0 := by
    have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
    rw [hArgs] at hI
    exact hI
  -- The run for either outcome `c` of the comparison `a.get() > b.get()`.
  have hGen : ∀ (c : Bool) (res : ScalarVal),
      evalBinOp .gt (.scalar aSv) (.scalar bSv) = .ok (.bool c) →
      res = (match c with | true => bSv | false => aSv) →
      RunsV2 p (fun o => o = TerminalOut.returned ⟨.scalar res, q.callerMem⟩) s0 := by
    intro c res hCmp hRes
    -- bb0: storageLive 3, 4, 5
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb0 stmt 3: _5 = copy _1
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hANz rfl rfl))
    -- bb0 term: coreCall nonZeroGet [move _5] -> _4, goto bb1
    apply runsV2_step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_nonZeroGet_usize m0 aSv hANz)
        (writePlaceV2_immediate_ok hAInt rfl rfl))
    -- bb1: storageDead 5; storageLive 6, 7
    apply runsV2_step rfl
    apply runsV2_step rfl
    apply runsV2_step rfl
    -- bb1 stmt 3: _7 = copy _2
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hBNz rfl rfl))
    -- bb1 term: coreCall nonZeroGet [move _7] -> _6, goto bb2
    apply runsV2_step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_nonZeroGet_usize m0 bSv hBNz)
        (writePlaceV2_immediate_ok hBInt rfl rfl))
    -- bb2 stmt 0: storageDead 7
    apply runsV2_step rfl
    -- bb2 stmt 1: _3 = move _4 > move _6
    apply runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalBinOp .gt (.scalar aSv) (.scalar bSv) with
            | Except.error k => Except.error k
            | Except.ok v => Except.ok (v, _, m0)) = _
          rw [hCmp])
        (writePlaceDestV2_immediate_ok rfl rfl rfl))
    cases c with
    | true =>
      subst hRes
      -- bb2 term: switchInt _3 (= true) -> bb3
      apply runsV2_step rfl
      -- bb3: storageDead 6, 4
      apply runsV2_step rfl
      apply runsV2_step rfl
      -- bb3 stmt 2: _0 = copy _2
      apply runsV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hBNz rfl rfl))
      -- bb3 term: goto bb5
      apply runsV2_step rfl
      -- bb5 stmt 0: storageDead 3
      apply runsV2_step rfl
      -- bb5 term: return_
      exact runsV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl)
        rfl
    | false =>
      subst hRes
      -- bb2 term: switchInt _3 (= false) -> bb4
      apply runsV2_step rfl
      -- bb4: storageDead 6, 4
      apply runsV2_step rfl
      apply runsV2_step rfl
      -- bb4 stmt 2: _0 = copy _1
      apply runsV2_step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hANz rfl rfl))
      -- bb4 term: goto bb5
      apply runsV2_step rfl
      -- bb5 stmt 0: storageDead 3
      apply runsV2_step rfl
      -- bb5 term: return_
      exact runsV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl)
        rfl
  have hCmp := evalBinOp_gt_usize hALt hBLt
  cases Nat.lt_or_ge bb.toNat ab.toNat with
  | inl hLt =>
    rw [decide_eq_true hLt] at hCmp
    rw [Anneal.InitLemmas.ite_true_of hLt]
    exact returnsExactly_of_runsV2 hInit (hGen true bSv hCmp rfl)
  | inr hGe =>
    rw [decide_eq_false (Nat.not_lt_of_ge hGe)] at hCmp
    rw [Anneal.InitLemmas.ite_false_of (Nat.not_lt_of_ge hGe)]
    exact returnsExactly_of_runsV2 hInit (hGen false aSv hCmp rfl)

private theorem body3_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3
      (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.minPost Captured.program := by
  refine ⟨⟨rfl, by decide, fun q hValid _ => ?_⟩, ?_⟩
  · have hCor := body3_correct q hValid
    let ⟨_, _, hArgs, _⟩ := nonZero_nonZero_args_inv hValid.2.1
    rw [hArgs] at hCor
    exact hCor.1
  · refine ⟨by decide, rfl, rfl, fun q hValid => ?_⟩
    have hCor := body3_correct q hValid
    let ⟨_, _, hArgs, _⟩ := nonZero_nonZero_args_inv hValid.2.1
    rw [hArgs] at hCor ⊢
    exact hCor.2

/-! ## Part 8: Top-Level Claim -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · exact
      forall_getElem?_cons body0_verified.1 (
      forall_getElem?_cons body1_verified.1 (
      forall_getElem?_cons body2_verified.1 (
      forall_getElem?_cons body3_verified.1 (
      forall_getElem?_nil))))
  · exact ⟨body0_verified.2, body1_verified.2, body2_verified.2, body3_verified.2⟩

end Proof
