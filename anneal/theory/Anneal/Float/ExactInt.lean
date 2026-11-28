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
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Int.Basic
public import Anneal.InitLemmas
public import Anneal.LinearArith
public import Anneal.Float.SoftFloat
public import Anneal.Float.IeeeCast
public import Anneal.Float.IeeeArith

public section

/-!
# Format-Parametric IEEE-754 Exact-Integer & `NaN`-Guard Algebra (`ExactInt`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `sorryAx`, `0` `Classical.choice`, `0` `Quot.sound`, axioms `⊆ [propext]`)
fast-path algebra over `Anneal.Float` (`binary32` / `binary64`) for exact
integer subrings, polarized `NaN` guards, and saturating `FloatToInt` casts.
-/

namespace Anneal.Float

open Anneal.LinearArith

/-- Maximum contiguous exact integer magnitude `2^p - 1`. -/
@[expose] def maxExactInt (f : IeeeFormat) : Nat := pow2 f.precision - 1

/-- `true` iff `|z| ≤ 2^f.precision - 1`. -/
@[expose] def inExactIntRange (f : IeeeFormat) (z : Int) : Bool :=
  Nat.ble (Int.natAbs z) (maxExactInt f)

/-- Canonical IEEE-754 `roundTiesToEven` encoding of `z` (`0 ↦ +0.0`). -/
@[expose] def encInt (f : IeeeFormat) (z : Int) : Nat :=
  roundRatioTiesToEven f (intLtB z (Int.ofNat 0)) (Int.natAbs z) 1

/-- Exact `Int` boolean comparison matching `FloatCmpOp`. -/
@[expose] def evalIntCmp (op : FloatCmpOp) (a b : Int) : Bool :=
  match op with
  | .eq => intEqB a b | .ne => !(intEqB a b) | .lt => intLtB a b
  | .le => intLeB a b | .gt => intLtB b a | .ge => intLeB b a

/-- `evalIntToFloatRoundTiesToEven` (`as f32`/`f64`) equals `encInt`. -/
theorem evalIntToFloatRoundTiesToEven_eq_encInt (signed : Bool) (w bits : Nat) (f : IeeeFormat) :
    evalIntToFloatRoundTiesToEven signed w bits f = encInt f (intValueOfBits signed w bits) := rfl

/-- `encInt` always produces an in-width `< 2^f.width` bit pattern. -/
theorem encInt_lt_width (f : IeeeFormat) (z : Int) :
    encInt f z < pow2 f.width := roundRatioTiesToEven_lt f _ _ 1

/-- `0` encodes to canonical positive zero `+0.0` (`[]` zero axioms). -/
theorem encInt_zero (f : IeeeFormat) : encInt f (Int.ofNat 0) = zeroBits f false := rfl

/-- `binary32` cliff at `2^24`: `16_777_216` and `16_777_217` collide. -/
theorem encInt_binary32_cliff :
    encInt .binary32 (Int.ofNat 16777216) = encInt .binary32 (Int.ofNat 16777217) := rfl

/-- `binary64` precision cliff at `2^53`: `2^53` and `2^53 + 1` collide. -/
theorem encInt_binary64_cliff :
    encInt .binary64 (Int.ofNat 9007199254740992) = encInt .binary64 (Int.ofNat 9007199254740993) := rfl

private theorem nat_mul_rcomm (a b c : Nat) : a * b * c = a * c * b := by
  rw [Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_assoc]
private theorem nat_beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hB : Nat.beq a b with | false => rfl | true => exact False.elim (h (Anneal.InitLemmas.nat_eq_of_beq hB))
private theorem ite_false_eq {α : Type} {b : Bool} (h : b = false) (t e : α) :
    (if b = true then t else e) = e := by subst h; rfl
private theorem div_mod_mul_cancel (n : Nat) {d k : Nat} (hd : 0 < d) (hk : 0 < k) :
    Nat.div (n * k) (d * k) = Nat.div n d ∧ Nat.mod (n * k) (d * k) = Nat.mod n d * k := by
  have hRem := Nat.mul_lt_mul_of_pos_right (Anneal.InitLemmas.nat_mod_lt n hd) hk
  have hSplit : n * k = Nat.mod n d * k + (d * k) * Nat.div n d := by
    have hM := congrArg (· * k) (Anneal.InitLemmas.nat_div_add_mod n d).symm
    change n * k = (d * Nat.div n d + Nat.mod n d) * k at hM
    rw [Nat.add_mul, nat_mul_rcomm d (Nat.div n d) k, Nat.add_comm] at hM; exact hM
  exact ⟨by rw [hSplit, Anneal.InitLemmas.nat_add_mul_div_left _ _ (Nat.mul_pos hd hk),
              Anneal.InitLemmas.nat_div_eq_of_lt hRem, Nat.zero_add],
         by rw [hSplit, Anneal.InitLemmas.nat_add_mul_mod_self_left, Anneal.InitLemmas.nat_mod_eq_of_lt hRem]⟩
private theorem roundQuotientTiesToEven_mul_right (n : Nat) {d k : Nat} (hd : 0 < d) (hk : 0 < k) :
    roundQuotientTiesToEven (n * k) (d * k) = roundQuotientTiesToEven n d := by
  let ⟨hDiv, hMod⟩ := div_mod_mul_cancel n hd hk
  dsimp only [roundQuotientTiesToEven]; rw [hDiv, hMod, nat_mul_rcomm (Nat.mod n d) k 2]
  have hBlt : Nat.blt (d * k) ((Nat.mod n d * 2) * k) = Nat.blt d (Nat.mod n d * 2) := by
    cases hB : Nat.blt d (Nat.mod n d * 2) with
    | true =>
      exact (Anneal.InitLemmas.nat_blt_iff _ _).mpr (Nat.mul_lt_mul_of_pos_right ((Anneal.InitLemmas.nat_blt_iff _ _).mp hB) hk)
    | false =>
      exact (Anneal.InitLemmas.nat_blt_false_iff _ _).mpr (Nat.mul_le_mul_right k ((Anneal.InitLemmas.nat_blt_false_iff _ _).mp hB))
  have hBeq : Nat.beq ((Nat.mod n d * 2) * k) (d * k) = Nat.beq (Nat.mod n d * 2) d := by
    cases hE : Nat.beq (Nat.mod n d * 2) d with
    | true => rw [Anneal.InitLemmas.nat_eq_of_beq hE]; exact Anneal.InitLemmas.nat_beq_refl (d * k)
    | false =>
      refine nat_beq_false_ne fun hM => ?_
      rw [(Anneal.InitLemmas.nat_beq_iff _ _).mpr (Nat.eq_of_mul_eq_mul_right hk hM)] at hE; nomatch hE
  rw [hBlt, hBeq]
private theorem powScale_mul_right (m k : Nat) (e : Int) :
    powScale (m * k) k e = ((powScale m 1 e).1 * k, (powScale m 1 e).2 * k) := by
  cases e with
  | ofNat s => dsimp only [powScale]; rw [nat_mul_rcomm m k (pow2 s), Nat.one_mul]
  | negSucc _ => dsimp only [powScale]; rw [Nat.one_mul, Nat.mul_comm k]

/-- Canceling `k > 0` in `(m * k) / k` preserves `roundRatioTiesToEven`. -/
theorem roundRatioTiesToEven_mul_cancel (f : IeeeFormat) (neg : Bool) (m : Nat) {k : Nat}
    (hk : 0 < k) : roundRatioTiesToEven f neg (m * k) k = roundRatioTiesToEven f neg m 1 := by
  dsimp only [roundRatioTiesToEven, roundRatioBits]; rw [nat_beq_false_ne (Nat.ne_of_gt hk)]; dsimp only
  cases m with
  | zero => rw [Nat.zero_mul]
  | succ m' =>
    have hP0 := nat_beq_false_ne (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ m') hk))
    have hM0 : Nat.beq (m' + 1) 0 = false := rfl
    have hRE : ratioExponent ((m' + 1) * k) k = ratioExponent (m' + 1) 1 := by
      dsimp only [ratioExponent]
      have hKL : k ≤ (m' + 1) * k := by
        have h := Nat.mul_le_mul_right k (Nat.succ_le_succ (Nat.zero_le m')); rw [Nat.one_mul] at h; exact h
      have hDK : Nat.div ((m' + 1) * k) k = m' + 1 := by
        rw [Nat.mul_comm]; exact Anneal.InitLemmas.nat_mul_div_cancel_left _ hk
      rw [(Anneal.InitLemmas.nat_ble_iff k _).mpr hKL,
        (Anneal.InitLemmas.nat_ble_iff 1 (m' + 1)).mpr (Nat.succ_le_succ (Nat.zero_le m'))]
      dsimp only; rw [hDK, Anneal.InitLemmas.nat_div_one]
    let sh := Int.sub (Int.ofNat f.fractionBits) (intMax (ratioExponent (m' + 1) 1) f.minExponent)
    have hDP : 0 < (powScale (m' + 1) 1 sh).2 := by
      cases sh with | ofNat _ => exact Nat.zero_lt_succ 0 | negSucc _ => dsimp only [powScale]; rw [Nat.one_mul]; exact pow2_pos _
    have hRQ : roundQuotient .tiesToEven neg (powScale ((m' + 1) * k) k sh).1 (powScale ((m' + 1) * k) k sh).2 =
        roundQuotient .tiesToEven neg (powScale (m' + 1) 1 sh).1 (powScale (m' + 1) 1 sh).2 := by
      rw [powScale_mul_right (m' + 1) k sh]; exact roundQuotientTiesToEven_mul_right _ hDP hk
    rw [hP0, hM0]; dsimp only; rw [hRE]
    cases intLtB f.maxExponent (intMax (ratioExponent (m' + 1) 1) f.minExponent) with
    | true => rfl | false => dsimp only; rw [hRQ]

private theorem pow2_prec_le_8192 (f : IeeeFormat) : pow2 f.precision ≤ pow2 8192 := by
  have h128 : pow2 f.precision ≤ pow2 128 := by cases f <;> decide
  have hMul := Nat.mul_le_mul_left (pow2 128) (pow2_pos 8064)
  rw [Nat.mul_one, ← pow2_add 128 8064] at hMul; exact Nat.le_trans h128 hMul
private theorem int_sub_add_bias (k bias : Nat) :
    Int.sub (Int.ofNat (k + bias)) (Int.ofNat bias) = Int.ofNat k := by
  have h : Int.sub (Int.ofNat (k + bias)) (Int.ofNat bias) = Int.ofNat (k + bias - bias) :=
    Anneal.InitLemmas.int_ofNat_sub_of_le (Nat.le_add_left bias k)
  rw [Nat.add_sub_cancel] at h; exact h
private theorem decodeBits_roundRatio_of_log2 (f : IeeeFormat) (neg : Bool) {m k : Nat}
    (hGe1 : 1 ≤ m) (hLt : m < pow2 f.precision) (hEqLog : natLog2 m = k)
    (hkLo : pow2 k ≤ m) (hkHi : m < pow2 (k + 1)) :
    decodeBits f (roundRatioTiesToEven f neg m 1) =
      .finite neg (m * pow2 (f.fractionBits - k)) (pow2 (f.fractionBits - k)) := by
  have hkLeFb : k ≤ f.fractionBits := by
    cases Nat.lt_or_ge f.fractionBits k with
    | inr hLe => exact hLe
    | inl hGt => exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (pow2_le_of_le hGt) hkLo) hLt)
  have hks : k + (f.fractionBits - k) = f.fractionBits := by rw [Nat.add_comm]; exact Nat.sub_add_cancel hkLeFb
  have hSigLo : pow2 f.fractionBits ≤ m * pow2 (f.fractionBits - k) := by
    have hEqP : pow2 f.fractionBits = pow2 k * pow2 (f.fractionBits - k) := by rw [← pow2_add, hks]
    rw [hEqP]; exact Nat.mul_le_mul_right _ hkLo
  have hSigHi : m * pow2 (f.fractionBits - k) < pow2 (f.fractionBits + 1) := by
    have hA1 : (k + 1) + (f.fractionBits - k) = f.fractionBits + 1 := by rw [Nat.add_right_comm k 1, hks]
    rw [← hA1, pow2_add]; exact Nat.mul_lt_mul_of_pos_right hkHi (pow2_pos _)
  have hFbLt : f.fractionBits < f.bias := by cases f <;> decide
  have hMaxF : intLtB f.maxExponent (Int.ofNat k) = false := by
    dsimp only [IeeeFormat.maxExponent, intLtB, intLeB]
    exact (Anneal.InitLemmas.nat_ble_false_iff (f.bias + 1) k).mpr
      (Nat.lt_trans (Nat.lt_of_le_of_lt hkLeFb hFbLt) (Nat.lt_succ_self f.bias))
  have hMinM : intMax (Int.ofNat k) f.minExponent = Int.ofNat k := by cases f <;> rfl
  have hRQ1 : roundQuotient .tiesToEven neg (powScale m 1 (Int.ofNat (f.fractionBits - k))).1
      (powScale m 1 (Int.ofNat (f.fractionBits - k))).2 = m * pow2 (f.fractionBits - k) := by
    have hMod1 : Nat.mod (m * pow2 (f.fractionBits - k)) 1 = 0 := Nat.mod_one _
    dsimp only [powScale, roundQuotient, roundQuotientTiesToEven]
    rw [Anneal.InitLemmas.nat_div_one, hMod1]; rfl
  have hEncEq : roundRatioTiesToEven f neg m 1 =
      encodeBits f neg (k + f.bias) (m * pow2 (f.fractionBits - k) - pow2 f.fractionBits) := by
    dsimp only [roundRatioTiesToEven, roundRatioBits]
    rw [nat_beq_false_ne (Nat.ne_of_gt hGe1)]; dsimp only
    have hRE : ratioExponent m 1 = Int.ofNat k := by
      dsimp only [ratioExponent]; rw [(Anneal.InitLemmas.nat_ble_iff 1 m).mpr hGe1]; dsimp only
      rw [Anneal.InitLemmas.nat_div_one, hEqLog]
    have hSubInt : Int.sub (Int.ofNat f.fractionBits) (Int.ofNat k) =
        Int.ofNat (f.fractionBits - k) := Anneal.InitLemmas.int_ofNat_sub_of_le hkLeFb
    rw [hRE, hMinM, hMaxF]; dsimp only; rw [hSubInt]
    have hBleHi := (Anneal.InitLemmas.nat_ble_false_iff
      (pow2 (f.fractionBits + 1)) (m * pow2 (f.fractionBits - k))).mpr hSigHi
    have hBltLo := (Anneal.InitLemmas.nat_blt_false_iff
      (m * pow2 (f.fractionBits - k)) (pow2 f.fractionBits)).mpr hSigLo
    have hCarryF : Nat.ble (pow2 (f.fractionBits + 1))
        (roundQuotient .tiesToEven neg (powScale m 1 (Int.ofNat (f.fractionBits - k))).1
          (powScale m 1 (Int.ofNat (f.fractionBits - k))).2) = false := by rw [hRQ1]; exact hBleHi
    rw [ite_false_eq hCarryF, ite_false_eq hCarryF, hRQ1, hMaxF, hBltLo, hBleHi]; rfl
  rw [hEncEq]
  have hBiasAll : f.fractionBits + f.bias < f.allOnesExp := by cases f <;> decide
  have hAllLt : f.allOnesExp < pow2 f.exponentBits := by cases f <;> decide
  have hExpAll := Nat.lt_of_le_of_lt (Nat.add_le_add_right hkLeFb f.bias) hBiasAll
  have hFracLt : m * pow2 (f.fractionBits - k) - pow2 f.fractionBits < pow2 f.fractionBits := by
    have hTwo : pow2 (f.fractionBits + 1) = pow2 f.fractionBits + pow2 f.fractionBits := by rw [pow2_succ, Nat.mul_two]
    rw [hTwo] at hSigHi; exact Nat.sub_lt_left_of_lt_add hSigLo hSigHi
  dsimp only [decodeBits]; rw [unpackBits_encodeBits f neg (Nat.lt_trans hExpAll hAllLt) hFracLt]; dsimp only
  have hBiasPos : 0 < f.bias := by cases f <;> decide
  rw [nat_beq_false_ne (Nat.ne_of_lt hExpAll),
    nat_beq_false_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hBiasPos (Nat.le_add_left _ _)))]; dsimp only
  have hAddSub : pow2 f.fractionBits + (m * pow2 (f.fractionBits - k) - pow2 f.fractionBits) =
      m * pow2 (f.fractionBits - k) := by rw [Nat.add_comm]; exact Nat.sub_add_cancel hSigLo
  rw [hAddSub, int_sub_add_bias k f.bias]
  cases hSub : f.fractionBits - k with
  | zero =>
    have hSub0 : Int.sub (Int.ofNat f.fractionBits) (Int.ofNat f.fractionBits) = Int.ofNat 0 := by cases f <;> rfl
    have hP0 : pow2 0 = 1 := rfl
    rw [Nat.le_antisymm hkLeFb (Nat.le_of_sub_eq_zero hSub), hSub0]; dsimp only [powScale]; rw [hP0, Nat.mul_one]
  | succ s' =>
    have hNegSub : Int.sub (Int.ofNat k) (Int.ofNat f.fractionBits) = Int.negSucc s' := by
      change Int.ofNat k - Int.ofNat f.fractionBits = Int.negSucc s'
      rw [Anneal.InitLemmas.int_sub_ofNat_neg_swap, Anneal.InitLemmas.int_ofNat_sub_of_le hkLeFb, hSub]; rfl
    rw [hNegSub]; dsimp only [powScale]; rw [Nat.one_mul]

/-- Positive integers `1 ≤ m < 2^f.precision` decode without rounding error to
`.finite neg (m * 2^s) (2^s)` with `s = f.fractionBits - natLog2 m`. -/
theorem decodeBits_roundRatioTiesToEven_posInt (f : IeeeFormat) (neg : Bool) {m : Nat}
    (hGe1 : 1 ≤ m) (hLt : m < pow2 f.precision) :
    let s := f.fractionBits - natLog2 m
    decodeBits f (roundRatioTiesToEven f neg m 1) = .finite neg (m * pow2 s) (pow2 s) := by
  have hLog := natLog2_bounds hGe1 (Nat.lt_of_lt_of_le hLt (pow2_prec_le_8192 f))
  exact decodeBits_roundRatio_of_log2 f neg hGe1 hLt rfl hLog.1 hLog.2

private theorem intLtB_negSucc_zero (m : Nat) : intLtB (Int.negSucc m) (Int.ofNat 0) = true := by cases m <;> rfl
private theorem nzMulPos {z : Int} {d : Nat} (hz : z ≠ Int.ofNat 0) (hd : 0 < d) : 0 < Int.natAbs z * d := by
  cases z with
  | ofNat m => cases m with | zero => exact False.elim (hz rfl) | succ m' => exact Nat.mul_pos (Nat.zero_lt_succ m') hd
  | negSucc m => exact Nat.mul_pos (Nat.zero_lt_succ m) hd

/-- Exact decoding characterization of `encInt f z` on `inExactIntRange`. -/
theorem isFiniteOrZero_encInt {f : IeeeFormat} {z : Int} (h : inExactIntRange f z = true) :
    (z = Int.ofNat 0 ∧ decodeBits f (encInt f z) = .zero false) ∨
      (z ≠ Int.ofNat 0 ∧ ∃ neg n d, decodeBits f (encInt f z) = .finite neg n d ∧
        0 < d ∧ n = Int.natAbs z * d ∧ neg = intLtB z (Int.ofNat 0) ∧
        signedNum neg n = Int.mul z (Int.ofNat d)) := by
  have hLt := Nat.lt_of_le_of_lt ((Anneal.InitLemmas.nat_ble_iff _ _).mp h)
    (Nat.sub_lt (pow2_pos f.precision) (Nat.zero_lt_succ 0))
  cases z with
  | ofNat n =>
    cases n with
    | zero => refine Or.inl ⟨rfl, ?_⟩; cases f <;> rfl
    | succ n' =>
      let s := f.fractionBits - natLog2 (n' + 1)
      have hDec := decodeBits_roundRatioTiesToEven_posInt f false (Nat.succ_le_succ (Nat.zero_le n')) hLt
      apply Or.inr; exact ⟨(fun hEq => nomatch hEq), false, (n' + 1) * pow2 s, pow2 s, hDec, pow2_pos s, rfl, rfl, rfl⟩
  | negSucc m =>
    let s := f.fractionBits - natLog2 (m + 1)
    have hDec : decodeBits f (encInt f (Int.negSucc m)) = .finite true ((m + 1) * pow2 s) (pow2 s) := by
      dsimp only [encInt]; rw [intLtB_negSucc_zero m]
      exact decodeBits_roundRatioTiesToEven_posInt f true (Nat.succ_le_succ (Nat.zero_le m)) hLt
    have hSgn : signedNum true ((m + 1) * pow2 s) = Int.mul (Int.negSucc m) (Int.ofNat (pow2 s)) := by
      rw [int_mul_negSucc_left]; rfl
    apply Or.inr
    exact ⟨(fun hEq => nomatch hEq), true, (m + 1) * pow2 s, pow2 s, hDec, pow2_pos s, rfl,
      (intLtB_negSucc_zero m).symm, hSgn⟩

/-- `encInt f z` is never `NaN` when `inExactIntRange f z = true`. -/
theorem isNaNBits_encInt_false {f : IeeeFormat} {z : Int} (h : inExactIntRange f z = true) :
    isNaNBits f (encInt f z) = false := by
  dsimp only [isNaNBits]
  cases isFiniteOrZero_encInt h with | inl hZ => rw [hZ.2] | inr hF => let ⟨_, _, _, hDec, _⟩ := hF.2; rw [hDec]

private theorem int_ofNat_mul_ei (a b : Nat) : Int.mul (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a * b) := rfl
private theorem int_zero_add_ei (a : Int) : Int.add (Int.ofNat 0) a = a := by
  cases a with | ofNat m => change Int.ofNat (0 + m) = Int.ofNat m; rw [Nat.zero_add] | negSucc _ => rfl
private theorem int_add_zero_ei (a : Int) : Int.add a (Int.ofNat 0) = a := by cases a <;> rfl
private theorem int_mul_zero_ei (a : Int) : Int.mul a (Int.ofNat 0) = Int.ofNat 0 := by
  cases a with | ofNat m => change Int.ofNat (m * 0) = Int.ofNat 0; rw [Nat.mul_zero] | negSucc _ => rfl
private theorem int_zero_mul_ei (a : Int) : Int.mul (Int.ofNat 0) a = Int.ofNat 0 := by
  cases a with
  | ofNat m => change Int.ofNat (0 * m) = Int.ofNat 0; rw [Nat.zero_mul]
  | negSucc m => change Int.negOfNat (0 * (m + 1)) = Int.ofNat 0; rw [Nat.zero_mul]; rfl
private theorem int_mul_comm_ei (a b : Int) : Int.mul a b = Int.mul b a :=
  intBalance_eq_of_eq (intBalance_mul (intBalance_self a) (intBalance_self b))
    (intBalance_of_add_eq (intBalance_mul (intBalance_self b) (intBalance_self a))
      (by rw [Nat.mul_comm (intPos b) (intPos a), Nat.mul_comm (intNeg b) (intNeg a),
            Nat.mul_comm (intPos b) (intNeg a), Nat.mul_comm (intNeg b) (intPos a),
            Nat.add_comm (intNeg a * intPos b) (intPos a * intNeg b)]))
private theorem int_neg_mul_left_ei (a b : Int) : Int.mul (Int.neg a) b = Int.neg (Int.mul a b) :=
  intBalance_eq_of_eq (intBalance_mul (intBalance_neg (intBalance_self a)) (intBalance_self b))
    (intBalance_of_add_eq (intBalance_neg (intBalance_mul (intBalance_self a) (intBalance_self b)))
      (by rw [Nat.add_comm (intPos a * intNeg b), Nat.add_comm (intPos a * intPos b)]))
private theorem int_mul_ofNat_assoc_ei (x : Int) (k1 k2 : Nat) :
    Int.mul (Int.mul x (Int.ofNat k1)) (Int.ofNat k2) = Int.mul x (Int.ofNat (k1 * k2)) := by
  cases x with
  | ofNat m => exact congrArg Int.ofNat (Nat.mul_assoc m k1 k2)
  | negSucc _ =>
    rw [int_mul_negSucc_left, int_neg_mul_left_ei, int_mul_negSucc_left,
      int_ofNat_mul_ei, int_ofNat_mul_ei, int_ofNat_mul_ei, Nat.mul_assoc]
private theorem int_add_mul_ofNat_ei (x y : Int) (k : Nat) :
    Int.mul (Int.add x y) (Int.ofNat k) = Int.add (Int.mul x (Int.ofNat k)) (Int.mul y (Int.ofNat k)) := by
  rw [int_mul_comm_ei (Int.add x y), int_mul_comm_ei x, int_mul_comm_ei y]
  exact intBalance_eq_of_eq (intBalance_mul_nat k (intBalance_add (intBalance_self x) (intBalance_self y)))
    (intBalance_of_add_eq (intBalance_add (intBalance_mul_nat k (intBalance_self x))
      (intBalance_mul_nat k (intBalance_self y))) (by rw [Nat.mul_add, Nat.mul_add]))
private theorem intLeB_mul_ofNat_right (a b : Int) {k : Nat} (hk : 0 < k) :
    intLeB (Int.mul a (Int.ofNat k)) (Int.mul b (Int.ofNat k)) = intLeB a b := by
  have ha := intBalance_self a; have hb := intBalance_self b
  have hIff : Int.mul a (Int.ofNat k) ≤ Int.mul b (Int.ofNat k) ↔ a ≤ b := by
    rw [int_mul_comm_ei a, int_mul_comm_ei b,
      intBalance_le (intBalance_mul_nat k ha) (intBalance_mul_nat k hb), intBalance_le ha hb, ← Nat.mul_add, ← Nat.mul_add]
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h hk, Nat.mul_le_mul_left k⟩
  cases hB : intLeB a b with
  | true => exact (intLeB_iff_le _ _).mpr (hIff.mpr ((intLeB_iff_le a b).mp hB))
  | false =>
    cases hM : intLeB (Int.mul a (Int.ofNat k)) (Int.mul b (Int.ofNat k)) with
    | false => rfl
    | true => rw [(intLeB_iff_le a b).mpr (hIff.mp ((intLeB_iff_le _ _).mp hM))] at hB; nomatch hB
private theorem intEqB_eq_le_and_ge (a b : Int) : intEqB a b = (intLeB a b && intLeB b a) := by
  cases hE : intEqB a b with
  | true =>
    have hEq : a = b := by
      cases a <;> cases b <;> first
        | exact congrArg Int.ofNat (Anneal.InitLemmas.nat_eq_of_beq hE)
        | exact congrArg Int.negSucc (Anneal.InitLemmas.nat_eq_of_beq hE)
        | nomatch hE
    subst hEq; rw [(intLeB_iff_le a a).mpr ((intBalance_le (intBalance_self a) (intBalance_self a)).mpr (Nat.le_refl _))]; rfl
  | false =>
    cases h1 : intLeB a b with
    | false => rfl
    | true =>
      cases h2 : intLeB b a with
      | false => rfl
      | true =>
        have hEq := Anneal.InitLemmas.int_le_antisymm ((intLeB_iff_le a b).mp h1) ((intLeB_iff_le b a).mp h2)
        subst hEq; cases a <;> rw [intEqB, Anneal.InitLemmas.nat_beq_refl] at hE <;> nomatch hE
private theorem intLtB_eq_le_and_not_ge (a b : Int) : intLtB a b = (intLeB a b && !(intLeB b a)) := by
  have hIff : intLtB a b = true ↔ a < b := intLeB_iff_le (Int.add a 1) b
  cases hBA : intLeB b a with
  | true =>
    cases hLt : intLtB a b with
    | false => cases intLeB a b <;> rfl
    | true => exact False.elim (Anneal.InitLemmas.int_not_lt_of_ge ((intLeB_iff_le b a).mp hBA) (hIff.mp hLt))
  | false =>
    rw [(intLeB_iff_le a b).mpr (le_of_intLeB_false hBA)]
    cases hLt : intLtB a b with
    | true => rfl
    | false =>
      have ha := intBalance_self a; have hb := intBalance_self b
      cases Nat.lt_or_ge (intPos a + intNeg b) (intPos b + intNeg a) with
      | inr hG => rw [(intLeB_iff_le b a).mpr ((intBalance_le hb ha).mpr hG)] at hBA; nomatch hBA
      | inl hL =>
        have hP : Int.add a (Int.ofNat 1) ≤ b :=
          (intBalance_le (intBalance_add ha (intBalance_ofNat 1)) hb).mpr (by
            change (intPos a + 1) + intNeg b ≤ intPos b + (intNeg a + 0); rw [Nat.add_zero, Nat.add_right_comm]; exact hL)
        rw [hIff.mpr hP] at hLt; nomatch hLt
private theorem intEqB_mul_ofNat_right (a b : Int) {k : Nat} (hk : 0 < k) :
    intEqB (Int.mul a (Int.ofNat k)) (Int.mul b (Int.ofNat k)) = intEqB a b := by
  rw [intEqB_eq_le_and_ge, intEqB_eq_le_and_ge, intLeB_mul_ofNat_right a b hk, intLeB_mul_ofNat_right b a hk]
private theorem intLtB_mul_ofNat_right (a b : Int) {k : Nat} (hk : 0 < k) :
    intLtB (Int.mul a (Int.ofNat k)) (Int.mul b (Int.ofNat k)) = intLtB a b := by
  rw [intLtB_eq_le_and_not_ge, intLtB_eq_le_and_not_ge, intLeB_mul_ofNat_right a b hk, intLeB_mul_ofNat_right b a hk]
private theorem evalFloatPartialCompare_encInt {f : IeeeFormat} {a b : Int}
    (ha : inExactIntRange f a = true) (hb : inExactIntRange f b = true) :
    evalFloatPartialCompare f (encInt f a) (encInt f b) =
      some (if intLtB a b then .lt else if intEqB a b then .eq else .gt) := by
  dsimp only [evalFloatPartialCompare]
  rw [Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f a), Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f b)]
  cases isFiniteOrZero_encInt ha with
  | inl hZa =>
    rw [hZa.2, hZa.1]
    cases isFiniteOrZero_encInt hb with
    | inl hZb => rw [hZb.2, hZb.1]; rfl
    | inr hFb =>
      let ⟨_, _, db, hDec, hPos, hN, hSgn, _⟩ := hFb.2
      rw [hDec]; dsimp only; rw [hN, nat_beq_false_ne (Nat.ne_of_gt (nzMulPos hFb.1 hPos)), hSgn]
      cases b with | ofNat m => (cases m with | zero => exact False.elim (hFb.1 rfl) | succ _ => rfl) | negSucc m => rw [intLtB_negSucc_zero m]; rfl
  | inr hFa =>
    let ⟨_, _, da, hDecA, hPosA, hNA, hSgnA, hValA⟩ := hFa.2; rw [hDecA]
    cases isFiniteOrZero_encInt hb with
    | inl hZb =>
      rw [hZb.2, hZb.1]; dsimp only; rw [hNA, nat_beq_false_ne (Nat.ne_of_gt (nzMulPos hFa.1 hPosA)), hSgnA]
      cases a with | ofNat m => (cases m with | zero => exact False.elim (hFa.1 rfl) | succ _ => rfl) | negSucc m => rw [intLtB_negSucc_zero m]; rfl
    | inr hFb =>
      let ⟨_, _, db, hDecB, hPosB, _, _, hValB⟩ := hFb.2; rw [hDecB]; dsimp only
      rw [hValA, hValB, int_mul_ofNat_assoc_ei a da db, int_mul_ofNat_assoc_ei b db da, Nat.mul_comm db da]
      have hP := Nat.mul_pos hPosA hPosB; rw [intLtB_mul_ofNat_right a b hP, intEqB_mul_ofNat_right a b hP]

/-- Exact integer comparison reduction (`[propext]` only). -/
theorem evalFloatCmp_encInt (op : FloatCmpOp) (f : IeeeFormat) {a b : Int}
    (ha : inExactIntRange f a = true) (hb : inExactIntRange f b = true) :
    evalFloatCmp op f (encInt f a) (encInt f b) = evalIntCmp op a b := by
  dsimp only [evalFloatCmp, evalIntCmp]
  rw [evalFloatPartialCompare_encInt ha hb, intLtB_eq_le_and_not_ge a b, intLtB_eq_le_and_not_ge b a, intEqB_eq_le_and_ge a b]
  cases hAB : intLeB a b with
  | true => cases intLeB b a <;> cases op <;> rfl
  | false => rw [(intLeB_iff_le b a).mpr (le_of_intLeB_false hAB)]; cases op <;> rfl

private theorem natAbs_neg_ofNat_ei (n : Nat) : Int.natAbs (Int.neg (Int.ofNat n)) = n := by cases n <;> rfl
private theorem natAbs_mul_ofNat_ei (z : Int) (k : Nat) :
    Int.natAbs (Int.mul z (Int.ofNat k)) = Int.natAbs z * k := by
  cases z with | ofNat _ => rfl | negSucc _ => rw [int_mul_negSucc_left, int_ofNat_mul_ei, natAbs_neg_ofNat_ei]; rfl

/-- Exact integer addition reduction (`[propext]` only). -/
theorem evalFloatArithBase_add_encInt (f : IeeeFormat) {a b : Int}
    (ha : inExactIntRange f a = true) (hb : inExactIntRange f b = true) :
    evalFloatArithBase .add f (encInt f a) (encInt f b) = encInt f (Int.add a b) := by
  dsimp only [evalFloatArithBase]
  rw [Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f a), Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f b)]
  cases isFiniteOrZero_encInt ha with
  | inl hZa =>
    rw [hZa.2, hZa.1, int_zero_add_ei]
    cases isFiniteOrZero_encInt hb with
    | inl hZb => rw [hZb.2, hZb.1]; rfl
    | inr hFb =>
      let ⟨_, _, db, hDec, hPos, hN, hSgn, _⟩ := hFb.2
      rw [hDec]; dsimp only [exactSumFloat]; rw [hN, nat_beq_false_ne (Nat.ne_of_gt (nzMulPos hFb.1 hPos)), hSgn]
      exact roundRatioTiesToEven_mul_cancel f _ (Int.natAbs b) hPos
  | inr hFa =>
    let ⟨ln, na, da, hDecA, hPosA, hNA, hSgnA, hValA⟩ := hFa.2
    rw [hDecA]; have haNe0 := nat_beq_false_ne (Nat.ne_of_gt (nzMulPos hFa.1 hPosA))
    cases isFiniteOrZero_encInt hb with
    | inl hZb =>
      rw [hZb.2, hZb.1, int_add_zero_ei]; dsimp only [exactSumFloat]; rw [hNA, haNe0, hSgnA]
      exact roundRatioTiesToEven_mul_cancel f _ (Int.natAbs a) hPosA
    | inr hFb =>
      let ⟨rn, nb, db, hDecB, hPosB, _, _, hValB⟩ := hFb.2; rw [hDecB]; dsimp only [exactSumFloat]
      have hSumEq : Int.add (Int.mul (signedNum ln na) (Int.ofNat db))
          (Int.mul (signedNum rn nb) (Int.ofNat da)) = Int.mul (Int.add a b) (Int.ofNat (da * db)) := by
        rw [hValA, hValB, int_mul_ofNat_assoc_ei a da db, int_mul_ofNat_assoc_ei b db da,
          Nat.mul_comm db da, ← int_add_mul_ofNat_ei a b (da * db)]
      have hP := Nat.mul_pos hPosA hPosB
      have hEq0 : intEqB (Int.mul (Int.add a b) (Int.ofNat (da * db))) (Int.ofNat 0) = intEqB (Int.add a b) (Int.ofNat 0) := by
        have h := intEqB_mul_ofNat_right (Int.add a b) (Int.ofNat 0) hP; rw [int_zero_mul_ei] at h; exact h
      have hLt0 : intLtB (Int.mul (Int.add a b) (Int.ofNat (da * db))) (Int.ofNat 0) = intLtB (Int.add a b) (Int.ofNat 0) := by
        have h := intLtB_mul_ofNat_right (Int.add a b) (Int.ofNat 0) hP; rw [int_zero_mul_ei] at h; exact h
      rw [hSumEq, hEq0, natAbs_mul_ofNat_ei (Int.add a b) (da * db), hNA, haNe0]
      cases hSum0 : intEqB (Int.add a b) (Int.ofNat 0) with
      | true =>
        rw [intEqB_eq_le_and_ge] at hSum0
        have hAB0 := Anneal.InitLemmas.int_le_antisymm
          ((intLeB_iff_le _ _).mp (Anneal.InitLemmas.bool_and_left hSum0))
          ((intLeB_iff_le _ _).mp (Anneal.InitLemmas.bool_and_right hSum0))
        rw [hAB0]; exact roundRatioTiesToEven_mul_cancel f false 0 hP
      | false => rw [hLt0]; exact roundRatioTiesToEven_mul_cancel f _ _ hP

/-- Exact integer subtraction reduction (`[propext]` only). -/
theorem evalFloatArithBase_sub_encInt (f : IeeeFormat) {a b : Int}
    (ha : inExactIntRange f a = true) (hb : inExactIntRange f b = true) :
    evalFloatArithBase .sub f (encInt f a) (encInt f b) = encInt f (Int.sub a b) := by
  have hAbs : Int.natAbs (Int.neg b) = Int.natAbs b := by cases b with | ofNat m => cases m <;> rfl | negSucc _ => rfl
  have hbNeg : inExactIntRange f (Int.neg b) = true := by dsimp only [inExactIntRange]; rw [hAbs]; exact hb
  have hAdd := evalFloatArithBase_add_encInt f ha hbNeg
  dsimp only [evalFloatArithBase] at hAdd; dsimp only [evalFloatArithBase]
  rw [Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f a), Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f b)]
  rw [Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f a),
    Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f (Int.neg b))] at hAdd
  change _ = encInt f (Int.add a (Int.neg b)); rw [← hAdd]
  cases isFiniteOrZero_encInt hb with
  | inl hZb =>
    have hNeg0 : Int.neg (Int.ofNat 0) = Int.ofNat 0 := rfl
    have hZ0 : decodeBits f (encInt f (Int.ofNat 0)) = .zero false := by cases f <;> rfl
    rw [hZb.2, hZb.1, hNeg0, hZ0]
    cases isFiniteOrZero_encInt ha with
    | inl hZa => rw [hZa.2]; rfl
    | inr hFa =>
      let ⟨_, _, da, hDecA, hPosA, hNA, _⟩ := hFa.2
      rw [hDecA]; dsimp only [exactSumFloat, negateFloatKind]
      rw [hNA, nat_beq_false_ne (Nat.ne_of_gt (nzMulPos hFa.1 hPosA))]; rfl
  | inr hFb =>
    have hLtB := Nat.lt_of_le_of_lt ((Anneal.InitLemmas.nat_ble_iff _ _).mp hb)
      (Nat.sub_lt (pow2_pos f.precision) (Nat.zero_lt_succ 0))
    have hbGe1 : 1 ≤ Int.natAbs b := by
      cases b with
      | ofNat m => cases m with | zero => exact False.elim (hFb.1 rfl) | succ m' => exact Nat.succ_le_succ (Nat.zero_le m')
      | negSucc m => exact Nat.succ_le_succ (Nat.zero_le m)
    have hNegEnc : encInt f (Int.neg b) = roundRatioTiesToEven f (!(intLtB b (Int.ofNat 0))) (Int.natAbs b) 1 := by
      dsimp only [encInt]
      cases b with
      | ofNat m =>
        cases m with
        | zero => exact False.elim (hFb.1 rfl)
        | succ m' =>
          change roundRatioTiesToEven f (intLtB (Int.negSucc m') (Int.ofNat 0)) (m' + 1) 1 = _; rw [intLtB_negSucc_zero m']; rfl
      | negSucc m =>
        change roundRatioTiesToEven f (intLtB (Int.ofNat (m + 1)) (Int.ofNat 0)) (m + 1) 1 = _; rw [intLtB_negSucc_zero m]; rfl
    rw [hNegEnc]; dsimp only [encInt]
    rw [decodeBits_roundRatioTiesToEven_posInt f (intLtB b (Int.ofNat 0)) hbGe1 hLtB,
      decodeBits_roundRatioTiesToEven_posInt f (!(intLtB b (Int.ofNat 0))) hbGe1 hLtB]; rfl

/-- Signed-zero-exact integer multiplication across all `a, b` in
`inExactIntRange f` (`[propext]` only; preserves `-0.0` on negative × zero). -/
theorem evalFloatArithBase_mul_encInt_signedZero (f : IeeeFormat) {a b : Int}
    (ha : inExactIntRange f a = true) (hb : inExactIntRange f b = true) :
    evalFloatArithBase .mul f (encInt f a) (encInt f b) =
      roundRatioTiesToEven f (bne (intLtB a (Int.ofNat 0)) (intLtB b (Int.ofNat 0))) (Int.natAbs (Int.mul a b)) 1 := by
  dsimp only [evalFloatArithBase]
  rw [Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f a), Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f b)]
  cases isFiniteOrZero_encInt ha with
  | inl hZa =>
    rw [hZa.2, hZa.1, int_zero_mul_ei]
    cases isFiniteOrZero_encInt hb with
    | inl hZb => rw [hZb.2, hZb.1]; rfl
    | inr hFb => let ⟨_, _, _, hDec, _, _, hSgn, _⟩ := hFb.2; rw [hDec, hSgn]; rfl
  | inr hFa =>
    let ⟨_, _, da, hDecA, hPosA, hNA, hSgnA, _⟩ := hFa.2; rw [hDecA]
    cases isFiniteOrZero_encInt hb with
    | inl hZb => rw [hZb.2, hZb.1, int_mul_zero_ei, hSgnA]; rfl
    | inr hFb =>
      let ⟨_, _, db, hDecB, hPosB, hNB, hSgnB, _⟩ := hFb.2; rw [hDecB]; dsimp only; rw [hNA, hNB, hSgnA, hSgnB]
      have hAbsMul : Int.natAbs (Int.mul a b) = Int.natAbs a * Int.natAbs b := by
        cases a with
        | ofNat _ =>
          cases b with
          | ofNat _ => rfl
          | negSucc _ => rw [int_mul_comm_ei, int_mul_negSucc_left, int_ofNat_mul_ei, natAbs_neg_ofNat_ei, Nat.mul_comm]; rfl
        | negSucc _ =>
          cases b with | ofNat _ => rw [int_mul_negSucc_left, int_ofNat_mul_ei, natAbs_neg_ofNat_ei]; rfl | negSucc _ => rfl
      have hRearr : (Int.natAbs a * da) * (Int.natAbs b * db) = (Int.natAbs a * Int.natAbs b) * (da * db) := by
        rw [Nat.mul_assoc (Int.natAbs a) da, Nat.mul_left_comm da (Int.natAbs b) db, ← Nat.mul_assoc]
      rw [hRearr, ← hAbsMul]; exact roundRatioTiesToEven_mul_cancel f _ _ (Nat.mul_pos hPosA hPosB)

private theorem intLtB_neg_mul_succ (x y : Nat) :
    intLtB (Int.neg (Int.ofNat ((x + 1) * (y + 1)))) (Int.ofNat 0) = true := by
  rw [Nat.succ_mul, ← Nat.add_assoc]; exact intLtB_negSucc_zero _

/-- Exact integer multiplication reduction to `encInt f (a * b)` whenever
`a * b ≠ 0` or `0 ≤ a ∧ 0 ≤ b` (`[propext]` only). -/
theorem evalFloatArithBase_mul_encInt (f : IeeeFormat) {a b : Int}
    (ha : inExactIntRange f a = true) (hb : inExactIntRange f b = true)
    (hNoNegZero : Int.mul a b ≠ Int.ofNat 0 ∨ (Int.ofNat 0 ≤ a ∧ Int.ofNat 0 ≤ b)) :
    evalFloatArithBase .mul f (encInt f a) (encInt f b) = encInt f (Int.mul a b) := by
  rw [evalFloatArithBase_mul_encInt_signedZero f ha hb]; dsimp only [encInt]
  have hSign : bne (intLtB a (Int.ofNat 0)) (intLtB b (Int.ofNat 0)) = intLtB (Int.mul a b) (Int.ofNat 0) := by
    cases hNoNegZero with
    | inl hNz =>
      cases a with
      | ofNat ma =>
        cases ma with
        | zero => exact False.elim (hNz (int_zero_mul_ei b))
        | succ _ =>
          cases b with
          | ofNat mb => cases mb with | zero => exact False.elim (hNz (int_mul_zero_ei _)) | succ _ => rfl
          | negSucc _ => rw [int_mul_comm_ei, int_mul_negSucc_left, int_ofNat_mul_ei, intLtB_negSucc_zero, intLtB_neg_mul_succ]; rfl
      | negSucc ma =>
        cases b with
        | ofNat mb =>
          cases mb with
          | zero => exact False.elim (hNz (int_mul_zero_ei _))
          | succ _ => rw [int_mul_negSucc_left, int_ofNat_mul_ei, intLtB_negSucc_zero, intLtB_neg_mul_succ]; rfl
        | negSucc mb =>
          change bne (intLtB (Int.negSucc ma) (Int.ofNat 0)) (intLtB (Int.negSucc mb) (Int.ofNat 0)) =
            intLtB (Int.ofNat ((ma + 1) * (mb + 1))) (Int.ofNat 0)
          rw [intLtB_negSucc_zero, intLtB_negSucc_zero]; rfl
    | inr hNN =>
      cases a with | negSucc _ => nomatch hNN.1 | ofNat _ => cases b with | negSucc _ => nomatch hNN.2 | ofNat _ => rfl
  rw [hSign]

private theorem evalFloatPartialCompare_nan_left (f : IeeeFormat) {nanBits : Nat} (rhs : Nat)
    (hNaN : isNaNBits f (Nat.mod nanBits (pow2 f.width)) = true) : evalFloatPartialCompare f nanBits rhs = none := by
  dsimp only [evalFloatPartialCompare]; dsimp only [isNaNBits] at hNaN
  cases hDec : decodeBits f (Nat.mod nanBits (pow2 f.width)) with
  | nan _ _ _ => rfl | zero _ | finite _ _ _ | inf _ => rw [hDec] at hNaN; nomatch hNaN

/-- Negated disjunctive range checks `!(x < lo || x > hi)` admit `NaN`. -/
theorem negatedDisjunctiveGuard_admits_nan (f : IeeeFormat) (lo hi : Nat) {nanBits : Nat}
    (hNaN : isNaNBits f (Nat.mod nanBits (pow2 f.width)) = true) :
    (!(evalFloatCmp .lt f nanBits lo || evalFloatCmp .gt f nanBits hi)) = true := by
  dsimp only [evalFloatCmp]; rw [evalFloatPartialCompare_nan_left f lo hNaN, evalFloatPartialCompare_nan_left f hi hNaN]; rfl

/-- Conjunctive range checks `x >= lo && x <= hi` reject `NaN` (`[propext]`). -/
theorem conjunctiveGuard_rejects_nan (f : IeeeFormat) {x lo hi : Nat}
    (hGuard : (evalFloatCmp .ge f x lo && evalFloatCmp .le f x hi) = true) :
    isNaNBits f (Nat.mod x (pow2 f.width)) = false := by
  cases hNaN : isNaNBits f (Nat.mod x (pow2 f.width)) with
  | false => rfl
  | true =>
    have hL := Anneal.InitLemmas.bool_and_left hGuard; dsimp only [evalFloatCmp] at hL
    rw [evalFloatPartialCompare_nan_left f lo hNaN] at hL; nomatch hL

/-- `evalFloatToIntChecked` returns `some z` on in-range exact integers. -/
theorem evalFloatToIntChecked_encInt (f : IeeeFormat) {z : Int}
    (target : FloatIntTarget) (pw : FloatPtrWidth) (hExact : inExactIntRange f z = true)
    (hLo : target.minValue pw ≤ z) (hHi : z ≤ target.maxValue pw) :
    evalFloatToIntChecked f (encInt f z) target pw = some z := by
  dsimp only [evalFloatToIntChecked]; rw [Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f z)]
  cases isFiniteOrZero_encInt hExact with
  | inl hZ => rw [hZ.2, hZ.1]
  | inr hF =>
    let ⟨neg, n, d, hDec, hPos, hN, hSgn, _⟩ := hF.2; rw [hDec]; dsimp only
    have hDiv : Nat.div (Int.natAbs z * d) d = Int.natAbs z := by
      rw [Nat.mul_comm]; exact Anneal.InitLemmas.nat_mul_div_cancel_left _ hPos
    have hTrunc : truncRatio neg n d = z := by
      dsimp only [truncRatio]; rw [hN, hDiv, hSgn]
      cases z with | ofNat _ => rfl | negSucc m => rw [intLtB_negSucc_zero m]; rfl
    rw [hTrunc, (intLeB_iff_le _ z).mpr hLo, (intLeB_iff_le z _).mpr hHi]; rfl

/-- `evalFloatToIntSaturating` recovers exact two's-complement bits. -/
theorem evalFloatToIntSaturating_encInt (f : IeeeFormat) {z : Int}
    (target : FloatIntTarget) (pw : FloatPtrWidth) (hExact : inExactIntRange f z = true)
    (hLo : target.minValue pw ≤ z) (hHi : z ≤ target.maxValue pw) :
    (evalFloatToIntSaturating f (encInt f z) target pw).bits = encodeTwosComplement (target.bitWidth pw) z :=
  congrArg FloatScalarInt.bits
    (evalFloatToIntChecked_some_agrees_saturating f (encInt f z) target pw
      (evalFloatToIntChecked_encInt f target pw hExact hLo hHi))

end Anneal.Float

end
