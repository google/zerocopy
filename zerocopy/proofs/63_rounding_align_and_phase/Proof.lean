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

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise Anneal.MirWp

/-! ## Part 1: Constructive 64-Bit Highest-Set-Bit & Bitwise Partition Math -/

private theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) :
    Nat.pow 2 a ≤ Nat.pow 2 b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl 1
  | succ b ih =>
    cases hEq : Nat.beq a (b + 1) with
    | true =>
      have ha : a = b + 1 := Nat.eq_of_beq_eq_true hEq
      subst ha
      exact Nat.le_refl _
    | false =>
      have hNe : a ≠ b + 1 := fun h1 => by rw [h1, Nat.beq_refl] at hEq; cases hEq
      have hLe : a ≤ b := by omega
      have h1 := ih hLe
      have h2 : Nat.pow 2 (b + 1) = Nat.pow 2 b * 2 := nat_pow_succ 2 b
      omega

private theorem pow2_lt_pow2 {a b : Nat} (h : a < b) :
    Nat.pow 2 a < Nat.pow 2 b := by
  have h1 : Nat.pow 2 a < Nat.pow 2 (a + 1) := by
    rw [nat_pow_succ]
    have hPos : 0 < Nat.pow 2 a := nat_two_pow_pos a
    omega
  exact Nat.lt_of_lt_of_le h1 (pow2_le_pow2 h)

private theorem shiftRight_eq_div_pow2 (x : Nat) :
    ∀ n : Nat, Nat.shiftRight x n = x / Nat.pow 2 n
  | 0 => by
    change x = x / 1
    exact (Nat.div_one x).symm
  | n + 1 => by
    have hStep : Nat.shiftRight x (n + 1) = Nat.shiftRight x n / 2 := rfl
    rw [hStep, shiftRight_eq_div_pow2 x n, Nat.div_div_eq_div_mul, nat_pow_succ]

private theorem shiftLeft_eq_mul_pow2 :
    ∀ n a : Nat, Nat.shiftLeft a n = a * Nat.pow 2 n
  | 0, a => by
    change a = a * 1
    omega
  | n + 1, a => by
    have hStep : Nat.shiftLeft a (n + 1) = Nat.shiftLeft (2 * a) n := rfl
    rw [hStep, shiftLeft_eq_mul_pow2 n (2 * a), nat_pow_succ,
        Nat.mul_comm 2 a, Nat.mul_assoc, Nat.mul_comm 2 (Nat.pow 2 n)]

private theorem shiftLeft_one_eq_pow2 (n : Nat) :
    Nat.shiftLeft 1 n = Nat.pow 2 n := by
  rw [shiftLeft_eq_mul_pow2 n 1, Nat.one_mul]

private theorem leadingZerosFrom_spec (bits : Nat) :
    ∀ n : Nat, 0 < bits → bits < Nat.pow 2 n →
      leadingZerosFrom bits n < n ∧
      Nat.pow 2 (n - 1 - leadingZerosFrom bits n) ≤ bits ∧
      bits < Nat.pow 2 (n - leadingZerosFrom bits n)
  | 0, hPos, hLt => by
    have : Nat.pow 2 0 = 1 := rfl
    omega
  | n + 1, hPos, hLt => by
    have hPow : Nat.pow 2 (n + 1) = Nat.pow 2 n * 2 := nat_pow_succ 2 n
    have hShift : Nat.shiftRight bits n = bits / Nat.pow 2 n :=
      shiftRight_eq_div_pow2 bits n
    have hDivLt : bits / Nat.pow 2 n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (nat_two_pow_pos n)]
      omega
    cases hCmp : Nat.blt bits (Nat.pow 2 n) with
    | true =>
      have hBitsLt : bits < Nat.pow 2 n := (nat_blt_iff bits (Nat.pow 2 n)).mp hCmp
      have hDivZero : bits / Nat.pow 2 n = 0 := Nat.div_eq_of_lt hBitsLt
      have hLandZero : Nat.land (Nat.shiftRight bits n) 1 = 0 := by
        rw [hShift, hDivZero]; rfl
      have hLz : leadingZerosFrom bits (n + 1) = 1 + leadingZerosFrom bits n := by
        change (if Nat.beq (Nat.land (Nat.shiftRight bits n) 1) 1 = true then 0
          else 1 + leadingZerosFrom bits n) = 1 + leadingZerosFrom bits n
        rw [hLandZero]
        rfl
      have ih := leadingZerosFrom_spec bits n hPos hBitsLt
      rw [hLz]
      refine ⟨by omega, ?_, ?_⟩
      · have hIdx : n + 1 - 1 - (1 + leadingZerosFrom bits n) =
            n - 1 - leadingZerosFrom bits n := by omega
        rw [hIdx]
        exact ih.2.1
      · have hIdx : n + 1 - (1 + leadingZerosFrom bits n) =
            n - leadingZerosFrom bits n := by omega
        rw [hIdx]
        exact ih.2.2
    | false =>
      have hBitsGe : Nat.pow 2 n ≤ bits := (nat_blt_false_iff bits (Nat.pow 2 n)).mp hCmp
      have hDivGe1 : 1 ≤ bits / Nat.pow 2 n := by
        have hDM := Nat.div_add_mod bits (Nat.pow 2 n)
        have hModLt := Nat.mod_lt bits (nat_two_pow_pos n)
        cases hQ : bits / Nat.pow 2 n with
        | zero =>
          rw [hQ, Nat.mul_zero, Nat.zero_add] at hDM
          omega
        | succ _ => omega
      have hDivOne : bits / Nat.pow 2 n = 1 := by omega
      have hLandOne : Nat.land (Nat.shiftRight bits n) 1 = 1 := by
        rw [hShift, hDivOne]; rfl
      have hLz : leadingZerosFrom bits (n + 1) = 0 := by
        change (if Nat.beq (Nat.land (Nat.shiftRight bits n) 1) 1 = true then 0
          else 1 + leadingZerosFrom bits n) = 0
        rw [hLandOne]
        rfl
      rw [hLz]
      refine ⟨by omega, ?_, ?_⟩
      · have hIdx : n + 1 - 1 - 0 = n := by omega
        rw [hIdx]
        exact hBitsGe
      · have hIdx : n + 1 - 0 = n + 1 := by omega
        rw [hIdx]
        exact hLt

private theorem land_pow2_eq_zero_of_lt {k phase : Nat}
    (h : phase < Nat.pow 2 k) : Nat.land (Nat.pow 2 k) phase = 0 := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_land, testBit_two_pow, zero_testBit]
  cases hEq : decide (k = i) with
  | false => rfl
  | true =>
    have hki : k = i := of_decide_eq_true hEq
    subst hki
    rw [testBit_eq_false_of_lt h]
    rfl

private theorem lor_pow2_eq_add_of_lt {k phase : Nat}
    (h : phase < Nat.pow 2 k) : Nat.lor (Nat.pow 2 k) phase = Nat.pow 2 k + phase := by
  have hSum := lor_add_land (Nat.pow 2 k) phase
  rw [land_pow2_eq_zero_of_lt h, Nat.add_zero] at hSum
  exact hSum

private theorem xor_add_pow2_eq_of_lt {k phase : Nat}
    (h : phase < Nat.pow 2 k) :
    Nat.xor (Nat.pow 2 k + phase) (Nat.pow 2 k) = phase := by
  rw [← lor_pow2_eq_add_of_lt h]
  apply eq_of_testBit_eq
  intro i
  rw [testBit_xor, testBit_lor, testBit_two_pow]
  cases hEq : decide (k = i) with
  | false =>
    cases Nat.testBit phase i <;> rfl
  | true =>
    have hki : k = i := of_decide_eq_true hEq
    subst hki
    rw [testBit_eq_false_of_lt h]
    rfl

private theorem pow2_phase_unique {k1 k2 p1 p2 : Nat}
    (h1 : p1 < Nat.pow 2 k1) (h2 : p2 < Nat.pow 2 k2)
    (hEq : Nat.pow 2 k1 + p1 = Nat.pow 2 k2 + p2) :
    k1 = k2 ∧ p1 = p2 := by
  cases hLt1 : Nat.blt k1 k2 with
  | true =>
    have hk : k1 < k2 := (nat_blt_iff k1 k2).mp hLt1
    have hLe : Nat.pow 2 (k1 + 1) ≤ Nat.pow 2 k2 := pow2_le_pow2 hk
    have hSucc : Nat.pow 2 (k1 + 1) = Nat.pow 2 k1 * 2 := nat_pow_succ 2 k1
    omega
  | false =>
    have hGe1 : k2 ≤ k1 := (nat_blt_false_iff k1 k2).mp hLt1
    cases hLt2 : Nat.blt k2 k1 with
    | true =>
      have hk : k2 < k1 := (nat_blt_iff k2 k1).mp hLt2
      have hLe : Nat.pow 2 (k2 + 1) ≤ Nat.pow 2 k1 := pow2_le_pow2 hk
      have hSucc : Nat.pow 2 (k2 + 1) = Nat.pow 2 k2 * 2 := nat_pow_succ 2 k2
      omega
    | false =>
      have hGe2 : k1 ≤ k2 := (nat_blt_false_iff k2 k1).mp hLt2
      have hkEq : k1 = k2 := by omega
      subst hkEq
      exact ⟨rfl, by omega⟩

/-! ## Part 2: Scalar & BitVec Helpers -/

private theorem bv128_toNat_ofNat {n : Nat} (h : n < Nat.pow 2 128) :
    (BitVec.ofNat 128 n).toNat = n := by
  change Nat.mod n (Nat.pow 2 128) = n
  exact nat_mod_eq_of_lt h

private theorem pow2_64_lt_128 : Nat.pow 2 64 < Nat.pow 2 128 :=
  pow2_lt_pow2 (by decide : 64 < 128)

private theorem pow2_32_lt_64 : Nat.pow 2 32 < Nat.pow 2 64 :=
  pow2_lt_pow2 (by decide : 32 < 64)

private theorem truncateBits_isize_ofNat {n : Nat} (h : n < Nat.pow 2 64) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply truncateBits_of_toNat_lt
  rw [bv128_toNat_ofNat (Nat.lt_trans h pow2_64_lt_128)]
  exact h

private theorem truncateBits_i32_ofNat {n : Nat} (h : n < Nat.pow 2 32) :
    truncateBits .i32 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply truncateBits_of_toNat_lt
  rw [bv128_toNat_ofNat (Nat.lt_trans (Nat.lt_trans h pow2_32_lt_64) pow2_64_lt_128)]
  exact h

private theorem checkVal_usize {n : Nat} (h : n < Nat.pow 2 64) :
    checkVal (Spec.usizeVal n) (.int .isize false) = true := by
  unfold checkVal Val.ty? Spec.usizeVal ScalarVal.wf
  dsimp only
  rw [truncateBits_isize_ofNat h, beq_self_eq_true]
  rfl

private theorem checkValV2_usize {n : Nat} (h : n < Nat.pow 2 64) :
    checkValV2 (Spec.usizeVal n) (.int .isize false) = true :=
  checkVal_usize h

private theorem checkVal_u32 {n : Nat} (h : n < Nat.pow 2 32) :
    checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 n⟩) (.int .i32 false) = true := by
  unfold checkVal Val.ty? ScalarVal.wf
  dsimp only
  rw [truncateBits_i32_ofNat h, beq_self_eq_true]
  rfl

private theorem checkValV2_nonZeroUsize {n : Nat}
    (hPos : 0 < n) (hLt : n < Nat.pow 2 64) :
    checkValV2 (Spec.usizeVal n) (.nonZero .isize false) = true := by
  unfold checkValV2 Spec.usizeVal
  dsimp only
  rw [show checkVal (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩) (.int .isize false) = true
    from checkVal_usize hLt]
  rw [bv128_toNat_ofNat (Nat.lt_trans hLt pow2_64_lt_128)]
  have hNe0 : Nat.beq n 0 = false := by
    cases n with
    | zero => omega
    | succ _ => rfl
  rw [hNe0]
  rfl

private theorem checkValV2_optNonZero_some {n : Nat}
    (hPos : 0 < n) (hLt : n < Nat.pow 2 64) :
    checkValV2 (.adtVal 1 (.tuple [Spec.usizeVal n])) Captured.ty_4 = true := by
  dsimp only [checkValV2, Captured.ty_4, Captured.ty_3, Captured.ty_2,
    checkValV2Nth, checkValV2List]
  rw [checkValV2_nonZeroUsize hPos hLt]
  rfl

private theorem checkValV2_ty0 {a p : Nat}
    (haPos : 0 < a) (haLt : a < Nat.pow 2 64) (hpLt : p < Nat.pow 2 64) :
    checkValV2 (.tuple [Spec.usizeVal a, Spec.usizeVal p]) Captured.ty_0 = true := by
  dsimp only [checkValV2, Captured.ty_0, checkValV2List]
  rw [checkValV2_nonZeroUsize haPos haLt,
      show checkValV2 (Spec.usizeVal p) (.int .isize false) = true from checkVal_usize hpLt]
  rfl

private theorem checkValV2_ty1_elim {args : List Val}
    (h : checkArgsMatchV2 args [Captured.ty_1] = true) :
    ∃ encSv : ScalarVal,
      args = [.tuple [.scalar encSv]] ∧
      encSv = ⟨.isize, false, BitVec.ofNat 128 encSv.bits.toNat⟩ ∧
      0 < encSv.bits.toNat ∧
      encSv.bits.toNat < Nat.pow 2 64 := by
  cases args with
  | nil => cases h
  | cons v rest =>
    cases rest with
    | cons _ _ =>
      dsimp only [checkArgsMatchV2] at h
      rw [Bool.and_false] at h
      cases h
    | nil =>
      dsimp only [checkArgsMatchV2] at h
      have hv : checkValV2 v Captured.ty_1 = true := bool_and_left h
      cases v with
      | tuple fs =>
        cases fs with
        | nil => dsimp only [checkValV2, Captured.ty_1, checkValV2List] at hv; cases hv
        | cons f0 frest =>
          cases frest with
          | cons _ _ =>
            dsimp only [checkValV2, Captured.ty_1, checkValV2List] at hv
            rw [Bool.and_false] at hv; cases hv
          | nil =>
            dsimp only [checkValV2, Captured.ty_1, checkValV2List] at hv
            have hf0 : checkValV2 f0 (.nonZero .isize false) = true := bool_and_left hv
            cases f0 with
            | scalar sv =>
              dsimp only [checkValV2] at hf0
              have hChk : checkVal (.scalar sv) (.int .isize false) = true := bool_and_left hf0
              have hNz : (!Nat.beq sv.bits.toNat 0) = true := bool_and_right hf0
              have hNe0 : Nat.beq sv.bits.toNat 0 = false := bool_not_true_eq_false hNz
              have hPos : 0 < sv.bits.toNat := by
                cases hT : sv.bits.toNat with
                | zero => rw [hT] at hNe0; cases hNe0
                | succ _ => omega
              unfold checkVal Val.ty? at hChk
              dsimp only at hChk
              cases hWf : sv.wf with
              | false => rw [hWf] at hChk; cases hChk
              | true =>
                rw [hWf] at hChk
                unfold MirTy.beq at hChk
                have hW : sv.width = .isize := by
                  have hWb := bool_and_left hChk
                  cases hw : sv.width <;> rw [hw] at hWb <;> first | rfl | cases hWb
                have hS : sv.signed = false := by
                  have hSb := bool_and_right hChk
                  cases hs : sv.signed <;> rw [hs] at hSb <;> first | rfl | cases hSb
                unfold ScalarVal.wf at hWf
                have hTrunc : truncateBits sv.width sv.bits = sv.bits := eq_of_beq hWf
                rw [hW] at hTrunc
                have hLt : sv.bits.toNat < Nat.pow 2 64 := by
                  have hToNat : (truncateBits .isize sv.bits).toNat = sv.bits.toNat :=
                    congrArg BitVec.toNat hTrunc
                  rw [toNat_truncateBits] at hToNat
                  rw [← hToNat]
                  exact nat_mod_lt _ (nat_two_pow_pos 64)
                have hSvEq : sv = ⟨.isize, false, BitVec.ofNat 128 sv.bits.toNat⟩ := by
                  cases sv with
                  | mk sw ss sb =>
                    dsimp only at hW hS hLt
                    subst hW; subst hS
                    congr 1
                    apply bitVec_eq_of_toNat_eq
                    exact (bv128_toNat_ofNat (Nat.lt_trans hLt pow2_64_lt_128)).symm
                exact ⟨sv, rfl, hSvEq, hPos, hLt⟩
            | _ =>
              try (dsimp only [checkValV2] at hf0)
              try cases hf0
              all_goals (rename_i o; cases o <;> cases hf0)
      | _ =>
        try (dsimp only [checkValV2, Captured.ty_1] at hv)
        try cases hv
        all_goals (rename_i o; cases o <;> cases hv)

/-! ## Part 3: Operation & CoreCall Evaluators -/

private theorem evalIntToIntCast_u32_to_usize {lz : Nat} (h : lz < Nat.pow 2 32) :
    evalIntToIntCast (.scalar ⟨.i32, false, BitVec.ofNat 128 lz⟩) (.int .isize false) =
      .ok (Spec.usizeVal lz) := by
  unfold evalIntToIntCast intLikeBits Spec.usizeVal
  change (match some (truncateBits .i32 (BitVec.ofNat 128 lz)).toNat with
    | none => Except.error FaultKind.unsupported
    | some bits => Except.ok (Val.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 bits)⟩)) =
    Except.ok (Val.scalar ⟨.isize, false, BitVec.ofNat 128 lz⟩)
  dsimp only
  rw [truncateBits_i32_ofNat h,
      bv128_toNat_ofNat (Nat.lt_trans (Nat.lt_trans h pow2_32_lt_64) pow2_64_lt_128),
      truncateBits_isize_ofNat (Nat.lt_trans h pow2_32_lt_64)]

private theorem evalBinOp_sub_usize {a b : Nat} (hab : b ≤ a) (ha : a < Nat.pow 2 64) :
    evalBinOp .sub (Spec.usizeVal a) (Spec.usizeVal b) = .ok (Spec.usizeVal (a - b)) := by
  have hb : b < Nat.pow 2 64 := Nat.lt_of_le_of_lt hab ha
  have hSubLt : a - b < Nat.pow 2 64 := by omega
  have hDecA : decodeScalar ⟨.isize, false, BitVec.ofNat 128 a⟩ = Int.ofNat a := by
    rw [decodeScalar_unsigned_of_lt (by rw [bv128_toNat_ofNat (Nat.lt_trans ha pow2_64_lt_128)]; exact ha),
        bv128_toNat_ofNat (Nat.lt_trans ha pow2_64_lt_128)]
  have hDecB : decodeScalar ⟨.isize, false, BitVec.ofNat 128 b⟩ = Int.ofNat b := by
    rw [decodeScalar_unsigned_of_lt (by rw [bv128_toNat_ofNat (Nat.lt_trans hb pow2_64_lt_128)]; exact hb),
        bv128_toNat_ofNat (Nat.lt_trans hb pow2_64_lt_128)]
  unfold evalBinOp Spec.usizeVal
  dsimp only
  rw [ite_bool_false (by rfl), ite_bool_false (by rfl), hDecA, hDecB]
  unfold evalArithOp
  dsimp only
  rw [ite_bool_false (by rfl), ite_bool_false (by rfl)]
  have hSub : (Int.ofNat a - Int.ofNat b) = Int.ofNat (a - b) := (Int.ofNat_sub hab).symm
  rw [hSub, truncateScalar_unsigned_eq]
  dsimp only
  rw [ite_bool_false (by rw [show BinOp.sub.isUnchecked = false from rfl, Bool.and_false]),
      ite_bool_false (by rfl)]
  have hBv : bvOfInt 128 (Int.ofNat (a - b)) = BitVec.ofNat 128 (a - b) := by
    apply bitVec_eq_of_toNat_eq
    rw [bvOfInt_ofNat_toNat, bv128_toNat_ofNat (Nat.lt_trans hSubLt pow2_64_lt_128)]
    exact nat_mod_eq_of_lt (Nat.lt_trans hSubLt pow2_64_lt_128)
  rw [hBv, truncateBits_isize_ofNat hSubLt]

private theorem evalBinOp_shl_one_usize {sh : Nat} (hSh : sh < 64) :
    evalBinOp .shl (Spec.usizeVal 1) (Spec.usizeVal sh) =
      .ok (Spec.usizeVal (Nat.pow 2 sh)) := by
  have h1Lt : 1 < Nat.pow 2 64 := by decide
  have hShLt : sh < Nat.pow 2 64 := Nat.lt_trans hSh (by decide : 64 < Nat.pow 2 64)
  have hPowLt : Nat.pow 2 sh < Nat.pow 2 64 := pow2_lt_pow2 hSh
  have hDec1 : decodeScalar ⟨.isize, false, BitVec.ofNat 128 1⟩ = Int.ofNat 1 := by
    rw [decodeScalar_unsigned_of_lt (by rw [bv128_toNat_ofNat (Nat.lt_trans h1Lt pow2_64_lt_128)]; exact h1Lt),
        bv128_toNat_ofNat (Nat.lt_trans h1Lt pow2_64_lt_128)]
  have hDecSh : decodeScalar ⟨.isize, false, BitVec.ofNat 128 sh⟩ = Int.ofNat sh := by
    rw [decodeScalar_unsigned_of_lt (by rw [bv128_toNat_ofNat (Nat.lt_trans hShLt pow2_64_lt_128)]; exact hShLt),
        bv128_toNat_ofNat (Nat.lt_trans hShLt pow2_64_lt_128)]
  unfold evalBinOp Spec.usizeVal
  dsimp only
  rw [ite_bool_true (by rfl), hDec1, hDecSh]
  unfold evalShiftOp
  rw [show IntWidth.isize.bitWidth = 64 from rfl, intEmod_ofNat, nat_mod_eq_of_lt hSh]
  change (match truncateScalar .isize false (Int.ofNat (Nat.shiftLeft 1 sh)) with
    | Except.error k => Except.error k
    | Except.ok (res, _) =>
      if ((Int.ofNat sh != Int.ofNat sh) && BinOp.shl.isUnchecked) = true then
        Except.error FaultKind.undefined
      else Except.ok (Val.scalar res)) =
    Except.ok (Val.scalar ⟨.isize, false, BitVec.ofNat 128 (Nat.pow 2 sh)⟩)
  rw [shiftLeft_one_eq_pow2, truncateScalar_unsigned_eq]
  dsimp only
  rw [ite_bool_false (by rw [show BinOp.shl.isUnchecked = false from rfl, Bool.and_false])]
  have hBv : bvOfInt 128 (Int.ofNat (Nat.pow 2 sh)) = BitVec.ofNat 128 (Nat.pow 2 sh) := by
    apply bitVec_eq_of_toNat_eq
    rw [bvOfInt_ofNat_toNat, bv128_toNat_ofNat (Nat.lt_trans hPowLt pow2_64_lt_128)]
    exact nat_mod_eq_of_lt (Nat.lt_trans hPowLt pow2_64_lt_128)
  rw [hBv, truncateBits_isize_ofNat hPowLt]

private theorem evalBinOp_xor_usize {a b : Nat}
    (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .bitXor (Spec.usizeVal a) (Spec.usizeVal b) =
      .ok (Spec.usizeVal (Nat.xor a b)) := by
  have hXorLt : Nat.xor a b < Nat.pow 2 64 := xor_lt_two_pow ha hb
  unfold evalBinOp bvXor Spec.usizeVal
  dsimp only
  rw [ite_bool_false (by rfl), ite_bool_false (by rfl),
      truncateBits_isize_ofNat ha, truncateBits_isize_ofNat hb,
      bv128_toNat_ofNat (Nat.lt_trans ha pow2_64_lt_128),
      bv128_toNat_ofNat (Nat.lt_trans hb pow2_64_lt_128),
      truncateBits_isize_ofNat hXorLt]

private theorem execCoreCall_nonZeroGet {m : MemoryState} {n : Nat}
    (hPos : 0 < n) (hLt : n < Nat.pow 2 64) :
    execCoreCallWithMemOutcome m (.nonZeroGet .isize false)
      [(.nonZero .isize false, Spec.usizeVal n)] (.int .isize false) =
      .ok (Spec.usizeVal n) m := by
  unfold execCoreCallWithMemOutcome execCoreContractOpOutcome execCoreContractOpInfallible
    CoreCallOutcome.ofExcept Spec.usizeVal
  dsimp only
  rw [ite_bool_false (by rfl),
      ite_bool_false (by
        rw [show checkValV2 (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩) (.nonZero .isize false) = true
          from checkValV2_nonZeroUsize hPos hLt]; rfl)]

private theorem execCoreCall_leadingZeros {m : MemoryState} {n : Nat}
    (hLt : n < Nat.pow 2 64) :
    execCoreCallWithMemOutcome m (.numLeadingZeros .isize false)
      [(.int .isize false, Spec.usizeVal n)] (.int .i32 false) =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 (leadingZerosFrom n 64)⟩) m := by
  have hLzLe : leadingZerosFrom n 64 ≤ 64 := by
    have hGen : ∀ k : Nat, leadingZerosFrom n k ≤ k := by
      intro k
      induction k with
      | zero => exact Nat.le_refl 0
      | succ k ih =>
        unfold leadingZerosFrom
        split
        · exact Nat.zero_le _
        · omega
    exact hGen 64
  have hLzLt32 : leadingZerosFrom n 64 < Nat.pow 2 32 :=
    Nat.lt_of_le_of_lt hLzLe (by decide : 64 < Nat.pow 2 32)
  unfold execCoreCallWithMemOutcome execCoreContractOpOutcome execCoreContractOpInfallible
    CoreCallOutcome.ofExcept Spec.usizeVal
  dsimp only
  rw [ite_bool_false (by rfl),
      show IntWidth.isize.bitWidth = 64 from rfl,
      truncateBits_isize_ofNat hLt,
      bv128_toNat_ofNat (Nat.lt_trans hLt pow2_64_lt_128),
      truncateBits_i32_ofNat hLzLt32]

private theorem execCoreCall_nonZeroNew_pos {m : MemoryState} {n : Nat}
    (hPos : 0 < n) (hLt : n < Nat.pow 2 64) :
    execCoreCallWithMemOutcome m (.nonZeroNew .isize false)
      [(.int .isize false, Spec.usizeVal n)] Captured.ty_4 =
      .ok (.adtVal 1 (.tuple [Spec.usizeVal n])) m := by
  unfold execCoreCallWithMemOutcome execCoreContractOpOutcome execCoreContractOpInfallible
    CoreCallOutcome.ofExcept Spec.usizeVal
  dsimp only [Captured.ty_4, Captured.ty_3, Captured.ty_2]
  rw [ite_bool_false (by rfl), ite_bool_false (by decide),
      ite_bool_false (by
        rw [show checkVal (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩) (.int .isize false) = true
          from checkVal_usize hLt]; rfl)]
  rw [bv128_toNat_ofNat (Nat.lt_trans hLt pow2_64_lt_128)]
  have hNe0 : Nat.beq n 0 = false := by
    cases n with
    | zero => omega
    | succ _ => rfl
  rw [ite_bool_false hNe0]

/-! ## Part 4: Shared Stepping Proof for `components` (`body_0`) Above Arbitrary Callers -/

private theorem components_runsTo
    (p : Program)
    (hBody0 : Trusted.MirSemantics.getElem? p.bodies 0 = some Captured.body_0)
    (enc : Nat) (hPos : 0 < enc) (hLt : enc < Nat.pow 2 64)
    (retDst? : Option Place) (retTarget? : Option BasicBlockId)
    (callers : List FrameState) (cm : CallerMemory) (m : MemoryState) :
    let shift := 63 - leadingZerosFrom enc 64
    let align := Nat.pow 2 shift
    let phase := enc - align
    RunsToV2 p
      (stackStateV2
        ({ frameV2 0 0 0 (initLocalsLoop Captured.body_0
            [.tuple [Spec.usizeVal enc]] 0 Captured.body_0.locals) with
          retDst? := retDst?, retTarget? := retTarget? } :: callers)
        cm m)
      (stackStateV2
        ({ frameV2 0 8 15
            [.immediate (some (.tuple [Spec.usizeVal align, Spec.usizeVal phase])),
             .immediate (some (.tuple [Spec.usizeVal enc])),
             .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .dead, .dead, .immediate none, .dead, .immediate none,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead] with
          retDst? := retDst?, retTarget? := retTarget? } :: callers)
        cm m) := by
  have hSpec := leadingZerosFrom_spec enc 64 hPos hLt
  let lz := leadingZerosFrom enc 64
  have hLzLt64 : lz < 64 := hSpec.1
  have hLzLt32 : lz < Nat.pow 2 32 := Nat.lt_trans hLzLt64 (by decide : 64 < Nat.pow 2 32)
  have hLzLt64Pow : lz < Nat.pow 2 64 := Nat.lt_trans hLzLt32 pow2_32_lt_64
  let shift := 63 - lz
  have hShiftLt64 : shift < 64 := by omega
  have hShiftLtPow : shift < Nat.pow 2 64 :=
    Nat.lt_trans hShiftLt64 (by decide : 64 < Nat.pow 2 64)
  let align := Nat.pow 2 shift
  have hAlignPos : 0 < align := nat_two_pow_pos shift
  have hAlignLt : align < Nat.pow 2 64 := pow2_lt_pow2 hShiftLt64
  have hAlignLe : align ≤ enc := hSpec.2.1
  have hEncLt2Align : enc < Nat.pow 2 (64 - lz) := hSpec.2.2
  have hSuccIdx : 64 - lz = shift + 1 := by omega
  rw [hSuccIdx, nat_pow_succ] at hEncLt2Align
  let phase := enc - align
  have hPhaseLtAlign : phase < align := by omega
  have hPhaseLt64 : phase < Nat.pow 2 64 := Nat.lt_trans hPhaseLtAlign hAlignLt
  have hXorEq : Nat.xor enc align = phase := by
    have hEq := xor_add_pow2_eq_of_lt hPhaseLtAlign
    rw [show align + phase = enc by omega] at hEq
    exact hEq
  have hEncChk : checkValV2 (Spec.usizeVal enc) (.int .isize false) = true :=
    checkVal_usize hLt
  have hEncNzChk : checkValV2 (Spec.usizeVal enc) (.nonZero .isize false) = true :=
    checkValV2_nonZeroUsize hPos hLt
  have hLzU32Chk : checkValV2 (.scalar ⟨.i32, false, BitVec.ofNat 128 lz⟩) (.int .i32 false) = true :=
    checkVal_u32 hLzLt32
  have hLzUsizeChk : checkValV2 (Spec.usizeVal lz) (.int .isize false) = true :=
    checkVal_usize hLzLt64Pow
  have hShiftChk : checkValV2 (Spec.usizeVal shift) (.int .isize false) = true :=
    checkVal_usize hShiftLtPow
  have hAlignChk : checkValV2 (Spec.usizeVal align) (.int .isize false) = true :=
    checkVal_usize hAlignLt
  have hAlignNzChk : checkValV2 (Spec.usizeVal align) (.nonZero .isize false) = true :=
    checkValV2_nonZeroUsize hAlignPos hAlignLt
  have hOptChk : checkValV2 (.adtVal 1 (.tuple [Spec.usizeVal align])) Captured.ty_4 = true :=
    checkValV2_optNonZero_some hAlignPos hAlignLt
  have hPhaseChk : checkValV2 (Spec.usizeVal phase) (.int .isize false) = true :=
    checkVal_usize hPhaseLt64
  have hRetChk : checkValV2 (.tuple [Spec.usizeVal align, Spec.usizeVal phase]) Captured.ty_0 = true :=
    checkValV2_ty0 hAlignPos hAlignLt hPhaseLt64
  have hAct0 : ∀ b i l,
      activeFrameBody p
        { frameV2 0 b i l with retDst? := retDst?, retTarget? := retTarget? } =
      some Captured.body_0 := fun _ _ _ => hBody0
  have hLoc0 :
      initLocalsLoop Captured.body_0 [.tuple [Spec.usizeVal enc]] 0 Captured.body_0.locals =
        [.immediate none, .immediate (some (.tuple [Spec.usizeVal enc])),
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
         .dead, .dead, .dead, .immediate none, .dead, .immediate none,
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead] := rfl
  rw [hLoc0]
  -- bb0: stmts 0..7 + coreCall nonZeroGet -> bb1
  -- stmt 0: storageLive 2
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 1: storageLive 3
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 2: _3 := 64 - 1 = 63
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl
    (by
      change evalRvalueV2 _ _ _ _ _ _ = .ok (Spec.usizeVal 63, _, m)
      rfl)
    (writePlaceDestV2_immediate_ok (checkValV2_usize (by decide : 63 < Nat.pow 2 64)) rfl rfl))
  -- stmts 3..6: storageLive 4, 5, 6, 7
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 7: _7 := copy _1.0
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok hEncNzChk rfl rfl))
  -- bb0 term: coreCall nonZeroGet [move _7] -> _6, goto bb1
  apply RunsToV2.step (evalStepV2_coreCall_contract_ok (hAct0 _ _ _) rfl rfl rfl rfl rfl rfl rfl
    (execCoreCall_nonZeroGet hPos hLt)
    (writePlaceV2_immediate_ok hEncChk rfl rfl))
  -- bb1: stmt 0: storageDead 7
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- bb1 term: coreCall numLeadingZeros [move _6] -> _5, goto bb2
  apply RunsToV2.step (evalStepV2_coreCall_contract_ok (hAct0 _ _ _) rfl rfl rfl rfl rfl rfl rfl
    (execCoreCall_leadingZeros hLt)
    (writePlaceV2_immediate_ok hLzU32Chk rfl rfl))
  -- bb2: stmt 0: storageDead 6
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 1: _4 := cast intToInt (move _5) usize
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl
    (by
      change (match evalIntToIntCast (.scalar ⟨.i32, false, BitVec.ofNat 128 lz⟩) (.int .isize false) with
        | Except.error k => Except.error k
        | Except.ok res => Except.ok (res, _, m)) = Except.ok (Spec.usizeVal lz, _, m)
      rw [evalIntToIntCast_u32_to_usize hLzLt32])
    (writePlaceDestV2_immediate_ok hLzUsizeChk rfl rfl))
  -- stmt 2: storageDead 5
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 3: _2 := move _3 - move _4 = 63 - lz = shift
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl
    (by
      change (match evalBinOp .sub (Spec.usizeVal 63) (Spec.usizeVal lz) with
        | Except.error k => Except.error k
        | Except.ok res => Except.ok (res, _, m)) = Except.ok (Spec.usizeVal shift, _, m)
      rw [evalBinOp_sub_usize (by omega : lz ≤ 63) (by decide : 63 < Nat.pow 2 64)])
    (writePlaceDestV2_immediate_ok hShiftChk rfl rfl))
  -- stmts 4..7: storageDead 4, 3; storageLive 8, 9
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 8: _9 := copy _2
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok hShiftChk rfl rfl))
  -- stmt 9: _8 := 1usize << move _9 = align
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl
    (by
      change (match evalBinOp .shl (Spec.usizeVal 1) (Spec.usizeVal shift) with
        | Except.error k => Except.error k
        | Except.ok res => Except.ok (res, _, m)) = Except.ok (Spec.usizeVal align, _, m)
      rw [evalBinOp_shl_one_usize hShiftLt64])
    (writePlaceDestV2_immediate_ok hAlignChk rfl rfl))
  -- stmts 10..13: storageDead 9; storageLive 10, 11, 12
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 14: _12 := copy _8
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok hAlignChk rfl rfl))
  -- bb2 term: coreCall nonZeroNew [move _12] -> _11, goto bb3
  apply RunsToV2.step (evalStepV2_coreCall_contract_ok (hAct0 _ _ _) rfl rfl rfl rfl rfl rfl rfl
    (execCoreCall_nonZeroNew_pos hAlignPos hAlignLt)
    (writePlaceV2_immediate_ok hOptChk rfl rfl))
  -- bb3: stmt 0: storageDead 12; stmt 1: nop
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 2: _13 := discriminant(_11) = 1isize
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (by decide) rfl rfl))
  -- bb3 term: switchInt (move _13) [(0,5),(1,6)] 4 -> bb6
  apply RunsToV2.step (evalStepV2_term_callers (hAct0 _ _ _) rfl rfl rfl
    (.inr ⟨_, _, rfl⟩) rfl)
  -- bb6: stmt 0: storageLive 14
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 1: _14 := copy _11.downcast(1).0
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok hAlignNzChk rfl rfl))
  -- stmt 2: _10 := copy _14
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok hAlignNzChk rfl rfl))
  -- stmts 3..7: storageDead 14, 11; storageLive 17, 18, 19
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 8: _19 := copy _1.0
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok hEncNzChk rfl rfl))
  -- bb6 term: coreCall nonZeroGet [move _19] -> _18, goto bb7
  apply RunsToV2.step (evalStepV2_coreCall_contract_ok (hAct0 _ _ _) rfl rfl rfl rfl rfl rfl rfl
    (execCoreCall_nonZeroGet hPos hLt)
    (writePlaceV2_immediate_ok hEncChk rfl rfl))
  -- bb7: stmts 0..2: storageDead 19; storageLive 20, 21
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 3: _21 := copy _10
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok hAlignNzChk rfl rfl))
  -- bb7 term: coreCall nonZeroGet [move _21] -> _20, goto bb8
  apply RunsToV2.step (evalStepV2_coreCall_contract_ok (hAct0 _ _ _) rfl rfl rfl rfl rfl rfl rfl
    (execCoreCall_nonZeroGet hAlignPos hAlignLt)
    (writePlaceV2_immediate_ok hAlignChk rfl rfl))
  -- bb8: stmt 0: storageDead 21
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 1: _17 := move _18 ^ move _20 = phase
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl
    (by
      change (match evalBinOp .bitXor (Spec.usizeVal enc) (Spec.usizeVal align) with
        | Except.error k => Except.error k
        | Except.ok res => Except.ok (res, _, m)) = Except.ok (Spec.usizeVal phase, _, m)
      rw [evalBinOp_xor_usize hLt hAlignLt, hXorEq])
    (writePlaceDestV2_immediate_ok hPhaseChk rfl rfl))
  -- stmts 2..4: storageDead 20, 18; storageLive 22
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 5: _22 := copy _10
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok hAlignNzChk rfl rfl))
  -- stmt 6: storageLive 23
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  -- stmt 7: _23 := copy _17
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok hPhaseChk rfl rfl))
  -- stmt 8: _0 := aggregateStruct ty_0 [move _22, move _23]
  apply RunsToV2.step (evalStepV2_assign_local_callers (hAct0 _ _ _) rfl rfl rfl
    (by
      change (if (!typedArgsMatchV2
          [(.nonZero .isize false, Spec.usizeVal align), (.int .isize false, Spec.usizeVal phase)]
          [.nonZero .isize false, .int .isize false] ||
          !checkValV2List [Spec.usizeVal align, Spec.usizeVal phase]
            [.nonZero .isize false, .int .isize false]) = true then
        Except.error FaultKind.unsupported
      else Except.ok (Val.tuple [Spec.usizeVal align, Spec.usizeVal phase], _, m)) =
        Except.ok (Val.tuple [Spec.usizeVal align, Spec.usizeVal phase], _, m)
      rw [ite_bool_false (by
        change (!true || !checkValV2 (.tuple [Spec.usizeVal align, Spec.usizeVal phase]) Captured.ty_0) = false
        rw [hRetChk]; rfl)])
    (writePlaceDestV2_immediate_ok hRetChk rfl rfl))
  -- stmts 9..14: storageDead 23, 22, 17, 10, 8, 2
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  apply RunsToV2.step (evalStepV2_stmt_callers (hAct0 _ _ _) rfl rfl rfl)
  exact .refl _

/-! ## Part 5: Body 0 (`components`) & Body 1 (`align`) Correctness -/

private theorem body0_runs (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    match q.args with
    | [.tuple [.scalar encSv]] =>
      let shift := 63 - leadingZerosFrom encSv.bits.toNat 64
      let align := Nat.pow 2 shift
      let phase := encSv.bits.toNat - align
      Spec.isPowerOfTwo64 align ∧
      phase < align ∧
      align + phase = encSv.bits.toNat ∧
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      Spec.returnsExactly Captured.program 0 q
        (.returned ⟨.tuple [Spec.usizeVal align, Spec.usizeVal phase], q.callerMem⟩)
    | _ => False := by
  let ⟨hCM, hMatch, _, _, _⟩ := hValid
  let ⟨encSv, hArgs, hSvEq, hPos, hLt⟩ := checkValV2_ty1_elim hMatch
  rw [hArgs]
  dsimp only
  let enc := encSv.bits.toNat
  let lz := leadingZerosFrom enc 64
  let shift := 63 - lz
  let align := Nat.pow 2 shift
  let phase := enc - align
  have hSpec := leadingZerosFrom_spec enc 64 hPos hLt
  have hLzLt64 : lz < 64 := hSpec.1
  have hShiftLt64 : shift < 64 := by omega
  have hAlignLe : align ≤ enc := hSpec.2.1
  have hEncLt : enc < Nat.pow 2 (64 - lz) := hSpec.2.2
  have hSuccIdx : 64 - lz = shift + 1 := by omega
  rw [hSuccIdx, nat_pow_succ] at hEncLt
  have hPhaseLt : phase < align := by omega
  have hSum : align + phase = enc := by omega
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid
  have hArgsVal : q.args = [.tuple [Spec.usizeVal enc]] := by
    rw [hArgs, hSvEq]; rfl
  rw [hArgsVal] at hInit
  let out : TerminalOut :=
    .returned ⟨.tuple [Spec.usizeVal align, Spec.usizeVal phase], q.callerMem⟩
  have hRuns : RunsV2 (entryProgForBody Captured.program 0) (fun o => o = out)
      (stateV2
        (frameV2 0 0 0 (initLocalsLoop Captured.body_0 [.tuple [Spec.usizeVal enc]]
          0 Captured.body_0.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    apply runsToV2_runsV2
      (components_runsTo (entryProgForBody Captured.program 0) rfl
        enc hPos hLt none none [] q.callerMem (entryMemoryWithCaller q.callerMem))
    exact runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      rfl
  have ⟨hWf, hBeh⟩ := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨⟨shift, hShiftLt64, rfl⟩, hPhaseLt, hSum, hWf, hBeh, hWf, ?_⟩
  intro o ho
  exact behaviorV2_eq_of_runsV2 hInit hRuns ho

private theorem body1_runs (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    match q.args with
    | [.tuple [.scalar encSv]] =>
      let shift := 63 - leadingZerosFrom encSv.bits.toNat 64
      let align := Nat.pow 2 shift
      Spec.isPowerOfTwo64 align ∧
      align ≤ encSv.bits.toNat ∧
      encSv.bits.toNat - align < align ∧
      WellFormedV2 (entryProgForBody Captured.program 1) q ∧
      Spec.returnsExactly Captured.program 1 q
        (.returned ⟨Spec.usizeVal align, q.callerMem⟩)
    | _ => False := by
  let ⟨hCM, hMatch, _, _, _⟩ := hValid
  let ⟨encSv, hArgs, hSvEq, hPos, hLt⟩ := checkValV2_ty1_elim hMatch
  rw [hArgs]
  dsimp only
  let enc := encSv.bits.toNat
  let lz := leadingZerosFrom enc 64
  let shift := 63 - lz
  let align := Nat.pow 2 shift
  let phase := enc - align
  have hSpec := leadingZerosFrom_spec enc 64 hPos hLt
  have hLzLt64 : lz < 64 := hSpec.1
  have hShiftLt64 : shift < 64 := by omega
  have hAlignPos : 0 < align := nat_two_pow_pos shift
  have hAlignLt : align < Nat.pow 2 64 := pow2_lt_pow2 hShiftLt64
  have hAlignLe : align ≤ enc := hSpec.2.1
  have hEncLt : enc < Nat.pow 2 (64 - lz) := hSpec.2.2
  have hSuccIdx : 64 - lz = shift + 1 := by omega
  rw [hSuccIdx, nat_pow_succ] at hEncLt
  have hPhaseLt : phase < align := by omega
  have hPhaseLt64 : phase < Nat.pow 2 64 := Nat.lt_trans hPhaseLt hAlignLt
  have hEncTy1Chk : checkValV2 (.tuple [Spec.usizeVal enc]) Captured.ty_1 = true := by
    dsimp only [checkValV2, Captured.ty_1, checkValV2List]
    rw [checkValV2_nonZeroUsize hPos hLt]
    rfl
  have hAlignNzChk : checkValV2 (Spec.usizeVal align) (.nonZero .isize false) = true :=
    checkValV2_nonZeroUsize hAlignPos hAlignLt
  have hRetChk : checkValV2 (.tuple [Spec.usizeVal align, Spec.usizeVal phase]) Captured.ty_0 = true :=
    checkValV2_ty0 hAlignPos hAlignLt hPhaseLt64
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid
  have hArgsVal : q.args = [.tuple [Spec.usizeVal enc]] := by
    rw [hArgs, hSvEq]; rfl
  rw [hArgsVal] at hInit
  let p1 := entryProgForBody Captured.program 1
  let m0 := entryMemoryWithCaller q.callerMem
  let out : TerminalOut := .returned ⟨Spec.usizeVal align, q.callerMem⟩
  have hRuns : RunsV2 p1 (fun o => o = out)
      (stateV2
        (frameV2 1 0 0 (initLocalsLoop Captured.body_1 [.tuple [Spec.usizeVal enc]]
          0 Captured.body_1.locals))
        q.callerMem m0) := by
    -- bb0 stmt 0: storageLive 2
    apply runsV2_step (evalStepV2_stmt_callers (p := p1) (callers := []) rfl rfl rfl rfl)
    -- bb0 stmt 1: storageLive 3
    apply runsV2_step (evalStepV2_stmt_callers (p := p1) (callers := []) rfl rfl rfl rfl)
    -- bb0 stmt 2: _3 := copy _1
    apply runsV2_step (evalStepV2_assign_local_callers (p := p1) (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hEncTy1Chk rfl rfl))
    -- bb0 term: call 0 [move _3] -> _2, continue at bb1
    apply runsV2_step (evalStepV2_call_ok_imm (p := p1) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl rfl
      (by
        change checkArgsMatchV2 [.tuple [Spec.usizeVal enc]] [Captured.ty_1] = true
        dsimp only [checkArgsMatchV2]
        rw [hEncTy1Chk]; rfl)
      rfl rfl rfl rfl rfl rfl)
    -- callee body_0 runs to bb8 return_
    apply runsToV2_runsV2
      (components_runsTo p1 rfl enc hPos hLt (some ⟨2, []⟩) (some 1) _ q.callerMem m0)
    -- return from body_0 to caller body_1 bb1
    apply runsV2_step (evalStepV2_return_call_ok (p := p1) (rest := [])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (writePlaceV2_immediate_ok hRetChk rfl rfl))
    -- bb1 stmt 0: storageDead 3
    apply runsV2_step (evalStepV2_stmt_callers (p := p1) (callers := []) rfl rfl rfl rfl)
    -- bb1 stmt 1: _0 := copy _2.0
    apply runsV2_step (evalStepV2_assign_local_callers (p := p1) (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hAlignNzChk rfl rfl))
    -- bb1 stmt 2: storageDead 2
    apply runsV2_step (evalStepV2_stmt_callers (p := p1) (callers := []) rfl rfl rfl rfl)
    -- bb1 term: return_
    exact runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      rfl
  have ⟨hWf, hBeh⟩ := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨⟨shift, hShiftLt64, rfl⟩, hAlignLe, hPhaseLt, hWf, hBeh, hWf, ?_⟩
  intro o ho
  exact behaviorV2_eq_of_runsV2 hInit hRuns ho

/-! ## Part 6: Top-Level `UnitTheoremV2` Proof -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · -- BodyVerifiedV2 for every body in Captured.program
    intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      refine ⟨rfl, by decide, ?_⟩
      intro q hValid _
      have hCor := body0_runs q hValid
      let ⟨_, hArgs, _, _, _⟩ := checkValV2_ty1_elim hValid.2.1
      rw [hArgs] at hCor
      exact hCor.2.2.2.1
    | succ defId' =>
      cases defId' with
      | zero =>
        change some Captured.body_1 = some body at hBody
        cases hBody
        refine ⟨rfl, by decide, ?_⟩
        intro q hValid _
        have hCor := body1_runs q hValid
        let ⟨_, hArgs, _, _, _⟩ := checkValV2_ty1_elim hValid.2.1
        rw [hArgs] at hCor
        exact hCor.2.2.2.1
      | succ _ =>
        change none = some body at hBody
        cases hBody
  · -- Spec.property: componentsSpec ∧ alignSpec
    constructor
    · -- componentsSpec
      refine ⟨by decide, rfl, rfl, ?_, ?_⟩
      · intro q hValid
        have hCor := body0_runs q hValid
        let ⟨encSv, hArgs, _, _, _⟩ := checkValV2_ty1_elim hValid.2.1
        rw [hArgs] at hCor ⊢
        exact ⟨_, _, hCor.1, hCor.2.1, hCor.2.2.1, hCor.2.2.2.2⟩
      · intro align phase q ⟨k, hk, hAlignEq⟩ hPhaseLt
        subst hAlignEq
        have hLor : Nat.lor (Nat.pow 2 k) phase = Nat.pow 2 k + phase :=
          lor_pow2_eq_add_of_lt hPhaseLt
        refine ⟨hLor, ?_⟩
        intro hValid hArgs
        have hCor := body0_runs q hValid
        rw [hArgs] at hCor
        dsimp only [Spec.usizeVal] at hCor
        have hEncLt64 : Nat.pow 2 k + phase < Nat.pow 2 64 := by
          have hLe : Nat.pow 2 (k + 1) ≤ Nat.pow 2 64 := pow2_le_pow2 hk
          have hSucc : Nat.pow 2 (k + 1) = Nat.pow 2 k * 2 := nat_pow_succ 2 k
          omega
        have hToNat : (BitVec.ofNat 128 (Nat.lor (Nat.pow 2 k) phase)).toNat =
            Nat.pow 2 k + phase := by
          rw [hLor]
          exact bv128_toNat_ofNat (Nat.lt_trans hEncLt64 pow2_64_lt_128)
        let ⟨k', _, hPowEq⟩ := hCor.1
        rw [hToNat] at hPowEq
        have hSum : Nat.pow 2 k' + (Nat.pow 2 k + phase - Nat.pow 2 k') =
            Nat.pow 2 k + phase := by
          have hS := hCor.2.2.1
          rw [hToNat, hPowEq] at hS
          exact hS
        have hP2 : Nat.pow 2 k + phase - Nat.pow 2 k' < Nat.pow 2 k' := by
          have hP := hCor.2.1
          rw [hToNat, hPowEq] at hP
          exact hP
        have ⟨hkEq, _⟩ := pow2_phase_unique hP2 hPhaseLt hSum
        have hAlignEq' : Nat.pow 2 (63 - leadingZerosFrom (Nat.pow 2 k + phase) 64) =
            Nat.pow 2 k := by
          rw [hPowEq, hkEq]
        have hRet := hCor.2.2.2.2
        rw [hToNat, hAlignEq', show Nat.pow 2 k + phase - Nat.pow 2 k = phase by omega] at hRet
        exact hRet
    · -- alignSpec
      refine ⟨by decide, rfl, rfl, ?_, ?_⟩
      · intro q hValid
        have hCor := body1_runs q hValid
        let ⟨encSv, hArgs, _, _, _⟩ := checkValV2_ty1_elim hValid.2.1
        rw [hArgs] at hCor ⊢
        exact ⟨_, hCor.1, hCor.2.1, hCor.2.2.1, hCor.2.2.2.2⟩
      · intro align phase q ⟨k, hk, hAlignEq⟩ hPhaseLt hValid hArgs
        subst hAlignEq
        have hLor : Nat.lor (Nat.pow 2 k) phase = Nat.pow 2 k + phase :=
          lor_pow2_eq_add_of_lt hPhaseLt
        have hCor := body1_runs q hValid
        rw [hArgs] at hCor
        dsimp only [Spec.usizeVal] at hCor
        have hEncLt64 : Nat.pow 2 k + phase < Nat.pow 2 64 := by
          have hLe : Nat.pow 2 (k + 1) ≤ Nat.pow 2 64 := pow2_le_pow2 hk
          have hSucc : Nat.pow 2 (k + 1) = Nat.pow 2 k * 2 := nat_pow_succ 2 k
          omega
        have hToNat : (BitVec.ofNat 128 (Nat.lor (Nat.pow 2 k) phase)).toNat =
            Nat.pow 2 k + phase := by
          rw [hLor]
          exact bv128_toNat_ofNat (Nat.lt_trans hEncLt64 pow2_64_lt_128)
        let ⟨k', _, hPowEq⟩ := hCor.1
        rw [hToNat] at hPowEq
        have hLe' : Nat.pow 2 k' ≤ Nat.pow 2 k + phase := by
          have hL := hCor.2.1
          rw [hToNat, hPowEq] at hL
          exact hL
        have hP2 : Nat.pow 2 k + phase - Nat.pow 2 k' < Nat.pow 2 k' := by
          have hP := hCor.2.2.1
          rw [hToNat, hPowEq] at hP
          exact hP
        have hSum : Nat.pow 2 k' + (Nat.pow 2 k + phase - Nat.pow 2 k') =
            Nat.pow 2 k + phase := by omega
        have ⟨hkEq, _⟩ := pow2_phase_unique hP2 hPhaseLt hSum
        have hAlignEq' : Nat.pow 2 (63 - leadingZerosFrom (Nat.pow 2 k + phase) 64) =
            Nat.pow 2 k := by
          rw [hPowEq, hkEq]
        have hRet := hCor.2.2.2.2
        rw [hToNat, hAlignEq'] at hRet
        exact hRet

end Proof
