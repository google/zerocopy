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
public import Init.SimpLemmas
public import Anneal.RepAlgebra.Core

public section

/-!
# Computable Alignment Rounding and Symbolic Alignment Soundness (`RoundUp`)

Zero-TCB, zero-axiom (`[]`) computable rounding evaluator `alignUp` paired with
`Anneal.RepAlgebra.{IsDvd, IsRoundUp}` equivalence, uniqueness, idempotence,
monotonicity, additive-shift laws, and universal base-address soundness and
completeness for `symbolicOffsetAlignOk`.

All definitions are computable (`0` `noncomputable`, `0` `._unsafe_rec`), and
every theorem compiles with zero axioms (`[]`).
-/

namespace Anneal.RepAlgebra

/-! ## Part I: Constructive `Nat` Order, Equality, Min/Max, and Powers of Two -/

/-- Constructive reflexivity of `Nat.beq` (`[]` zero axioms). -/
theorem natBeq_refl : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | n + 1 => natBeq_refl n

/-- Constructive soundness of `Nat.beq` (`[]` zero axioms). -/
theorem natEq_of_beq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEq_of_beq h)

/-- Constructive completeness of `Nat.beq` (`[]` zero axioms). -/
theorem natBeq_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h
  exact natBeq_refl a

/-- Constructive reflection equivalence `Nat.ble a b = true ↔ a ≤ b`
(`[]` zero axioms). -/
theorem natBle_iff_le : ∀ (a b : Nat), Nat.ble a b = true ↔ a ≤ b
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | _ + 1, 0 =>
    ⟨fun h => Bool.noConfusion h,
     fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  | a + 1, b + 1 => by
    have ih := natBle_iff_le a b
    exact ⟨fun h => Nat.succ_le_succ (ih.mp h),
           fun h => ih.mpr (Nat.le_of_succ_le_succ h)⟩

/-- Constructive reflection equivalence `Nat.blt a b = true ↔ a < b`
(`[]` zero axioms). -/
theorem natBlt_iff_lt (a b : Nat) : Nat.blt a b = true ↔ a < b :=
  natBle_iff_le (a + 1) b

/-- Constructive subtraction cancellation `a + (b - a) = b` for `a ≤ b`
(`[]` zero axioms). -/
theorem natSub_add_cancel : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b
  | 0, b, _ => by
    rw [Nat.zero_add, Nat.sub_zero]
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (natSub_add_cancel (Nat.le_of_succ_le_succ h))

/-- Constructive addition-subtraction cancellation `(a + b) - b = a`
(`[]` zero axioms). -/
theorem natAdd_sub_cancel (a : Nat) : ∀ b : Nat, a + b - b = a
  | 0 => rfl
  | b + 1 => by
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact natAdd_sub_cancel a b

/-- Computable maximum of two `Nat`s (`0` `._unsafe_rec`). -/
@[expose] def natMax (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

/-- Computable minimum of two `Nat`s (`0` `._unsafe_rec`). -/
@[expose] def natMin (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

/-- `Nat.ble a b = false` implies `b < a` (`[]` zero axioms). -/
theorem natLt_of_ble_false :
    ∀ {a b : Nat}, Nat.ble a b = false → b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_lt_succ _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (natLt_of_ble_false h)

private theorem natLe_of_ble_false {a b : Nat} (h : Nat.ble a b = false) :
    b ≤ a :=
  Nat.le_of_lt (natLt_of_ble_false h)

/-- `a ≤ natMax a b` (`[]` zero axioms). -/
theorem natMax_ge_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b with
  | true => exact (natBle_iff_le a b).mp h
  | false => exact Nat.le_refl a

/-- `b ≤ natMax a b` (`[]` zero axioms). -/
theorem natMax_ge_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false => exact natLe_of_ble_false h

/-- `natMax a b ≤ c` whenever `a ≤ c` and `b ≤ c` (`[]` zero axioms). -/
theorem natMax_le_of_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    natMax a b ≤ c := by
  unfold natMax
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

/-- `natMin a b ≤ a` (`[]` zero axioms). -/
theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  unfold natMin
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false => exact natLe_of_ble_false h

/-- `natMin a b ≤ b` (`[]` zero axioms). -/
theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  unfold natMin
  cases h : Nat.ble a b with
  | true => exact (natBle_iff_le a b).mp h
  | false => exact Nat.le_refl b

/-- Every power of two `Nat.pow 2 e` is strictly positive (`[]` zero axioms). -/
theorem pow2_pos (e : Nat) : 0 < Nat.pow 2 e :=
  Nat.pow_pos (Nat.zero_lt_succ 1)

/-! ## Part II: Constructive `IsDvd` Algebra -/

/-- Reflexivity of `IsDvd` (`[]` zero axioms). -/
theorem isDvd_refl (a : Nat) : IsDvd a a :=
  ⟨1, (Nat.mul_one a).symm⟩

/-- Every `Nat` divides `0` (`[]` zero axioms). -/
theorem isDvd_zero (a : Nat) : IsDvd a 0 :=
  ⟨0, (Nat.mul_zero a).symm⟩

/-- `1` divides every `Nat` (`[]` zero axioms). -/
theorem isDvd_one_left (n : Nat) : IsDvd 1 n :=
  ⟨n, (Nat.one_mul n).symm⟩

theorem natLe_of_add_le_add_left :
    ∀ {k a b : Nat}, k + a ≤ k + b → a ≤ b
  | 0, a, b, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | k + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact natLe_of_add_le_add_left (Nat.le_of_succ_le_succ h)

theorem natLe_of_add_le_add_right {a b k : Nat}
    (h : a + k ≤ b + k) : a ≤ b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact natLe_of_add_le_add_left h

private theorem natMul_assoc (a b : Nat) :
    ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, natMul_assoc a b c]

/-- Transitivity of `IsDvd` (`[]` zero axioms). -/
theorem isDvd_trans {a b c : Nat} (hab : IsDvd a b) (hbc : IsDvd b c) :
    IsDvd a c := by
  let ⟨k₁, hk₁⟩ := hab
  let ⟨k₂, hk₂⟩ := hbc
  refine ⟨k₁ * k₂, ?_⟩
  rw [hk₂, hk₁, natMul_assoc]

/-- `IsDvd` is closed under addition (`[]` zero axioms). -/
theorem isDvd_add {a b c : Nat} (hb : IsDvd a b) (hc : IsDvd a c) :
    IsDvd a (b + c) := by
  let ⟨k₁, hk₁⟩ := hb
  let ⟨k₂, hk₂⟩ := hc
  refine ⟨k₁ + k₂, ?_⟩
  rw [hk₁, hk₂, Nat.mul_add]

/-- `IsDvd` is closed under right multiplication (`[]` zero axioms). -/
theorem isDvd_mul_right {a b : Nat} (c : Nat) (h : IsDvd a b) :
    IsDvd a (b * c) := by
  let ⟨k, hk⟩ := h
  refine ⟨k * c, ?_⟩
  rw [hk, natMul_assoc]

/-- `IsDvd` is closed under left multiplication (`[]` zero axioms). -/
theorem isDvd_mul_left {a b : Nat} (c : Nat) (h : IsDvd a b) :
    IsDvd a (c * b) := by
  rw [Nat.mul_comm]
  exact isDvd_mul_right c h

/-- Any divisor of a positive `Nat` is at most that `Nat` (`[]` zero axioms). -/
theorem le_of_isDvd_pos {a b : Nat} (hb : 0 < b) (h : IsDvd a b) : a ≤ b := by
  let ⟨k, hk⟩ := h
  cases k with
  | zero =>
    rw [Nat.mul_zero] at hk
    subst hk
    exact False.elim (Nat.lt_irrefl 0 hb)
  | succ k' =>
    rw [hk, Nat.mul_succ]
    exact Nat.le_add_left a (a * k')

private theorem mul_sub_left_distrib_of_le (a c q : Nat) (h : c ≤ q) :
    a * c + a * (q - c) = a * q := by
  have hsub : c + (q - c) = q := natSub_add_cancel h
  rw [← Nat.mul_add, hsub]

/-- Additive cancellation for `IsDvd`: if `a ∣ b` and `a ∣ (d + b)`, then
`a ∣ d` (`[]` zero axioms). -/
theorem isDvd_cancel_right_add {a b d : Nat}
    (hb : IsDvd a b) (hsum : IsDvd a (d + b)) : IsDvd a d := by
  cases a with
  | zero =>
    let ⟨kb, hkb⟩ := hb
    let ⟨ks, hks⟩ := hsum
    rw [Nat.zero_mul] at hkb hks
    rw [hkb, Nat.add_zero] at hks
    exact ⟨0, hks⟩
  | succ a' =>
    have ha : 0 < a' + 1 := Nat.zero_lt_succ a'
    let ⟨kb, hkb⟩ := hb
    let ⟨ks, hks⟩ := hsum
    have hkb_le_ks : kb ≤ ks := by
      cases Nat.lt_or_ge ks kb with
      | inr hge => exact hge
      | inl hlt =>
        have h1 : (a' + 1) * (ks + 1) ≤ (a' + 1) * kb :=
          Nat.mul_le_mul_left (a' + 1) hlt
        rw [Nat.mul_succ, ← hks, ← hkb] at h1
        have h2 : b + (d + (a' + 1)) ≤ b + 0 := by
          rw [Nat.add_zero b, ← Nat.add_assoc b d (a' + 1), Nat.add_comm b d]
          exact h1
        have h3 : d + (a' + 1) ≤ 0 := natLe_of_add_le_add_left h2
        have ha0 : a' + 1 ≤ 0 := Nat.le_trans (Nat.le_add_left _ d) h3
        exact False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le ha ha0))
    have hsplit : (a' + 1) * ks = b + (a' + 1) * (ks - kb) := by
      rw [← mul_sub_left_distrib_of_le (a' + 1) kb ks hkb_le_ks, ← hkb]
    have hEqSum : b + d = b + (a' + 1) * (ks - kb) := by
      rw [Nat.add_comm b d, hks, hsplit]
    have hd_le : d ≤ (a' + 1) * (ks - kb) :=
      natLe_of_add_le_add_left (Nat.le_of_eq hEqSum)
    have hge_d : (a' + 1) * (ks - kb) ≤ d :=
      natLe_of_add_le_add_left (Nat.le_of_eq hEqSum.symm)
    exact ⟨ks - kb, Nat.le_antisymm hd_le hge_d⟩

private theorem pow2_add (e₁ : Nat) :
    ∀ e₂ : Nat, Nat.pow 2 (e₁ + e₂) = Nat.pow 2 e₁ * Nat.pow 2 e₂
  | 0 => by
    rw [Nat.add_zero]
    exact (Nat.mul_one (Nat.pow 2 e₁)).symm
  | e₂ + 1 => by
    rw [Nat.add_succ]
    change Nat.pow 2 (e₁ + e₂) * 2 = Nat.pow 2 e₁ * (Nat.pow 2 e₂ * 2)
    rw [pow2_add e₁ e₂, natMul_assoc]

/-- Monotonicity of power-of-two divisibility: `e₁ ≤ e₂ → 2^e₁ ∣ 2^e₂`
(`[]` zero axioms). -/
theorem isDvd_pow2_of_le {e₁ e₂ : Nat} (h : e₁ ≤ e₂) :
    IsDvd (Nat.pow 2 e₁) (Nat.pow 2 e₂) := by
  refine ⟨Nat.pow 2 (e₂ - e₁), ?_⟩
  rw [← pow2_add e₁ (e₂ - e₁), natSub_add_cancel h]

/-- Strict monotonicity of powers of two (`[]` zero axioms). -/
theorem pow2_lt_pow2_of_lt {e₁ e₂ : Nat} (h : e₁ < e₂) :
    Nat.pow 2 e₁ < Nat.pow 2 e₂ := by
  have hLeSucc : Nat.pow 2 (e₁ + 1) ≤ Nat.pow 2 e₂ :=
    le_of_isDvd_pos (pow2_pos e₂) (isDvd_pow2_of_le h)
  have hStep : Nat.pow 2 e₁ < Nat.pow 2 (e₁ + 1) := by
    change Nat.pow 2 e₁ < Nat.pow 2 e₁ * 2
    have hTwo : Nat.pow 2 e₁ * 2 = Nat.pow 2 e₁ + Nat.pow 2 e₁ := by
      rw [Nat.mul_succ, Nat.mul_one]
    rw [hTwo]
    exact Nat.add_le_add_left (pow2_pos e₁) (Nat.pow 2 e₁)
  exact Nat.lt_of_lt_of_le hStep hLeSucc

/-- Exponent order reflection from `2^e₁ ≤ 2^e₂` (`[]` zero axioms). -/
theorem le_of_pow2_le {e₁ e₂ : Nat}
    (h : Nat.pow 2 e₁ ≤ Nat.pow 2 e₂) : e₁ ≤ e₂ := by
  cases Nat.lt_or_ge e₂ e₁ with
  | inr hge => exact hge
  | inl hlt =>
    exact False.elim (Nat.not_le_of_lt (pow2_lt_pow2_of_lt hlt) h)

private theorem dite_true_of {p : Prop} {α : Type} {d : Decidable p}
    {t : p → α} {e : ¬ p → α} (hp : p) :
    (@dite α p d t e) = t hp := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hp hn

private theorem dite_false_of {p : Prop} {α : Type} {d : Decidable p}
    {t : p → α} {e : ¬ p → α} (hnp : ¬ p) :
    (@dite α p d t e) = e hnp := by
  cases d with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ => rfl

private theorem ite_true_of {p : Prop} {α : Type} {d : Decidable p}
    {t e : α} (hp : p) : (@ite α p d t e) = t := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hp hn

private theorem ite_false_of {p : Prop} {α : Type} {d : Decidable p}
    {t e : α} (hnp : ¬ p) : (@ite α p d t e) = e := by
  cases d with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ => rfl

private theorem natSub_lt_of_lt_succ {y x f : Nat}
    (hy : 0 < y) (hLe : y ≤ x) (hf : x < f + 1) : x - y < f :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hy hLe) hy)
    (Nat.le_of_lt_succ hf)

private theorem natDiv_go_add_modCore_go (y : Nat) (hy : 0 < y) :
    ∀ (fuel x : Nat) (hfuel : x < fuel),
      y * Nat.div.go y hy fuel x hfuel +
        Nat.modCore.go y hy fuel x hfuel = x
  | 0, _, hfuel => nomatch hfuel
  | f + 1, x, hfuel => by
    unfold Nat.div.go Nat.modCore.go
    change y * (if h : y ≤ x then
        Nat.div.go y hy f (x - y) (natSub_lt_of_lt_succ hy h hfuel) + 1
      else 0) +
      (if h : y ≤ x then
        Nat.modCore.go y hy f (x - y) (natSub_lt_of_lt_succ hy h hfuel)
      else x) = x
    cases Nat.decLe y x with
    | isFalse hNotLe =>
      rw [dite_false_of hNotLe, dite_false_of hNotLe,
        Nat.mul_zero, Nat.zero_add]
    | isTrue hLe =>
      have hSub : x - y < f := natSub_lt_of_lt_succ hy hLe hfuel
      rw [dite_true_of hLe, dite_true_of hLe]
      have ih := natDiv_go_add_modCore_go y hy f (x - y) hSub
      rw [Nat.mul_succ, Nat.add_assoc,
        Nat.add_comm y (Nat.modCore.go y hy f (x - y) hSub),
        ← Nat.add_assoc, ih, Nat.add_comm (x - y) y, natSub_add_cancel hLe]

/-- Constructive Euclidean identity `y * Nat.div x y + Nat.mod x y = x`
(`[]` zero axioms). -/
theorem natDiv_add_mod (x y : Nat) : y * Nat.div x y + Nat.mod x y = x := by
  cases y with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    cases x with
    | zero => rfl
    | succ n =>
      unfold Nat.mod Nat.modCore
      dsimp only
      rw [ite_true_of (Nat.zero_le (n + 1)), dite_false_of (Nat.lt_irrefl 0)]
  | succ y' =>
    have hy : 0 < y' + 1 := Nat.zero_lt_succ y'
    cases x with
    | zero =>
      unfold Nat.div Nat.mod
      dsimp only
      rw [dite_true_of hy]
      have hNotLe : ¬ (y' + 1 ≤ 0) := Nat.not_succ_le_zero y'
      have hGo0 :
          Nat.div.go (y' + 1) hy 1 0 (Nat.lt_succ_self 0) = 0 := by
        unfold Nat.div.go
        exact dite_false_of hNotLe
      rw [hGo0, Nat.mul_zero]
    | succ n =>
      unfold Nat.div Nat.mod Nat.modCore
      dsimp only
      rw [dite_true_of hy, dite_true_of hy]
      cases Nat.decLe (y' + 1) (n + 1) with
      | isTrue hOk =>
        rw [ite_true_of (p := y' + 1 ≤ n.succ) hOk]
        exact natDiv_go_add_modCore_go (y' + 1) hy (n + 2) (n + 1)
          (Nat.lt_succ_self (n + 1))
      | isFalse hNo =>
        rw [ite_false_of (p := y' + 1 ≤ n.succ) hNo]
        have hDiv0 :
            Nat.div.go (y' + 1) hy (n + 2) (n + 1)
              (Nat.lt_succ_self (n + 1)) = 0 := by
          unfold Nat.div.go
          exact dite_false_of hNo
        rw [hDiv0, Nat.mul_zero, Nat.zero_add]

private theorem natModCore_go_mul_self (a : Nat) (ha : 0 < a) :
    ∀ (fuel k : Nat) (hfuel : a * k < fuel),
      Nat.modCore.go a ha fuel (a * k) hfuel = 0
  | 0, _, hfuel => nomatch hfuel
  | f + 1, 0, hfuel => by
    unfold Nat.modCore.go
    have hNotLe : ¬ (a ≤ a * 0) := by
      rw [Nat.mul_zero]
      exact Nat.not_le_of_lt ha
    change (if h : a ≤ a * 0 then
        Nat.modCore.go a ha f (a * 0 - a) (natSub_lt_of_lt_succ ha h hfuel)
      else a * 0) = 0
    rw [dite_false_of hNotLe, Nat.mul_zero]
  | f + 1, k + 1, hfuel => by
    unfold Nat.modCore.go
    have hLe : a ≤ a * (k + 1) := by
      rw [Nat.mul_succ]
      exact Nat.le_add_left a (a * k)
    have hSubEq : a * (k + 1) - a = a * k := by
      rw [Nat.mul_succ]
      exact natAdd_sub_cancel (a * k) a
    have hSubLt : a * (k + 1) - a < f := natSub_lt_of_lt_succ ha hLe hfuel
    change (if h : a ≤ a * (k + 1) then
        Nat.modCore.go a ha f (a * (k + 1) - a)
          (natSub_lt_of_lt_succ ha h hfuel)
      else a * (k + 1)) = 0
    rw [dite_true_of hLe]
    have hCast :
        ∀ (m : Nat) (hm : m < f),
          m = a * k → Nat.modCore.go a ha f m hm = 0 := by
      intro m hm hEq
      subst hEq
      exact natModCore_go_mul_self a ha f k hm
    exact hCast (a * (k + 1) - a) hSubLt hSubEq

/-- `IsDvd a b` implies `Nat.mod b a = 0` (`[]` zero axioms). -/
theorem natMod_eq_zero_of_isDvd {a b : Nat} (h : IsDvd a b) :
    Nat.mod b a = 0 := by
  let ⟨k, hk⟩ := h
  rw [hk]
  cases a with
  | zero =>
    rw [Nat.zero_mul]
  | succ a' =>
    have ha : 0 < a' + 1 := Nat.zero_lt_succ a'
    cases k with
    | zero =>
      rw [Nat.mul_zero]
      rfl
    | succ k' =>
      have hMulPos : ∃ n : Nat, (a' + 1) * (k' + 1) = n + 1 :=
        ⟨(a' + 1) * k' + a', rfl⟩
      let ⟨n, hn⟩ := hMulPos
      have hLe : a' + 1 ≤ n + 1 := by
        rw [← hn, Nat.mul_succ]
        exact Nat.le_add_left (a' + 1) ((a' + 1) * k')
      rw [hn]
      unfold Nat.mod Nat.modCore
      dsimp only
      rw [ite_true_of hLe, dite_true_of ha]
      have hCast :
          ∀ (m : Nat) (hm : m < m + 1),
            m = (a' + 1) * (k' + 1) →
            Nat.modCore.go (a' + 1) ha (m + 1) m hm = 0 := by
        intro m hm hEq
        subst hEq
        exact natModCore_go_mul_self (a' + 1) ha _ (k' + 1) hm
      exact hCast (n + 1) (Nat.lt_succ_self (n + 1)) hn.symm

/-- `Nat.mod b a = 0` implies `IsDvd a b` (`[]` zero axioms). -/
theorem isDvd_of_natMod_eq_zero {a b : Nat} (h : Nat.mod b a = 0) :
    IsDvd a b := by
  refine ⟨Nat.div b a, ?_⟩
  have hDiv : a * Nat.div b a + Nat.mod b a = b := natDiv_add_mod b a
  rw [h, Nat.add_zero] at hDiv
  exact hDiv.symm

/-! ## Part III: ZST Geometry Bounds and Symbolic Alignment Legality -/

private theorem eq_zero_of_le_zero : ∀ {n : Nat}, n ≤ 0 → n = 0
  | 0, _ => rfl
  | _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)

/-- Uniform zero-sized bound (`[]` zero axioms): when `g.extent = 0`,
`ValidGeometry g` forces every addressable designator offset to equal `0`. -/
theorem validGeometry_zst_offset_eq_zero {D : Type} {g : Geometry D}
    (hZst : g.extent = 0) (hg : ValidGeometry g)
    {d : D} {off : Nat} (hOff : g.offsetOf d = some off) :
    off = 0 := by
  have hLe : off ≤ g.extent := hg.offsetsInBounds d off hOff
  rw [hZst] at hLe
  exact eq_zero_of_le_zero hLe

/-- Any zero-sized geometry assigning a positive offset `k + 1` violates
`ValidGeometry` (`[]` zero axioms). -/
theorem not_validGeometry_zst_pos_offset {D : Type} {g : Geometry D}
    (hZst : g.extent = 0) {d : D} {k : Nat}
    (hOff : g.offsetOf d = some (k + 1)) :
    ¬ ValidGeometry g := by
  intro hg
  have hZero : k + 1 = 0 := validGeometry_zst_offset_eq_zero hZst hg hOff
  exact Nat.noConfusion hZero

/-- `sizedGeometry` satisfies `ValidGeometry` unconditionally (`[]` axioms). -/
theorem sizedGeometry_valid (size alignLog2 : Nat) :
    ValidGeometry (sizedGeometry size alignLog2) :=
  ⟨fun e _ _ => Empty.elim e⟩

/-- Erasing designators preserves `RustTypeValidGeometry` (`[]` axioms). -/
theorem eraseDesignators_rustTypeValid {D : Type}
    {typeMaxUnits maxAlignLog2 : Nat} {g : Geometry D}
    (h : RustTypeValidGeometry typeMaxUnits maxAlignLog2 g) :
    RustTypeValidGeometry typeMaxUnits maxAlignLog2 g.eraseDesignators :=
  ⟨sizedGeometry_valid g.extent g.alignLog2,
   h.alignDivSize, h.sizeBounded, h.alignBounded⟩

/-- Symbolic declaration-alignment legality: accessing at alignment
`2^accessAlignLog2` inside storage declared with alignment `2^declAlignLog2`
requires `accessAlignLog2 ≤ declAlignLog2`, independent of any concrete
bump-allocator base address. -/
@[expose] def symbolicDeclAlignOk (declAlignLog2 accessAlignLog2 : Nat) :
    Bool :=
  Nat.ble accessAlignLog2 declAlignLog2

/-- Symbolic allocation-relative alignment legality: checks both
`accessAlignLog2 ≤ declAlignLog2` and `relOff % 2^accessAlignLog2 == 0`. -/
@[expose] def symbolicOffsetAlignOk
    (declAlignLog2 relOff accessAlignLog2 : Nat) : Bool :=
  symbolicDeclAlignOk declAlignLog2 accessAlignLog2 &&
    Nat.beq (Nat.mod relOff (Nat.pow 2 accessAlignLog2)) 0

/-- Concrete raw-address alignment check `addr % 2^accessAlignLog2 == 0`.
Sound only when `addr` is not artificially over-aligned by a fixed-stride
bump allocator; see `symbolicOffsetAlignOk_iff_all_aligned_bases`. -/
@[expose] def concreteAddrAligned (addr accessAlignLog2 : Nat) : Bool :=
  Nat.beq (Nat.mod addr (Nat.pow 2 accessAlignLog2)) 0

/-- Constructive base-address counterexample witness when
`symbolicOffsetAlignOk declAlignLog2 relOff accessAlignLog2 = false`: chooses
`0` if `relOff` itself is misaligned, or `2^declAlignLog2` if `relOff` is
aligned yet `declAlignLog2 < accessAlignLog2`. -/
@[expose] def misalignedBaseWitness
    (declAlignLog2 relOff accessAlignLog2 : Nat) : Nat :=
  if Nat.beq (Nat.mod relOff (Nat.pow 2 accessAlignLog2)) 0 then
    Nat.pow 2 declAlignLog2
  else
    0

/-- `concreteAddrAligned addr e = true ↔ IsDvd (2^e) addr` (`[]` axioms). -/
theorem concreteAddrAligned_iff_isDvd (addr e : Nat) :
    concreteAddrAligned addr e = true ↔ IsDvd (Nat.pow 2 e) addr := by
  unfold concreteAddrAligned
  exact ⟨fun h => isDvd_of_natMod_eq_zero (natEq_of_beq h),
         fun h => natBeq_of_eq (natMod_eq_zero_of_isDvd h)⟩

/-- Exact characterization of symbolic alignment (`[]` zero axioms):
`symbolicOffsetAlignOk declAlignLog2 relOff accessAlignLog2 = true` holds iff
`(baseAddr + relOff)` is aligned to `2^accessAlignLog2` across *every*
`2^declAlignLog2`-aligned concrete base address `baseAddr`. -/
theorem symbolicOffsetAlignOk_iff_all_aligned_bases
    (declAlignLog2 relOff accessAlignLog2 : Nat) :
    symbolicOffsetAlignOk declAlignLog2 relOff accessAlignLog2 = true ↔
      ∀ baseAddr : Nat,
        IsDvd (Nat.pow 2 declAlignLog2) baseAddr →
        IsDvd (Nat.pow 2 accessAlignLog2) (baseAddr + relOff) := by
  unfold symbolicOffsetAlignOk symbolicDeclAlignOk
  constructor
  · intro h baseAddr hBase
    cases hBle : Nat.ble accessAlignLog2 declAlignLog2 with
    | false =>
      rw [hBle] at h
      exact Bool.noConfusion h
    | true =>
      rw [hBle] at h
      have hLe : accessAlignLog2 ≤ declAlignLog2 :=
        (natBle_iff_le accessAlignLog2 declAlignLog2).mp hBle
      have hDvdBase : IsDvd (Nat.pow 2 accessAlignLog2) baseAddr :=
        isDvd_trans (isDvd_pow2_of_le hLe) hBase
      have hDvdOff : IsDvd (Nat.pow 2 accessAlignLog2) relOff :=
        isDvd_of_natMod_eq_zero (natEq_of_beq h)
      exact isDvd_add hDvdBase hDvdOff
  · intro hAll
    have hAt0 : IsDvd (Nat.pow 2 accessAlignLog2) (0 + relOff) :=
      hAll 0 (isDvd_zero _)
    rw [Nat.zero_add] at hAt0
    have hMod0 : Nat.mod relOff (Nat.pow 2 accessAlignLog2) = 0 :=
      natMod_eq_zero_of_isDvd hAt0
    have hAtDecl :
        IsDvd (Nat.pow 2 accessAlignLog2)
          (Nat.pow 2 declAlignLog2 + relOff) :=
      hAll (Nat.pow 2 declAlignLog2) (isDvd_refl _)
    have hDvdDecl :
        IsDvd (Nat.pow 2 accessAlignLog2) (Nat.pow 2 declAlignLog2) :=
      isDvd_cancel_right_add hAt0 hAtDecl
    have hPowLe : Nat.pow 2 accessAlignLog2 ≤ Nat.pow 2 declAlignLog2 :=
      le_of_isDvd_pos (pow2_pos declAlignLog2) hDvdDecl
    have hExpLe : accessAlignLog2 ≤ declAlignLog2 := le_of_pow2_le hPowLe
    rw [(natBle_iff_le accessAlignLog2 declAlignLog2).mpr hExpLe,
      natBeq_of_eq hMod0]
    rfl

/-- Explicit refutation witness (`[]` zero axioms): whenever
`symbolicOffsetAlignOk declAlignLog2 relOff accessAlignLog2 = false`,
`misalignedBaseWitness` produces an ABI-legal `2^declAlignLog2`-aligned base
address `b` at which `concreteAddrAligned (b + relOff) accessAlignLog2` is
`false`. -/
theorem misalignedBaseWitness_refutes
    {declAlignLog2 relOff accessAlignLog2 : Nat}
    (hFail :
      symbolicOffsetAlignOk declAlignLog2 relOff accessAlignLog2 = false) :
    let b := misalignedBaseWitness declAlignLog2 relOff accessAlignLog2
    IsDvd (Nat.pow 2 declAlignLog2) b ∧
      concreteAddrAligned (b + relOff) accessAlignLog2 = false := by
  dsimp only [misalignedBaseWitness]
  cases hMod : Nat.beq (Nat.mod relOff (Nat.pow 2 accessAlignLog2)) 0 with
  | false =>
    change IsDvd (Nat.pow 2 declAlignLog2) 0 ∧
      concreteAddrAligned (0 + relOff) accessAlignLog2 = false
    rw [Nat.zero_add]
    exact ⟨isDvd_zero _, hMod⟩
  | true =>
    change IsDvd (Nat.pow 2 declAlignLog2) (Nat.pow 2 declAlignLog2) ∧
      concreteAddrAligned (Nat.pow 2 declAlignLog2 + relOff) accessAlignLog2 =
        false
    refine ⟨isDvd_refl _, ?_⟩
    cases hConc :
        concreteAddrAligned
          (Nat.pow 2 declAlignLog2 + relOff) accessAlignLog2 with
    | false => rfl
    | true =>
      have hDvdSum :
          IsDvd (Nat.pow 2 accessAlignLog2)
            (Nat.pow 2 declAlignLog2 + relOff) :=
        (concreteAddrAligned_iff_isDvd _ _).mp hConc
      have hDvdOff : IsDvd (Nat.pow 2 accessAlignLog2) relOff :=
        isDvd_of_natMod_eq_zero (natEq_of_beq hMod)
      have hDvdDecl :
          IsDvd (Nat.pow 2 accessAlignLog2) (Nat.pow 2 declAlignLog2) :=
        isDvd_cancel_right_add hDvdOff hDvdSum
      have hExpLe : accessAlignLog2 ≤ declAlignLog2 :=
        le_of_pow2_le (le_of_isDvd_pos (pow2_pos declAlignLog2) hDvdDecl)
      unfold symbolicOffsetAlignOk symbolicDeclAlignOk at hFail
      rw [(natBle_iff_le _ _).mpr hExpLe, hMod] at hFail
      exact Bool.noConfusion hFail

/-! ## Part IV: Computable `alignUp` and `IsRoundUp` Laws -/

/-- Computable alignment-rounding evaluator (`0` `._unsafe_rec`): returns `0`
when `a = 0` and `⌊(n + (a - 1)) / a⌋ * a` otherwise. -/
@[expose] def alignUp (n a : Nat) : Nat :=
  match Nat.beq a 0 with
  | true => 0
  | false => Nat.div (n + (a - 1)) a * a

private theorem natBeq_zero_false_of_pos {a : Nat} (ha : 0 < a) :
    Nat.beq a 0 = false := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 ha)
  | succ _ => rfl

/-- `alignUp n a` is always a multiple of `a` (`[]` zero axioms). -/
theorem alignUp_dvd (n a : Nat) : IsDvd a (alignUp n a) := by
  unfold alignUp
  cases h : Nat.beq a 0 with
  | true =>
    have ha := natEq_of_beq h
    subst ha
    exact ⟨0, rfl⟩
  | false =>
    exact ⟨Nat.div (n + (a - 1)) a, Nat.mul_comm _ _⟩

/-- For positive `a`, `n ≤ alignUp n a` (`[]` zero axioms). -/
theorem alignUp_ge {n a : Nat} (ha : 0 < a) : n ≤ alignUp n a := by
  unfold alignUp
  rw [natBeq_zero_false_of_pos ha]
  dsimp only
  have hdiv :
      n + (a - 1) =
        Nat.div (n + (a - 1)) a * a + Nat.mod (n + (a - 1)) a := by
    rw [Nat.mul_comm]
    exact (natDiv_add_mod (n + (a - 1)) a).symm
  have hmod_lt : Nat.mod (n + (a - 1)) a < a := Nat.mod_lt (n + (a - 1)) ha
  have hmod_le : Nat.mod (n + (a - 1)) a ≤ a - 1 := by
    cases a with
    | zero => exact False.elim (Nat.lt_irrefl 0 ha)
    | succ _ => exact Nat.le_of_lt_succ hmod_lt
  have hsum : n + (a - 1) ≤ Nat.div (n + (a - 1)) a * a + (a - 1) :=
    Nat.le_trans (Nat.le_of_eq hdiv) (Nat.add_le_add_left hmod_le _)
  exact natLe_of_add_le_add_right hsum

/-- Minimality of `alignUp`: any multiple `m` of positive `a` with `n ≤ m`
satisfies `alignUp n a ≤ m` (`[]` zero axioms). -/
theorem alignUp_minimal {n a m : Nat} (ha : 0 < a)
    (hDvd : IsDvd a m) (hLe : n ≤ m) : alignUp n a ≤ m := by
  unfold alignUp
  rw [natBeq_zero_false_of_pos ha]
  dsimp only
  let ⟨k, hk⟩ := hDvd
  have hm : m = k * a := by rw [hk, Nat.mul_comm]
  let q := Nat.div (n + (a - 1)) a
  have hqa_le : q * a ≤ n + (a - 1) := by
    have hdiv : q * a + Nat.mod (n + (a - 1)) a = n + (a - 1) := by
      rw [Nat.mul_comm]
      exact natDiv_add_mod (n + (a - 1)) a
    have h1 : q * a ≤ q * a + Nat.mod (n + (a - 1)) a := Nat.le_add_right _ _
    rw [hdiv] at h1
    exact h1
  have hbound : q * a ≤ k * a + (a - 1) := by
    have h2 : n + (a - 1) ≤ k * a + (a - 1) := by
      rw [← hm]
      exact Nat.add_le_add_right hLe (a - 1)
    exact Nat.le_trans hqa_le h2
  cases Nat.lt_or_ge k q with
  | inr hqk =>
    rw [hm]
    exact Nat.mul_le_mul_right a hqk
  | inl hkq =>
    have hk1 : (k + 1) * a ≤ q * a := Nat.mul_le_mul_right a hkq
    rw [Nat.succ_mul] at hk1
    have hcontra : k * a + a ≤ k * a + (a - 1) := Nat.le_trans hk1 hbound
    have ha_le : a ≤ a - 1 := natLe_of_add_le_add_left hcontra
    cases a with
    | zero => exact False.elim (Nat.lt_irrefl 0 ha)
    | succ a' => exact False.elim (Nat.not_succ_le_self a' ha_le)

/-- `alignUp n a` satisfies declarative `IsRoundUp n a` for every positive `a`
(`[]` zero axioms). -/
theorem alignUp_isRoundUp {n a : Nat} (ha : 0 < a) :
    IsRoundUp n a (alignUp n a) :=
  ⟨ha, alignUp_dvd n a, alignUp_ge ha,
   fun _ hm hle => alignUp_minimal ha hm hle⟩

/-- Uniqueness of `IsRoundUp` (`[]` zero axioms). -/
theorem isRoundUp_unique {n a r₁ r₂ : Nat}
    (h₁ : IsRoundUp n a r₁) (h₂ : IsRoundUp n a r₂) : r₁ = r₂ :=
  Nat.le_antisymm (h₁.minimal r₂ h₂.dvd h₂.ge) (h₂.minimal r₁ h₁.dvd h₁.ge)

/-- `alignUp 0 a = 0` for all `a : Nat` (`[]` zero axioms). -/
theorem alignUp_zero_left (a : Nat) : alignUp 0 a = 0 := by
  cases a with
  | zero => rfl
  | succ a' =>
    have ha : 0 < a' + 1 := Nat.zero_lt_succ a'
    exact isRoundUp_unique (alignUp_isRoundUp ha)
      ⟨ha, isDvd_zero (a' + 1), Nat.zero_le 0, fun _ _ _ => Nat.zero_le _⟩

/-- `alignUp n 1 = n` for all `n : Nat` (`[]` zero axioms). -/
theorem alignUp_one_right (n : Nat) : alignUp n 1 = n :=
  isRoundUp_unique (alignUp_isRoundUp (Nat.zero_lt_succ 0))
    ⟨Nat.zero_lt_succ 0, isDvd_one_left n, Nat.le_refl n, fun _ _ h => h⟩

/-- Idempotence `alignUp (alignUp n a) a = alignUp n a` (`[]` zero axioms). -/
theorem alignUp_idemp (n a : Nat) : alignUp (alignUp n a) a = alignUp n a := by
  cases a with
  | zero => rfl
  | succ a' =>
    have ha : 0 < a' + 1 := Nat.zero_lt_succ a'
    exact isRoundUp_unique (alignUp_isRoundUp ha)
      ⟨ha, alignUp_dvd n (a' + 1), Nat.le_refl _, fun _ _ h => h⟩

/-- Monotonicity of `alignUp` in its first argument (`[]` zero axioms). -/
theorem alignUp_mono {n₁ n₂ a : Nat} (hLe : n₁ ≤ n₂) :
    alignUp n₁ a ≤ alignUp n₂ a := by
  cases a with
  | zero => exact Nat.le_refl 0
  | succ a' =>
    have ha : 0 < a' + 1 := Nat.zero_lt_succ a'
    exact alignUp_minimal ha (alignUp_dvd n₂ (a' + 1))
      (Nat.le_trans hLe (alignUp_ge ha))

/-- Rounding an already-aligned value `n` is the identity (`[]` zero axioms). -/
theorem alignUp_eq_self_of_dvd {n a : Nat} (ha : 0 < a) (hDvd : IsDvd a n) :
    alignUp n a = n :=
  isRoundUp_unique (alignUp_isRoundUp ha)
    ⟨ha, hDvd, Nat.le_refl n, fun _ _ h => h⟩

/-- Additive shift by a multiple of `a`:
`alignUp (c * a + k) a = c * a + alignUp k a` (`[]` zero axioms). -/
theorem alignUp_add_mul_left (k c a : Nat) (ha : 0 < a) :
    alignUp (c * a + k) a = c * a + alignUp k a := by
  refine isRoundUp_unique (alignUp_isRoundUp ha) ?_
  have hr := alignUp_isRoundUp (n := k) ha
  refine ⟨ha, ?_, Nat.add_le_add_left hr.ge (c * a), ?_⟩
  · let ⟨q, hq⟩ := hr.dvd
    refine ⟨c + q, ?_⟩
    rw [Nat.mul_add, Nat.mul_comm c a, ← hq]
  · intro m hDvd hLe
    let ⟨qm, hqm⟩ := hDvd
    have hca_le_m : c * a ≤ m :=
      Nat.le_trans (Nat.le_add_right (c * a) k) hLe
    have hc_le_qm : c ≤ qm := by
      cases Nat.lt_or_ge qm c with
      | inr hge => exact hge
      | inl hlt =>
        have h1 : (qm + 1) * a ≤ c * a := Nat.mul_le_mul_right a hlt
        rw [Nat.succ_mul, Nat.mul_comm qm a, ← hqm] at h1
        have h2 : m + a ≤ m := Nat.le_trans h1 hca_le_m
        have ha0 : a ≤ 0 := natLe_of_add_le_add_left h2
        exact False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le ha ha0))
    have hm_split : m = c * a + a * (qm - c) := by
      rw [Nat.mul_comm c a, mul_sub_left_distrib_of_le a c qm hc_le_qm, ← hqm]
    have hk_le : k ≤ a * (qm - c) := by
      rw [hm_split] at hLe
      exact natLe_of_add_le_add_left hLe
    have hr_le : alignUp k a ≤ a * (qm - c) :=
      hr.minimal (a * (qm - c)) ⟨qm - c, rfl⟩ hk_le
    rw [hm_split]
    exact Nat.add_le_add_left hr_le (c * a)

end Anneal.RepAlgebra

end
