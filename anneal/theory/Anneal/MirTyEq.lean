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
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.SimpLemmas
public import Trusted.MirAst.Types

@[expose] public section

namespace Anneal.MirTyEq

open Trusted.MirAst

/-!
# Computable Depth-Bounded `MirTy` Equality (`Anneal.MirTyEq`)

`Trusted.MirAst.MirTy.beq` is marked `noncomputable` so `Trusted.*` stays free
of executable codegen obligations. Downstream computable evaluators and
symbolic executors (`Anneal.MirTotal.StepCore`, `Anneal.MirSymExec`, and
`Anneal.Core.BlockTree`) currently maintain separate copies of computable
`MirTy` equality helpers.

This standalone Pass-1 module provides a single shared implementation built
strictly on `prelude` + locked `Init.*` + `Trusted.MirAst.Types`, staged so
those downstream modules can switch to importing `Anneal.MirTyEq` in a
follow-up once active manifest-touching work drains:

1. **Primitive & Metadata Comparators:** computable mirrors for `Bool`,
   `IntWidth`, `Mutability`, `List Nat`, `EnumTagRepr`, `StructLayout`, and
   `EnumTy`, each proven equal to its `Trusted.MirAst` counterpart.
2. **Depth-Bounded Equality (`mirTyBeqAt` and `mirTyEqExact`):**
   - `mirTyBeqAt fuel a b : Bool` returns `false` conservatively when nesting
     depth exceeds `fuel` (so a `false` result does not distinguish inequality
     from fuel exhaustion without a depth bound). It is unconditionally sound
     when returning `true` (`mirTyBeqAt_true_sound`) and equals `MirTy.beq a b`
     whenever `mirTyDepth a ≤ fuel` (`mirTyBeqAt_eq_of_depth`).
   - `mirTyEqExact fuel a b : Option Bool` returns `none` on depth exhaustion
     and `some r` only when `r = MirTy.beq a b` holds unconditionally.
3. **Soundness, Completeness & Reflection Canaries:** full proofs connecting
   `mirTyBeqAt`, `mirTyEqExact`, and `MirTy.beq` / `MirTy.beqList`, plus
   computable reflection checks across every `MirTy` constructor.
-/

/-! ## 1. Primitive and Metadata Comparators -/

/-- Computable equality on `Bool`, matching `BEq.beq`. -/
def boolBeq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

theorem boolBeq_eq (a b : Bool) : boolBeq a b = (a == b) := by
  cases a <;> cases b <;> rfl

/-- Computable structural equality on `IntWidth`, matching `IntWidth.beq`. -/
def intWidthBeq : IntWidth → IntWidth → Bool
  | .i8, .i8 => true
  | .i16, .i16 => true
  | .i32, .i32 => true
  | .i64, .i64 => true
  | .i128, .i128 => true
  | .isize, .isize => true
  | _, _ => false

theorem intWidthBeq_eq (a b : IntWidth) : intWidthBeq a b = IntWidth.beq a b := by
  cases a <;> cases b <;> rfl

/-- Computable structural equality on `Mutability`, matching
`Mutability.beq`. -/
def mutabilityBeq : Mutability → Mutability → Bool
  | .shared, .shared => true
  | .mut, .mut => true
  | _, _ => false

theorem mutabilityBeq_eq (a b : Mutability) :
    mutabilityBeq a b = Mutability.beq a b := by
  cases a <;> cases b <;> rfl

/-- Computable elementwise equality on `List Nat`, matching `natListBeq`. -/
def natListBeqComp (xs ys : List Nat) : Bool :=
  List.foldr
    (fun (x : Nat) (ih : List Nat → Bool) (zs : List Nat) =>
      match zs with
      | [] => false
      | z :: tl => Nat.beq x z && ih tl)
    (fun zs => match zs with | [] => true | _ :: _ => false)
    xs ys

theorem natListBeqComp_eq : ∀ xs ys : List Nat, natListBeqComp xs ys = natListBeq xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    change (Nat.beq x y && natListBeqComp xs ys) = (Nat.beq x y && natListBeq xs ys)
    rw [natListBeqComp_eq xs ys]

/-- Computable structural equality on `EnumTagRepr`, matching
`EnumTagRepr.beq`. -/
def enumTagReprBeq : EnumTagRepr → EnumTagRepr → Bool
  | .zeroSized, .zeroSized => true
  | .scalar w₁ s₁, .scalar w₂ s₂ => intWidthBeq w₁ w₂ && boolBeq s₁ s₂
  | _, _ => false

theorem enumTagReprBeq_eq (a b : EnumTagRepr) :
    enumTagReprBeq a b = EnumTagRepr.beq a b := by
  cases a <;> cases b <;> first | rfl | (
    change (intWidthBeq _ _ && boolBeq _ _) = (IntWidth.beq _ _ && (_ == _))
    rw [intWidthBeq_eq, boolBeq_eq])

/-- Computable structural equality on `StructLayout`, matching
`StructLayout.beq`. -/
def structLayoutBeq (a b : StructLayout) : Bool :=
  Nat.beq a.id b.id && Nat.beq a.size b.size &&
    Nat.beq a.alignLog2 b.alignLog2 &&
    natListBeqComp a.fieldOffsets b.fieldOffsets

theorem structLayoutBeq_eq (a b : StructLayout) :
    structLayoutBeq a b = StructLayout.beq a b := by
  unfold structLayoutBeq StructLayout.beq
  rw [natListBeqComp_eq]

/-- Computable structural equality on `EnumTy`, matching `EnumTy.beq`. -/
def enumTyBeq (a b : EnumTy) : Bool :=
  Nat.beq a.id b.id &&
    intWidthBeq a.discrWidth b.discrWidth &&
    boolBeq a.discrSigned b.discrSigned &&
    enumTagReprBeq a.tagRepr b.tagRepr &&
    natListBeqComp a.discriminants b.discriminants

theorem enumTyBeq_eq (a b : EnumTy) : enumTyBeq a b = EnumTy.beq a b := by
  unfold enumTyBeq EnumTy.beq
  rw [intWidthBeq_eq, boolBeq_eq, enumTagReprBeq_eq, natListBeqComp_eq]

/-! ## 2. Nesting Depth and List Comparators -/

/-- Maximum helper returning the larger of two `Nat`s without extra imports. -/
def natMax (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

theorem natMax_le_left {a b c : Nat} (h : natMax a b ≤ c) : a ≤ c := by
  unfold natMax at h
  cases hLe : Nat.ble a b with
  | true =>
    rw [hLe] at h
    exact Nat.le_trans (Nat.le_of_ble_eq_true hLe) h
  | false =>
    rw [hLe] at h
    exact h

theorem natMax_le_right {a b c : Nat} (h : natMax a b ≤ c) : b ≤ c := by
  unfold natMax at h
  cases hLe : Nat.ble a b with
  | true =>
    rw [hLe] at h
    exact h
  | false =>
    rw [hLe] at h
    have hLt : b < a := Nat.lt_of_not_le (fun hba => by
      have hT : Nat.ble a b = true := Nat.ble_eq_true_of_le hba
      rw [hT] at hLe
      cases hLe)
    exact Nat.le_trans (Nat.le_of_lt hLt) h

mutual
  /-- Logical nesting depth of a `MirTy` tree (leaf types have depth `1`,
  compound types have depth `child depth + 1`). `mirTyBeqAt fuel a b` and
  `mirTyEqExact fuel a b` are exact whenever `mirTyDepth a ≤ fuel`. -/
  noncomputable def mirTyDepth : MirTy → Nat
    | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
    | .str | .recSelf _ | .unsupported => 1
    | .tuple fs => mirTyListDepth fs + 1
    | .ref _ p | .rawPtr _ p | .slice p | .array p _ | .vec p | .box p
    | .rangeTo p | .rangeFrom p | .range p | .option p
    | .recAdt _ p => mirTyDepth p + 1
    | .struct_ _ fs => mirTyListDepth fs + 1

  /-- Maximum logical nesting depth across a list of `MirTy` values (`0` for
  `[]`). -/
  noncomputable def mirTyListDepth : List MirTy → Nat
    | [] => 0
    | x :: xs => natMax (mirTyDepth x) (mirTyListDepth xs)
end

/-- Every `MirTy` has depth at least `1`. -/
theorem mirTyDepth_pos (a : MirTy) : 1 ≤ mirTyDepth a := by
  cases a <;> first
    | exact Nat.le_refl 1
    | exact Nat.succ_le_succ (Nat.zero_le _)

/-- Elementwise boolean list equality using `elemEq` via `List.foldr`. -/
def mirTyListBeqWith (elemEq : MirTy → MirTy → Bool)
    (xs ys : List MirTy) : Bool :=
  List.foldr
    (fun (x : MirTy) (ih : List MirTy → Bool) (zs : List MirTy) =>
      match zs with
      | [] => false
      | z :: tl => elemEq x z && ih tl)
    (fun zs => match zs with | [] => true | _ :: _ => false)
    xs ys

/-- Elementwise exact `Option Bool` list equality using `elemEq`. Returns
`none` only if `elemEq` returns `none` on a pair whose preceding elements all
matched. -/
def mirTyListEqExactWith (elemEq : MirTy → MirTy → Option Bool)
    (xs ys : List MirTy) : Option Bool :=
  List.foldr
    (fun (x : MirTy) (ih : List MirTy → Option Bool) (zs : List MirTy) =>
      match zs with
      | [] => some false
      | z :: tl =>
        match elemEq x z with
        | none => none
        | some false => some false
        | some true => ih tl)
    (fun zs => match zs with | [] => some true | _ :: _ => some false)
    xs ys

theorem mirTyListBeqWith_eq (elemEq : MirTy → MirTy → Bool) {fuel : Nat}
    (hElem : ∀ a b, mirTyDepth a ≤ fuel → elemEq a b = MirTy.beq a b) :
    ∀ (xs ys : List MirTy), mirTyListDepth xs ≤ fuel →
      mirTyListBeqWith elemEq xs ys = MirTy.beqList xs ys
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, hDepth => by
    change (elemEq x y && mirTyListBeqWith elemEq xs ys) =
      (MirTy.beq x y && MirTy.beqList xs ys)
    have hx : mirTyDepth x ≤ fuel := natMax_le_left hDepth
    have hxs : mirTyListDepth xs ≤ fuel := natMax_le_right hDepth
    rw [hElem x y hx, mirTyListBeqWith_eq elemEq hElem xs ys hxs]

theorem mirTyListEqExactWith_sound (elemEq : MirTy → MirTy → Option Bool)
    (hElem : ∀ a b r, elemEq a b = some r → r = MirTy.beq a b) :
    ∀ (xs ys : List MirTy) (r : Bool),
      mirTyListEqExactWith elemEq xs ys = some r → r = MirTy.beqList xs ys
  | [], [], r, h => by cases h; rfl
  | [], _ :: _, r, h => by cases h; rfl
  | _ :: _, [], r, h => by cases h; rfl
  | x :: xs, y :: ys, r, h => by
    change (match elemEq x y with
      | none => none
      | some false => some false
      | some true => mirTyListEqExactWith elemEq xs ys) = some r at h
    change r = (MirTy.beq x y && MirTy.beqList xs ys)
    cases hE : elemEq x y with
    | none => rw [hE] at h; cases h
    | some b =>
      rw [hE] at h
      have hB := hElem x y b hE
      rw [← hB]
      cases b with
      | false => cases h; rfl
      | true => exact mirTyListEqExactWith_sound elemEq hElem xs ys r h

theorem mirTyListEqExactWith_complete (elemEq : MirTy → MirTy → Option Bool)
    {fuel : Nat}
    (hElem : ∀ a b, mirTyDepth a ≤ fuel → elemEq a b = some (MirTy.beq a b)) :
    ∀ (xs ys : List MirTy), mirTyListDepth xs ≤ fuel →
      mirTyListEqExactWith elemEq xs ys = some (MirTy.beqList xs ys)
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, hDepth => by
    change (match elemEq x y with
      | none => none
      | some false => some false
      | some true => mirTyListEqExactWith elemEq xs ys) =
      some (MirTy.beq x y && MirTy.beqList xs ys)
    have hx : mirTyDepth x ≤ fuel := natMax_le_left hDepth
    have hxs : mirTyListDepth xs ≤ fuel := natMax_le_right hDepth
    rw [hElem x y hx]
    cases hB : MirTy.beq x y with
    | false => rfl
    | true => exact mirTyListEqExactWith_complete elemEq hElem xs ys hxs

/-! ## 3. Depth-Bounded Computable `MirTy` Equality -/

/-- Single recursive step for `mirTyBeqAt`. -/
def mirTyBeqStep (ih : MirTy → MirTy → Bool) (a b : MirTy) : Bool :=
  match a, b with
  | .bool, .bool => true
  | .int w₁ s₁, .int w₂ s₂ => intWidthBeq w₁ w₂ && boolBeq s₁ s₂
  | .unit, .unit => true
  | .never, .never => true
  | .char, .char => true
  | .ordering, .ordering => true
  | .enum e₁, .enum e₂ => enumTyBeq e₁ e₂
  | .tuple fs₁, .tuple fs₂ => mirTyListBeqWith ih fs₁ fs₂
  | .ref m₁ p₁, .ref m₂ p₂ => mutabilityBeq m₁ m₂ && ih p₁ p₂
  | .rawPtr m₁ p₁, .rawPtr m₂ p₂ => mutabilityBeq m₁ m₂ && ih p₁ p₂
  | .slice e₁, .slice e₂ => ih e₁ e₂
  | .str, .str => true
  | .array e₁ n₁, .array e₂ n₂ => Nat.beq n₁ n₂ && ih e₁ e₂
  | .vec e₁, .vec e₂ => ih e₁ e₂
  | .box p₁, .box p₂ => ih p₁ p₂
  | .rangeTo e₁, .rangeTo e₂ => ih e₁ e₂
  | .rangeFrom e₁, .rangeFrom e₂ => ih e₁ e₂
  | .range e₁, .range e₂ => ih e₁ e₂
  | .option e₁, .option e₂ => ih e₁ e₂
  | .struct_ l₁ fs₁, .struct_ l₂ fs₂ =>
    structLayoutBeq l₁ l₂ && mirTyListBeqWith ih fs₁ fs₂
  | .recAdt i₁ d₁, .recAdt i₂ d₂ => Nat.beq i₁ i₂ && ih d₁ d₂
  | .recSelf i₁, .recSelf i₂ => Nat.beq i₁ i₂
  | .unsupported, .unsupported => true
  | _, _ => false

/-- Depth-bounded LCNF-computable structural equality on `MirTy` (`0`
`noncomputable`, `0` `._unsafe_rec`). Built with `@Nat.rec` to stay free of
`._unsafe_rec` helpers (constructing `O(fuel)` step closures eagerly, so
callers should pass a small depth bound such as `8`–`16`). Returns `false`
conservatively when `fuel` is exhausted before matching nested children, so
`false` alone does not imply `MirTy.beq a b = false` unless
`mirTyDepth a ≤ fuel` (use `mirTyEqExact` when sound `false` is needed without
a depth bound). -/
def mirTyBeqAt (fuel : Nat) : MirTy → MirTy → Bool :=
  @Nat.rec (fun _ => MirTy → MirTy → Bool)
    (fun _ _ => false)
    (fun _ ih => mirTyBeqStep ih)
    fuel

theorem mirTyBeqAt_succ (fuel : Nat) (a b : MirTy) :
    mirTyBeqAt (fuel + 1) a b = mirTyBeqStep (mirTyBeqAt fuel) a b := rfl

/-- Base case (`fuel = 0`) for `mirTyEqExact`. -/
def mirTyEqExactZero (a b : MirTy) : Option Bool :=
  match a, b with
  | .bool, .bool => some true
  | .int w₁ s₁, .int w₂ s₂ => some (intWidthBeq w₁ w₂ && boolBeq s₁ s₂)
  | .unit, .unit => some true
  | .never, .never => some true
  | .char, .char => some true
  | .ordering, .ordering => some true
  | .enum e₁, .enum e₂ => some (enumTyBeq e₁ e₂)
  | .str, .str => some true
  | .recSelf i₁, .recSelf i₂ => some (Nat.beq i₁ i₂)
  | .unsupported, .unsupported => some true
  | .tuple _, .tuple _
  | .ref _ _, .ref _ _
  | .rawPtr _ _, .rawPtr _ _
  | .slice _, .slice _
  | .array _ _, .array _ _
  | .vec _, .vec _
  | .box _, .box _
  | .rangeTo _, .rangeTo _
  | .rangeFrom _, .rangeFrom _
  | .range _, .range _
  | .option _, .option _
  | .struct_ _ _, .struct_ _ _
  | .recAdt _ _, .recAdt _ _ => none
  | _, _ => some false

/-- Single recursive step for `mirTyEqExact`. -/
def mirTyEqExactStep (ih : MirTy → MirTy → Option Bool) (a b : MirTy) :
    Option Bool :=
  match a, b with
  | .bool, .bool => some true
  | .int w₁ s₁, .int w₂ s₂ => some (intWidthBeq w₁ w₂ && boolBeq s₁ s₂)
  | .unit, .unit => some true
  | .never, .never => some true
  | .char, .char => some true
  | .ordering, .ordering => some true
  | .enum e₁, .enum e₂ => some (enumTyBeq e₁ e₂)
  | .tuple fs₁, .tuple fs₂ => mirTyListEqExactWith ih fs₁ fs₂
  | .ref m₁ p₁, .ref m₂ p₂ =>
    if mutabilityBeq m₁ m₂ then ih p₁ p₂ else some false
  | .rawPtr m₁ p₁, .rawPtr m₂ p₂ =>
    if mutabilityBeq m₁ m₂ then ih p₁ p₂ else some false
  | .slice e₁, .slice e₂ => ih e₁ e₂
  | .str, .str => some true
  | .array e₁ n₁, .array e₂ n₂ =>
    if Nat.beq n₁ n₂ then ih e₁ e₂ else some false
  | .vec e₁, .vec e₂ => ih e₁ e₂
  | .box p₁, .box p₂ => ih p₁ p₂
  | .rangeTo e₁, .rangeTo e₂ => ih e₁ e₂
  | .rangeFrom e₁, .rangeFrom e₂ => ih e₁ e₂
  | .range e₁, .range e₂ => ih e₁ e₂
  | .option e₁, .option e₂ => ih e₁ e₂
  | .struct_ l₁ fs₁, .struct_ l₂ fs₂ =>
    if structLayoutBeq l₁ l₂ then mirTyListEqExactWith ih fs₁ fs₂
    else some false
  | .recAdt i₁ d₁, .recAdt i₂ d₂ =>
    if Nat.beq i₁ i₂ then ih d₁ d₂ else some false
  | .recSelf i₁, .recSelf i₂ => some (Nat.beq i₁ i₂)
  | .unsupported, .unsupported => some true
  | _, _ => some false

/-- Depth-bounded LCNF-computable exact structural equality on `MirTy` (`0`
`noncomputable`, `0` `._unsafe_rec`). Built with `@Nat.rec` to stay free of
`._unsafe_rec` helpers (`O(fuel)` step closures; pass a small depth bound).
Returns `some r` only when `r = MirTy.beq a b` holds unconditionally, and
`none` when two matching compound constructors exhaust `fuel`. -/
def mirTyEqExact (fuel : Nat) : MirTy → MirTy → Option Bool :=
  @Nat.rec (fun _ => MirTy → MirTy → Option Bool)
    mirTyEqExactZero
    (fun _ ih => mirTyEqExactStep ih)
    fuel

theorem mirTyEqExact_zero (a b : MirTy) :
    mirTyEqExact 0 a b = mirTyEqExactZero a b := rfl

theorem mirTyEqExact_succ (fuel : Nat) (a b : MirTy) :
    mirTyEqExact (fuel + 1) a b = mirTyEqExactStep (mirTyEqExact fuel) a b := rfl

/-! ## 4. Equivalence Theorems with `Trusted.MirAst.MirTy.beq` -/

theorem mirTyListBeqWith_true_sound (elemEq : MirTy → MirTy → Bool)
    (hElem : ∀ a b, elemEq a b = true → MirTy.beq a b = true) :
    ∀ (xs ys : List MirTy),
      mirTyListBeqWith elemEq xs ys = true → MirTy.beqList xs ys = true
  | [], [], _ => rfl
  | [], _ :: _, h => by nomatch h
  | _ :: _, [], h => by nomatch h
  | x :: xs, y :: ys, h => by
    change (elemEq x y && mirTyListBeqWith elemEq xs ys) = true at h
    change (MirTy.beq x y && MirTy.beqList xs ys) = true
    cases hE : elemEq x y with
    | false => rw [hE] at h; nomatch h
    | true =>
      rw [hE] at h
      rw [hElem x y hE, mirTyListBeqWith_true_sound elemEq hElem xs ys h]
      rfl

/-- Unconditional positive soundness of `mirTyBeqAt`: a `true` result always
implies `MirTy.beq a b = true` at any nesting depth (whereas a `false` result
may also indicate fuel exhaustion). -/
theorem mirTyBeqAt_true_sound :
    ∀ (fuel : Nat) (a b : MirTy),
      mirTyBeqAt fuel a b = true → MirTy.beq a b = true
  | 0, _, _, h => by nomatch h
  | fuel + 1, a, b, h => by
    rw [mirTyBeqAt_succ] at h
    have ih : ∀ x y, mirTyBeqAt fuel x y = true → MirTy.beq x y = true :=
      fun x y hx => mirTyBeqAt_true_sound fuel x y hx
    cases a <;> cases b <;> dsimp only [mirTyBeqStep, MirTy.beq] at h <;>
      dsimp only [mirTyBeqStep, MirTy.beq] <;>
      first
      | exact h
      | exact Bool.noConfusion h
      | (rw [intWidthBeq_eq, boolBeq_eq] at h; exact h)
      | (rw [enumTyBeq_eq] at h; exact h)
      | exact mirTyListBeqWith_true_sound (mirTyBeqAt fuel) ih _ _ h
      | exact ih _ _ h
      | (rw [mutabilityBeq_eq] at h
         cases hM : Mutability.beq _ _ with
         | false => rw [hM] at h; nomatch h
         | true => rw [hM] at h; exact ih _ _ h)
      | (cases hN : Nat.beq _ _ with
         | false => rw [hN] at h; nomatch h
         | true => rw [hN] at h; exact ih _ _ h)
      | (rw [structLayoutBeq_eq] at h
         cases hL : StructLayout.beq _ _ with
         | false => rw [hL] at h; nomatch h
         | true =>
           rw [hL] at h
           exact mirTyListBeqWith_true_sound (mirTyBeqAt fuel) ih _ _ h)

/-- `mirTyBeqAt fuel a b` equals `MirTy.beq a b` whenever
`mirTyDepth a ≤ fuel`. -/
theorem mirTyBeqAt_eq_of_depth :
    ∀ (fuel : Nat) (a b : MirTy),
      mirTyDepth a ≤ fuel → mirTyBeqAt fuel a b = MirTy.beq a b
  | 0, a, _, hDepth =>
    False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (mirTyDepth_pos a) hDepth))
  | fuel + 1, a, b, hDepth => by
    rw [mirTyBeqAt_succ]
    have ih : ∀ x y, mirTyDepth x ≤ fuel → mirTyBeqAt fuel x y = MirTy.beq x y :=
      fun x y hx => mirTyBeqAt_eq_of_depth fuel x y hx
    cases a <;> cases b <;> dsimp only [mirTyDepth] at hDepth <;>
      dsimp only [mirTyBeqStep, MirTy.beq] <;>
      first
      | rfl
      | rw [intWidthBeq_eq, boolBeq_eq]
      | exact enumTyBeq_eq _ _
      | exact mirTyListBeqWith_eq (mirTyBeqAt fuel) ih _ _ (Nat.le_of_succ_le_succ hDepth)
      | (rw [mutabilityBeq_eq, ih _ _ (Nat.le_of_succ_le_succ hDepth)])
      | (rw [ih _ _ (Nat.le_of_succ_le_succ hDepth)])
      | (rw [structLayoutBeq_eq,
           mirTyListBeqWith_eq (mirTyBeqAt fuel) ih _ _ (Nat.le_of_succ_le_succ hDepth)])

/-- Unconditional soundness of `mirTyEqExact`: whenever it returns `some r`,
`r = MirTy.beq a b` holds at any nesting depth. -/
theorem mirTyEqExact_sound :
    ∀ (fuel : Nat) (a b : MirTy) (r : Bool),
      mirTyEqExact fuel a b = some r → r = MirTy.beq a b
  | 0, a, b, r, h => by
    rw [mirTyEqExact_zero] at h
    cases a <;> cases b <;> dsimp only [mirTyEqExactZero] at h <;>
      dsimp only [MirTy.beq] <;>
      cases h <;>
      first
      | rfl
      | rw [intWidthBeq_eq, boolBeq_eq]
      | exact enumTyBeq_eq _ _
  | fuel + 1, a, b, r, h => by
    rw [mirTyEqExact_succ] at h
    have ih : ∀ x y r', mirTyEqExact fuel x y = some r' → r' = MirTy.beq x y :=
      fun x y r' hr => mirTyEqExact_sound fuel x y r' hr
    cases a <;> cases b <;> dsimp only [mirTyEqExactStep] at h <;>
      dsimp only [MirTy.beq] <;>
      first
      | (cases h; rfl)
      | (cases h; rw [intWidthBeq_eq, boolBeq_eq])
      | (cases h; exact enumTyBeq_eq _ _)
      | exact mirTyListEqExactWith_sound (mirTyEqExact fuel) ih _ _ r h
      | exact ih _ _ r h
      | (rw [mutabilityBeq_eq] at h
         cases hM : Mutability.beq _ _ with
         | false => rw [hM] at h; cases h; rfl
         | true => rw [hM] at h; exact ih _ _ r h)
      | (cases hN : Nat.beq _ _ with
         | false => rw [hN] at h; cases h; rfl
         | true => rw [hN] at h; exact ih _ _ r h)
      | (rw [structLayoutBeq_eq] at h
         cases hL : StructLayout.beq _ _ with
         | false => rw [hL] at h; cases h; rfl
         | true =>
           rw [hL] at h
           exact mirTyListEqExactWith_sound (mirTyEqExact fuel) ih _ _ r h)

/-- Completeness of `mirTyEqExact`: whenever `mirTyDepth a ≤ fuel`,
`mirTyEqExact fuel a b` succeeds with `some (MirTy.beq a b)`. -/
theorem mirTyEqExact_complete :
    ∀ (fuel : Nat) (a b : MirTy),
      mirTyDepth a ≤ fuel → mirTyEqExact fuel a b = some (MirTy.beq a b)
  | 0, a, _, hDepth =>
    False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (mirTyDepth_pos a) hDepth))
  | fuel + 1, a, b, hDepth => by
    rw [mirTyEqExact_succ]
    have ih : ∀ x y, mirTyDepth x ≤ fuel →
        mirTyEqExact fuel x y = some (MirTy.beq x y) :=
      fun x y hx => mirTyEqExact_complete fuel x y hx
    cases a <;> cases b <;> dsimp only [mirTyDepth] at hDepth <;>
      dsimp only [mirTyEqExactStep, MirTy.beq] <;>
      first
      | rfl
      | rw [intWidthBeq_eq, boolBeq_eq]
      | rw [enumTyBeq_eq]
      | exact mirTyListEqExactWith_complete (mirTyEqExact fuel) ih _ _
          (Nat.le_of_succ_le_succ hDepth)
      | exact ih _ _ (Nat.le_of_succ_le_succ hDepth)
      | (rw [mutabilityBeq_eq]
         cases hM : Mutability.beq _ _ with
         | false => rfl
         | true => exact ih _ _ (Nat.le_of_succ_le_succ hDepth))
      | (cases hN : Nat.beq _ _ with
         | false => rfl
         | true => exact ih _ _ (Nat.le_of_succ_le_succ hDepth))
      | (rw [structLayoutBeq_eq]
         cases hL : StructLayout.beq _ _ with
         | false => rfl
         | true =>
           exact mirTyListEqExactWith_complete (mirTyEqExact fuel) ih _ _
             (Nat.le_of_succ_le_succ hDepth))

/-! ## 5. Reflection Canaries Covering Every `MirTy` Constructor -/

/-- Sample `EnumTy` used by `sampleTys`. -/
def sampleEnum : EnumTy :=
  { id := 7, discrWidth := .i8, discrSigned := false,
    tagRepr := .scalar .i8 false, discriminants := [0, 1] }

/-- Sample `StructLayout` used by `sampleTys`. -/
def sampleLayout : StructLayout :=
  { id := 11, size := 8, alignLog2 := 2, fieldOffsets := [0, 4] }

/-- Sample list containing one representative of every `MirTy` constructor so
computable reflection checks cover the full AST surface. -/
def sampleTys : List MirTy :=
  [ .bool,
    .int .i32 false,
    .unit,
    .never,
    .char,
    .ordering,
    .enum sampleEnum,
    .tuple [.bool, .int .i8 true],
    .ref .shared .bool,
    .rawPtr .mut (.int .i64 false),
    .slice (.int .i8 false),
    .str,
    .array (.int .i8 false) 4,
    .vec (.int .i32 false),
    .box .unit,
    .rangeTo (.int .isize false),
    .rangeFrom (.int .isize false),
    .range (.int .isize false),
    .option (.int .i32 false),
    .struct_ sampleLayout [.int .i32 false, .int .i32 false],
    .recAdt 13 (.struct_ sampleLayout [.box (.recSelf 13)]),
    .recSelf 13,
    .unsupported ]

/-- Check pairwise diagonal equality across `tys` under both `mirTyBeqAt` and
`mirTyEqExact` at depth `fuel`. -/
def checkPairwiseMatrix (fuel : Nat) (tys : List MirTy) : Bool :=
  let indexed := tys.zip (List.range tys.length)
  indexed.all (fun (t1, i) =>
    indexed.all (fun (t2, j) =>
      let expect := Nat.beq i j
      let b1 := boolBeq (mirTyBeqAt fuel t1 t2) expect
      let b2 := match mirTyEqExact fuel t1 t2 with
        | some r => boolBeq r expect
        | none => false
      b1 && b2))

/-- All `23 × 23` constructor pairs in `sampleTys` agree under both
`mirTyBeqAt 4` and `mirTyEqExact 4` by kernel reduction (`rfl`). -/
theorem canary_sampleTys_pairwise_parity :
    checkPairwiseMatrix 4 sampleTys = true := rfl

/-- Depth-exhaustion edge cases: `mirTyEqExact` returns `none` when fuel runs
out on compound types, while still deciding mismatched constructors and leaf
types at fuel `0`; `mirTyBeqAt` fails closed to `false` on fuel exhaustion. -/
theorem canary_depth_exhaustion :
    mirTyEqExact 0 (.option .bool) (.option .bool) = none ∧
    mirTyEqExact 0 (.option .bool) .bool = some false ∧
    mirTyEqExact 0 .bool .bool = some true ∧
    mirTyEqExact 1 (.option (.option .bool)) (.option (.option .bool)) = none ∧
    mirTyBeqAt 0 (.option .bool) (.option .bool) = false ∧
    mirTyBeqAt 1 (.option (.option .bool)) (.option (.option .bool)) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.MirTyEq
