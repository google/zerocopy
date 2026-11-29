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
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.PTree
public import Anneal.Backend.Rules

public section

/-!
# Log-Depth Certificate Data Structures (`Anneal.Backend.TreeCert.Data`)

Provides the Pass-1-portable (`0` `._unsafe_rec`, `hasIR = true`) data
structures that lift e-graph certificate validation from `O(N + S)` linear
recursion depth to `O(log N + log S)`:

- `IdxTrie`: `@Nat.rec`-bounded computable `idxTrieGet` / `idxTrieSet` over
  `Anneal.PTree.RawTree` and `Anneal.PTree.natToPosAt`.
- `BinSeq`: depth-16 balanced binary sequence tree (`binSeqSize`,
  `binSeqFoldOpt`, `binSeqFoldOptFuel_inv`).
- `checkRange16`: binary-halving range predicate check (`O(log n)` stack depth).
- `RefinesProp`: nominal proposition wrapper shielding `refinesPoison` from
  premature WHNF unfolding.
-/

namespace Anneal.Backend

open Anneal.InitLemmas Anneal.PTree

/-- `Nat`-indexed radix trie backed by `Anneal.PTree.RawTree`. -/
abbrev IdxTrie (α : Type) : Type := RawTree α

/-- Bounded computable lookup on `RawTree` (`0` `._unsafe_rec`). -/
@[expose] def rawTreeGetFuel {α : Type} (fuel0 : Nat) :
    IdxTrie α → Pos → Option α :=
  @Nat.rec (fun _ => IdxTrie α → Pos → Option α)
    (fun _ _ => none)
    (fun _ ih t p =>
      match t with
      | .leaf => none
      | .node l v r =>
        match p with
        | .xH => v
        | .xO p' => ih l p'
        | .xI p' => ih r p')
    fuel0

/-- Bounded computable insert/overwrite on `RawTree`. -/
@[expose] def rawTreeSetFuel {α : Type} (fuel0 : Nat) :
    IdxTrie α → Pos → α → IdxTrie α :=
  @Nat.rec (fun _ => IdxTrie α → Pos → α → IdxTrie α)
    (fun t _ _ => t)
    (fun _ ih t p val =>
      match t with
      | .leaf =>
        match p with
        | .xH => .node .leaf (some val) .leaf
        | .xO p' => .node (ih .leaf p' val) none .leaf
        | .xI p' => .node .leaf none (ih .leaf p' val)
      | .node l v r =>
        match p with
        | .xH => .node l (some val) r
        | .xO p' => .node (ih l p' val) v r
        | .xI p' => .node l v (ih r p' val))
    fuel0

/-- Logarithmic 16-step `Nat -> Pos` key encoder (exact for `0 .. 65534`). -/
@[expose] def idxToPos16 (n : Nat) : Pos :=
  natToPosAt 16 n

/-- `O(log N)` computable lookup at index `n`. -/
@[expose] def idxTrieGet {α : Type} (t : IdxTrie α) (n : Nat) : Option α :=
  rawTreeGetFuel 17 t (idxToPos16 n)

/-- `O(log N)` computable update at index `n`. -/
@[expose] def idxTrieSet {α : Type} (t : IdxTrie α) (n : Nat) (v : α) :
    IdxTrie α :=
  rawTreeSetFuel 17 t (idxToPos16 n) v

theorem rawTreeGetFuel_leaf {α : Type} :
    ∀ (fuel : Nat) (p : Pos), rawTreeGetFuel fuel (.leaf : IdxTrie α) p = none
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem idxTrieGet_leaf {α : Type} (n : Nat) :
    idxTrieGet (.leaf : IdxTrie α) n = none :=
  rawTreeGetFuel_leaf 17 (idxToPos16 n)

private theorem posDepth_posOfNatFuel_le :
    ∀ (fuel m : Nat), posDepth (posOfNatFuel fuel m) ≤ fuel + 1
  | 0, _ => Nat.le_refl 1
  | d + 1, m => by
    change posDepth
      (cond (Nat.ble m 1) .xH
        (cond (Nat.beq (Nat.mod m 2) 0)
          (.xO (posOfNatFuel d (Nat.div m 2)))
          (.xI (posOfNatFuel d (Nat.div m 2))))) ≤ d + 2
    cases Nat.ble m 1 with
    | true => exact Nat.succ_le_succ (Nat.zero_le (d + 1))
    | false =>
      cases Nat.beq (Nat.mod m 2) 0 with
      | true =>
        exact Nat.succ_le_succ (posDepth_posOfNatFuel_le d (Nat.div m 2))
      | false =>
        exact Nat.succ_le_succ (posDepth_posOfNatFuel_le d (Nat.div m 2))

theorem rawTreeGetFuel_set_same {α : Type} :
    ∀ (fuel : Nat) (t : IdxTrie α) (p : Pos) (val : α),
      posDepth p ≤ fuel →
      rawTreeGetFuel fuel (rawTreeSetFuel fuel t p val) p = some val
  | 0, _, p, _, hD => by
    cases p with
    | xH => exact absurd hD (Nat.not_succ_le_zero 0)
    | xO p' => exact absurd hD (Nat.not_succ_le_zero (posDepth p'))
    | xI p' => exact absurd hD (Nat.not_succ_le_zero (posDepth p'))
  | _ + 1, .leaf, .xH, _, _ => rfl
  | f + 1, .leaf, .xO p', val, hD =>
    rawTreeGetFuel_set_same f .leaf p' val (Nat.le_of_succ_le_succ hD)
  | f + 1, .leaf, .xI p', val, hD =>
    rawTreeGetFuel_set_same f .leaf p' val (Nat.le_of_succ_le_succ hD)
  | _ + 1, .node _ _ _, .xH, _, _ => rfl
  | f + 1, .node l _ _, .xO p', val, hD =>
    rawTreeGetFuel_set_same f l p' val (Nat.le_of_succ_le_succ hD)
  | f + 1, .node _ _ r, .xI p', val, hD =>
    rawTreeGetFuel_set_same f r p' val (Nat.le_of_succ_le_succ hD)

/-- Look-up after `idxTrieSet t n v` at index `n` returns `some v`. -/
theorem idxTrieGet_set_same {α : Type} (t : IdxTrie α) (n : Nat) (v : α) :
    idxTrieGet (idxTrieSet t n v) n = some v :=
  rawTreeGetFuel_set_same 17 t (idxToPos16 n) v
    (posDepth_posOfNatFuel_le 16 (n + 1))

/-- Any entry read from `rawTreeSetFuel` is either `val` or was present in `t`.
-/
theorem rawTreeGetFuel_set_cases {α : Type} :
    ∀ (fuel : Nat) (t : IdxTrie α) (pIns pQ : Pos) (val c : α),
      rawTreeGetFuel fuel (rawTreeSetFuel fuel t pIns val) pQ = some c →
      c = val ∨ rawTreeGetFuel fuel t pQ = some c
  | 0, _, _, _, _, _, h => Or.inr h
  | _ + 1, .leaf, .xH, .xH, _, _, h => by
    injection h with hEq; exact Or.inl hEq.symm
  | f + 1, .leaf, .xH, .xO q', _, c, h => by
    change rawTreeGetFuel f .leaf q' = some c at h
    rw [rawTreeGetFuel_leaf f q'] at h; nomatch h
  | f + 1, .leaf, .xH, .xI q', _, c, h => by
    change rawTreeGetFuel f .leaf q' = some c at h
    rw [rawTreeGetFuel_leaf f q'] at h; nomatch h
  | _ + 1, .leaf, .xO _, .xH, _, _, h => by nomatch h
  | f + 1, .leaf, .xO p', .xO q', val, c, h => by
    cases rawTreeGetFuel_set_cases f .leaf p' q' val c h with
    | inl hEq => exact Or.inl hEq
    | inr hOld => rw [rawTreeGetFuel_leaf f q'] at hOld; nomatch hOld
  | f + 1, .leaf, .xO _, .xI q', _, c, h => by
    change rawTreeGetFuel f .leaf q' = some c at h
    rw [rawTreeGetFuel_leaf f q'] at h; nomatch h
  | _ + 1, .leaf, .xI _, .xH, _, _, h => by nomatch h
  | f + 1, .leaf, .xI _, .xO q', _, c, h => by
    change rawTreeGetFuel f .leaf q' = some c at h
    rw [rawTreeGetFuel_leaf f q'] at h; nomatch h
  | f + 1, .leaf, .xI p', .xI q', val, c, h => by
    cases rawTreeGetFuel_set_cases f .leaf p' q' val c h with
    | inl hEq => exact Or.inl hEq
    | inr hOld => rw [rawTreeGetFuel_leaf f q'] at hOld; nomatch hOld
  | _ + 1, .node _ _ _, .xH, .xH, _, _, h => by
    injection h with hEq; exact Or.inl hEq.symm
  | _ + 1, .node _ _ _, .xH, .xO _, _, _, h => Or.inr h
  | _ + 1, .node _ _ _, .xH, .xI _, _, _, h => Or.inr h
  | _ + 1, .node _ _ _, .xO _, .xH, _, _, h => Or.inr h
  | f + 1, .node l _ _, .xO p', .xO q', val, c, h =>
    rawTreeGetFuel_set_cases f l p' q' val c h
  | _ + 1, .node _ _ _, .xO _, .xI _, _, _, h => Or.inr h
  | _ + 1, .node _ _ _, .xI _, .xH, _, _, h => Or.inr h
  | _ + 1, .node _ _ _, .xI _, .xO _, _, _, h => Or.inr h
  | f + 1, .node _ _ r, .xI p', .xI q', val, c, h =>
    rawTreeGetFuel_set_cases f r p' q' val c h

/-- Balanced binary sequence tree keeping step-fold recursion depth `O(log S)`.
-/
inductive BinSeq (α : Type) where
  | empty
  | single (x : α)
  | branch (l r : BinSeq α)

@[expose] def binSeqSizeFuel {α : Type} (fuel0 : Nat) : BinSeq α → Nat :=
  @Nat.rec (fun _ => BinSeq α → Nat)
    (fun _ => 0)
    (fun _ ih s =>
      match s with
      | .empty => 0
      | .single _ => 1
      | .branch l r => ih l + ih r)
    fuel0

/-- `.single`-leaf count of a balanced `BinSeq` up to depth `16` (`65,536`
leaves; `.empty`/`.branch` spine visits stay bounded by fuel `17`). -/
@[expose] def binSeqSize {α : Type} (s : BinSeq α) : Nat :=
  binSeqSizeFuel 17 s

@[expose] def binSeqFoldOptFuel {α σ : Type} (stepFn : σ → α → Option σ)
    (fuel0 : Nat) : BinSeq α → σ → Option σ :=
  @Nat.rec (fun _ => BinSeq α → σ → Option σ)
    (fun _ _ => none)
    (fun _ ih s acc =>
      match s with
      | .empty => some acc
      | .single x => stepFn acc x
      | .branch l r =>
        match ih l acc with
        | none => none
        | some mid => ih r mid)
    fuel0

/-- Short-circuiting fallible left-to-right fold over `BinSeq` (`depth ≤ 16`,
`fuel = 17`). -/
@[expose] def binSeqFoldOpt {α σ : Type} (stepFn : σ → α → Option σ)
    (s : BinSeq α) (init : σ) : Option σ :=
  binSeqFoldOptFuel stepFn 17 s init

private theorem binSeqFoldOptFuel_branch {α σ : Type}
    (stepFn : σ → α → Option σ) (f : Nat) (l r : BinSeq α) (st : σ) :
    binSeqFoldOptFuel stepFn (f + 1) (.branch l r) st =
      match binSeqFoldOptFuel stepFn f l st with
      | none => none
      | some mid => binSeqFoldOptFuel stepFn f r mid :=
  rfl

theorem binSeqFoldOptFuel_inv {α σ : Type} {Inv : σ → Prop}
    {stepFn : σ → α → Option σ}
    (hStep : ∀ st x st', Inv st → stepFn st x = some st' → Inv st') :
    ∀ (fuel : Nat) (s : BinSeq α) (st st' : σ),
      Inv st → binSeqFoldOptFuel stepFn fuel s st = some st' → Inv st'
  | 0, _, _, _, _, h => by nomatch h
  | _ + 1, .empty, _, _, hI, h => by
    injection h with hEq; rw [← hEq]; exact hI
  | _ + 1, .single x, st, st', hI, h => hStep st x st' hI h
  | f + 1, .branch l r, st, st', hI, h => by
    rw [binSeqFoldOptFuel_branch] at h
    cases hL : binSeqFoldOptFuel stepFn f l st with
    | none => rw [hL] at h; nomatch h
    | some mid =>
      rw [hL] at h
      exact binSeqFoldOptFuel_inv hStep f r mid st'
        (binSeqFoldOptFuel_inv hStep f l st mid hI hL) h

/-- Binary-halving range check over `[lo, lo + count)` (`depth ≤ fuel0`). -/
@[expose] def checkRangeFuel (p : Nat → Bool) (fuel0 : Nat) :
    Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Bool)
    (fun _ count => Nat.beq count 0)
    (fun _ ih lo count =>
      match count with
      | 0 => true
      | c' + 1 =>
        match c' with
        | 0 => p lo
        | _ + 1 =>
          let half := Nat.div count 2
          ih lo half && ih (lo + half) (count - half))
    fuel0

/-- Check `p 0 && ... && p (n - 1)` in `O(log n)` stack depth (`n ≤ 65,536`,
`fuel = 17`). -/
@[expose] def checkRange16 (p : Nat → Bool) (n : Nat) : Bool :=
  checkRangeFuel p 17 0 n

private theorem checkRangeFuel_step2 (p : Nat → Bool) (f lo c'' : Nat) :
    checkRangeFuel p (f + 1) lo (c'' + 2) =
      (checkRangeFuel p f lo (Nat.div (c'' + 2) 2) &&
       checkRangeFuel p f (lo + Nat.div (c'' + 2) 2)
         (c'' + 2 - Nat.div (c'' + 2) 2)) :=
  rfl

theorem checkRangeFuel_sound (p : Nat → Bool) :
    ∀ (fuel lo count : Nat),
      checkRangeFuel p fuel lo count = true →
      ∀ k, lo ≤ k → k < lo + count → p k = true
  | 0, lo, count, h, _, hLo, hHi => by
    rw [nat_eq_of_beq h, Nat.add_zero] at hHi
    exact absurd (Nat.lt_of_le_of_lt hLo hHi) (Nat.lt_irrefl lo)
  | _ + 1, lo, 0, _, _, hLo, hHi => by
    rw [Nat.add_zero] at hHi
    exact absurd (Nat.lt_of_le_of_lt hLo hHi) (Nat.lt_irrefl lo)
  | _ + 1, lo, 1, h, k, hLo, hHi => by
    rw [Nat.le_antisymm (Nat.le_of_lt_succ hHi) hLo]; exact h
  | f + 1, lo, c'' + 2, h, k, hLo, hHi => by
    rw [checkRangeFuel_step2] at h
    let half := Nat.div (c'' + 2) 2
    cases Nat.lt_or_ge k (lo + half) with
    | inl hLtMid =>
      exact checkRangeFuel_sound p f lo half (bool_and_left h) k hLo hLtMid
    | inr hGeMid =>
      have hHalfLe : half ≤ c'' + 2 := nat_div_le_self (c'' + 2) 2
      have hEqAdd : (lo + half) + (c'' + 2 - half) = lo + (c'' + 2) := by
        rw [Nat.add_assoc, Nat.add_sub_of_le hHalfLe]
      rw [← hEqAdd] at hHi
      exact checkRangeFuel_sound p f (lo + half) (c'' + 2 - half)
        (bool_and_right h) k hGeMid hHi

theorem checkRange16_sound (p : Nat → Bool) {n : Nat}
    (h : checkRange16 p n = true) :
    ∀ k, k < n → p k = true :=
  fun k hk =>
    checkRangeFuel_sound p 17 0 n h k (Nat.zero_le k) (by
      rw [Nat.zero_add]; exact hk)

/-- Nominal WHNF shield around `refinesPoison`: prevents Lean's elaborator from
unfolding deep `evalTreeNode` graphs until `.holds` is projected explicitly. -/
structure RefinesProp (src tgt : PoisonOr Nat) : Prop where
  holds : refinesPoison src tgt

end Anneal.Backend

end
