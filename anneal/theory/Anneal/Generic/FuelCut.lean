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
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Int.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Anneal.InitLemmas

@[expose] public section

/-!
# Existential / Monotone Step-Fuel & Checked-Arithmetic Cuts
(`Anneal.Generic.FuelCut`)

Standalone `anneal/theory/` (`prelude` + locked `Init.*` +
`Trusted.MirSemantics.Ops`, `0` `._unsafe_rec`, axioms `⊆ [propext]`)
fuel-hiding weakest-precondition combinators parameterized over an abstract
relational transition `State → StepResult State Out → Prop` or deterministic
evaluator `State → StepResult State Out`:

1. **`@Nat.rec` Fuel & Existential Cuts (`WpUntilFuel`, `WpFuel`,
   `WpWithinFuel`, `TerminatesWithinFuel`, `UniformWpWithinFuel`,
   `StepUntilFuel`, `StepWithinFuel`):** Defines bounded-fuel weakest
   preconditions directly via `@Nat.rec` (`0` `._unsafe_rec`) and hides
   concrete step counts behind `∃ fuel, ...`.
2. **Sequencing, Call, Loop, & Adequacy Combinators (`bind_block`,
   `call_bracket`, `step_rel`, `loop_nat`, `trace_safe`):** Composes
   relational and deterministic state-predicate cuts and `Nat`-ranked loops
   without exposing fuel polynomials in theorem statements.
3. **Checked Unsigned `subWithOverflow` & Two-Step Guard Sequencing
   (`evalArithOp_subWithOverflow_unsigned_ok`,
   `evalArithOp_subWithOverflow_unsigned_underflow`,
   `step_subWithOverflow_assert`):** Proves exact
   `evalArithOp .subWithOverflow` unsigned success and underflow laws across
   all 6 `IntWidth`s and absorbs a 2-step `subWithOverflow` + `assert` guard
   into `WpWithinFuel`.
-/

namespace Anneal.Generic

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-! ## 1. `@Nat.rec` Relational & Deterministic Fuel Predicates -/

/-- Bounded-fuel relational weakest precondition up to cut `stop` or terminal
`post`, defined directly via `@Nat.rec` (`0` `._unsafe_rec`). -/
def WpUntilFuel {State Out : Type}
    (step : State → StepResult State Out → Prop)
    (stop : State → Prop) (post : Out → Prop)
    (fuel : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop)
    (fun s0 => stop s0)
    (fun _ ih s0 =>
      stop s0 ∨
        ((∃ r, step s0 r) ∧
          ∀ r, step s0 r →
            match r with
            | .step s' => ih s'
            | .done out => post out
            | .fault _ => False))
    fuel s

/-- Bounded-fuel relational total termination predicate (`stop := False`),
defined directly via `@Nat.rec` (`0` `._unsafe_rec`). -/
def WpFuel {State Out : Type}
    (step : State → StepResult State Out → Prop)
    (post : Out → Prop) (fuel : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop)
    (fun _ => False)
    (fun _ ih s0 =>
      (∃ r, step s0 r) ∧
        ∀ r, step s0 r →
          match r with
          | .step s' => ih s'
          | .done out => post out
          | .fault _ => False)
    fuel s

/-- Pointwise existential-fuel relational weakest precondition up to `stop`. -/
def WpWithinFuel {State Out : Type}
    (step : State → StepResult State Out → Prop)
    (stop : State → Prop) (post : Out → Prop) (s : State) : Prop :=
  ∃ fuel, WpUntilFuel step stop post fuel s

/-- Pointwise existential-fuel total termination (`∃ fuel, WpFuel ...`). -/
def TerminatesWithinFuel {State Out : Type}
    (step : State → StepResult State Out → Prop)
    (post : Out → Prop) (s : State) : Prop :=
  ∃ fuel, WpFuel step post fuel s

/-- Uniform Hoare-triple relational cut `{pre} —within fuel→ {stop | post}`:
quantifies `∃ fuel` outside `∀ s, pre s → ...` so sequential and loop cuts
compose across nondeterministic `.traitCall` transitions without `choice`. -/
def UniformWpWithinFuel {State Out : Type}
    (step : State → StepResult State Out → Prop)
    (pre stop : State → Prop) (post : Out → Prop) : Prop :=
  ∃ fuel, ∀ s, pre s → WpUntilFuel step stop post fuel s

/-- Bounded-fuel deterministic evaluator weakest precondition up to `stop`. -/
def StepUntilFuel {State Out : Type}
    (eval : State → StepResult State Out)
    (stop : State → Prop) (post : Out → Prop)
    (fuel : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop)
    (fun s0 => stop s0)
    (fun _ ih s0 =>
      stop s0 ∨
        match eval s0 with
        | .step s' => ih s'
        | .done out => post out
        | .fault _ => False)
    fuel s

/-- Pointwise existential-fuel deterministic weakest precondition. -/
def StepWithinFuel {State Out : Type}
    (eval : State → StepResult State Out)
    (stop : State → Prop) (post : Out → Prop) (s : State) : Prop :=
  ∃ fuel, StepUntilFuel eval stop post fuel s

/-! ## 2. Monotonicity, Termination Equivalence, & Trace Adequacy -/

theorem WpUntilFuel.stop {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {stop : State → Prop} {post : Out → Prop} {s : State}
    (hStop : stop s) : WpWithinFuel step stop post s :=
  ⟨0, hStop⟩

theorem WpUntilFuel.mono_fuel {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {stop : State → Prop} {post : Out → Prop} :
    ∀ {f₁ f₂ : Nat} {s : State},
      f₁ ≤ f₂ →
      WpUntilFuel step stop post f₁ s →
      WpUntilFuel step stop post f₂ s
  | 0, 0, _, _, h => h
  | 0, _ + 1, _, _, h => .inl h
  | _ + 1, 0, _, hLe, _ => by nomatch hLe
  | f₁ + 1, f₂ + 1, _, hLe, .inl hStop => .inl hStop
  | f₁ + 1, f₂ + 1, _, hLe, .inr ⟨hEx, hAll⟩ =>
    .inr ⟨hEx, fun r hr => by
      have hR := hAll r hr
      cases r with
      | step s' =>
        exact WpUntilFuel.mono_fuel (Nat.le_of_succ_le_succ hLe) hR
      | done _ => exact hR
      | fault _ => exact hR⟩

theorem WpUntilFuel.mono {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {stop₁ stop₂ : State → Prop} {post₁ post₂ : Out → Prop}
    (hStop : ∀ s, stop₁ s → stop₂ s)
    (hPost : ∀ o, post₁ o → post₂ o) :
    ∀ {fuel : Nat} {s : State},
      WpUntilFuel step stop₁ post₁ fuel s →
      WpUntilFuel step stop₂ post₂ fuel s
  | 0, s, h => hStop s h
  | _ + 1, s, .inl h => .inl (hStop s h)
  | _ + 1, _, .inr ⟨hEx, hAll⟩ =>
    .inr ⟨hEx, fun r hr => by
      have hR := hAll r hr
      cases r with
      | step s' => exact WpUntilFuel.mono hStop hPost hR
      | done o => exact hPost o hR
      | fault _ => exact hR⟩

theorem WpWithinFuel.mono {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {stop₁ stop₂ : State → Prop} {post₁ post₂ : Out → Prop} {s : State}
    (hStop : ∀ s', stop₁ s' → stop₂ s')
    (hPost : ∀ o, post₁ o → post₂ o)
    (hWp : WpWithinFuel step stop₁ post₁ s) :
    WpWithinFuel step stop₂ post₂ s := by
  cases hWp with
  | intro fuel h => exact ⟨fuel, WpUntilFuel.mono hStop hPost h⟩

theorem wpFuel_iff_wpUntilFuel_false {State Out : Type}
    (step : State → StepResult State Out → Prop) (post : Out → Prop) :
    ∀ (fuel : Nat) (s : State),
      WpFuel step post fuel s ↔
        WpUntilFuel step (fun _ => False) post fuel s
  | 0, _ => Iff.rfl
  | fuel + 1, s => by
    constructor
    · intro ⟨hEx, hAll⟩
      refine .inr ⟨hEx, fun r hr => ?_⟩
      have hR := hAll r hr
      cases r with
      | step s' => exact (wpFuel_iff_wpUntilFuel_false step post fuel s').mp hR
      | done _ => exact hR
      | fault _ => exact hR
    · intro h
      cases h with
      | inl hFalse => nomatch hFalse
      | inr hStep =>
        refine ⟨hStep.1, fun r hr => ?_⟩
        have hR := hStep.2 r hr
        cases r with
        | step s' =>
          exact (wpFuel_iff_wpUntilFuel_false step post fuel s').mpr hR
        | done _ => exact hR
        | fault _ => exact hR

/-- Equivalence between `TerminatesWithinFuel` and `WpWithinFuel` at
`stop := fun _ => False`. -/
theorem terminatesWithinFuel_iff {State Out : Type}
    (step : State → StepResult State Out → Prop) (post : Out → Prop)
    (s : State) :
    TerminatesWithinFuel step post s ↔
      WpWithinFuel step (fun _ => False) post s := by
  constructor
  · intro ⟨fuel, h⟩
    exact ⟨fuel, (wpFuel_iff_wpUntilFuel_false step post fuel s).mp h⟩
  · intro ⟨fuel, h⟩
    exact ⟨fuel, (wpFuel_iff_wpUntilFuel_false step post fuel s).mpr h⟩

/-- Reflexive-transitive closure of `.step` transitions in `step`. -/
inductive RelStepStar {State Out : Type}
    (step : State → StepResult State Out → Prop) : State → State → Prop where
  | refl (s : State) : RelStepStar step s s
  | tail {s₁ s₂ s₃ : State} :
      RelStepStar step s₁ s₂ → step s₂ (.step s₃) → RelStepStar step s₁ s₃

theorem wpFuel_step_inv {State Out : Type}
    {step : State → StepResult State Out → Prop} {post : Out → Prop} :
    ∀ {fuel : Nat} {s s' : State},
      WpFuel step post fuel s →
      step s (.step s') →
      ∃ fuel', WpFuel step post fuel' s'
  | 0, _, _, h, _ => by nomatch h
  | fuel + 1, _, s', ⟨_, hAll⟩, hStep => ⟨fuel, hAll (.step s') hStep⟩

theorem TerminatesWithinFuel.preserved_by_star {State Out : Type}
    {step : State → StepResult State Out → Prop} {post : Out → Prop}
    {s₀ s : State}
    (hTerm : TerminatesWithinFuel step post s₀)
    (hReach : RelStepStar step s₀ s) :
    TerminatesWithinFuel step post s := by
  induction hReach with
  | refl => exact hTerm
  | tail _ hStep ih =>
    cases ih with
    | intro fuel hF => exact wpFuel_step_inv hF hStep

/-- Trace safety adequacy: from any `TerminatesWithinFuel` start state `s₀`,
every reachable state can step, never faults (`.fault k`), and satisfies `post`
on every `.done out` transition. -/
theorem TerminatesWithinFuel.trace_safe {State Out : Type}
    {step : State → StepResult State Out → Prop} {post : Out → Prop}
    {s₀ s : State}
    (hTerm : TerminatesWithinFuel step post s₀)
    (hReach : RelStepStar step s₀ s) :
    (∃ r, step s r) ∧
      (∀ r, step s r → ∀ k, r ≠ .fault k) ∧
      (∀ out, step s (.done out) → post out) := by
  cases hTerm.preserved_by_star hReach with
  | intro fuel hF =>
    cases fuel with
    | zero => nomatch hF
    | succ n =>
      exact ⟨hF.1,
             fun r hr k hEq => by rw [hEq] at hr; exact hF.2 (.fault k) hr,
             fun out hDone => hF.2 (.done out) hDone⟩

/-! ## 3. Sequencing (`bind_block`), Call, & Loop Combinators -/

theorem WpUntilFuel.trans {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {mid stop : State → Prop} {post : Out → Prop} :
    ∀ {f₁ f₂ : Nat} {s : State},
      WpUntilFuel step mid post f₁ s →
      (∀ s', mid s' → WpUntilFuel step stop post f₂ s') →
      WpUntilFuel step stop post (f₁ + f₂) s
  | 0, _, s, hMid, hCont => by
    rw [Nat.zero_add]
    exact hCont s hMid
  | f₁ + 1, f₂, s, .inl hMid, hCont =>
    WpUntilFuel.mono_fuel (Nat.le_add_left f₂ (f₁ + 1)) (hCont s hMid)
  | f₁ + 1, f₂, _, .inr ⟨hEx, hAll⟩, hCont => by
    rw [Nat.succ_add]
    refine .inr ⟨hEx, fun r hr => ?_⟩
    have hR := hAll r hr
    cases r with
    | step s' => exact WpUntilFuel.trans hR hCont
    | done _ => exact hR
    | fault _ => exact hR

/-- Relational basic-block sequencing (`bind_block`): composes `{pre} → {mid}`
and `{mid} → {stop}` with zero manual fuel addition. -/
theorem UniformWpWithinFuel.bind_block {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {pre mid stop : State → Prop} {post : Out → Prop}
    (h₁ : UniformWpWithinFuel step pre mid post)
    (h₂ : UniformWpWithinFuel step mid stop post) :
    UniformWpWithinFuel step pre stop post := by
  cases h₁ with
  | intro f₁ hf₁ =>
    cases h₂ with
    | intro f₂ hf₂ =>
      exact ⟨f₁ + f₂, fun s hPre => WpUntilFuel.trans (hf₁ s hPre) hf₂⟩

/-- Compose a pointwise `WpWithinFuel` prefix with a `UniformWpWithinFuel`
continuation. -/
theorem WpWithinFuel.bind_uniform {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {mid stop : State → Prop} {post : Out → Prop} {s : State}
    (h₁ : WpWithinFuel step mid post s)
    (h₂ : UniformWpWithinFuel step mid stop post) :
    WpWithinFuel step stop post s := by
  cases h₁ with
  | intro f₁ hf₁ =>
    cases h₂ with
    | intro f₂ hf₂ =>
      exact ⟨f₁ + f₂, WpUntilFuel.trans hf₁ hf₂⟩

/-- Pointwise single-state cut (`mid := fun s' => s' = s₁`). -/
theorem WpWithinFuel.bind_state {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {stop : State → Prop} {post : Out → Prop} {s₀ s₁ : State}
    (h₁ : WpWithinFuel step (fun s' => s' = s₁) post s₀)
    (h₂ : WpWithinFuel step stop post s₁) :
    WpWithinFuel step stop post s₀ :=
  h₁.bind_uniform
    (by
      cases h₂ with
      | intro f₂ hf₂ =>
        exact ⟨f₂, fun s' hEq => by rw [hEq]; exact hf₂⟩)

/-- Single relational transition into `WpWithinFuel`. -/
theorem WpWithinFuel.step_rel {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {stop : State → Prop} {post : Out → Prop} {s : State} {mid : State → Prop}
    (hEx : ∃ r, step s r)
    (hStep : ∀ r, step s r →
      match r with
      | .step s' => mid s'
      | .done out => post out
      | .fault _ => False)
    (hCont : UniformWpWithinFuel step mid stop post) :
    WpWithinFuel step stop post s := by
  cases hCont with
  | intro fCont hfCont =>
    refine ⟨fCont + 1, .inr ⟨hEx, fun r hr => ?_⟩⟩
    have hR := hStep r hr
    cases r with
    | step s' => exact hfCont s' hR
    | done _ => exact hR
    | fault _ => exact hR

/-- Bracket a call site (`pre → atCall → postCall → stop`) without exposing
pre-call, call, or post-call fuel constants. -/
theorem UniformWpWithinFuel.call_bracket {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {pre atCall postCall stop : State → Prop} {post : Out → Prop}
    (hPre : UniformWpWithinFuel step pre atCall post)
    (hCall : ∀ s, atCall s →
      (∃ r, step s r) ∧
        ∀ r, step s r →
          match r with
          | .step s' => postCall s'
          | .done out => post out
          | .fault _ => False)
    (hPost : UniformWpWithinFuel step postCall stop post) :
    UniformWpWithinFuel step pre stop post := by
  have hCallU : UniformWpWithinFuel step atCall postCall post :=
    ⟨1, fun s hAt => by
      have ⟨hEx, hAll⟩ := hCall s hAt
      refine .inr ⟨hEx, fun r hr => ?_⟩
      have hR := hAll r hr
      cases r with
      | step _ => exact hR
      | done _ => exact hR
      | fault _ => exact hR⟩
  exact (hPre.bind_block hCallU).bind_block hPost

/-- Ranked `Nat`-induction loop combinator for relational semantics: if `inv 0`
reaches `exitInv` within uniform fuel and each `inv (n + 1)` body iteration
reaches `inv n ∨ exitInv` within uniform body fuel (regardless of whether the
body takes `k` or `k + 2` steps after overflow-check insertion), then every
`inv n` reaches `exitInv` within fuel. -/
theorem UniformWpWithinFuel.loop_nat {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {inv : Nat → State → Prop} {exitInv : State → Prop} {post : Out → Prop}
    (hBase : UniformWpWithinFuel step (inv 0) exitInv post)
    (hBody : UniformWpWithinFuel step
      (fun s => ∃ n, inv (n + 1) s)
      (fun _ => True) post → True := fun _ => trivial)
    (hStep : ∃ bodyFuel, ∀ n s, inv (n + 1) s →
      WpUntilFuel step (fun s' => inv n s' ∨ exitInv s') post bodyFuel s) :
    ∀ n, UniformWpWithinFuel step (inv n) exitInv post := by
  let _ := hBody
  cases hStep with
  | intro bodyFuel hB =>
    intro n
    induction n with
    | zero => exact hBase
    | succ k ih =>
      cases ih with
      | intro fK hfK =>
        refine ⟨bodyFuel + fK, fun s hInv => ?_⟩
        exact WpUntilFuel.trans (hB k s hInv) (fun s' hOr => by
          cases hOr with
          | inl hNext => exact hfK s' hNext
          | inr hExit =>
            exact WpUntilFuel.mono_fuel (Nat.zero_le fK) hExit)

/-- Deterministic pointwise `StepWithinFuel.bind_block`: requires no uniform
fuel bound across `mid` states because `eval` is deterministic (`0`
`Classical.choice`). -/
theorem StepWithinFuel.bind_block {State Out : Type}
    {eval : State → StepResult State Out}
    {mid stop : State → Prop} {post : Out → Prop} {s₀ : State}
    (h₁ : StepWithinFuel eval mid post s₀)
    (h₂ : ∀ s₁, mid s₁ → StepWithinFuel eval stop post s₁) :
    StepWithinFuel eval stop post s₀ := by
  cases h₁ with
  | intro f₁ hf₁ =>
    induction f₁ generalizing s₀ with
    | zero => exact h₂ s₀ hf₁
    | succ k ih =>
      cases hf₁ with
      | inl hMid => exact h₂ s₀ hMid
      | inr hStep =>
        cases hEv : eval s₀ with
        | step s' =>
          rw [hEv] at hStep
          cases ih hStep with
          | intro f₂ hf₂ =>
            refine ⟨f₂ + 1, .inr ?_⟩
            rw [hEv]
            exact hf₂
        | done out =>
          rw [hEv] at hStep
          refine ⟨1, .inr ?_⟩
          rw [hEv]
          exact hStep
        | fault knd =>
          rw [hEv] at hStep
          nomatch hStep

theorem StepWithinFuel.det_step {State Out : Type}
    {eval : State → StepResult State Out}
    {stop : State → Prop} {post : Out → Prop} {s s' : State}
    (hEv : eval s = .step s')
    (hNext : StepWithinFuel eval stop post s') :
    StepWithinFuel eval stop post s := by
  cases hNext with
  | intro f hf =>
    refine ⟨f + 1, .inr ?_⟩
    rw [hEv]
    exact hf

theorem StepWithinFuel.det_done {State Out : Type}
    {eval : State → StepResult State Out}
    {stop : State → Prop} {post : Out → Prop} {s : State} {out : Out}
    (hEv : eval s = .done out) (hPost : post out) :
    StepWithinFuel eval stop post s := by
  refine ⟨1, .inr ?_⟩
  rw [hEv]
  exact hPost

/-- Deterministic ranked `Nat` loop combinator (no uniform body-fuel hypothesis
needed). -/
theorem StepWithinFuel.loop_nat {State Out : Type}
    {eval : State → StepResult State Out}
    {inv : Nat → State → Prop} {exitInv : State → Prop} {post : Out → Prop}
    (hBase : ∀ s, inv 0 s → StepWithinFuel eval exitInv post s)
    (hBody : ∀ n s, inv (n + 1) s →
      StepWithinFuel eval (fun s' => inv n s' ∨ exitInv s') post s) :
    ∀ n s, inv n s → StepWithinFuel eval exitInv post s
  | 0, s, hInv => hBase s hInv
  | n + 1, s, hInv =>
    (hBody n s hInv).bind_block (fun s' hOr => by
      cases hOr with
      | inl hNext => exact StepWithinFuel.loop_nat hBase hBody n s' hNext
      | inr hExit => exact ⟨0, hExit⟩)

/-! ## 4. Checked Unsigned `subWithOverflow` & Block-Insertion Invariance -/

theorem intWidth_bitWidth_le_128 (w : IntWidth) : w.bitWidth ≤ 128 := by
  cases w <;> decide

private theorem bv128_eq_of_toNat {a b : BitVec 128}
    (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofFin fa =>
    cases b with
    | ofFin fb => exact congrArg BitVec.ofFin (Fin.eq_of_val_eq h)

private theorem bv128_bne_self (x : BitVec 128) : (x != x) = false := by
  change (!(x == x)) = false
  rw [beq_self_eq_true x]
  rfl

/-- `truncateBits w` is the identity on `BitVec.ofNat 128 n` whenever
`n < 2^w.bitWidth`. -/
theorem truncateBits_ofNat_lt_width (w : IntWidth) {n : Nat}
    (hLt : n < Nat.pow 2 w.bitWidth) :
    truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  have hLt128 : n < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hLt (nat_two_pow_le_of_le (intWidth_bitWidth_le_128 w))
  have hShift0 :
      Nat.shiftRight (BitVec.ofNat 128 n).toNat 0 = n :=
    bv_toNat_ofNat_of_lt hLt128
  cases w <;>
    (apply bv128_eq_of_toNat
     dsimp only [truncateBits, bvZeroExtend, bvExtractLsb, bvExtractLsb',
       IntWidth.bitWidth, IntWidth.byteSize] at hLt
     dsimp only [truncateBits, bvZeroExtend, bvExtractLsb, bvExtractLsb',
       IntWidth.bitWidth, IntWidth.byteSize]
     rw [hShift0]
     repeat rw [bv_toNat_ofNat_of_lt hLt])

/-- `decodeScalar` of an in-range unsigned `BitVec.ofNat 128 n` returns
`Int.ofNat n`. -/
theorem decodeScalar_unsigned_ofNat {w : IntWidth} {n : Nat}
    (hLt : n < Nat.pow 2 w.bitWidth) :
    decodeScalar ⟨w, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
  unfold decodeScalar
  dsimp only [ite_false]
  rw [truncateBits_ofNat_lt_width w hLt]
  have hLt128 : n < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hLt (nat_two_pow_le_of_le (intWidth_bitWidth_le_128 w))
  exact congrArg Int.ofNat (Nat.mod_eq_of_lt hLt128)

/-- Exact non-overflowing `evalArithOp .subWithOverflow` evaluation on unsigned
integers `b ≤ a < 2^w.bitWidth`: produces `(a - b, false)`. -/
theorem evalArithOp_subWithOverflow_unsigned_ok (w : IntWidth) {a b : Nat}
    (hLe : b ≤ a) (hBound : a < Nat.pow 2 w.bitWidth) :
    evalArithOp .subWithOverflow w false (Int.ofNat a) (Int.ofNat b) =
      .ok (.tuple [.scalar ⟨w, false, BitVec.ofNat 128 (a - b)⟩,
                   .bool false]) := by
  have hDiffLtW : a - b < Nat.pow 2 w.bitWidth :=
    Nat.lt_of_le_of_lt (Nat.sub_le a b) hBound
  have hDiffLt128 : a - b < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hDiffLtW
      (nat_two_pow_le_of_le (intWidth_bitWidth_le_128 w))
  have hPow128 : (HPow.hPow (2 : Int) 128) = Int.ofNat (Nat.pow 2 128) := rfl
  have hNotNeg : decide (Int.ofNat (a - b) < 0) = false := by
    cases hD : decide (Int.ofNat (a - b) < 0) with
    | false => rfl
    | true =>
      exact False.elim
        (int_not_lt_of_ge (int_ofNat_zero_le (a - b)) (of_decide_eq_true hD))
  have hNotBig :
      decide (Int.ofNat (a - b) ≥ HPow.hPow (2 : Int) 128) = false := by
    rw [hPow128]
    cases hD : decide (Int.ofNat (a - b) ≥ Int.ofNat (Nat.pow 2 128)) with
    | false => rfl
    | true =>
      have hGe : Nat.pow 2 128 ≤ a - b :=
        (int_ofNat_le_iff _ _).mp (of_decide_eq_true hD)
      exact False.elim (Nat.not_lt_of_ge hGe hDiffLt128)
  have hTrunc :
      truncateScalar w false (Int.ofNat (a - b)) =
        .ok (⟨w, false, BitVec.ofNat 128 (a - b)⟩, false) := by
    dsimp only [truncateScalar, bvOfInt, intEmod, Int.natAbs, Int.toNat]
    have hMod : Nat.mod (a - b) (Nat.pow 2 128) = a - b :=
      Nat.mod_eq_of_lt hDiffLt128
    rw [hMod, truncateBits_ofNat_lt_width w hDiffLtW,
        bv128_bne_self (BitVec.ofNat 128 (a - b))]
    rfl
  dsimp only [evalArithOp, BinOp.isUnchecked, BinOp.isOverflowing]
  rw [int_ofNat_sub_of_le hLe, hTrunc, hNotNeg, hNotBig]
  rfl

/-- Exact underflowing `evalArithOp .subWithOverflow` evaluation on unsigned
integers `a < b`: sets the overflow boolean to `true` without faulting. -/
theorem evalArithOp_subWithOverflow_unsigned_underflow (w : IntWidth)
    {a b : Nat} (hLt : a < b) :
    ∃ wrapped : ScalarVal,
      evalArithOp .subWithOverflow w false (Int.ofNat a) (Int.ofNat b) =
        .ok (.tuple [.scalar wrapped, .bool true]) := by
  have hNeg : decide (Int.negSucc (b - a - 1) < 0) = true :=
    decide_eq_true (int_negSucc_lt_ofNat (b - a - 1) 0)
  dsimp only [evalArithOp, truncateScalar, BinOp.isUnchecked,
    BinOp.isOverflowing]
  rw [int_ofNat_sub_of_lt hLt, hNeg]
  exact ⟨_, rfl⟩

/-- Checked-subtraction + `assert(!ovf)` two-step combinator:
1. When `b ≤ a < 2^w.bitWidth`, `evalArithOp .subWithOverflow` evaluates to
   `(a - b, false)`, the `assert` takes its normal branch `sOk (a - b)` with
   overflow flag `false`, and `WpWithinFuel` absorbs the 2 guard steps.
2. When `a < b` (underflow) and `post (.aborted cmAbort)` holds, `evalArithOp`
   evaluates to `(wrapped, true)` and `assert` cleanly aborts into `post`. -/
theorem WpWithinFuel.step_subWithOverflow_assert {State : Type}
    {step : State → StepResult State TerminalOut → Prop}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (w : IntWidth) {a b : Nat} {s₀ : State}
    (sMid : ScalarVal → Bool → State) (sOk : Nat → State)
    (cmAbort : CallerMemory)
    (hBoundA : a < Nat.pow 2 w.bitWidth)
    (hStepArith : ∀ sv ovf,
      evalArithOp .subWithOverflow w false (Int.ofNat a) (Int.ofNat b) =
        .ok (.tuple [.scalar sv, .bool ovf]) →
      (∃ r, step s₀ r) ∧
        ∀ r, step s₀ r → r = .step (sMid sv ovf))
    (hStepAssert : ∀ sv ovf,
      (∃ r, step (sMid sv ovf) r) ∧
        ∀ r, step (sMid sv ovf) r →
          if ovf then r = .done (.aborted cmAbort)
          else r = .step (sOk sv.bits.toNat))
    (hOkCont : b ≤ a → WpWithinFuel step stop post (sOk (a - b)))
    (hAbortOk : a < b → post (.aborted cmAbort)) :
    WpWithinFuel step stop post s₀ := by
  cases Nat.lt_or_ge a b with
  | inr hLe =>
    have hArith := evalArithOp_subWithOverflow_unsigned_ok w hLe hBoundA
    have ⟨hEx1, hAll1⟩ := hStepArith _ false hArith
    have ⟨hEx2, hAll2⟩ :=
      hStepAssert ⟨w, false, BitVec.ofNat 128 (a - b)⟩ false
    have hDiffLt128 : a - b < Nat.pow 2 128 :=
      Nat.lt_of_le_of_lt (Nat.sub_le a b)
        (Nat.lt_of_lt_of_le hBoundA
          (nat_two_pow_le_of_le (intWidth_bitWidth_le_128 w)))
    have hToNat : (BitVec.ofNat 128 (a - b)).toNat = a - b :=
      Nat.mod_eq_of_lt hDiffLt128
    cases hOkCont hLe with
    | intro fCont hfCont =>
      refine ⟨fCont + 2, .inr ⟨hEx1, fun r1 hr1 => ?_⟩⟩
      rw [hAll1 r1 hr1]
      refine .inr ⟨hEx2, fun r2 hr2 => ?_⟩
      have hR2 : r2 = .step (sOk (BitVec.ofNat 128 (a - b)).toNat) :=
        hAll2 r2 hr2
      rw [hToNat] at hR2
      rw [hR2]
      exact hfCont
  | inl hLt =>
    have ⟨sv, hArith⟩ := evalArithOp_subWithOverflow_unsigned_underflow w hLt
    have ⟨hEx1, hAll1⟩ := hStepArith sv true hArith
    have ⟨hEx2, hAll2⟩ := hStepAssert sv true
    refine ⟨2, .inr ⟨hEx1, fun r1 hr1 => ?_⟩⟩
    rw [hAll1 r1 hr1]
    refine .inr ⟨hEx2, fun r2 hr2 => ?_⟩
    have hR2 : r2 = .done (.aborted cmAbort) := hAll2 r2 hr2
    rw [hR2]
    exact hAbortOk hLt

/-- Block-insertion invariance: replacing a direct unchecked transition
`{pre} → {mid}` with a multi-step checked-arithmetic guard block `{pre} → {mid}`
leaves the composed specification `UniformWpWithinFuel step pre stop post`
completely unchanged. -/
theorem UniformWpWithinFuel.insert_checked_block {State Out : Type}
    {step : State → StepResult State Out → Prop}
    {pre mid stop : State → Prop} {post : Out → Prop}
    (hGuardBlock : UniformWpWithinFuel step pre mid post)
    (hDownstream : UniformWpWithinFuel step mid stop post) :
    UniformWpWithinFuel step pre stop post :=
  hGuardBlock.bind_block hDownstream

end Anneal.Generic

end
