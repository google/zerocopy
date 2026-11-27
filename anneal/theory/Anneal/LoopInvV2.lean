-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Framework.StepWp
public import Anneal.MirWp.V2StepShield

public section

namespace Anneal.LoopInvV2

open Trusted.MirAst Trusted.MirSemantics Anneal.Framework.StepWp Anneal.MirWp

/-!
# Profile v2 Loop-Invariant Combinators (`Anneal.LoopInvV2`)

The Profile v2 counterpart of `Anneal.LoopInv`. Every combinator here is
stated over the trusted Profile v2 transition `evalStepV2` (through
`evalStepV2Choice` and `ValidChoice`, exactly as `StepV2` uses them) and hands
off to the Profile v2 judgments `RunsV2`, `execProgV2`, `SatisfiesPostV2`,
`DivergesV2`, and `BehaviorV2`.

1. **Checkpoint Weakest Precondition (`wpUntilV2`, `execUntilV2`):**
   `wpUntilV2` runs a program until it reaches a state satisfying a checkpoint
   predicate `stop`, while accounting for early termination (`onDone`) and
   faults (`onFault`). Checkpoints compose (`wpUntilV2_bind`), hand over to
   `RunsV2` (`wpUntilV2_to_runsV2`), and yield the trusted Profile v2
   judgments (`wellFormed_and_spec_of_wpUntilV2`).
2. **Loop-Invariant Induction (`wpLoopV2_nat`, `wpLoopV2_nat_exists`,
   `wpLoopV2_countdown`, `wpLoopV2_list`, `wpLoopV2_list_split`,
   `wpLoopV2_state_exists`):** an invariant at a loop head, with a decreasing
   `Nat` variant, an exact iteration count, or a list, yields a checkpoint
   proof for the whole loop.
3. **Frames:** a checkpoint predicate is a predicate on the whole `State`, so
   it sees the frame stack. `LoopHeadV2 callers frame b P` names a loop head
   structurally: the active frame is `frame` (body and return continuation) at
   the first statement of block `b` above exactly the caller frames `callers`,
   so every iteration between two loop heads returns to the same frame.
   `evalStepV2_frame_lift` shows that a step that neither calls nor returns
   runs the active frame alone, whatever caller frames lie beneath it.
4. **Partial Correctness (`wlpUntilV2`, `WlpV2`):** `WlpV2 p stop post s`
   says that every execution from `s` that terminates before reaching
   `stop` terminates with an outcome satisfying `post`; faulting and
   diverging executions are unconstrained. Its loop rule `wlpLoopV2` needs no
   variant, and `behaviorV2_post_of_wlpV2` turns a proof from the initial
   state into a claim about every `BehaviorV2` outcome.
-/

/-! ## Part I: Checkpoint Weakest Precondition (`wpUntilV2`, `execUntilV2`) -/

/-- Fuel-bounded weakest precondition of Profile v2 execution up to a
checkpoint: every execution of `p` from `s` reaches a state satisfying `stop`
within `fuel` steps of `evalStepV2`, unless it first terminates with an outcome
satisfying `onDone` or first faults with a kind satisfying `onFault`. -/
@[expose] def wpUntilV2 (p : Program) (stop : State → Prop)
    (onDone : TerminalOut → Prop) (onFault : FaultKind → Prop)
    (fuel : Nat) (s : State) : Prop :=
  wpUntilPred (ValidChoice p) (evalStepV2Choice p) stop (fun _ => onDone)
    (fun _ => onFault) fuel s

/-- Checkpoint weakest precondition that forbids every fault. -/
abbrev wpUntilOkV2 (p : Program) (stop : State → Prop)
    (onDone : TerminalOut → Prop) (fuel : Nat) (s : State) : Prop :=
  wpUntilV2 p stop onDone (fun _ => False) fuel s

/-- Checkpoint weakest precondition that forbids early termination and
faults. -/
abbrev wpReachV2 (p : Program) (stop : State → Prop) (fuel : Nat)
    (s : State) : Prop :=
  wpUntilV2 p stop (fun _ => False) (fun _ => False) fuel s

/-- Deterministic counterpart of `wpUntilV2` over `evalStepV2 p`. -/
@[expose] def execUntilV2 (p : Program) (stop : State → Prop)
    (onDone : TerminalOut → Prop) (onFault : FaultKind → Prop)
    (fuel : Nat) (s : State) : Prop :=
  execUntilPred (evalStepV2 p) stop (fun _ => onDone) (fun _ => onFault) fuel s

/-- `ValidChoice` admits exactly the choice `0`. -/
theorem validChoice_iff (p : Program) :
    ∀ (s : State) (c : Choice), ValidChoice p s c ↔ c = 0 :=
  fun _ _ => Iff.rfl

/-- `evalStepV2Choice` ignores the choice. -/
theorem evalStepV2Choice_eq (p : Program) (c : Choice) (s : State) :
    evalStepV2Choice p c s = evalStepV2 p s :=
  rfl

/-- Unfold `execOutcomeStateV2` at fuel `fuel + 1`. -/
theorem execOutcomeStateV2_succ_iff {p : Program}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State} :
    execOutcomeStateV2 p onDone onFault (fuel + 1) s ↔
      (match evalStepV2 p s with
        | .step st' => execOutcomeStateV2 p onDone onFault fuel st'
        | .done out => onDone out
        | .fault k => onFault k) :=
  Iff.rfl

/-- `execOutcomeStateV2` is the generic deterministic step predicate over
`evalStepV2`. -/
theorem execOutcomeStateV2_iff_execStepPred {p : Program}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} :
    ∀ {fuel : Nat} {s : State},
      execOutcomeStateV2 p onDone onFault fuel s ↔
        execStepPred (evalStepV2Choice p 0) (fun _ => onDone)
          (fun _ => onFault) fuel s
  | 0, _ => Iff.rfl
  | fuel + 1, s => by
    rw [execOutcomeStateV2_succ_iff, execStepPred_succ_iff,
      evalStepV2Choice_eq]
    cases evalStepV2 p s with
    | step st' => exact execOutcomeStateV2_iff_execStepPred
    | done out => exact Iff.rfl
    | fault k => exact Iff.rfl

/-- Unfold `wpUntilV2` at fuel `0`. -/
theorem wpUntilV2_zero_iff {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} {s : State} :
    wpUntilV2 p stop onDone onFault 0 s ↔ stop s :=
  Iff.rfl

/-- Transport `wpUntilV2` along an equation between fuel budgets. -/
theorem wpUntilV2_fuel_cast {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {a b : Nat} {s : State} (hEq : a = b)
    (h : wpUntilV2 p stop onDone onFault a s) :
    wpUntilV2 p stop onDone onFault b s :=
  wpUntilPred_fuel_cast hEq h

/-- A state that already satisfies `stop` satisfies `wpUntilV2` at every
fuel. -/
theorem wpUntilV2_stop {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State} (h : stop s) :
    wpUntilV2 p stop onDone onFault fuel s :=
  wpUntilPred_stop h

/-- Single-step introduction rule for `wpUntilV2`. -/
theorem wpUntilV2_step {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State}
    (h : match evalStepV2 p s with
      | .step s' => wpUntilV2 p stop onDone onFault fuel s'
      | .done out => onDone out
      | .fault k => onFault k) :
    wpUntilV2 p stop onDone onFault (fuel + 1) s := by
  refine wpUntilPred_step (validChoice := ValidChoice p) (c₀ := 0)
    (validChoice_iff p) ?_
  rw [evalStepV2Choice_eq]
  cases hEv : evalStepV2 p s <;> rw [hEv] at h <;> exact h

/-- Extend `wpUntilV2` backwards across one step `evalStepV2 p s = .step s'`.
-/
theorem wpUntilV2_step_eq {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s s' : State}
    (hStep : evalStepV2 p s = .step s')
    (h : wpUntilV2 p stop onDone onFault fuel s') :
    wpUntilV2 p stop onDone onFault (fuel + 1) s := by
  refine wpUntilV2_step ?_
  rw [hStep]
  exact h

/-- A step that terminates with an accepted outcome satisfies `wpUntilV2`. -/
theorem wpUntilV2_done_eq {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State} {out : TerminalOut}
    (hStep : evalStepV2 p s = .done out) (h : onDone out) :
    wpUntilV2 p stop onDone onFault (fuel + 1) s := by
  refine wpUntilV2_step ?_
  rw [hStep]
  exact h

/-- A step that faults with an accepted kind satisfies `wpUntilV2`. -/
theorem wpUntilV2_fault_eq {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State} {k : FaultKind}
    (hStep : evalStepV2 p s = .fault k) (h : onFault k) :
    wpUntilV2 p stop onDone onFault (fuel + 1) s := by
  refine wpUntilV2_step ?_
  rw [hStep]
  exact h

/-- Exact equivalence between `wpUntilV2` and the deterministic
`execUntilV2`. -/
theorem wpUntilV2_iff_execUntilV2 {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} :
    ∀ {fuel : Nat} {s : State},
      wpUntilV2 p stop onDone onFault fuel s ↔
      execUntilV2 p stop onDone onFault fuel s :=
  wpUntilPred_iff_execUntilPred (validChoice := ValidChoice p) (c₀ := 0)
    (validChoice_iff p)

/-- Lift a deterministic `execUntilV2` derivation into `wpUntilV2`. -/
theorem wpUntilV2_of_execUntilV2 {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State}
    (h : execUntilV2 p stop onDone onFault fuel s) :
    wpUntilV2 p stop onDone onFault fuel s :=
  wpUntilV2_iff_execUntilV2.mpr h

/-- Rule of consequence for `wpUntilV2`. -/
theorem wpUntilV2_mono {p : Program} {stop₁ stop₂ : State → Prop}
    {onDone₁ onDone₂ : TerminalOut → Prop}
    {onFault₁ onFault₂ : FaultKind → Prop}
    (hStop : ∀ s, stop₁ s → stop₂ s)
    (hDone : ∀ out, onDone₁ out → onDone₂ out)
    (hFault : ∀ k, onFault₁ k → onFault₂ k)
    {fuel : Nat} {s : State}
    (h : wpUntilV2 p stop₁ onDone₁ onFault₁ fuel s) :
    wpUntilV2 p stop₂ onDone₂ onFault₂ fuel s :=
  wpUntilPred_mono hStop (fun _ => hDone) (fun _ => hFault) h

/-- Fuel weakening for `wpUntilV2`. -/
theorem wpUntilV2_fuel_mono {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel₁ fuel₂ : Nat} {s : State} (hLe : fuel₁ ≤ fuel₂)
    (h : wpUntilV2 p stop onDone onFault fuel₁ s) :
    wpUntilV2 p stop onDone onFault fuel₂ s :=
  wpUntilPred_fuel_mono hLe h

/-- Sequential composition of checkpoints: if `s` reaches `mid` within `f₁`
steps and every `mid` state reaches `stop` within `f₂` steps, then `s` reaches
`stop` within `f₁ + f₂` steps. -/
theorem wpUntilV2_bind {p : Program} {mid stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {f₁ f₂ : Nat} {s : State}
    (h : wpUntilV2 p mid onDone onFault f₁ s)
    (hK : ∀ s', mid s' → wpUntilV2 p stop onDone onFault f₂ s') :
    wpUntilV2 p stop onDone onFault (f₁ + f₂) s :=
  wpUntilPred_bind h hK

/-- Sequential composition of checkpoints with existential fuel. -/
theorem wpUntilV2_bind_exists {p : Program} {mid stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {s : State}
    (h : ∃ f₁, wpUntilV2 p mid onDone onFault f₁ s)
    (hK : ∀ s', mid s' → ∃ f₂, wpUntilV2 p stop onDone onFault f₂ s') :
    ∃ F, wpUntilV2 p stop onDone onFault F s :=
  wpUntilPred_bind_exists (validChoice := ValidChoice p) (c₀ := 0)
    (validChoice_iff p) h hK

/-- Hand a checkpoint proof over to `execOutcomeStateV2` with existential
fuel: if `s` reaches `stop` and every `stop` state terminates, then `s`
terminates. -/
theorem wpUntilV2_to_execOutcomeStateV2_exists {p : Program}
    {stop : State → Prop} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {s : State}
    (h : ∃ f₁, wpUntilV2 p stop onDone onFault f₁ s)
    (hK : ∀ s', stop s' → ∃ f₂, execOutcomeStateV2 p onDone onFault f₂ s') :
    ∃ F, execOutcomeStateV2 p onDone onFault F s :=
  let ⟨F, hF⟩ := wpUntilPred_to_wpStepPred_exists
    (validChoice := ValidChoice p) (c₀ := 0) (validChoice_iff p) h
    (fun s' hs' =>
      let ⟨f₂, h₂⟩ := hK s' hs'
      ⟨f₂, wpStepPred_of_execStepPred (validChoice_iff p)
        (execOutcomeStateV2_iff_execStepPred.mp h₂)⟩)
  ⟨F, execOutcomeStateV2_iff_execStepPred.mpr
    (execStepPred_of_wpStepPred (validChoice_iff p) hF)⟩

/-- Hand a fault-free checkpoint proof over to `RunsV2`. -/
theorem wpUntilV2_to_runsV2 {p : Program} {stop : State → Prop}
    {post : TerminalOut → Prop} {s : State}
    (h : ∃ f₁, wpUntilOkV2 p stop post f₁ s)
    (hK : ∀ s', stop s' → RunsV2 p post s') :
    RunsV2 p post s :=
  wpUntilV2_to_execOutcomeStateV2_exists h hK

/-- Adequacy of the Profile v2 checkpoint weakest precondition. If
`initStateV2 p q` succeeds with `s₀`, every execution from `s₀` reaches the
checkpoint `stop` (or returns an outcome satisfying `post`) without faulting,
and every `stop` state runs to an outcome satisfying `post`, then `(p, q)`
satisfies the trusted contract `SatisfiesPostV2 p q post` (which includes
`WellFormedV2 p q`), does not diverge, and has a terminating behavior that
satisfies `post`. -/
theorem wellFormed_and_spec_of_wpUntilV2 {p : Program} {q : Query}
    {stop : State → Prop} {post : TerminalOut → Prop} {f₁ : Nat}
    {s₀ : State}
    (hInit : initStateV2 p q = .ok s₀)
    (hWp : wpUntilOkV2 p stop post f₁ s₀)
    (hK : ∀ s', stop s' → RunsV2 p post s') :
    SatisfiesPostV2 p q post ∧ ¬ DivergesV2 p q ∧
      ∃ out, BehaviorV2 p q out ∧ post out :=
  let ⟨F, hF⟩ := wpUntilV2_to_runsV2 ⟨f₁, hWp⟩ hK
  wellFormed_and_spec_of_execV2_base p q F post (by
    unfold execProgV2
    rw [hInit]
    exact hF)

/-! ## Part II: Loop-Invariant Induction Combinators -/

/-- Fixed-budget `Nat`-variant loop rule: each iteration from an `Inv` state
that is not an `Exit` state has a positive variant and within `stepFuel` steps
reaches an `Inv` state with a smaller variant or an `Exit` state. Then every
`Inv` state reaches `Exit` within `rank s * stepFuel` steps. -/
theorem wpLoopV2_nat {p : Program} {Inv Exit : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {rank : State → Nat} {stepFuel : Nat}
    (hStep : ∀ s, Inv s →
      Exit s ∨ (0 < rank s ∧
        wpUntilV2 p (fun s' => (Inv s' ∧ rank s' < rank s) ∨ Exit s')
          onDone onFault stepFuel s))
    (s : State) (hInv : Inv s) :
    wpUntilV2 p Exit onDone onFault (rank s * stepFuel) s :=
  Anneal.Framework.StepWp.wpLoop_nat hStep s hInv

/-- Variable-budget `Nat`-variant loop rule. -/
theorem wpLoopV2_nat_exists {p : Program} {Inv Exit : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {rank : State → Nat}
    (hStep : ∀ s, Inv s →
      Exit s ∨ (0 < rank s ∧ ∃ f,
        wpUntilV2 p (fun s' => (Inv s' ∧ rank s' < rank s) ∨ Exit s')
          onDone onFault f s))
    (s : State) (hInv : Inv s) :
    ∃ F, wpUntilV2 p Exit onDone onFault F s :=
  Anneal.Framework.StepWp.wpLoop_nat_exists
    (validChoice := ValidChoice p) (c₀ := 0) (validChoice_iff p) hStep s hInv

/-- Exact countdown loop rule: `Inv n` records that exactly `n` iterations
remain. -/
theorem wpLoopV2_countdown {p : Program} {Inv : Nat → State → Prop}
    {Exit : State → Prop} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (hBase : ∀ s, Inv 0 s → Exit s)
    (hStep : ∀ n s, Inv (n + 1) s →
      ∃ f, wpUntilV2 p (fun s' => Inv n s' ∨ Exit s') onDone onFault f s) :
    ∀ (n : Nat) (s : State), Inv n s →
      ∃ F, wpUntilV2 p Exit onDone onFault F s :=
  Anneal.Framework.StepWp.wpLoop_countdown
    (validChoice := ValidChoice p) (c₀ := 0) (validChoice_iff p) hBase hStep

/-- Exact countdown loop rule with a fixed per-iteration budget. -/
theorem wpLoopV2_countdown_fuel {p : Program} {Inv : Nat → State → Prop}
    {Exit : State → Prop} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {stepFuel : Nat}
    (hBase : ∀ s, Inv 0 s → Exit s)
    (hStep : ∀ n s, Inv (n + 1) s →
      wpUntilV2 p (fun s' => Inv n s' ∨ Exit s') onDone onFault stepFuel s) :
    ∀ (n : Nat) (s : State), Inv n s →
      wpUntilV2 p Exit onDone onFault (n * stepFuel) s :=
  Anneal.Framework.StepWp.wpLoop_countdown_fuel hBase hStep

/-- List-traversal loop rule: `Inv xs` records the elements that remain. -/
theorem wpLoopV2_list {α : Type} {p : Program}
    {Inv : List α → State → Prop} {Exit : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hBase : ∀ s, Inv [] s → Exit s)
    (hStep : ∀ x xs s, Inv (x :: xs) s →
      ∃ f, wpUntilV2 p (fun s' => Inv xs s' ∨ Exit s') onDone onFault f s) :
    ∀ (xs : List α) (s : State), Inv xs s →
      ∃ F, wpUntilV2 p Exit onDone onFault F s :=
  Anneal.Framework.StepWp.wpLoop_list
    (validChoice := ValidChoice p) (c₀ := 0) (validChoice_iff p) hBase hStep

/-- List loop rule by length: each iteration reaches `Inv ys` for a strictly
shorter `ys`, or `Exit`. -/
theorem wpLoopV2_list_measure {α : Type} {p : Program}
    {Inv : List α → State → Prop} {Exit : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hBase : ∀ s, Inv [] s → Exit s)
    (hStep : ∀ xs s, Inv xs s → xs ≠ [] →
      ∃ f, wpUntilV2 p
        (fun s' => (∃ ys, ys.length < xs.length ∧ Inv ys s') ∨ Exit s')
        onDone onFault f s)
    (xs : List α) (s : State) (hInv : Inv xs s) :
    ∃ F, wpUntilV2 p Exit onDone onFault F s :=
  Anneal.Framework.StepWp.wpLoop_list_measure
    (validChoice := ValidChoice p) (c₀ := 0) (validChoice_iff p)
    hBase hStep xs s hInv

/-- Chunked list-traversal loop rule: each iteration consumes a non-empty
prefix `pre` of `xs = pre ++ rest` and reaches `Inv rest`, or reaches `Exit`.
-/
theorem wpLoopV2_list_split {α : Type} {p : Program}
    {Inv : List α → State → Prop} {Exit : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hBase : ∀ s, Inv [] s → Exit s)
    (hStep : ∀ xs s, Inv xs s → xs ≠ [] →
      ∃ f, wpUntilV2 p
        (fun s' =>
          (∃ pre rest, xs = pre ++ rest ∧ pre ≠ [] ∧ Inv rest s') ∨
            Exit s')
        onDone onFault f s)
    (xs : List α) (s : State) (hInv : Inv xs s) :
    ∃ F, wpUntilV2 p Exit onDone onFault F s :=
  Anneal.Framework.StepWp.wpLoop_list_split
    (validChoice := ValidChoice p) (c₀ := 0) (validChoice_iff p)
    hBase hStep xs s hInv

/-- Breakable `Nat`-variant loop rule: the loop of `wpLoopV2_nat_exists`,
followed by a terminating continuation from every `Exit` state, terminates. An
iteration may also end the execution directly through `onDone`. -/
theorem wpLoopV2_nat_or_done {p : Program} {Inv Exit : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {rank : State → Nat}
    (hStep : ∀ s, Inv s →
      Exit s ∨ (0 < rank s ∧ ∃ f,
        wpUntilV2 p (fun s' => (Inv s' ∧ rank s' < rank s) ∨ Exit s')
          onDone onFault f s))
    (hExit : ∀ s, Exit s → ∃ f, execOutcomeStateV2 p onDone onFault f s)
    (s : State) (hInv : Inv s) :
    ∃ F, execOutcomeStateV2 p onDone onFault F s :=
  wpUntilV2_to_execOutcomeStateV2_exists (wpLoopV2_nat_exists hStep s hInv)
    hExit

/-- Fault-free specialization of `wpLoopV2_nat_or_done` into `RunsV2`. -/
theorem wpLoopV2_state_exists {p : Program} {Inv Exit : State → Prop}
    {post : TerminalOut → Prop} {rank : State → Nat}
    (hStep : ∀ s, Inv s →
      Exit s ∨ (0 < rank s ∧ ∃ f,
        wpUntilOkV2 p (fun s' => (Inv s' ∧ rank s' < rank s) ∨ Exit s')
          post f s))
    (hExit : ∀ s, Exit s → RunsV2 p post s)
    (s : State) (hInv : Inv s) :
    RunsV2 p post s :=
  wpLoopV2_nat_or_done hStep hExit s hInv

/-! ## Part III: Frames -/

/-- The state with frame stack `frames`, caller memory `cm`, and memory `m`.
-/
abbrev mkStateV2 (frames : List FrameState) (cm : CallerMemory)
    (m : MemoryState) : State :=
  { frames := frames, callerMem := cm, mem := m }

/-- `frame` moved to the first statement of block `b` with locals `l`. -/
abbrev frameAtHeadV2 (frame : FrameState) (b : BasicBlockId)
    (l : List LocalSlot) : FrameState :=
  { frame with blockIdx := b, stmtIdx := 0, locals := l }

/-- Loop-head checkpoint: the active frame is `frame` (its body `defId` and its
return continuation `retDst?`/`retTarget?`, which stay fixed while the frame
runs) at the first statement of block `b`, directly above the caller frames
`callers`, and its locals together with the caller memory and the memory
satisfy `P`. Fixing `frame` and `callers` makes every iteration between two
loop heads return to the same frame. -/
@[expose] def LoopHeadV2 (callers : List FrameState) (frame : FrameState)
    (b : BasicBlockId)
    (P : List LocalSlot → CallerMemory → MemoryState → Prop)
    (s : State) : Prop :=
  ∃ l : List LocalSlot,
    s.frames = frameAtHeadV2 frame b l :: callers ∧ P l s.callerMem s.mem

/-- A loop head is the state its frame, caller frames, locals, and memories
determine. -/
theorem LoopHeadV2.elim {callers : List FrameState} {frame : FrameState}
    {b : BasicBlockId}
    {P : List LocalSlot → CallerMemory → MemoryState → Prop} {s : State}
    (h : LoopHeadV2 callers frame b P s) :
    ∃ l cm m,
      s = { frames := frameAtHeadV2 frame b l :: callers, callerMem := cm,
            mem := m } ∧ P l cm m := by
  let ⟨l, hFr, hP⟩ := h
  cases s with
  | mk frames cm m =>
    dsimp only at hFr hP
    subst hFr
    exact ⟨l, cm, m, rfl, hP⟩

/-- A single-frame state built with `stateV2` and `frameV2` is at the loop
head of block `b` of body `defId` exactly when its locals and memories
satisfy `P`. -/
theorem loopHeadV2_stateV2_iff {defId : DefId} {b : BasicBlockId}
    {P : List LocalSlot → CallerMemory → MemoryState → Prop}
    {l : List LocalSlot} {cm : CallerMemory} {m : MemoryState} :
    LoopHeadV2 [] (frameV2 defId 0 0 []) b P
        (stateV2 (frameV2 defId b 0 l) cm m) ↔ P l cm m :=
  ⟨fun ⟨_, hFr, hP⟩ => by
    injection hFr with hHead
    injection hHead with _ _ _ hl
    subst hl
    exact hP,
   fun hP => ⟨l, rfl, hP⟩⟩

/-- Whether `t` is executed by `evalTerminatorV2` on the active frame alone.
The frame-local terminators are listed explicitly; everything else (an
intra-crate call, which pushes a frame, a `return`, which pops one or
finishes, and any terminator kind added later) is not frame-local. -/
@[expose] def isFrameLocalTerminatorV2 : TerminatorKind → Bool
  | .goto _ | .switchInt _ _ | .unreachable | .unwindResume
  | .assert _ _ _ _ _ | .coreCall _ _ _ _ _ | .sysrootCall _ _ _ _ _
  | .drop _ _ _ | .unsupported => true
  | _ => false

/-- The instruction at the active position of `frame` runs the frame alone: it
is a statement, or a terminator for which `isFrameLocalTerminatorV2` holds. -/
@[expose] def FrameLocalPosV2 (p : Program) (frame : FrameState) : Prop :=
  ∀ body bb, activeFrameBody p frame = some body →
    Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb →
    Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none →
    isFrameLocalTerminatorV2 bb.terminator = true

/-- `attachCallers` of a step appends the caller frames. -/
theorem attachCallers_step (callers : List FrameState) (s' : State) :
    attachCallers callers (.step s') =
      .step { s' with frames := s'.frames ++ callers } := by
  cases callers with
  | nil =>
    rw [List.append_nil]
    rfl
  | cons _ _ => rfl

/-- Frame lifting: at a frame-local position, a step of the active frame with
caller frames `callers` beneath it is the step of the active frame alone, with
`callers` attached. -/
theorem evalStepV2_frame_lift {p : Program} {frame : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    (hLocal : FrameLocalPosV2 p frame) :
    evalStepV2 p { frames := frame :: callers, callerMem := cm, mem := m } =
      attachCallers callers
        (evalStepV2 p { frames := [frame], callerMem := cm, mem := m }) := by
  cases callers with
  | nil => rfl
  | cons c cs =>
    unfold evalStepV2
    dsimp only
    cases hB : activeFrameBody p frame with
    | none => rfl
    | some body =>
      dsimp only
      cases hBB : Trusted.MirSemantics.getElem? body.basicBlocks
          frame.blockIdx with
      | none => rfl
      | some bb =>
        dsimp only
        cases hS : Trusted.MirSemantics.getElem? bb.statements
            frame.stmtIdx with
        | some stmt => rfl
        | none =>
          dsimp only
          have hT := hLocal body bb hB hBB hS
          cases hEnd : Nat.beq frame.stmtIdx bb.statements.length with
          | false => rfl
          | true =>
            revert hT
            cases bb.terminator with
            | goto _ | switchInt _ _ | unreachable | unwindResume
            | assert _ _ _ _ _ | coreCall _ _ _ _ _ | sysrootCall _ _ _ _ _
            | drop _ _ _ | unsupported => intro _; rfl
            | _ => intro hT; cases hT

/-- Frame lifting of a single step that continues. -/
theorem evalStepV2_frame_lift_step {p : Program} {frame : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {s' : State} (hLocal : FrameLocalPosV2 p frame)
    (hStep : evalStepV2 p { frames := [frame], callerMem := cm, mem := m } =
      .step s') :
    evalStepV2 p { frames := frame :: callers, callerMem := cm, mem := m } =
      .step { s' with frames := s'.frames ++ callers } := by
  rw [evalStepV2_frame_lift hLocal, hStep]
  exact attachCallers_step callers s'

/-- A statement step of the active frame `frame`, above any caller frames. -/
theorem evalStepV2_stmt_frame {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {stmt : StatementKind}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some stmt) :
    evalStepV2 p (mkStateV2 (frame :: callers) cm m) =
      attachCallers callers (evalStatementV2 body frame m cm stmt) := by
  unfold evalStepV2
  dsimp only
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]

/-- A statement step of the active frame that continues with the single
frame `frame'`, above any caller frames. -/
theorem evalStepV2_stmt_frame_step {p : Program} {body : Body}
    {bb : BasicBlock} {frame frame' : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m m' : MemoryState} {stmt : StatementKind}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some stmt)
    (hS : evalStatementV2 body frame m cm stmt =
      .step (mkStateV2 [frame'] cm m')) :
    evalStepV2 p (mkStateV2 (frame :: callers) cm m) =
      .step (mkStateV2 (frame' :: callers) cm m') := by
  rw [evalStepV2_stmt_frame hBody hBB hStmt, hS]
  exact attachCallers_step callers (mkStateV2 [frame'] cm m')

/-- `frame` advanced to its next statement with locals `l`. -/
abbrev nextStmtV2 (frame : FrameState) (l : List LocalSlot) : FrameState :=
  { frame with stmtIdx := frame.stmtIdx + 1, locals := l }

/-- An `assign` statement of any frame, split into the resolution of its
destination, the evaluation of its rvalue, the write, and the copy-hazard
check. -/
theorem evalStatementV2_assign_frame {body : Body} {frame : FrameState}
    {cm : CallerMemory} {m m1 m2 : MemoryState} {dst : Place} {rv : Rvalue}
    {ty : MirTy} {dest : PlaceDestV2} {v : Val} {l1 l2 : List LocalSlot}
    (hTy : placeStaticTyV2 body.locals dst = some ty)
    (hDest : resolvePlaceDestV2 body.locals frame.locals m dst ty = .ok dest)
    (hRv : evalRvalueV2 body.locals frame.locals m ty rv = .ok (v, l1, m1))
    (hW : writePlaceDestV2 l1 m1 dest ty v = .ok (l2, m2))
    (hHaz : checkAssignCopyHazardV2 body.locals frame.locals m dest ty rv =
      .ok ()) :
    evalStatementV2 body frame m cm (.assign dst rv) =
      .step (mkStateV2 [nextStmtV2 frame l2] cm m2) := by
  unfold evalStatementV2
  dsimp only
  rw [hTy]
  dsimp only
  rw [hDest]
  dsimp only
  rw [hRv]
  dsimp only
  rw [hW]
  dsimp only
  rw [hHaz]

/-- `deallocateStack` of a live, mutable allocation at offset `0` marks it
dead. -/
theorem deallocateStack_ok {m : MemoryState} {aid : AllocId}
    {a : Allocation}
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true) (hMut : a.mutability = .mut) :
    deallocateStack m ⟨aid, 0⟩ =
      .ok { m with
        allocations := replaceAllocation { a with live := false }
          m.allocations } := by
  unfold deallocateStack
  dsimp only
  rw [ite_bool_false (b := !Nat.beq 0 0) rfl, hFind]
  dsimp only
  rw [ite_bool_false (b := !a.live) (by rw [hLive]; rfl), hMut]

/-- `StorageDead` of a local held in memory deallocates its allocation. -/
theorem evalStatementV2_storageDead_frame {body : Body} {frame : FrameState}
    {cm : CallerMemory} {m m1 : MemoryState} {lid : LocalId}
    {old : LocalSlot} {l1 : List LocalSlot}
    (hNz : Nat.beq lid 0 = false)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals lid = some old)
    (hSet : Trusted.MirSemantics.setElem? frame.locals lid .dead = some l1)
    (hDealloc : deallocateLocal m old = .ok m1) :
    evalStatementV2 body frame m cm (.storageDead lid) =
      .step (mkStateV2 [nextStmtV2 frame l1] cm m1) := by
  unfold evalStatementV2
  dsimp only
  rw [ite_bool_false hNz, hSlot]
  dsimp only
  rw [hSet]
  dsimp only
  rw [hDealloc]

/-! ## Part IV: Partial Correctness (`wlpUntilV2`, `WlpV2`)

`BehaviorV2 p q out` says only that some execution reaches `out`, so a claim
about every terminal behavior is partial correctness: it says nothing about
executions that fault or diverge. `WlpV2 p stop post s` states exactly that
for the executions from `s`: every execution that reaches a terminal outcome
before a checkpoint `stop` reaches one satisfying `post`. It is the
fuel-indexed weakest liberal precondition `wlpUntilV2` at every fuel, so a
proof never establishes termination or the absence of faults, and its loop
rule `wlpLoopV2` needs no variant. -/

/-- Fuel-bounded weakest liberal precondition up to a checkpoint: every
execution from `s` that within `fuel` steps of `evalStepV2` terminates before
reaching a state satisfying `stop` terminates with an outcome satisfying
`post`. Faults and running out of fuel are accepted. -/
@[expose] def wlpUntilV2 (p : Program) (stop : State → Prop)
    (post : TerminalOut → Prop) (fuel : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop)
    (fun _ => True)
    (fun _ ih st =>
      stop st ∨
      match evalStepV2 p st with
      | .step st' => ih st'
      | .done out => post out
      | .fault _ => True)
    fuel s

/-- Partial correctness up to a checkpoint: `wlpUntilV2` at every fuel. -/
@[expose] def WlpV2 (p : Program) (stop : State → Prop)
    (post : TerminalOut → Prop) (s : State) : Prop :=
  ∀ fuel, wlpUntilV2 p stop post fuel s

/-- Unfold `wlpUntilV2` at fuel `fuel + 1`. -/
theorem wlpUntilV2_succ_iff {p : Program} {stop : State → Prop}
    {post : TerminalOut → Prop} {fuel : Nat} {s : State} :
    wlpUntilV2 p stop post (fuel + 1) s ↔
      (stop s ∨
        match evalStepV2 p s with
        | .step st' => wlpUntilV2 p stop post fuel st'
        | .done out => post out
        | .fault _ => True) :=
  Iff.rfl

/-- A checkpoint state satisfies `WlpV2`. -/
theorem WlpV2.stop {p : Program} {stop : State → Prop}
    {post : TerminalOut → Prop} {s : State} (h : stop s) :
    WlpV2 p stop post s
  | 0 => trivial
  | _ + 1 => Or.inl h

/-- Extend `WlpV2` backwards across one step. -/
theorem WlpV2.step_eq {p : Program} {stop : State → Prop}
    {post : TerminalOut → Prop} {s s' : State}
    (hStep : evalStepV2 p s = .step s') (h : WlpV2 p stop post s') :
    WlpV2 p stop post s
  | 0 => trivial
  | fuel + 1 => by
    refine Or.inr ?_
    rw [hStep]
    exact h fuel

/-- A step that terminates with an outcome satisfying `post` satisfies
`WlpV2`. -/
theorem WlpV2.done_eq {p : Program} {stop : State → Prop}
    {post : TerminalOut → Prop} {s : State} {out : TerminalOut}
    (hStep : evalStepV2 p s = .done out) (h : post out) :
    WlpV2 p stop post s
  | 0 => trivial
  | _ + 1 => by
    refine Or.inr ?_
    rw [hStep]
    exact h

/-- A step that faults satisfies `WlpV2`. -/
theorem WlpV2.fault_eq {p : Program} {stop : State → Prop}
    {post : TerminalOut → Prop} {s : State} {k : FaultKind}
    (hStep : evalStepV2 p s = .fault k) : WlpV2 p stop post s
  | 0 => trivial
  | _ + 1 => by
    refine Or.inr ?_
    rw [hStep]
    exact True.intro

/-- Every state satisfies `WlpV2` for the trivial postcondition. -/
theorem WlpV2.true {p : Program} {stop : State → Prop} {s : State} :
    WlpV2 p stop (fun _ => True) s := by
  intro fuel
  induction fuel generalizing s with
  | zero => exact True.intro
  | succ n ih =>
    refine Or.inr ?_
    cases evalStepV2 p s with
    | step s' => exact ih
    | done _ => exact True.intro
    | fault _ => exact True.intro

/-- Rule of consequence for `wlpUntilV2`. -/
theorem wlpUntilV2_mono {p : Program} {stop₁ stop₂ : State → Prop}
    {post₁ post₂ : TerminalOut → Prop}
    (hStop : ∀ s, stop₁ s → stop₂ s) (hPost : ∀ out, post₁ out → post₂ out) :
    ∀ {fuel : Nat} {s : State},
      wlpUntilV2 p stop₁ post₁ fuel s → wlpUntilV2 p stop₂ post₂ fuel s
  | 0, _, _ => trivial
  | fuel + 1, s, h => by
    cases h with
    | inl hs => exact Or.inl (hStop s hs)
    | inr hr =>
      refine Or.inr ?_
      revert hr
      cases evalStepV2 p s with
      | step s' => exact wlpUntilV2_mono hStop hPost
      | done out => exact hPost out
      | fault _ => exact fun _ => trivial

/-- Rule of consequence for `WlpV2`. -/
theorem WlpV2.mono {p : Program} {stop₁ stop₂ : State → Prop}
    {post₁ post₂ : TerminalOut → Prop}
    (hStop : ∀ s, stop₁ s → stop₂ s) (hPost : ∀ out, post₁ out → post₂ out)
    {s : State} (h : WlpV2 p stop₁ post₁ s) : WlpV2 p stop₂ post₂ s :=
  fun fuel => wlpUntilV2_mono hStop hPost (h fuel)

private theorem wlpUntilV2_bind_aux {p : Program} {mid stop : State → Prop}
    {post : TerminalOut → Prop}
    (hK : ∀ s', mid s' → WlpV2 p stop post s') :
    ∀ {fuel : Nat} {s : State},
      wlpUntilV2 p mid post fuel s → wlpUntilV2 p stop post fuel s
  | 0, _, _ => trivial
  | fuel + 1, s, h => by
    cases h with
    | inl hm => exact hK s hm (fuel + 1)
    | inr hr =>
      refine Or.inr ?_
      revert hr
      cases evalStepV2 p s with
      | step s' => exact wlpUntilV2_bind_aux hK
      | done out => exact fun h => h
      | fault _ => exact fun _ => trivial

/-- Sequential composition of partial-correctness checkpoints. -/
theorem WlpV2.bind {p : Program} {mid stop : State → Prop}
    {post : TerminalOut → Prop} {s : State} (h : WlpV2 p mid post s)
    (hK : ∀ s', mid s' → WlpV2 p stop post s') : WlpV2 p stop post s :=
  fun fuel => wlpUntilV2_bind_aux hK (h fuel)

private theorem wlpUntilV2_loop_aux {p : Program} {Inv Exit : State → Prop}
    {post : TerminalOut → Prop} (n : Nat)
    (hP : ∀ m, m ≤ n → ∀ s, Inv s → wlpUntilV2 p Exit post m s) :
    ∀ {fuel : Nat} {s : State}, fuel ≤ n →
      wlpUntilV2 p (fun s' => Inv s' ∨ Exit s') post fuel s →
      wlpUntilV2 p Exit post fuel s
  | 0, _, _, _ => trivial
  | fuel + 1, s, hLe, h => by
    cases h with
    | inl hie =>
      cases hie with
      | inl hInv => exact hP (fuel + 1) hLe s hInv
      | inr hExit => exact Or.inl hExit
    | inr hr =>
      refine Or.inr ?_
      revert hr
      cases evalStepV2 p s with
      | step s' =>
        exact wlpUntilV2_loop_aux n hP
          (Nat.le_trans (Nat.le_succ fuel) hLe)
      | done out => exact fun h => h
      | fault _ => exact fun _ => trivial

/-- Partial-correctness loop rule: if from every `Inv` state that is not an
`Exit` state, every execution reaches, after at least one step, an `Inv` or
`Exit` state (or terminates with an outcome satisfying `post`, or faults),
then every execution from an `Inv` state that terminates before reaching an
`Exit` state terminates with an outcome satisfying `post`; executions that
fault or never reach `Exit` are unconstrained. No variant is needed, because
partial correctness says nothing about executions that never reach `Exit`.
-/
theorem wlpLoopV2 {p : Program} {Inv Exit : State → Prop}
    {post : TerminalOut → Prop}
    (hStep : ∀ s, Inv s → Exit s ∨
      ∀ fuel, match evalStepV2 p s with
        | .step s' => wlpUntilV2 p (fun s'' => Inv s'' ∨ Exit s'') post fuel s'
        | .done out => post out
        | .fault _ => True)
    {s : State} (hInv : Inv s) : WlpV2 p Exit post s := by
  have hAll : ∀ n, ∀ m, m ≤ n → ∀ s, Inv s → wlpUntilV2 p Exit post m s := by
    intro n
    induction n with
    | zero =>
      intro m hm _ _
      rw [Nat.eq_zero_of_le_zero hm]
      exact True.intro
    | succ n ih =>
      intro m hm s hInv
      cases Nat.lt_or_ge m (n + 1) with
      | inl hLt => exact ih m (Nat.le_of_lt_succ hLt) s hInv
      | inr hGe =>
        have hEq : m = n + 1 := Nat.le_antisymm hm hGe
        subst hEq
        cases hStep s hInv with
        | inl hExit => exact Or.inl hExit
        | inr hNext =>
          refine Or.inr ?_
          have h := hNext n
          revert h
          cases evalStepV2 p s with
          | step s' => exact wlpUntilV2_loop_aux n ih (Nat.le_refl n)
          | done out => exact fun h => h
          | fault _ => exact fun _ => trivial
  exact fun fuel => hAll fuel fuel (Nat.le_refl fuel) s hInv

private theorem wlpV2_of_reaches {p : Program} {post : TerminalOut → Prop}
    {s₁ s₂ : State} (hReach : ReachesV2 p s₁ s₂)
    (h : WlpV2 p (fun _ => False) post s₁) :
    WlpV2 p (fun _ => False) post s₂ := by
  induction hReach with
  | refl => exact h
  | tail _ hStep ih =>
    let ⟨c, _, hEval⟩ := hStep
    intro fuel
    have h1 := ih (fuel + 1)
    cases h1 with
    | inl hF => exact False.elim hF
    | inr hr =>
      rw [show evalStepV2 _ _ = _ from hEval] at hr
      exact hr

/-- Adequacy of `WlpV2` for `BehaviorV2`: if `initStateV2 p q` succeeds with
`s₀` and every execution from `s₀` that terminates does so with an outcome
satisfying `post`, then every terminal behavior of `(p, q)` satisfies
`post`. -/
theorem behaviorV2_post_of_wlpV2 {p : Program} {q : Query}
    {post : TerminalOut → Prop} {s₀ : State}
    (hInit : initStateV2 p q = .ok s₀)
    (hWlp : WlpV2 p (fun _ => False) post s₀) :
    ∀ out, BehaviorV2 p q out → post out := by
  intro out hB
  unfold BehaviorV2 ReachesResultV2 at hB
  rw [hInit] at hB
  let ⟨s, hReach, c, _, hEval⟩ := hB
  have h1 := wlpV2_of_reaches hReach hWlp 1
  cases h1 with
  | inl hF => exact False.elim hF
  | inr hr =>
    rw [show evalStepV2 _ _ = _ from hEval] at hr
    exact hr

end Anneal.LoopInvV2

end
