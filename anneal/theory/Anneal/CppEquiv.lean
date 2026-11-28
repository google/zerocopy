-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.List.Basic
public import Trusted.Framework
public import Trusted.Framework.Link
public import Trusted.CppAst
public import Trusted.CppSemantics

public section

namespace Anneal.CppEquiv

open Trusted.Framework Trusted.CppAst Trusted.CppSemantics

/-!
# Rung-0 C11 Proof Theory and Cross-Language Equivalence (`Anneal.CppEquiv`)

Untrusted (`0`-TCB) proof theory over `Trusted.CppSemantics` and
`Trusted.Framework.Link`:

1. **Deterministic step and reachability laws:**
   - `cppReaches_single`, `cppReaches_trans`, `cppReaches_head`, and the
     step-counted `cppReachesN_det` and `cppReachesN_terminal_unique`
   - `cppTerminates_of_trace`: a single finite terminating trace from `s0` to
     `evalStep prog sEnd = .done out` simultaneously proves `CppWellFormed`,
     `¬ CppDiverges`, `CppBehavior prog q out`, and outcome uniqueness (`0`
     axioms).
   - `cppReaches_loop_inv`: `Nat`-indexed loop-invariant induction lemma for
     arbitrary-length buffer loops.
2. **Bidirectional total functional equivalence (`BiTotalEquiv`):** Relates a
   Rung-0 C11 function execution to a pure/Rust reference specification over
   arbitrary inputs and memories.
3. **C-ABI `SimConv` constructor (`mkCAbiSimConv`):** Builds a
   `Trusted.Framework.SimConv` whose `abiCompat` rejects every callee
   signature not declared with `CppAbiKind.c`. It is a proof-side convenience
   only: it pins neither the value/memory relations nor the execution models,
   so any linking claim stated with it inherits `Trusted.Framework.Link`'s
   pinning requirement.
-/

/-- Single forward step into `CppReaches`. -/
theorem cppReaches_single (prog : CppProgram) {s1 s2 : CppState}
    (h : evalStep prog s1 = .step s2) :
    CppReaches prog s1 s2 :=
  CppReaches.tail (CppReaches.refl s1) h

/-- Transitivity of `CppReaches`. -/
theorem cppReaches_trans (prog : CppProgram) {s1 s2 s3 : CppState}
    (h1 : CppReaches prog s1 s2) (h2 : CppReaches prog s2 s3) :
    CppReaches prog s1 s3 := by
  induction h2 with
  | refl => exact h1
  | tail _ hStep ih => exact CppReaches.tail ih hStep

/-- Prepend a single step to a `CppReaches` derivation. -/
theorem cppReaches_head (prog : CppProgram) {s1 s2 s3 : CppState}
    (hStep : evalStep prog s1 = .step s2) (hRest : CppReaches prog s2 s3) :
    CppReaches prog s1 s3 :=
  cppReaches_trans prog (cppReaches_single prog hStep) hRest

/-- Step-counted deterministic execution relation. Kept `noncomputable`
because structural recursion would otherwise emit a `._unsafe_rec` helper. -/
noncomputable def CppReachesN (prog : CppProgram) :
    Nat → CppState → CppState → Prop
  | 0, s1, s2 => s1 = s2
  | n + 1, s1, s3 =>
    ∃ s2 : CppState, evalStep prog s1 = .step s2 ∧ CppReachesN prog n s2 s3

theorem cppReachesN_to_reaches (prog : CppProgram) :
    ∀ {n : Nat} {s1 s2 : CppState},
      CppReachesN prog n s1 s2 → CppReaches prog s1 s2
  | 0, _, _, hEq => by
    subst hEq
    exact CppReaches.refl _
  | n + 1, _, _, ⟨_, hStep, hRest⟩ =>
    cppReaches_head prog hStep (cppReachesN_to_reaches prog hRest)

theorem cppReachesN_tail (prog : CppProgram) :
    ∀ {n : Nat} {s1 s2 s3 : CppState},
      CppReachesN prog n s1 s2 →
      evalStep prog s2 = .step s3 →
      CppReachesN prog (n + 1) s1 s3
  | 0, _, _, _, hEq, hStep => by
    subst hEq
    exact ⟨_, hStep, rfl⟩
  | n + 1, _, _, _, ⟨sMid, hFirst, hRest⟩, hStep =>
    ⟨sMid, hFirst, cppReachesN_tail prog hRest hStep⟩

theorem cppReaches_to_reachesN (prog : CppProgram) {s1 s2 : CppState}
    (h : CppReaches prog s1 s2) :
    ∃ n : Nat, CppReachesN prog n s1 s2 := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hStep ih =>
    cases ih with
    | intro n hn => exact ⟨n + 1, cppReachesN_tail prog hn hStep⟩

/-- Determinism of `CppReachesN` for equal step counts. -/
theorem cppReachesN_det (prog : CppProgram) :
    ∀ {n : Nat} {s0 s1 s2 : CppState},
      CppReachesN prog n s0 s1 → CppReachesN prog n s0 s2 → s1 = s2
  | 0, _, _, _, h1, h2 => by
    subst h1
    exact h2
  | n + 1, _, _, _, ⟨m1, hs1, hr1⟩, ⟨m2, hs2, hr2⟩ => by
    rw [hs1] at hs2
    injection hs2 with hMid
    subst hMid
    exact cppReachesN_det prog hr1 hr2

/-- If `s0` reaches `sEnd` in `n` steps and `sEnd` does not `.step`, then any
other non-stepping terminal/faulting state reachable from `s0` in `m` steps
must equal `sEnd` (and `m = n`). -/
theorem cppReachesN_terminal_unique (prog : CppProgram) :
    ∀ {n m : Nat} {s0 s1 s2 : CppState},
      CppReachesN prog n s0 s1 →
      (∀ s', evalStep prog s1 ≠ .step s') →
      CppReachesN prog m s0 s2 →
      (∀ s', evalStep prog s2 ≠ .step s') →
      s1 = s2
  | 0, 0, _, _, _, h1, _, h2, _ => by
    subst h1
    exact h2
  | 0, _ + 1, _, _, _, h1, hStop1, ⟨sNext, hStep, _⟩, _ => by
    subst h1
    exact False.elim (hStop1 sNext hStep)
  | _ + 1, 0, _, _, _, ⟨sNext, hStep, _⟩, _, h2, hStop2 => by
    subst h2
    exact False.elim (hStop2 sNext hStep)
  | n + 1, m + 1, _, _, _, ⟨a, ha, hra⟩, hStop1, ⟨b, hb, hrb⟩, hStop2 => by
    rw [ha] at hb
    injection hb with hEq
    subst hEq
    exact cppReachesN_terminal_unique prog hra hStop1 hrb hStop2

/-- Every state in a divergent trace is `CppReachesN`-reachable in `n` steps. -/
theorem cppTrace_reachesN (prog : CppProgram) (trace : Nat → CppState)
    (hStep : ∀ k : Nat, evalStep prog (trace k) = .step (trace (k + 1))) :
    ∀ n : Nat, CppReachesN prog n (trace 0) (trace n)
  | 0 => rfl
  | n + 1 =>
    cppReachesN_tail prog (cppTrace_reachesN prog trace hStep n) (hStep n)

/-- Master constructive determinism theorem for Rung-0 C11: a single finite
terminating trace from `initCppState prog q = .ok s0` to
`evalStep prog sEnd = .done out` yields `CppWellFormed`, `¬ CppDiverges`,
`CppBehavior prog q out`, and uniqueness of `out` with zero axioms. -/
theorem cppTerminates_of_trace (prog : CppProgram) (q : CppQuery)
    (s0 sEnd : CppState) (out : CppTerminalOut)
    (hInit : initCppState prog q = .ok s0)
    (hReach : CppReaches prog s0 sEnd)
    (hDone : evalStep prog sEnd = .done out) :
    CppWellFormed prog q ∧
    ¬ CppDiverges prog q ∧
    CppBehavior prog q out ∧
    (∀ out', CppBehavior prog q out' → out' = out) := by
  have ⟨nEnd, hReachN⟩ := cppReaches_to_reachesN prog hReach
  have hStopEnd : ∀ s', evalStep prog sEnd ≠ .step s' := by
    intro s' hStep
    rw [hDone] at hStep
    cases hStep
  have hNoFault : ∀ k : CppFaultKind, ¬ CppReachesResult prog q (.fault k) := by
    intro k hFault
    unfold CppReachesResult at hFault
    rw [hInit] at hFault
    cases hFault with
    | intro sF hF =>
      have ⟨nF, hRF⟩ := cppReaches_to_reachesN prog hF.1
      have hStopF : ∀ s', evalStep prog sF ≠ .step s' := by
        intro s' hStep
        rw [hF.2] at hStep
        cases hStep
      have hEq := cppReachesN_terminal_unique prog hReachN hStopEnd hRF hStopF
      subst hEq
      have hContra := hF.2
      rw [hDone] at hContra
      cases hContra
  have hNoDiv : ¬ CppDiverges prog q := by
    intro hDiv
    cases hDiv with
    | intro s0' hDiv1 =>
      rw [hInit] at hDiv1
      injection hDiv1.1 with hS0Eq
      subst hS0Eq
      cases hDiv1.2 with
      | intro trace hTr =>
        have hTrN := cppTrace_reachesN prog trace hTr.2 nEnd
        rw [hTr.1] at hTrN
        have hEq := cppReachesN_det prog hReachN hTrN
        have hStep := hTr.2 nEnd
        rw [← hEq, hDone] at hStep
        cases hStep
  refine ⟨⟨⟨s0, hInit⟩, hNoFault, hNoDiv⟩, hNoDiv, ?_, ?_⟩
  · unfold CppBehavior CppReachesResult
    rw [hInit]
    exact ⟨sEnd, hReach, hDone⟩
  · intro out' hBeh'
    unfold CppBehavior CppReachesResult at hBeh'
    rw [hInit] at hBeh'
    cases hBeh' with
    | intro sEnd' hE' =>
      have ⟨nEnd', hRN'⟩ := cppReaches_to_reachesN prog hE'.1
      have hStopEnd' : ∀ s', evalStep prog sEnd' ≠ .step s' := by
        intro s' hStep
        rw [hE'.2] at hStep
        cases hStep
      have hEq :=
        cppReachesN_terminal_unique prog hReachN hStopEnd hRN' hStopEnd'
      subst hEq
      have hD' := hE'.2
      rw [hDone] at hD'
      injection hD' with hOutEq
      exact hOutEq.symm

/-- `Nat`-indexed loop-invariant reachability lemma: if invariant `Inv k s`
steps from `Inv (k + 1) s` to `∃ s', CppReaches prog s s' ∧ Inv k s'`, then
`Inv n s0` reaches some `sFinal` satisfying `Inv 0 sFinal`. -/
theorem cppReaches_loop_inv (prog : CppProgram) (Inv : Nat → CppState → Prop)
    (hStep : ∀ (k : Nat) (s : CppState),
      Inv (k + 1) s → ∃ s' : CppState, CppReaches prog s s' ∧ Inv k s') :
    ∀ (n : Nat) (s0 : CppState),
      Inv n s0 → ∃ sFinal : CppState, CppReaches prog s0 sFinal ∧ Inv 0 sFinal
  | 0, s0, hInv => ⟨s0, CppReaches.refl s0, hInv⟩
  | k + 1, s0, hInv =>
    match hStep k s0 hInv with
    | ⟨s1, hR1, hInv1⟩ =>
      match cppReaches_loop_inv prog Inv hStep k s1 hInv1 with
      | ⟨sFinal, hR2, hInv0⟩ =>
        ⟨sFinal, cppReaches_trans prog hR1 hR2, hInv0⟩

/-- Existential UB fault witness helper: if `initCppState prog q = .ok s0`,
`CppReaches prog s0 sBad`, and `evalStep prog sBad = .fault .undefined`, then
`CppFaultsUB prog q`. -/
theorem cppFaultsUB_of_trace (prog : CppProgram) (q : CppQuery)
    (s0 sBad : CppState)
    (hInit : initCppState prog q = .ok s0)
    (hReach : CppReaches prog s0 sBad)
    (hFault : evalStep prog sBad = .fault .undefined) :
    CppFaultsUB prog q := by
  unfold CppFaultsUB CppReachesResult
  rw [hInit]
  exact ⟨sBad, hReach, hFault⟩

/-- Bidirectional total functional equivalence between the admitted Rung-0 C11
function body `body = prog.bodies[defId]` (with `prog` admitted under `policy`
and `prog.records`) and a pure/Rust reference specification
`specFn : SpecIn → SpecOut`:
1. **Static admission & policy binding:**
   `cppProgramAdmitted policy prog.records prog = true`,
   `cppBodiesHaveUniqueIdentities prog.bodies = true`, and every body in
   `prog.bodies` satisfies `cppBodyAdmitted prog`, binding `prog.policy` to
   `policy` and validating all helper callees.
2. **Forward refinement:** every `CppQuery` `q` related via `relIn x q` to an
   input `x` lies in the body's entry domain, terminates UB-freely
   (`CppWellFormed`, `¬ CppDiverges`), and every terminal outcome is a normal
   return that satisfies `CppReturnValid` and matches `specFn x` via `relOut`
   (queries outside `relIn` are unconstrained).
3. **Spec-domain totality:** every pure specification input `x` has at least
   one `relIn`-related C11 query. -/
@[expose] def BiTotalEquiv {SpecIn SpecOut : Type}
    (policy : CppLangPolicy) (prog : CppProgram) (defId : Nat) (body : CppBody)
    (specFn : SpecIn → SpecOut)
    (relIn : SpecIn → CppQuery → Prop)
    (relOut : SpecIn → SpecOut → CppVal → CppMemory → Prop) : Prop :=
  let ep := cppExecForBody prog defId
  cppProgramAdmitted policy prog.records prog = true ∧
  cppBodiesHaveUniqueIdentities prog.bodies = true ∧
  (∀ b, b ∈ prog.bodies → cppBodyAdmitted prog b = true) ∧
  cppBodyAdmitted prog body = true ∧
  cppGetElem? prog.bodies defId = some body ∧
  (∀ (x : SpecIn) (q : CppQuery),
    relIn x q →
    CppEntryDom policy prog.records body q ∧
    CppWellFormed ep q ∧
    ¬ CppDiverges ep q ∧
    (∃ r m, CppBehavior ep q (.returned { ret := r, mem := m }) ∧
      CppReturnValid policy prog.records body r m ∧
      relOut x (specFn x) r m) ∧
    (∀ out, CppBehavior ep q out →
      ∃ r m, out = .returned { ret := r, mem := m } ∧
        CppReturnValid policy prog.records body r m ∧
        relOut x (specFn x) r m)) ∧
  (∀ x : SpecIn,
    ∃ q : CppQuery, relIn x q)

/-- Construct an unbridged (`OracleGrade.unbridged "c_abi_v1"`)
`Trusted.Framework.SimConv` targeting a C-ABI (`CppAbiKind.c`) Rung-0 C11 callee
from an arbitrary caller profile `(SigA, QA, RA, MA)`. `abiCompat` conjoins the
caller-supplied `sigCompat` with `sb.abi = .c`; the query, return, unwind, and
abort relations are passed through unchanged. Whether each side's `safetyPre`
applies is chosen per body by `CrossLangLinkedTheorem`, not here. -/
@[expose] noncomputable def mkCAbiSimConv
    {SigA QA RA MA Frame : Type}
    (sigCompat : SigA → CppSignature → Bool)
    (relQuery : Frame → QA → CppQuery → Prop)
    (relReturn : Frame → CppVal → CppMemory → RA → MA → Prop)
    (relUnwind : Frame → CppMemory → MA → Prop)
    (relAbort : Frame → CppMemory → MA → Prop) :
    SimConv SigA QA RA MA CppSignature CppQuery CppVal CppMemory Frame :=
  { convId := "c_abi_v1"
    grade := .unbridged "c_abi_v1"
    abiCompat := fun sa sb => CppAbiKind.beq sb.abi .c && sigCompat sa sb
    relQuery := relQuery
    relReturn := relReturn
    relUnwind := relUnwind
    relAbort := relAbort }

/-- `mkCAbiSimConv` is ABI-compatible only with `CppAbiKind.c` callees whose
signatures also pass `sigCompat`. -/
theorem mkCAbiSimConv_abiCompat {SigA QA RA MA Frame : Type}
    {sigCompat : SigA → CppSignature → Bool}
    {relQuery : Frame → QA → CppQuery → Prop}
    {relReturn : Frame → CppVal → CppMemory → RA → MA → Prop}
    {relUnwind : Frame → CppMemory → MA → Prop}
    {relAbort : Frame → CppMemory → MA → Prop}
    {sa : SigA} {sb : CppSignature}
    (h : (mkCAbiSimConv sigCompat relQuery relReturn relUnwind
      relAbort).abiCompat sa sb = true) :
    CppAbiKind.beq sb.abi .c = true ∧ sigCompat sa sb = true := by
  have h' : (CppAbiKind.beq sb.abi .c && sigCompat sa sb) = true := h
  cases hAbi : CppAbiKind.beq sb.abi .c with
  | false =>
    rw [hAbi] at h'
    cases h'
  | true =>
    rw [hAbi] at h'
    exact ⟨rfl, h'⟩

/-- A C-ABI convention never discharges a stub with an Itanium C++ callee:
`StubDischargedByVerifiedCallee` fails whenever the callee entry's signature
uses `CppAbiKind.cxxItanium`. -/
theorem mkCAbiSimConv_rejects_cxxItanium {SigA QA RA MA Frame : Type}
    {sigCompat : SigA → CppSignature → Bool}
    {relQuery : Frame → QA → CppQuery → Prop}
    {relReturn : Frame → CppVal → CppMemory → RA → MA → Prop}
    {relUnwind : Frame → CppMemory → MA → Prop}
    {relAbort : Frame → CppMemory → MA → Prop}
    (callerStubIsUnsafe calleeIsUnsafe : Bool)
    (callerEntryDom : QA → Prop) (callerReturnValid : RA → MA → Prop)
    (callerMemValid : MA → Prop) (calleeEntryDom : CppQuery → Prop)
    (calleeReturnValid : CppVal → CppMemory → Prop)
    (calleeMemValid : CppMemory → Prop)
    (s : AssumedStub SigA QA RA MA) (e : CppVerifiedEntry)
    (hItanium : e.sig.abi = .cxxItanium) :
    ¬ StubDischargedByVerifiedCallee
        (mkCAbiSimConv (Frame := Frame) sigCompat relQuery relReturn
          relUnwind relAbort)
        callerStubIsUnsafe calleeIsUnsafe callerEntryDom callerReturnValid
        callerMemValid calleeEntryDom calleeReturnValid calleeMemValid s e := by
  intro hDis
  have hAbi := (mkCAbiSimConv_abiCompat hDis.2.1).1
  rw [hItanium] at hAbi
  cases hAbi

/-! ## Fuel-bounded execution runner

Bounded runs of programs through `initCppState` and `evalStep`. Concrete
execution canaries live in decoupled `Anneal.CppEquivCanaries`. -/

/-- Run `prog` for at most `n` steps from `s`. -/
@[expose] noncomputable def cppRunFrom (prog : CppProgram) :
    Nat → CppState → CppStepResult CppState CppTerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStep prog s with
    | .step s' => cppRunFrom prog n s'
    | .done o  => .done o
    | .fault k => .fault k

/-- Run `prog` on query `q` for at most `n` steps. -/
@[expose] noncomputable def cppRun (prog : CppProgram) (q : CppQuery)
    (n : Nat) :
    CppStepResult CppState CppTerminalOut :=
  match initCppState prog q with
  | .ok s    => cppRunFrom prog n s
  | .error k => .fault k

end Anneal.CppEquiv

end
