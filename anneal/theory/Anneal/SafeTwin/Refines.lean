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
public import Trusted.Framework
public import Trusted.Framework.Instances
public import Trusted.CppAst
public import Trusted.CppSemantics
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.CppEquiv
public import Anneal.MirWp.Core
public import Anneal.SafeTwin.V2

public section

/-!
# Composable Equivalence Refinement & Non-Vacuity (`Anneal.SafeTwin.Refines`)

Model-parametric 3-part composable equivalence and asymmetric UB-refinement
theory over `Trusted.Framework.ExecutionModel`, instantiating simultaneously
for Rust-to-Rust (`MirProfileV2` -> `MirProfileV2`), C11-to-Rust
(`CppProfileRung0` -> `MirProfileV2`), and detached Lean-model-to-code
refinement:

1. **Part 2 — Unified Composable Outcome Relation (`ComposableOutcomeRel`):**
   - Combines `onDefined` (exact matching, `error_map`, bounded numeric
     `approx`, `nondet_subset`, or `SimConv`-lifted relations) with an explicit
     `onBaseUB` policy (`checked_trap`, `err_return`, `err_or_checked_trap`)
     so `C/C++ -> Rust` migrations compose UB-strengthening and error mapping
     in a single relation.
   - `ExecUbRefines` guarantees `MHead.wellFormed` unconditionally (head never
     triggers UB), matches `onDefined` + `diverges` on non-UB base inputs, and
     enforces `onBaseUB` + termination whenever `MBase.faultsUB` holds.
   - Includes transitivity (`execUbRefines_trans`) for chained refactors
     (`C -> Rust_v1 -> Rust_v2`) and direct bridges from `Anneal.CppEquiv` +
     `Anneal.MirWp.execProgV2`.
2. **Part 3 — Disjoint Exception Partition (`ChangeSlice`, `DropSupportSlice`,
   `EquivPartitionContract`):**
   - `BaseCharacterization`: forces every `change(...)` slice to prove what the
     old program actually did on that slice.
   - `DeltaWitnessRealized`: requires a concrete witness where old and new
     satisfy their declared claims AND genuinely violate `rel.onDefined`
     (blocking ghost deltas; proved impossible on agreeing slices by
     `no_deltaWitness_of_onDefined`).
   - `PairwiseDisjoint`, `DropSupportWitness`, `SourceNonUBWitness` (blocking
     source-always-UB vacuity via `no_sourceNonUBWitness_of_alwaysUB`), and
     `deadBlockDischarged_of_unreachable` (single-proof discharge of
     unreachable defensive arms).
3. **Pole-B Concrete Refutation (`refute_execUbRefines_of_disagreement`,
   `refute_equivPartitionContract_of_default_disagreement`):**
   - Discharges `¬ ExecUbRefines` and `¬ EquivPartitionContract` from concrete
     non-UB disagreement witnesses or mutant head faults.
-/

namespace Anneal.SafeTwin

open Trusted.Framework Trusted.CppAst Trusted.CppSemantics
open Trusted.MirAst Trusted.MirSemantics Anneal.CppEquiv Anneal.MirWp

/-! ## Part I: Unified Composable Outcome Relation (`ComposableOutcomeRel`) -/

/-- Unified composable outcome relation between a base model's
`TerminalOutcome RB MB` and a head model's `TerminalOutcome RH MH`:
- `onDefined`: required correspondence whenever base has defined behavior;
- `onBaseUB`: permitted UB-free head outcomes when base triggers UB
  (`ub_refines`);
- `requireBaseDefined`: when `true` (`exact`), base UB is forbidden on the
  domain; when `false` (`ub_refines`), base UB is upgraded to `onBaseUB`. -/
structure ComposableOutcomeRel (RB MB RH MH : Type) where
  onDefined          : TerminalOutcome RB MB → TerminalOutcome RH MH → Prop
  onBaseUB           : TerminalOutcome RH MH → Prop
  requireBaseDefined : Bool

/-- Exact same-type outcome relation parameterized by a caller-supplied
equivalence relation `eqRel` (such as `Eq` or `exactAllocAlphaRel`), forbidding
base UB on the domain. -/
@[expose] def ComposableOutcomeRel.exact {R M : Type}
    (eqRel : TerminalOutcome R M → TerminalOutcome R M → Prop) :
    ComposableOutcomeRel R M R M where
  onDefined := eqRel
  onBaseUB := fun _ => False
  requireBaseDefined := true

/-- Enable UB-strengthening (`ub_refines`) on an existing outcome relation by
supplying the permitted UB-free head outcome policy `onBaseUB`. -/
@[expose] def ComposableOutcomeRel.withUbRefines {RB MB RH MH : Type}
    (rel : ComposableOutcomeRel RB MB RH MH)
    (onBaseUB : TerminalOutcome RH MH → Prop) :
    ComposableOutcomeRel RB MB RH MH where
  onDefined := rel.onDefined
  onBaseUB := onBaseUB
  requireBaseDefined := false

/-- Compose an explicit error/fault channel morphism `errMap` onto `onDefined`.
Callers should restrict `errMap` to error/fault outcomes so normal-return
agreement remains governed by `rel.onDefined`. -/
@[expose] def ComposableOutcomeRel.withErrorMap {RB MB RH MH : Type}
    (rel : ComposableOutcomeRel RB MB RH MH)
    (errMap : TerminalOutcome RB MB → TerminalOutcome RH MH → Prop) :
    ComposableOutcomeRel RB MB RH MH where
  onDefined := fun oB oH => rel.onDefined oB oH ∨ errMap oB oH
  onBaseUB := rel.onBaseUB
  requireBaseDefined := rel.requireBaseDefined

/-- Built-in `on_base_ub = checked_trap` policy: head aborts or unwinds cleanly
without UB. -/
@[expose] def BaseUBPolicy.checkedTrap {RH MH : Type} :
    TerminalOutcome RH MH → Prop
  | .returned _ _ => False
  | .unwound _ => True
  | .aborted _ => True

/-- Built-in `on_base_ub = err_return` policy parameterized by a predicate
identifying error return values `isErr : RH → Prop`. -/
@[expose] def BaseUBPolicy.errReturn {RH MH : Type} (isErr : RH → Prop) :
    TerminalOutcome RH MH → Prop
  | .returned r _ => isErr r
  | .unwound _ => False
  | .aborted _ => False

/-- Built-in `on_base_ub = err_or_checked_trap` default for `C/C++ -> Rust`. -/
@[expose] def BaseUBPolicy.errOrCheckedTrap {RH MH : Type} (isErr : RH → Prop) :
    TerminalOutcome RH MH → Prop :=
  fun o => BaseUBPolicy.errReturn isErr o ∨ BaseUBPolicy.checkedTrap o

/-- Model-parametric query-level equivalence / asymmetric UB refinement:
1. `headWf`: head is unconditionally `wellFormed` (zero UB);
2. `baseWellFormedOrUB`: base is either `wellFormed` or `faultsUB`, ruling out
   unmodeled `.unsupported` base faults silently bypassing all behavioral
   clauses in `ub_refines` mode;
3. `baseDefinedIfRequired`: in `exact` mode (`requireBaseDefined = true`), base
   must also be `wellFormed` and non-UB;
4. `onDefined`: wherever base is non-UB and well-formed, outcomes correspond
   bidirectionally via `rel.onDefined` and divergence agrees;
5. `onBaseUB`: wherever base faults with UB (`MBase.faultsUB`), every head
   outcome satisfies `rel.onBaseUB` and head does not diverge. -/
structure ExecUbRefines
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    (MBase : ExecutionModel PB BB SB QB RB MB)
    (MHead : ExecutionModel PH BH SH QH RH MH)
    (pBase : PB) (pHead : PH)
    (qBase : QB) (qHead : QH)
    (rel : ComposableOutcomeRel RB MB RH MH) : Prop where
  headWf : MHead.wellFormed pHead qHead
  baseWellFormedOrUB : MBase.wellFormed pBase qBase ∨ MBase.faultsUB pBase qBase
  baseDefinedIfRequired :
    rel.requireBaseDefined = true →
      MBase.wellFormed pBase qBase ∧ ¬ MBase.faultsUB pBase qBase
  definedForward :
    ¬ MBase.faultsUB pBase qBase → MBase.wellFormed pBase qBase →
      ∀ oH, MHead.produces pHead qHead oH →
        ∃ oB, MBase.produces pBase qBase oB ∧ rel.onDefined oB oH
  definedBackward :
    ¬ MBase.faultsUB pBase qBase → MBase.wellFormed pBase qBase →
      ∀ oB, MBase.produces pBase qBase oB →
        ∃ oH, MHead.produces pHead qHead oH ∧ rel.onDefined oB oH
  definedDivergesIff :
    ¬ MBase.faultsUB pBase qBase → MBase.wellFormed pBase qBase →
      (MHead.diverges pHead qHead ↔ MBase.diverges pBase qBase)
  onBaseUB :
    MBase.faultsUB pBase qBase →
      (∀ oH, MHead.produces pHead qHead oH → rel.onBaseUB oH) ∧
      ¬ MHead.diverges pHead qHead

/-- Reflexivity of `ExecUbRefines` on any well-formed non-UB base query. -/
theorem execUbRefines_refl
    {P B S Q R M : Type} (Mod : ExecutionModel P B S Q R M)
    {p : P} {q : Q} {rel : ComposableOutcomeRel R M R M}
    (hRefl : ∀ o, rel.onDefined o o)
    (hWf : Mod.wellFormed p q) (hNoUB : ¬ Mod.faultsUB p q) :
    ExecUbRefines Mod Mod p p q q rel :=
  ⟨hWf, Or.inl hWf, fun _ => ⟨hWf, hNoUB⟩,
    fun _ _ o h => ⟨o, h, hRefl o⟩,
    fun _ _ o h => ⟨o, h, hRefl o⟩,
    fun _ _ => Iff.rfl,
    fun hUB => False.elim (hNoUB hUB)⟩

/-- Weakening an exact relation into a `ub_refines` relation preserves
`ExecUbRefines` for any `onBaseUB` policy. -/
theorem execUbRefines_withUbRefines
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {MHead : ExecutionModel PH BH SH QH RH MH}
    {pBase : PB} {pHead : PH} {qBase : QB} {qHead : QH}
    {rel : ComposableOutcomeRel RB MB RH MH}
    {onBaseUB : TerminalOutcome RH MH → Prop}
    (hExact : rel.requireBaseDefined = true)
    (h : ExecUbRefines MBase MHead pBase pHead qBase qHead rel) :
    ExecUbRefines MBase MHead pBase pHead qBase qHead
      (rel.withUbRefines onBaseUB) := by
  have hDef := h.baseDefinedIfRequired hExact
  refine ⟨h.headWf, Or.inl hDef.1, fun hReq => (by cases hReq),
    h.definedForward, h.definedBackward, h.definedDivergesIff, ?_⟩
  intro hUB
  exact False.elim (hDef.2 hUB)

/-- Adding an explicit `error_map` disjunct to `rel.onDefined` preserves
`ExecUbRefines`. -/
theorem execUbRefines_withErrorMap
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {MHead : ExecutionModel PH BH SH QH RH MH}
    {pBase : PB} {pHead : PH} {qBase : QB} {qHead : QH}
    {rel : ComposableOutcomeRel RB MB RH MH}
    {errMap : TerminalOutcome RB MB → TerminalOutcome RH MH → Prop}
    (h : ExecUbRefines MBase MHead pBase pHead qBase qHead rel) :
    ExecUbRefines MBase MHead pBase pHead qBase qHead
      (rel.withErrorMap errMap) :=
  ⟨h.headWf, h.baseWellFormedOrUB, h.baseDefinedIfRequired,
    fun hNoUB hWf oH hPH => by
      cases h.definedForward hNoUB hWf oH hPH with
      | intro oB hB => exact ⟨oB, hB.1, Or.inl hB.2⟩,
    fun hNoUB hWf oB hPB => by
      cases h.definedBackward hNoUB hWf oB hPB with
      | intro oH hH => exact ⟨oH, hH.1, Or.inl hH.2⟩,
    h.definedDivergesIff,
    h.onBaseUB⟩

/-- Chained transitivity of asymmetric UB refinement (for example
`C11 -> Rust_v1 -> Rust_v2` where the second step preserves `onBaseUB` and
forbids middle UB). -/
theorem execUbRefines_trans
    {P₁ B₁ S₁ Q₁ R₁ M₁ P₂ B₂ S₂ Q₂ R₂ M₂ P₃ B₃ S₃ Q₃ R₃ M₃ : Type}
    {Mod₁ : ExecutionModel P₁ B₁ S₁ Q₁ R₁ M₁}
    {Mod₂ : ExecutionModel P₂ B₂ S₂ Q₂ R₂ M₂}
    {Mod₃ : ExecutionModel P₃ B₃ S₃ Q₃ R₃ M₃}
    {p₁ : P₁} {p₂ : P₂} {p₃ : P₃} {q₁ : Q₁} {q₂ : Q₂} {q₃ : Q₃}
    {r₁₂ : ComposableOutcomeRel R₁ M₁ R₂ M₂}
    {r₂₃ : ComposableOutcomeRel R₂ M₂ R₃ M₃}
    {r₁₃ : ComposableOutcomeRel R₁ M₁ R₃ M₃}
    (hNoMidUB : Mod₂.wellFormed p₂ q₂ → ¬ Mod₂.faultsUB p₂ q₂)
    (hReq : r₁₃.requireBaseDefined = true → r₁₂.requireBaseDefined = true)
    (hDefTrans : ∀ o₁ o₂ o₃,
      r₁₂.onDefined o₁ o₂ → r₂₃.onDefined o₂ o₃ → r₁₃.onDefined o₁ o₃)
    (hUbPres : ∀ o₂ o₃,
      r₁₂.onBaseUB o₂ → r₂₃.onDefined o₂ o₃ → r₁₃.onBaseUB o₃)
    (h₁₂ : ExecUbRefines Mod₁ Mod₂ p₁ p₂ q₁ q₂ r₁₂)
    (h₂₃ : ExecUbRefines Mod₂ Mod₃ p₂ p₃ q₂ q₃ r₂₃) :
    ExecUbRefines Mod₁ Mod₃ p₁ p₃ q₁ q₃ r₁₃ := by
  have hMidNoUB := hNoMidUB h₁₂.headWf
  refine ⟨h₂₃.headWf, h₁₂.baseWellFormedOrUB,
    fun hR => h₁₂.baseDefinedIfRequired (hReq hR),
    ?_, ?_, ?_, ?_⟩
  · intro hNoUB₁ hWf₁ o₃ hP₃
    cases h₂₃.definedForward hMidNoUB h₁₂.headWf o₃ hP₃ with
    | intro o₂ h₂ =>
      cases h₁₂.definedForward hNoUB₁ hWf₁ o₂ h₂.1 with
      | intro o₁ h₁ => exact ⟨o₁, h₁.1, hDefTrans o₁ o₂ o₃ h₁.2 h₂.2⟩
  · intro hNoUB₁ hWf₁ o₁ hP₁
    cases h₁₂.definedBackward hNoUB₁ hWf₁ o₁ hP₁ with
    | intro o₂ h₂ =>
      cases h₂₃.definedBackward hMidNoUB h₁₂.headWf o₂ h₂.1 with
      | intro o₃ h₃ => exact ⟨o₃, h₃.1, hDefTrans o₁ o₂ o₃ h₂.2 h₃.2⟩
  · intro hNoUB₁ hWf₁
    exact Iff.trans
      (h₂₃.definedDivergesIff hMidNoUB h₁₂.headWf)
      (h₁₂.definedDivergesIff hNoUB₁ hWf₁)
  · intro hUB₁
    have hMid := h₁₂.onBaseUB hUB₁
    refine ⟨?_, ?_⟩
    · intro o₃ hP₃
      cases h₂₃.definedForward hMidNoUB h₁₂.headWf o₃ hP₃ with
      | intro o₂ h₂ => exact hUbPres o₂ o₃ (hMid.1 o₂ h₂.1) h₂.2
    · intro hDiv₃
      exact hMid.2 ((h₂₃.definedDivergesIff hMidNoUB h₁₂.headWf).mp hDiv₃)

/-! ## Part II: Direct Bridges for `CppProfileRung0` and `MirProfileV2` -/

/-- Lift `SafeTwinV2QueryEquiv` into `ExecUbRefines MirProfileV2 MirProfileV2`
on any exact outcome relation over `TerminalOut`. -/
theorem execUbRefines_mirV2_of_safeTwinV2
    {pSafe pCand : Program} {qSafe qCand : Query}
    {relOut : TerminalOut → TerminalOut → Prop}
    (h : SafeTwinV2QueryEquiv pSafe pCand qSafe qCand relOut) :
    ExecUbRefines MirProfileV2 MirProfileV2 pSafe pCand qSafe qCand
      (ComposableOutcomeRel.exact (fun o₁ o₂ =>
        ∃ t₁ t₂ : TerminalOut,
          mapMirTerminalOut t₁ = o₁ ∧ mapMirTerminalOut t₂ = o₂ ∧
          relOut t₁ t₂)) := by
  have hNoUB : ¬ MirProfileV2.faultsUB pSafe qSafe :=
    fun hFault => h.wfSafe.2 .undefined hFault
  refine ⟨h.wfCand, Or.inl h.wfSafe, fun _ => ⟨h.wfSafe, hNoUB⟩, ?_, ?_, ?_, ?_⟩
  · intro _ _ oH hPH
    cases hPH with
    | intro tC htC =>
      cases h.forward tC htC.1 with
      | intro tS htS =>
        exact ⟨mapMirTerminalOut tS, ⟨tS, htS.1, rfl⟩,
          tS, tC, rfl, htC.2, htS.2⟩
  · intro _ _ oB hPB
    cases hPB with
    | intro tS htS =>
      cases h.backward tS htS.1 with
      | intro tC htC =>
        exact ⟨mapMirTerminalOut tC, ⟨tC, htC.1, rfl⟩,
          tS, tC, htS.2, rfl, htC.2⟩
  · intro _ _
    exact h.divergesIff
  · intro hUB
    exact False.elim (hNoUB hUB)

/-- Cross-language C11-to-Rust UB-upgrade theorem: when C11 triggers UB
(`CppFaultsUB`) and Rust `MirProfileV2` terminates UB-freely via `execProgV2`
with an outcome permitted by `rel.onBaseUB`, `ExecUbRefines` holds directly. -/
theorem execUbRefines_cpp_to_mirV2_on_baseUB
    {policy : CppLangPolicy} {records : List CppRecordDef}
    {pC : CppProgram} {pR : Program} {qC : CppQuery} {qR : Query}
    {fuelR : Nat} {outR : TerminalOut}
    {rel : ComposableOutcomeRel CppVal CppMemory Val CallerMemory}
    (hNotReq : rel.requireBaseDefined = false)
    (hCppUB : CppFaultsUB pC qC)
    (hMirExec : execProgV2 pR fuelR qR (fun o => o = outR))
    (hOnUB : rel.onBaseUB (mapMirTerminalOut outR)) :
    ExecUbRefines (CppProfileRung0 policy records) MirProfileV2
      pC pR qC qR rel := by
  let ⟨hWfR, _, hNdivR, hSatR⟩ := spec_and_behaviorV2_of_exec_eq hMirExec
  refine ⟨hWfR, Or.inr hCppUB,
    fun hReq => (by rw [hNotReq] at hReq; cases hReq),
    fun hNoUB _ _ _ => False.elim (hNoUB hCppUB),
    fun hNoUB _ _ _ => False.elim (hNoUB hCppUB),
    fun hNoUB _ => False.elim (hNoUB hCppUB),
    ?_⟩
  intro _
  refine ⟨?_, hNdivR⟩
  intro oH hPH
  cases hPH with
  | intro tR htR =>
    have hEqR : tR = outR := (hSatR (fun o => o = outR) rfl).2 tR htR.1
    rw [← htR.2, hEqR]
    exact hOnUB

/-- Cross-language C11-to-Rust defined-behavior theorem: a terminating C11 trace
(`cppTerminates_of_trace`) paired with a terminating Rust `execProgV2` run
whose outcomes satisfy `rel.onDefined` discharges `ExecUbRefines`. -/
theorem execUbRefines_cpp_to_mirV2_on_defined
    {policy : CppLangPolicy} {records : List CppRecordDef}
    {pC : CppProgram} {pR : Program} {qC : CppQuery} {qR : Query}
    {s0 sEnd : CppState} {outC : CppTerminalOut}
    {fuelR : Nat} {outR : TerminalOut}
    {rel : ComposableOutcomeRel CppVal CppMemory Val CallerMemory}
    (hInitC : initCppState pC qC = .ok s0)
    (hReachC : CppReaches pC s0 sEnd)
    (hDoneC : Trusted.CppSemantics.evalStep pC sEnd = .done outC)
    (hMirExec : execProgV2 pR fuelR qR (fun o => o = outR))
    (hRelDef :
      rel.onDefined (mapCppTerminalOut outC) (mapMirTerminalOut outR)) :
    ExecUbRefines (CppProfileRung0 policy records) MirProfileV2
      pC pR qC qR rel := by
  let ⟨hWfC, hNdivC, hBehC, hUniqC⟩ :=
    cppTerminates_of_trace pC qC s0 sEnd outC hInitC hReachC hDoneC
  let ⟨hWfR, hBehR, hNdivR, hSatR⟩ := spec_and_behaviorV2_of_exec_eq hMirExec
  have hNoUBC : ¬ CppFaultsUB pC qC := hWfC.2.1 .undefined
  refine ⟨hWfR, Or.inl hWfC, fun _ => ⟨hWfC, hNoUBC⟩, ?_, ?_, ?_, ?_⟩
  · intro _ _ oH hPH
    cases hPH with
    | intro tR htR =>
      have hEqR : tR = outR := (hSatR (fun o => o = outR) rfl).2 tR htR.1
      rw [← htR.2, hEqR]
      exact ⟨mapCppTerminalOut outC, ⟨outC, hBehC, rfl⟩, hRelDef⟩
  · intro _ _ oB hPB
    cases hPB with
    | intro tC htC =>
      have hEqC : tC = outC := hUniqC tC htC.1
      rw [← htC.2, hEqC]
      exact ⟨mapMirTerminalOut outR, ⟨outR, hBehR, rfl⟩, hRelDef⟩
  · intro _ _
    exact ⟨fun hDivR => False.elim (hNdivR hDivR),
           fun hDivC => False.elim (hNdivC hDivC)⟩
  · intro hUBC
    exact False.elim (hNoUBC hUBC)

/-! ## Part III: Exception Partition, Anti-Vacuity, & Pole-B Refutation -/

/-- Declared intentional behavior change
(`change(id, when, old_claim, new_claim)`).
Applies strictly to defined-behavior slices where head intentionally violates
`rel.onDefined`; C UB upgrades belong in `ub_refines`, not `ChangeSlice`. -/
structure ChangeSlice (QB RB MB QH RH MH : Type) where
  id       : String
  when     : QB → Prop
  oldClaim : QB → TerminalOutcome RB MB → Prop
  newClaim : QH → TerminalOutcome RH MH → Prop

/-- Declared domain restriction (`drop_support(id, when, rationale)`), always
surfaced as a blocking regression unless explicitly approved. -/
structure DropSupportSlice (QB : Type) where
  id        : String
  when      : QB → Prop
  rationale : String

/-- Kernel-checked `BaseCharacterization`: every query in `P_eff ∩ slice.when`
is non-UB in base and satisfies `slice.oldClaim`. -/
@[expose] def BaseCharacterization
    {PB BB SB QB RB MB QH RH MH : Type}
    (MBase : ExecutionModel PB BB SB QB RB MB)
    (pBase : PB) (pEff : QB → Prop)
    (slice : ChangeSlice QB RB MB QH RH MH) : Prop :=
  ∀ qB : QB, pEff qB → slice.when qB →
    MBase.wellFormed pBase qB ∧ ¬ MBase.faultsUB pBase qB ∧
      ∀ oB, MBase.produces pBase qB oB → slice.oldClaim qB oB

/-- Strict `DeltaWitnessRealized` (closes `V7` ghost deltas): witnesses a
concrete input in `P_eff ∩ slice.when` where old and new satisfy their declared
claims AND genuinely disagree with `rel.onDefined`. -/
@[expose] def DeltaWitnessRealized
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    (MBase : ExecutionModel PB BB SB QB RB MB)
    (MHead : ExecutionModel PH BH SH QH RH MH)
    (pBase : PB) (pHead : PH)
    (adapter : InputAdapter QB QH)
    (pEff : QB → Prop)
    (rel : ComposableOutcomeRel RB MB RH MH)
    (slice : ChangeSlice QB RB MB QH RH MH) : Prop :=
  ∃ qB : QB, ∃ qH : QH,
    ∃ oB : TerminalOutcome RB MB, ∃ oH : TerminalOutcome RH MH,
      pEff qB ∧ adapter.dom qB ∧ adapter.relIn qB qH ∧
      slice.when qB ∧
      MBase.produces pBase qB oB ∧ MHead.produces pHead qH oH ∧
      slice.oldClaim qB oB ∧ slice.newClaim qH oH ∧
      ¬ rel.onDefined oB oH

/-- Ghost-delta impossibility theorem: if `rel.onDefined` actually holds on all
produced outcomes in `slice.when`, `DeltaWitnessRealized` is provably false. -/
theorem no_deltaWitness_of_onDefined
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {MHead : ExecutionModel PH BH SH QH RH MH}
    {pBase : PB} {pHead : PH}
    {adapter : InputAdapter QB QH} {pEff : QB → Prop}
    {rel : ComposableOutcomeRel RB MB RH MH}
    {slice : ChangeSlice QB RB MB QH RH MH}
    (hAgree : ∀ qB qH oB oH,
      pEff qB → adapter.dom qB → adapter.relIn qB qH → slice.when qB →
      MBase.produces pBase qB oB → MHead.produces pHead qH oH →
      rel.onDefined oB oH) :
    ¬ DeltaWitnessRealized MBase MHead pBase pHead adapter pEff rel slice := by
  intro hW
  cases hW with
  | intro qB h1 =>
    cases h1 with
    | intro qH h2 =>
      cases h2 with
      | intro oB h3 =>
        cases h3 with
        | intro oH h4 =>
          exact h4.2.2.2.2.2.2.2.2
            (hAgree qB qH oB oH h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1
              h4.2.2.2.2.1 h4.2.2.2.2.2.1)

/-- Pairwise disjointness across a list of domain predicates (`0`
`._unsafe_rec`). -/
@[expose] noncomputable def PairwiseDisjoint {Q : Type} (dom : Q → Prop) :
    List (Q → Prop) → Prop
  | [] => True
  | p :: ps =>
    (∀ q, dom q → p q → ∀ p', p' ∈ ps → ¬ p' q) ∧ PairwiseDisjoint dom ps

/-- Constructive inhabitation witness for a `drop_support` slice inside
`dBase`. -/
@[expose] def DropSupportWitness {QB : Type}
    (dBase : QB → Prop) (drop : DropSupportSlice QB) : Prop :=
  ∃ qB : QB, dBase qB ∧ drop.when qB

/-- Global non-UB witness on the default (non-delta) slice of `pEff` (closes
`V2` source-always-UB vacuity). -/
@[expose] def SourceNonUBWitness
    {PB BB SB QB RB MB QH RH MH : Type}
    (MBase : ExecutionModel PB BB SB QB RB MB)
    (pBase : PB) (pEff : QB → Prop)
    (changes : List (ChangeSlice QB RB MB QH RH MH)) : Prop :=
  ∃ qB : QB, ∃ oB : TerminalOutcome RB MB,
    pEff qB ∧
    (∀ s, s ∈ changes → ¬ s.when qB) ∧
    MBase.wellFormed pBase qB ∧
    ¬ MBase.faultsUB pBase qB ∧
    MBase.produces pBase qB oB

/-- Source-always-UB vacuity impossibility (`V2`): if `pBase` faults with UB on
every query in `pEff`, `SourceNonUBWitness` is provably false. -/
theorem no_sourceNonUBWitness_of_alwaysUB
    {PB BB SB QB RB MB QH RH MH : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {pBase : PB} {pEff : QB → Prop}
    {changes : List (ChangeSlice QB RB MB QH RH MH)}
    (hAlwaysUB : ∀ qB : QB, pEff qB → MBase.faultsUB pBase qB) :
    ¬ SourceNonUBWitness MBase pBase pEff changes := by
  intro hW
  cases hW with
  | intro qB h1 =>
    cases h1 with
    | intro _ h2 =>
      exact h2.2.2.2.1 (hAlwaysUB qB h2.1)

/-- Dead-block discharge (`UnreachableUnderPre`): if `reachesBlock q` is
impossible for every query in `pEff` and a mutant `pMut` agrees with `pHead`
on every query that does not reach that block, then `pMut` is observationally
equivalent to `pHead` across all of `pEff` (`DeadBlockDischarged`). -/
theorem deadBlockDischarged_of_unreachable
    {P B S Q R M : Type} {Mod : ExecutionModel P B S Q R M}
    {pHead pMut : P} {pEff reachesBlock : Q → Prop}
    {rel : ComposableOutcomeRel R M R M}
    (hUnreach : ∀ q : Q, pEff q → ¬ reachesBlock q)
    (hSameOffBlock : ∀ q : Q, pEff q → ¬ reachesBlock q →
      ExecUbRefines Mod Mod pHead pMut q q rel) :
    ∀ q : Q, pEff q → ExecUbRefines Mod Mod pHead pMut q q rel :=
  fun q hQ => hSameOffBlock q hQ (hUnreach q hQ)

/-- Complete 3-part composable equivalence contract bundling `Adapter`,
`ComposableOutcomeRel`, disjoint `changes` + `drops`, `BaseCharacterization`,
`DeltaWitnessRealized`, and `SourceNonUBWitness`. -/
structure EquivPartitionContract
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    (MBase : ExecutionModel PB BB SB QB RB MB)
    (MHead : ExecutionModel PH BH SH QH RH MH)
    (pBase : PB) (pHead : PH)
    (dBase : QB → Prop)
    (adapter : InputAdapter QB QH)
    (rel : ComposableOutcomeRel RB MB RH MH)
    (changes : List (ChangeSlice QB RB MB QH RH MH))
    (drops : List (DropSupportSlice QB)) : Prop where
  disjoint :
    PairwiseDisjoint dBase
      (changes.map (fun s => s.when) ++ drops.map (fun d => d.when))
  dropWitnesses :
    ∀ d, d ∈ drops → DropSupportWitness dBase d
  adapterCovers :
    ∀ qB, dBase qB → (∀ d, d ∈ drops → ¬ d.when qB) → adapter.dom qB
  sourceWitness :
    SourceNonUBWitness MBase pBase
      (fun q => dBase q ∧ ∀ d, d ∈ drops → ¬ d.when q) changes
  defaultRefines :
    ∀ qB qH,
      dBase qB →
      (∀ d, d ∈ drops → ¬ d.when qB) →
      (∀ s, s ∈ changes → ¬ s.when qB) →
      adapter.relIn qB qH →
      ExecUbRefines MBase MHead pBase pHead qB qH rel
  changeBaseChars :
    ∀ s, s ∈ changes →
      BaseCharacterization MBase pBase
        (fun q => dBase q ∧ ∀ d, d ∈ drops → ¬ d.when q) s
  changeHeadObls :
    ∀ s, s ∈ changes → ∀ qB qH,
      dBase qB → (∀ d, d ∈ drops → ¬ d.when qB) →
      s.when qB → adapter.relIn qB qH →
      MHead.wellFormed pHead qH ∧
        (MHead.diverges pHead qH ↔ MBase.diverges pBase qB) ∧
        ∀ oH, MHead.produces pHead qH oH → s.newClaim qH oH
  changeWitnesses :
    ∀ s, s ∈ changes →
      DeltaWitnessRealized MBase MHead pBase pHead adapter
        (fun q => dBase q ∧ ∀ d, d ∈ drops → ¬ d.when q) rel s

/-- Concrete Pole-B refutation of `ExecUbRefines`: if base is non-UB and
uniquely produces `oB`, while head produces `oH` with `¬ rel.onDefined oB oH`,
then `¬ ExecUbRefines` (`KilledBySpec`). -/
theorem refute_execUbRefines_of_disagreement
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {MHead : ExecutionModel PH BH SH QH RH MH}
    {pBase : PB} {pMut : PH} {qBase : QB} {qMut : QH}
    {rel : ComposableOutcomeRel RB MB RH MH}
    {oB : TerminalOutcome RB MB} {oM : TerminalOutcome RH MH}
    (hWfB : MBase.wellFormed pBase qBase)
    (hNoUBB : ¬ MBase.faultsUB pBase qBase)
    (hUniqB : ∀ oB', MBase.produces pBase qBase oB' → oB' = oB)
    (hProdM : MHead.produces pMut qMut oM)
    (hDisagree : ¬ rel.onDefined oB oM) :
    ¬ ExecUbRefines MBase MHead pBase pMut qBase qMut rel := by
  intro hRef
  cases hRef.definedForward hNoUBB hWfB oM hProdM with
  | intro oB' hB' =>
    have hEq := hUniqB oB' hB'.1
    rw [hEq] at hB'
    exact hDisagree hB'.2

/-- Concrete Pole-B refutation of `ExecUbRefines` when mutant `pMut` fails
`MHead.wellFormed` (e.g. triggers UB or an unsupported fault). -/
theorem refute_execUbRefines_of_not_headWf
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {MHead : ExecutionModel PH BH SH QH RH MH}
    {pBase : PB} {pMut : PH} {qBase : QB} {qMut : QH}
    {rel : ComposableOutcomeRel RB MB RH MH}
    (hBad : ¬ MHead.wellFormed pMut qMut) :
    ¬ ExecUbRefines MBase MHead pBase pMut qBase qMut rel :=
  fun hRef => hBad hRef.headWf

/-- Lift a default-slice concrete Pole-B refutation to the whole
`EquivPartitionContract`, proving mutant `pMut` is killed by the contract. -/
theorem refute_equivPartitionContract_of_default_disagreement
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {MHead : ExecutionModel PH BH SH QH RH MH}
    {pBase : PB} {pMut : PH} {dBase : QB → Prop}
    {adapter : InputAdapter QB QH}
    {rel : ComposableOutcomeRel RB MB RH MH}
    {changes : List (ChangeSlice QB RB MB QH RH MH)}
    {drops : List (DropSupportSlice QB)}
    {qB : QB} {qM : QH}
    {oB : TerminalOutcome RB MB} {oM : TerminalOutcome RH MH}
    (hDBase : dBase qB)
    (hNoDrop : ∀ d, d ∈ drops → ¬ d.when qB)
    (hNoChange : ∀ s, s ∈ changes → ¬ s.when qB)
    (hRelIn : adapter.relIn qB qM)
    (hWfB : MBase.wellFormed pBase qB)
    (hNoUBB : ¬ MBase.faultsUB pBase qB)
    (hUniqB : ∀ oB', MBase.produces pBase qB oB' → oB' = oB)
    (hProdM : MHead.produces pMut qM oM)
    (hDisagree : ¬ rel.onDefined oB oM) :
    ¬ EquivPartitionContract MBase MHead pBase pMut dBase adapter rel
        changes drops := by
  intro hC
  exact refute_execUbRefines_of_disagreement hWfB hNoUBB hUniqB hProdM
    hDisagree (hC.defaultRefines qB qM hDBase hNoDrop hNoChange hRelIn)

/-- Lift a default-slice head-fault Pole-B refutation to the whole
`EquivPartitionContract`, proving mutant `pMut` is killed by the contract. -/
theorem refute_equivPartitionContract_of_default_not_headWf
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {MHead : ExecutionModel PH BH SH QH RH MH}
    {pBase : PB} {pMut : PH} {dBase : QB → Prop}
    {adapter : InputAdapter QB QH}
    {rel : ComposableOutcomeRel RB MB RH MH}
    {changes : List (ChangeSlice QB RB MB QH RH MH)}
    {drops : List (DropSupportSlice QB)}
    {qB : QB} {qM : QH}
    (hDBase : dBase qB)
    (hNoDrop : ∀ d, d ∈ drops → ¬ d.when qB)
    (hNoChange : ∀ s, s ∈ changes → ¬ s.when qB)
    (hRelIn : adapter.relIn qB qM)
    (hBad : ¬ MHead.wellFormed pMut qM) :
    ¬ EquivPartitionContract MBase MHead pBase pMut dBase adapter rel
        changes drops := by
  intro hC
  exact refute_execUbRefines_of_not_headWf hBad
    (hC.defaultRefines qB qM hDBase hNoDrop hNoChange hRelIn)

/-- A partial `InputAdapter` cannot silently drop an undeclared base-domain
input: any `qB` in `dBase` outside `drops` with `¬ adapter.dom qB` refutes
`EquivPartitionContract`. -/
theorem refute_equivPartitionContract_of_uncovered_base
    {PB BB SB QB RB MB PH BH SH QH RH MH : Type}
    {MBase : ExecutionModel PB BB SB QB RB MB}
    {MHead : ExecutionModel PH BH SH QH RH MH}
    {pBase : PB} {pHead : PH} {dBase : QB → Prop}
    {adapter : InputAdapter QB QH}
    {rel : ComposableOutcomeRel RB MB RH MH}
    {changes : List (ChangeSlice QB RB MB QH RH MH)}
    {drops : List (DropSupportSlice QB)}
    {qB : QB}
    (hDBase : dBase qB)
    (hNoDrop : ∀ d, d ∈ drops → ¬ d.when qB)
    (hNotDom : ¬ adapter.dom qB) :
    ¬ EquivPartitionContract MBase MHead pBase pHead dBase adapter rel
        changes drops :=
  fun hC => hNotDom (hC.adapterCovers qB hDBase hNoDrop)

end Anneal.SafeTwin

end
