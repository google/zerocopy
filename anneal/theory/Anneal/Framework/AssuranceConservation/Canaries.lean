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
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.Framework
public import Trusted.Framework.Link
public import Anneal.InitLemmas
public import Anneal.Framework.StepWp
public import Anneal.Framework.AssuranceConservation

public section

/-!
# Positive and Negative Soundness Canaries
(`Anneal.Framework.AssuranceConservation.Canaries`)

Exercises every conservation law and counterexample rejection in
`Anneal.Framework.AssuranceConservation`:

1. **Vacuous, unadmitted, and external callee counterexamples
   (`AdmittedTotalBody`):** Proves two-sidedly that a silent-stuck model
   satisfies `EnvelopeTheorem` for `impossibleTotalContract` without
   `ModelTotal`, and that unadmitted-program, unadmitted-body, and external-body
   stuck models **vacuously satisfy `ModelTotal`**, while `AdmittedTotalBody`
   and `AttributedSimLinkTheorem` reject every one of them.
2. **Boundary grade-laundering, reference-pinning, `.forwardSim` termination
   disclosure, & abort-remapping `liftEffects` counterexamples
   (`BoundaryRefOracle`, `withAttributedBoundary`,
   `withAttributedBoundaryLedger`, `boundaryClaimShapeGaps`,
   `oracleGradeMeet`):** Proves that empty
   (`produces := False, diverges := False`) reference oracles are rejected by
   `BoundaryForwardSimBridge` across **all** guest models `M`, and that stuck
   (`¬ ModelTotal M`) or unadmitted guest models are forced to `.unbridged`
   across **all** `isPinnedRef`, `tr`, and `BoundaryBridgeKind`; proves that
   under `noPinnedBoundaryRef` **every** boundary transform and
   `BoundaryBridgeKind` is forced to `.unbridged`; proves that against an
   independently specified pinned `hostOptionRefOracle`, `trapToOptionTransform`
   is forced to `.unbridged` across **every** `BoundaryBridgeKind` (blocking
   self-referential `remap ∘ M.produces` laundering); proves that under
   `noRing0PinnedBoundary` every caller boundary adapter emits
   `.boundaryAdapter` and blocks `.coreVerified`; proves `.unbridged` guest gap
   retention, `.forwardSim` termination disclosures, abort-remapping
   `liftEffects` bounds, and composite two-oracle conservation + direct
   reference-relation transfer under `faithfulTagTransform`.
3. **Multi-hop cross-language conservation & pinned vs. caller-adapter
   provenance (`SimProvenance`, `withAttributedSimAdapter`,
   `AttributedSimLinkTheorem`, `AttributedTwoHopLinkTheorem`):** Constructs a
   3-node (`2`-hop) call chain anchored on `zerocopy`'s
   `layout::add_scaled_metadata` (`zerocopy/src/layout.rs:1874`), proving that
   under `noRing0PinnedSim` `.ring0Pinned` is uninhabited and **every** valid
   `SimProvenance` (including degenerate constant-return `degenConstReturnSim`
   and unpinned local `mkIdSimConv`) emits `.simAdapter` and is universally
   blocked from `.coreVerified`, while an explicit root-pinned predicate
   `(· = sim)` permits `.coreVerified` for the pinned convention yet still
   rejects `degenConstReturnSim`, plus 2-hop `.subsetHyper` laundering
   rejection, safety-only abort rejection, and `existsWitness` caller rejection.
4. **Call-site-bound `InPlaceCertGate` delta conservation & `GateProvenance`
   pinning on `layout::add_scaled_metadata` (`noRing0PinnedGate`,
   `GateProvenance`, `GateObligation`, `inPlaceGateCheckCalls`,
   `eraseOneExtAssumption`, `batchAssumption_inj`):** Exercises a multi-call
   `GateObligation` (`calls = [((64, 12, 8), 160), ((32, 4, 8), 64)]`), proving
   exact `AssuredObligation` proof coupling and `.coreVerified` upgrade under
   `(· = zcAddScaledGate)` when all recorded calls are certified and
   `restPlugins = []`, universal non-erasure and `.coreVerified` blocking under
   `noRing0PinnedGate` (including a cross-type forged `Unit × Unit` gate whose
   `batchAssumption` collides with an uncertified call), same-type
   permuted-encoder non-erasure and cross-gate anti-spoofing rejection under
   `(· = zcAddScaledGate)` and on `callBatchId` reuse (`True`, single-call
   `[(call1, 160)]`, or altered `goalDigest`), duplicate `.opGate`
   preservation, fail-closed rejection of single-point witnesses (`[1]`), bad
   outputs, oversized witnesses, and mismatched `callBatchId`s, constructive
   refutation of unrecorded external calls, and `AllCallsPre` rejection of
   overflowing inputs.
-/

namespace Anneal.Framework.AssuranceConservation.Canaries

open Trusted.Framework Anneal.InitLemmas Anneal.Framework.StepWp
open Anneal.Framework.AssuranceConservation

theorem str_nonEmpty_of_beq_false {s : String}
    (h : (s == "") = false) : s ≠ "" := by
  intro hEq
  rw [hEq] at h
  cases h

theorem str_ne_of_beq_false {a b : String}
    (h : (a == b) = false) : a ≠ b := by
  intro hEq
  rw [hEq, beq_self_eq_true b] at h
  cases h

theorem not_mem_cons {α : Type} {x y : α} {ys : List α}
    (hNe : x ≠ y) (hTl : ¬ (x ∈ ys)) (hMem : x ∈ y :: ys) : False := by
  cases hMem with
  | head _ => exact hNe rfl
  | tail _ h => exact hTl h

/-! ## 1. Vacuous, Unadmitted, and External Callee Counterexample Canaries -/

/-- Defective execution model whose operational relation forgot an arm
(`produces := False`, `diverges := False`, `wellFormed := True`). -/
@[expose] def mkStuckCalleeModel (pid fnId : String)
    (progAdm bodyAdm isExt : Bool) :
    ExecutionModel Unit Unit Unit Nat Nat Unit where
  profileId        := pid
  oracleGrade      := .unbridged pid
  programAdmitted  := fun _ => progAdm
  bodyAdmitted     := fun _ _ => bodyAdm
  isPartialScope   := fun _ => false
  bodyAt           := fun _ idx =>
    match idx with
    | 0 => some ()
    | _ + 1 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun _ => fnId
  bodyIsUnsafe     := fun _ => false
  bodyIsExternal   := fun _ => isExt
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := []
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun p _ => p
  wellFormed       := fun _ _ => True
  produces         := fun _ _ _ => False
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

@[expose] def stuckImpossibleEntry : VerifiedEntry Unit Nat Nat Unit where
  identity         := "c_checked_mul_add"
  sig              := ()
  contract         := impossibleTotalContract Nat Nat Unit
  requireInhabited := true

/-- Two-sided `AdmittedTotalBody` anti-vacuity canary:
1. *Sensitivity:* Admitted `mkStuckCalleeModel ... true true false` satisfies
   `EnvelopeTheorem` on `impossibleTotalContract`; meanwhile, flipping
   `programAdmitted := false`, `bodyAdmitted := false`, or
   `bodyIsExternal := true` makes `ModelTotal` hold **vacuously**!
2. *Guard blocks all four:* `AdmittedTotalBody` rejects all four defective
   models (`¬ AdmittedTotalBody ... () 0 ()`). -/
theorem canary_admittedTotalBody_rejects_all_vacuous_callees :
    let mAdmittedStuck :=
      mkStuckCalleeModel "stuck_c" "c_checked_mul_add" true true false
    let mUnadmProg :=
      mkStuckCalleeModel "stuck_c" "c_checked_mul_add" false true false
    let mUnadmBody :=
      mkStuckCalleeModel "stuck_c" "c_checked_mul_add" true false false
    let mExternal :=
      mkStuckCalleeModel "stuck_c" "c_checked_mul_add" true true true
    EnvelopeTheorem
      (mkEnvelope mAdmittedStuck () [stuckImpossibleEntry] [] []
        [.forallSafety, .termination] [.unbridgedSemantics "stuck_c"]) ∧
    ModelTotal mUnadmProg ∧
    ModelTotal mUnadmBody ∧
    ModelTotal mExternal ∧
    ¬ AdmittedTotalBody mAdmittedStuck () 0 () ∧
    ¬ AdmittedTotalBody mUnadmProg () 0 () ∧
    ¬ AdmittedTotalBody mUnadmBody () 0 () ∧
    ¬ AdmittedTotalBody mExternal () 0 () := by
  intro mAdmittedStuck mUnadmProg mUnadmBody mExternal
  have hStuckEnv :
      EnvelopeTheorem
        (mkEnvelope mAdmittedStuck () [stuckImpossibleEntry] [] []
          [.forallSafety, .termination] [.unbridgedSemantics "stuck_c"]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ =>
        exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl,
            Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
        intro _ _ _
        exact ⟨(fun _ h => h), (fun _ _ h => False.elim h),
          (fun _ h => False.elim h), (fun _ h => False.elim h)⟩
    · intro _ hMem; cases hMem
    · intro _ hMem; cases hMem
    · intro defId _ hAt
      cases defId with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hTotUnadmProg : ModelTotal mUnadmProg :=
    fun _ _ _ _ hP => nomatch hP
  have hTotUnadmBody : ModelTotal mUnadmBody :=
    fun _ _ _ _ _ _ hB => nomatch hB
  have hTotExt : ModelTotal mExternal :=
    fun _ _ _ _ _ _ _ hE => nomatch hE
  have hRejStuck : ¬ AdmittedTotalBody mAdmittedStuck () 0 () := by
    intro hAdm
    cases hAdm.executes_or_diverges (q := 0) True.intro True.intro with
    | inl hOut =>
      cases hOut with
      | intro _ hFalse => exact hFalse
    | inr hDiv => exact hDiv
  exact ⟨hStuckEnv,
    hTotUnadmProg,
    hTotUnadmBody,
    hTotExt,
    hRejStuck,
    not_admittedTotalBody_of_program_unadmitted mUnadmProg () 0 () rfl,
    not_admittedTotalBody_of_body_unadmitted mUnadmBody () 0 () rfl,
    not_admittedTotalBody_of_external mExternal () 0 () rfl⟩

/-! ## 2. `withAttributedBoundary` & `oracleGradeMeet` Laundering Canaries -/

@[expose] def demoGuestEval (q : Nat) : TerminalOutcome Nat Nat :=
  match q with
  | 0 => .returned 42 7
  | _ + 1 => .aborted 9

/-- Bridged guest model (`oracleGrade := .biFaultEquiv "lean_miri_v1"`). -/
@[expose] def bridgedGuestModel :
    ExecutionModel Unit Unit Unit Nat Nat Nat where
  profileId        := "mir_v1"
  oracleGrade      := .biFaultEquiv "lean_miri_v1"
  programAdmitted  := fun _ => true
  bodyAdmitted     := fun _ _ => true
  isPartialScope   := fun _ => false
  bodyAt           := fun _ idx =>
    match idx with
    | 0 => some ()
    | _ + 1 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun _ => "guest_fn"
  bodyIsUnsafe     := fun _ => false
  bodyIsExternal   := fun _ => false
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := [.unverifiedDownstream "llvm_codegen"]
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun p _ => p
  wellFormed       := fun _ _ => True
  produces         := fun _ q out => demoGuestEval q = out
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

theorem bridgedGuestModel_admittedTotal :
    AdmittedTotalBody bridgedGuestModel () 0 () where
  program_admitted := rfl
  body_at          := rfl
  body_admitted    := rfl
  not_external     := rfl
  model_total      := fun _ _ _ q _ _ _ _ _ _ => Or.inl ⟨demoGuestEval q, rfl⟩

/-- Independently specified host FFI reference oracle (defined directly by
specification on `q`, without referencing `demoGuestEval` or `remap`): `q = 0`
returns `(some 42, 7)` and `q = n + 1` aborts at memory state `9`. -/
@[expose] def hostOptionRefOracle :
    BoundaryRefOracle Unit Nat (Option Nat) Nat where
  oracleId := "host_ffi_oracle_v1"
  produces := fun _ q out' =>
    match q with
    | 0 => out' = .returned (some 42) 7
    | _ + 1 => out' = .aborted 9
  diverges := fun _ _ => False
  faultsUB := fun _ _ => False

/-- Unbridged guest model (`oracleGrade := .unbridged "mir_profile_v2"`) whose
`modelGaps` does NOT explicitly list `.unbridgedSemantics "mir_profile_v2"`. -/
@[expose] def unbridgedGuestModel :
    ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { bridgedGuestModel with
    profileId   := "mir_profile_v2"
    oracleGrade := .unbridged "mir_profile_v2" }

theorem unbridgedGuestModel_admittedTotal :
    AdmittedTotalBody unbridgedGuestModel () 0 () where
  program_admitted := rfl
  body_at          := rfl
  body_admitted    := rfl
  not_external     := rfl
  model_total      := fun _ _ _ q _ _ _ _ _ _ => Or.inl ⟨demoGuestEval q, rfl⟩

/-- Two-sided boundary grade-laundering, reference-pinning, empty-oracle,
stuck/unadmitted guest, and `.boundaryAdapter` provenance canary:
1. Empty reference oracles (`produces := False, diverges := False`) are
   universally **rejected** by `BoundaryForwardSimBridge` across **all** guest
   models `MAny`, transforms `tr`, and `oid`, and stuck (`stuckBridgedGuest`) or
   unadmitted (`unadmBridgedGuest`) guest models are forced to `.unbridged`
   across **all** `isPinnedRef`, `tr`, and `BoundaryBridgeKind`.
2. Outside a root-pinned reference (`noPinnedBoundaryRef`), **every** `tr` and
   **every** `kind` satisfying `BoundaryBridgeValid` is forced to `.unbridged`.
3. Against the pinned `hostOptionRefOracle`
   (`isPinnedRef := (· = hostOptionRefOracle)`), `trapToOptionTransform` is
   forced to `.unbridged` across **every** `BoundaryBridgeKind` (blocking even
   self-referential `selfRef := tr.remap ∘ M.produces` laundering!), downgrading
   `oracleGrade` to `.unbridged` and forcing `.unbridgedSemantics "wasm_trap"`,
   `.unverifiedDownstream "wasm_trap"`, and
   `.unverifiedDownstream "llvm_codegen"` into `modelGaps`.
4. Wrapping `unbridgedGuestModel` retains `.unbridgedSemantics "mir_profile_v2"`
   even when `adapterId = "mir_profile_v2"`, with zero `profileId` collision.
5. Under `noRing0PinnedBoundary`, **every** valid `BoundaryProvenance` records a
   `.boundaryAdapter` `ExtAssumption` in `effectivePlugins` and blocks
   `.coreVerified`. -/
theorem canary_boundary_forbids_laundering_and_retains_guest_gaps :
    let tr := trapToOptionTransform Nat "wasm_trap"
    let wBridged := withUnbridgedBoundary tr bridgedGuestModel
    let trCollide := trapToOptionTransform Nat "mir_profile_v2"
    let wUnbridged := withUnbridgedBoundary trCollide unbridgedGuestModel
    let stuckBridgedGuest : ExecutionModel Unit Unit Unit Nat Nat Nat :=
      { bridgedGuestModel with
        produces := fun _ _ _ => False
        diverges := fun _ _ => False }
    let unadmBridgedGuest : ExecutionModel Unit Unit Unit Nat Nat Nat :=
      { bridgedGuestModel with
        programAdmitted := fun _ => false }
    let selfRef : BoundaryRefOracle Unit Nat (Option Nat) Nat :=
      { oracleId := "host_ffi_oracle_v1"
        produces := fun ep q out' =>
          ∃ out, bridgedGuestModel.produces ep q out ∧ tr.remap out = out'
        diverges := bridgedGuestModel.diverges
        faultsUB := bridgedGuestModel.faultsUB }
    let guestLedger : AssuranceLedger :=
      { effectiveGaps := [.unverifiedDownstream "llvm_codegen"]
        effectivePlugins := [] }
    (∀ (MAny : ExecutionModel Unit Unit Unit Nat Nat Nat)
       (trAny : BoundaryTransform Nat (Option Nat)) (oid : String),
      ¬ BoundaryForwardSimBridge MAny trAny
          { oracleId := oid
            produces := fun _ _ _ => False
            diverges := fun _ _ => False
            faultsUB := fun _ _ => False }) ∧
    (∀ (isPin : BoundaryRefOracle Unit Nat (Option Nat) Nat → Prop)
       (trAny : BoundaryTransform Nat (Option Nat))
       (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
       (hValid : BoundaryBridgeValid isPin stuckBridgedGuest trAny kind),
      kind = .unbridged ∧
      (withAttributedBoundary isPin trAny stuckBridgedGuest kind
        hValid).oracleGrade =
        .unbridged (boundaryProfileId "mir_v1" trAny.adapterId)) ∧
    (∀ (isPin : BoundaryRefOracle Unit Nat (Option Nat) Nat → Prop)
       (trAny : BoundaryTransform Nat (Option Nat))
       (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
       (hValid : BoundaryBridgeValid isPin unadmBridgedGuest trAny kind),
      kind = .unbridged ∧
      (withAttributedBoundary isPin trAny unadmBridgedGuest kind
        hValid).oracleGrade =
        .unbridged (boundaryProfileId "mir_v1" trAny.adapterId)) ∧
    (∀ (trAny : BoundaryTransform Nat (Option Nat))
       (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
       (hValid :
         BoundaryBridgeValid noPinnedBoundaryRef bridgedGuestModel trAny kind),
      kind = .unbridged ∧
      (withAttributedBoundary noPinnedBoundaryRef trAny bridgedGuestModel kind
        hValid).oracleGrade =
        .unbridged (boundaryProfileId "mir_v1" trAny.adapterId)) ∧
    selfRef ≠ hostOptionRefOracle ∧
    (∀ (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
       (hValid :
         BoundaryBridgeValid (fun r => r = hostOptionRefOracle)
           bridgedGuestModel tr kind),
      let w :=
        withAttributedBoundary (fun r => r = hostOptionRefOracle) tr
          bridgedGuestModel kind hValid
      kind = .unbridged ∧
      w.oracleGrade = .unbridged (boundaryProfileId "mir_v1" "wasm_trap") ∧
      .unbridgedSemantics "wasm_trap" ∈ w.modelGaps ∧
      .unverifiedDownstream "wasm_trap" ∈ w.modelGaps) ∧
    wBridged.oracleGrade.licenses .existsWitness = false ∧
    wBridged.oracleGrade.licenses .subsetHyper = false ∧
    (∀ gaps,
      EnvelopeCommonValid wBridged () [.forallSafety] gaps →
      .unbridgedSemantics "wasm_trap" ∈ gaps ∧
      .unverifiedDownstream "wasm_trap" ∈ gaps ∧
      .unverifiedDownstream "llvm_codegen" ∈ gaps) ∧
    wUnbridged.profileId ≠ "mir_profile_v2" ∧
    (∀ gaps,
      EnvelopeCommonValid wUnbridged () [.forallSafety] gaps →
      .unbridgedSemantics "mir_profile_v2" ∈ gaps ∧
      .unverifiedDownstream "llvm_codegen" ∈ gaps) ∧
    (∀ (prov : BoundaryProvenance noRing0PinnedBoundary tr)
       (hProv : BoundaryProvenanceValid prov),
      classifyAssurance
        (withAttributedBoundaryLedger noPinnedBoundaryRef bridgedGuestModel tr
          .unbridged True.intro prov hProv guestLedger (fun _ h => h)) ≠
          .coreVerified) := by
  intro tr wBridged trCollide wUnbridged stuckBridgedGuest unadmBridgedGuest
    selfRef guestLedger
  have hNoEmpty :
      ∀ (MAny : ExecutionModel Unit Unit Unit Nat Nat Nat)
        (trAny : BoundaryTransform Nat (Option Nat)) (oid : String),
        ¬ BoundaryForwardSimBridge MAny trAny
            { oracleId := oid
              produces := fun _ _ _ => False
              diverges := fun _ _ => False
              faultsUB := fun _ _ => False } :=
    fun MAny trAny oid =>
      boundaryForwardSimBridge_rejects_empty_ref MAny trAny oid
        (fun _ _ => False)
  have hStuckForcedUnb :
      ∀ (isPin : BoundaryRefOracle Unit Nat (Option Nat) Nat → Prop)
        (trAny : BoundaryTransform Nat (Option Nat))
        (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
        (hValid : BoundaryBridgeValid isPin stuckBridgedGuest trAny kind),
        kind = .unbridged ∧
        (withAttributedBoundary isPin trAny stuckBridgedGuest kind
          hValid).oracleGrade =
          .unbridged (boundaryProfileId "mir_v1" trAny.adapterId) := by
    intro isPin trAny kind hValid
    cases kind with
    | unbridged =>
      exact ⟨rfl,
        oracleGradeMeet_unbridged_right
          (boundaryProfileId "mir_v1" trAny.adapterId) trAny.adapterId
          stuckBridgedGuest.oracleGrade⟩
    | forwardSim r =>
      have hTot :=
        (boundaryBridgeValid_bridged_requires_modelTotal isPin stuckBridgedGuest
          trAny (.forwardSim r) hValid (fun h => by cases h)).1
      cases hTot () 0 () 0 rfl rfl rfl rfl True.intro True.intro with
      | inl hProd =>
        cases hProd with
        | intro _ hFalse => exact False.elim hFalse
      | inr hDiv => exact False.elim hDiv
    | biFaultEquiv r =>
      have hTot :=
        (boundaryBridgeValid_bridged_requires_modelTotal isPin stuckBridgedGuest
          trAny (.biFaultEquiv r) hValid (fun h => by cases h)).1
      cases hTot () 0 () 0 rfl rfl rfl rfl True.intro True.intro with
      | inl hProd =>
        cases hProd with
        | intro _ hFalse => exact False.elim hFalse
      | inr hDiv => exact False.elim hDiv
  have hUnadmForcedUnb :
      ∀ (isPin : BoundaryRefOracle Unit Nat (Option Nat) Nat → Prop)
        (trAny : BoundaryTransform Nat (Option Nat))
        (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
        (hValid : BoundaryBridgeValid isPin unadmBridgedGuest trAny kind),
        kind = .unbridged ∧
        (withAttributedBoundary isPin trAny unadmBridgedGuest kind
          hValid).oracleGrade =
          .unbridged (boundaryProfileId "mir_v1" trAny.adapterId) := by
    intro isPin trAny kind hValid
    cases kind with
    | unbridged =>
      exact ⟨rfl,
        oracleGradeMeet_unbridged_right
          (boundaryProfileId "mir_v1" trAny.adapterId) trAny.adapterId
          unadmBridgedGuest.oracleGrade⟩
    | forwardSim r =>
      have ⟨_, _, _, _, hAdm, _, _⟩ :=
        (boundaryBridgeValid_bridged_requires_modelTotal isPin unadmBridgedGuest
          trAny (.forwardSim r) hValid (fun h => by cases h)).2
      exact False.elim
        (not_admittedTotalBody_of_program_unadmitted unadmBridgedGuest () _ ()
          rfl hAdm)
    | biFaultEquiv r =>
      have ⟨_, _, _, _, hAdm, _, _⟩ :=
        (boundaryBridgeValid_bridged_requires_modelTotal isPin unadmBridgedGuest
          trAny (.biFaultEquiv r) hValid (fun h => by cases h)).2
      exact False.elim
        (not_admittedTotalBody_of_program_unadmitted unadmBridgedGuest () _ ()
          rfl hAdm)
  have hSelfNe : selfRef ≠ hostOptionRefOracle := by
    intro hEq
    have hProdEq :=
      congrArg (fun r : BoundaryRefOracle Unit Nat (Option Nat) Nat =>
        r.produces () 1 (.aborted 9)) hEq
    have hHostTrue : hostOptionRefOracle.produces () 1 (.aborted 9) := rfl
    rw [← hProdEq] at hHostTrue
    cases hHostTrue with
    | intro out hBoth =>
      have hDemo : demoGuestEval 1 = out := hBoth.1
      rw [← hDemo] at hBoth
      cases hBoth.2
  have hTrapUnb :
      ∀ (kind : BoundaryBridgeKind Unit Nat (Option Nat) Nat)
        (hValid :
          BoundaryBridgeValid (fun r => r = hostOptionRefOracle)
            bridgedGuestModel tr kind),
        let w :=
          withAttributedBoundary (fun r => r = hostOptionRefOracle) tr
            bridgedGuestModel kind hValid
        kind = .unbridged ∧
        w.oracleGrade = .unbridged (boundaryProfileId "mir_v1" "wasm_trap") ∧
        .unbridgedSemantics "wasm_trap" ∈ w.modelGaps ∧
        .unverifiedDownstream "wasm_trap" ∈ w.modelGaps := by
    intro kind hValid
    cases kind with
    | unbridged =>
      exact ⟨rfl, rfl,
        List.Mem.tail _ (List.Mem.head _),
        List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
    | forwardSim r =>
      have hR : r = hostOptionRefOracle := hValid.1
      have hFwd := hValid.2.2
      rw [hR] at hFwd
      have ⟨out, _, hRemap⟩ :=
        hFwd.outcome_contain () 0 () 1 (.aborted 9)
          bridgedGuestModel_admittedTotal True.intro True.intro rfl
      cases out <;> cases hRemap
    | biFaultEquiv r =>
      have hR : r = hostOptionRefOracle := hValid.1
      have hFwd := hValid.2.2.forward_bridge
      rw [hR] at hFwd
      have ⟨out, _, hRemap⟩ :=
        hFwd.outcome_contain () 0 () 1 (.aborted 9)
          bridgedGuestModel_admittedTotal True.intro True.intro rfl
      cases out <;> cases hRemap
  refine ⟨hNoEmpty, hStuckForcedUnb, hUnadmForcedUnb,
    (fun trAny kind hValid =>
      unpinned_boundary_forces_unbridged bridgedGuestModel trAny kind hValid),
    hSelfNe, hTrapUnb, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro gaps hCommon
    have hEnf :=
      withUnbridgedBoundary_enforces_downgrade_and_gaps bridgedGuestModel tr
        gaps hCommon.2.2.2.2.2.2.2
    exact ⟨hEnf.2.2.1, hEnf.2.2.2.1,
      hEnf.2.2.2.2 _ (List.Mem.head _)⟩
  · exact (withAttributedBoundary_profileId_distinct noPinnedBoundaryRef
      unbridgedGuestModel trCollide .unbridged True.intro).2.1
  · intro gaps hCommon
    have hEnf :=
      withUnbridgedBoundary_enforces_downgrade_and_gaps unbridgedGuestModel
        trCollide gaps hCommon.2.2.2.2.2.2.2
    exact ⟨hEnf.2.2.2.2 _ (List.Mem.head _),
      hEnf.2.2.2.2 _ (List.Mem.tail _ (List.Mem.head _))⟩
  · intro prov hProv
    exact (unpinned_boundaryAdapter_blocks_coreVerified noPinnedBoundaryRef
      bridgedGuestModel tr .unbridged True.intro prov hProv guestLedger
      (fun _ h => h)).2

/-- Positive simulation-bridged boundary canary against independently specified
`hostOptionRefOracle` (`isPinnedRef := (· = hostOptionRefOracle)`): an injective
return-tagging transform (`some`) preserving `.unwound` and `.aborted` verbatim
inhabits both `BoundaryForwardSimBridge` and `BoundaryBiEquivBridge` against
`hostOptionRefOracle`, preserving composite two-oracle grades, conserving
`bridgedGuestModel.modelGaps`, and directly embedding
`hostOptionRefOracle.produces` inside the wrapped model's `produces` relation.
-/
@[expose] def faithfulTagTransform : BoundaryTransform Nat (Option Nat) where
  adapterId := "opt_tag"
  onReturn  := some
  onUnwind  := .passUnwind
  onAbort   := .passAbort

theorem faithfulTag_hostRef_biEquiv :
    BoundaryBiEquivBridge bridgedGuestModel faithfulTagTransform
      hostOptionRefOracle := by
  refine BoundaryBiEquivBridge.ofEquiv
    ⟨(), 0, (), 0, bridgedGuestModel_admittedTotal, True.intro, True.intro⟩
    (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ q out' _ _ _ hRef => ?_)
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun _ _ _ out q _ _ _ hProd => ?_)
    (fun _ _ _ _ _ _ _ => Iff.rfl)
  · cases q with
    | zero =>
      exact ⟨.returned 42 7, rfl, hRef.symm⟩
    | succ n =>
      exact ⟨.aborted 9, rfl, hRef.symm⟩
  · cases q with
    | zero =>
      rw [← hProd]
      rfl
    | succ n =>
      rw [← hProd]
      rfl

theorem canary_verified_sim_boundary_preserves_bridged_grades :
    let hBi := faithfulTag_hostRef_biEquiv
    let hFwd := hBi.forward_bridge
    let wFwd :=
      withAttributedBoundary
        (fun r => r = hostOptionRefOracle)
        faithfulTagTransform bridgedGuestModel
        (.forwardSim hostOptionRefOracle)
        ⟨rfl, str_nonEmpty_of_beq_false rfl, hFwd⟩
    let wBi :=
      withAttributedBoundary
        (fun r => r = hostOptionRefOracle)
        faithfulTagTransform bridgedGuestModel
        (.biFaultEquiv hostOptionRefOracle)
        ⟨rfl, str_nonEmpty_of_beq_false rfl, hBi⟩
    let guestLedger : AssuranceLedger :=
      { effectiveGaps := [.unverifiedDownstream "llvm_codegen"]
        effectivePlugins := [] }
    let pinnedBoundaryLedger :=
      withAttributedBoundaryLedger
        (fun r => r = hostOptionRefOracle)
        bridgedGuestModel faithfulTagTransform
        (.biFaultEquiv hostOptionRefOracle)
        ⟨rfl, str_nonEmpty_of_beq_false rfl, hBi⟩
        (isPinnedTransform := fun t => t = faithfulTagTransform)
        (.ring0Pinned rfl) rfl guestLedger (fun _ h => h)
    wFwd.oracleGrade = .forwardSim "lean_miri_v1+host_ffi_oracle_v1" ∧
    oracleGradeMeet "composed" (.forwardSim "guest_fwd")
      (.biFaultEquiv "lean_miri_v1") =
      .forwardSim "guest_fwd+lean_miri_v1" ∧
    oracleAssuranceRank wFwd.oracleGrade = 1 ∧
    wFwd.oracleGrade.licenses .subsetHyper = true ∧
    wFwd.oracleGrade.licenses .existsWitness = false ∧
    wBi.oracleGrade = .biFaultEquiv "lean_miri_v1+host_ffi_oracle_v1" ∧
    oracleAssuranceRank wBi.oracleGrade = 2 ∧
    wBi.oracleGrade.licenses .existsWitness = true ∧
    wBi.produces () 0 (.returned (some 42) 7) ∧
    .unverifiedDownstream "llvm_codegen" ∈ wBi.modelGaps ∧
    classifyAssurance pinnedBoundaryLedger = .coreVerified := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, List.Mem.head _,
    rfl⟩

/-- Forward-simulation-only guest model
(`oracleGrade := .forwardSim "lean_miri_fwd"`), whose
`OracleGrade.licenses .termination` is `false`. -/
@[expose] def forwardSimGuestModel :
    ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { bridgedGuestModel with
    profileId   := "mir_fwd_guest"
    oracleGrade := .forwardSim "lean_miri_fwd" }

/-- Paired positive and negative `.forwardSim` boundary termination canary:
1. *Negative (`.forwardSim` guest + `.unbridged` boundary):* Claiming
   `ClaimShape.termination` on `withUnbridgedBoundary tr forwardSimGuestModel`
   is **rejected** by `EnvelopeTheorem` whenever either
   `.unbridgedSemantics "mir_fwd_guest"` or
   `.configuredReferenceScope "lean_miri_fwd"` is omitted from `gaps`.
2. *Positive (`.forwardSim` guest):* `EnvelopeTheorem` **succeeds** on
   `[.forallSafety]` without those termination disclosures, and **succeeds** on
   `[.forallSafety, .termination]` once both guest-attributed termination
   disclosures are included in `gaps`.
3. *Symmetric `.forwardSim` boundary bridge over an `.unbridged` guest:*
   Claiming `ClaimShape.termination` is **rejected** without
   `.unbridgedSemantics "opt_tag"` and
   `.configuredReferenceScope "host_ffi_oracle_v1"`, and **succeeds** when both
   are disclosed. -/
theorem canary_forwardSim_boundary_termination_disclosures :
    let tr := trapToOptionTransform Nat "wasm_trap"
    let wFwdGuest := withUnbridgedBoundary tr forwardSimGuestModel
    let totalOptEntry : VerifiedEntry Unit Nat (Option Nat) Nat :=
      { identity := "guest_fn", sig := (),
        contract :=
          { behaviorPre := fun q => q = 0
            effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let abortingTotalOptEntry : VerifiedEntry Unit Nat (Option Nat) Nat :=
      { identity := "guest_fn", sig := (),
        contract :=
          { effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let safetyOptEntry : VerifiedEntry Unit Nat (Option Nat) Nat :=
      { identity := "guest_fn", sig := (),
        contract :=
          { effects :=
              { terminates := false, noUnwind := true, noAbort := true } } }
    let baseGaps : List DisclosedGap :=
      [.unbridgedSemantics wFwdGuest.profileId,
       .unbridgedSemantics "wasm_trap",
       .unverifiedDownstream "wasm_trap",
       .unverifiedDownstream "llvm_codegen"]
    let fullTermGaps : List DisclosedGap :=
      .unbridgedSemantics "mir_fwd_guest" ::
        .configuredReferenceScope "lean_miri_fwd" :: baseGaps
    let hUnbFwd :
        BoundaryForwardSimBridge unbridgedGuestModel faithfulTagTransform
          hostOptionRefOracle :=
      { model_total := unbridgedGuestModel_admittedTotal.model_total
        admitted_inhabited :=
          ⟨(), 0, (), 0, unbridgedGuestModel_admittedTotal, True.intro,
            True.intro⟩
        fault_reflect := fun _ _ _ _ _ _ _ h => h
        ref_complete := fun _ _ _ q _ _ _ =>
          match q with
          | 0 => Or.inl ⟨.returned (some 42) 7, rfl⟩
          | _ + 1 => Or.inl ⟨.aborted 9, rfl⟩
        outcome_contain := fun _ _ _ q _ _ _ _ hRef =>
          match q with
          | 0 => ⟨.returned 42 7, rfl, hRef.symm⟩
          | _ + 1 => ⟨.aborted 9, rfl, hRef.symm⟩ }
    let wUnbFwdAd :=
      withAttributedBoundary
        (fun r => r = hostOptionRefOracle)
        faithfulTagTransform unbridgedGuestModel
        (.forwardSim hostOptionRefOracle)
        ⟨rfl, str_nonEmpty_of_beq_false rfl, hUnbFwd⟩
    let unbBaseGaps : List DisclosedGap :=
      [.unbridgedSemantics wUnbFwdAd.profileId,
       .unbridgedSemantics "mir_profile_v2",
       .unverifiedDownstream "llvm_codegen"]
    ¬ EnvelopeTheorem
        (mkEnvelope wFwdGuest () [totalOptEntry] [] []
          [.forallSafety, .termination]
          (.configuredReferenceScope "lean_miri_fwd" :: baseGaps)) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope wFwdGuest () [totalOptEntry] [] []
          [.forallSafety, .termination]
          (.unbridgedSemantics "mir_fwd_guest" :: baseGaps)) ∧
    ¬ EnvelopeTheorem
        (mkEnvelope wFwdGuest () [abortingTotalOptEntry] [] []
          [.forallSafety, .termination] fullTermGaps) ∧
    EnvelopeTheorem
      (mkEnvelope wFwdGuest () [safetyOptEntry] [] [] [.forallSafety]
        baseGaps) ∧
    EnvelopeTheorem
      (mkEnvelope wFwdGuest () [totalOptEntry] [] []
        [.forallSafety, .termination] fullTermGaps) ∧
    ¬ EnvelopeCommonValid wUnbFwdAd () [.forallSafety, .termination]
        (.configuredReferenceScope "host_ffi_oracle_v1" :: unbBaseGaps) ∧
    ¬ EnvelopeCommonValid wUnbFwdAd () [.forallSafety, .termination]
        (.unbridgedSemantics "opt_tag" :: unbBaseGaps) ∧
    EnvelopeCommonValid wUnbFwdAd () [.forallSafety, .termination]
      (.unbridgedSemantics "opt_tag" ::
        .configuredReferenceScope "host_ffi_oracle_v1" :: unbBaseGaps) := by
  intro tr wFwdGuest totalOptEntry abortingTotalOptEntry safetyOptEntry
    baseGaps fullTermGaps hUnbFwd wUnbFwdAd unbBaseGaps
  have hConGaps :=
    withAttributedBoundary_claimShapeGaps_conserved noPinnedBoundaryRef
      forwardSimGuestModel tr .unbridged True.intro
  have hConUnb :=
    withAttributedBoundary_claimShapeGaps_conserved
      (fun r => r = hostOptionRefOracle)
      unbridgedGuestModel faithfulTagTransform (.forwardSim hostOptionRefOracle)
      ⟨rfl, str_nonEmpty_of_beq_false rfl, hUnbFwd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEnv
    have hTermCs :=
      (hEnv.1.2.2.2.2.2.2.1 .termination
        (List.Mem.tail _ (List.Mem.head _))).2
    have hGuestUnb := (hConGaps.2.1 "lean_miri_fwd" _ rfl hTermCs).1
    exact (not_mem_cons (fun h => by cases h)
      (not_mem_cons
        (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
        (not_mem_cons
          (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
          (not_mem_cons (fun h => by cases h)
            (not_mem_cons (fun h => by cases h) (fun h => by cases h))))))
      hGuestUnb
  · intro hEnv
    have hTermCs :=
      (hEnv.1.2.2.2.2.2.2.1 .termination
        (List.Mem.tail _ (List.Mem.head _))).2
    have hRefScope := (hConGaps.2.1 "lean_miri_fwd" _ rfl hTermCs).2
    exact (not_mem_cons (fun h => by cases h)
      (not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h)
          (not_mem_cons (fun h => by cases h)
            (not_mem_cons (fun h => by cases h) (fun h => by cases h))))))
      hRefScope
  · intro hEnv
    have ⟨defId, _, hAt, hSat⟩ := hEnv.2.2.2.1 abortingTotalOptEntry
      (List.Mem.head _)
    cases defId with
    | succ _ => cases hAt
    | zero =>
      have hNoDiv :=
        (hSat.2.2.2.2.2.1 1 True.intro ⟨fun _ => True.intro, True.intro⟩).1 rfl
      exact hNoDiv (Or.inr ⟨rfl, 9, rfl⟩)
  · refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_, ?_⟩
      · intro cs hCs
        cases hCs with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
      · intro g hMod
        cases hMod with
        | head _ => exact List.Mem.head _
        | tail _ h1 =>
          cases h1 with
          | head _ => exact List.Mem.tail _ (List.Mem.head _)
          | tail _ h2 =>
            cases h2 with
            | head _ =>
              exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
            | tail _ h3 =>
              cases h3 with
              | head _ =>
                exact List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl,
            Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
        intro q _ _
        refine ⟨(fun h => by cases h), ?_, ?_, ?_⟩
        · intro r' m ⟨out, _, hMap⟩
          cases out with
          | returned r _ =>
            cases hMap
            exact ⟨Or.inl ⟨r, rfl, True.intro⟩, True.intro⟩
          | unwound _ => cases hMap
          | aborted _ =>
            cases hMap
            exact ⟨Or.inr ⟨Or.inr rfl, True.intro⟩, True.intro⟩
        · intro _ ⟨out, hDemo, hMap⟩
          cases out with
          | returned _ _ => cases hMap
          | aborted _ => cases hMap
          | unwound _ => cases q <;> cases hDemo
        · intro _ ⟨out, _, hMap⟩
          cases out <;> cases hMap
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  · refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h),
        ⟨rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ?_, ?_⟩
      · intro cs hCs
        cases hCs with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hTl =>
          cases hTl with
          | tail _ hNil => cases hNil
          | head _ =>
            refine ⟨rfl, ?_⟩
            intro g hCg
            cases hCg with
            | head _ => exact List.Mem.head _
            | tail _ hCg1 =>
              cases hCg1 with
              | head _ => exact List.Mem.tail _ (List.Mem.head _)
              | tail _ hNil => cases hNil
      · intro g hMod
        cases hMod with
        | head _ =>
          exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | tail _ h1 =>
          cases h1 with
          | head _ =>
            exact List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          | tail _ h2 =>
            cases h2 with
            | head _ =>
              exact List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
            | tail _ h3 =>
              cases h3 with
              | head _ =>
                exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
              | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ =>
        exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl,
            Or.inl ⟨0, True.intro, fun _ => True.intro, rfl⟩⟩⟩
        intro q _ hBeh
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro _ hDivW
          cases hDivW with
          | inl hDivM => exact hDivM
          | inr hRemapAbt =>
            cases hRemapAbt.2 with
            | intro _ hDemo =>
              rw [hBeh.2] at hDemo
              cases hDemo
        · intro r' m ⟨out, _, hMap⟩
          cases out with
          | returned r _ =>
            cases hMap
            exact ⟨Or.inl ⟨r, rfl, True.intro⟩, True.intro⟩
          | unwound _ => cases hMap
          | aborted _ =>
            cases hMap
            exact ⟨Or.inr ⟨Or.inr rfl, True.intro⟩, True.intro⟩
        · intro _ ⟨out, hDemo, hMap⟩
          cases out with
          | returned _ _ => cases hMap
          | aborted _ => cases hMap
          | unwound _ => cases q <;> cases hDemo
        · intro _ ⟨out, _, hMap⟩
          cases out <;> cases hMap
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  · intro hCommon
    have hTermCs :=
      (hCommon.2.2.2.2.2.2.1 .termination
        (List.Mem.tail _ (List.Mem.head _))).2
    have hAdUnb := (hConUnb.2.2 hostOptionRefOracle _ rfl hTermCs).1
    exact (not_mem_cons (fun h => by cases h)
      (not_mem_cons
        (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
        (not_mem_cons
          (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
          (not_mem_cons (fun h => by cases h) (fun h => by cases h)))))
      hAdUnb
  · intro hCommon
    have hTermCs :=
      (hCommon.2.2.2.2.2.2.1 .termination
        (List.Mem.tail _ (List.Mem.head _))).2
    have hRefScope := (hConUnb.2.2 hostOptionRefOracle _ rfl hTermCs).2
    exact (not_mem_cons (fun h => by cases h)
      (not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h)
          (not_mem_cons (fun h => by cases h) (fun h => by cases h)))))
      hRefScope
  · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h),
      ⟨rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ?_, ?_⟩
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | tail _ hNil => cases hNil
        | head _ =>
          refine ⟨rfl, ?_⟩
          intro g hCg
          cases hCg with
          | head _ => exact List.Mem.head _
          | tail _ hCg1 =>
            cases hCg1 with
            | head _ => exact List.Mem.tail _ (List.Mem.head _)
            | tail _ hNil => cases hNil
    · intro g hMod
      cases hMod with
      | head _ =>
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | tail _ h1 =>
        cases h1 with
        | head _ =>
          exact List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        | tail _ h2 =>
          cases h2 with
          | head _ =>
            exact List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          | tail _ hNil => cases hNil

/-- Paired positive and negative abort-remapping `BoundaryTransform.liftEffects`
canary:
1. *Positive (abort-free guest OR abort-preserving transform):*
   `trapToOptionTransform` preserves `terminates = true` when the guest already
   guarantees `noAbort = true` (`abortFreeEff`), and `unwindToResultTransform`
   (`onAbort = .passAbort`) preserves `terminates = true` while keeping
   `noAbort = false` on `mayAbortEff`.
2. *Negative (abort-remapping transform on `noAbort = false` guest):*
   `trapToOptionTransform` raises `noAbort` to `true` while clearing
   `terminates` to `false` on `mayAbortEff` (and a 2-hop `abortToUnwind` →
   `unwindToResultTransform` chain likewise clears `terminates` to `false`), so
   no `BoundaryTransform` can manufacture a literal-termination mask
   (`terminates = true ∧ noAbort = true`) from `eff.noAbort = false`. -/
theorem canary_liftEffects_abort_remapping :
    let abortFreeEff : EffectMask :=
      { terminates := true, noUnwind := false, noAbort := true }
    let mayAbortEff : EffectMask :=
      { terminates := true, noUnwind := false, noAbort := false }
    let trTrap := trapToOptionTransform Nat "wasm_trap"
    let trUnw := unwindToResultTransform Nat "unw_res"
    let trAbtToUnw : BoundaryTransform Nat Nat :=
      { adapterId := "abt_unw"
        onReturn  := fun r => r
        onUnwind  := .passUnwind
        onAbort   := .passUnwind }
    EffectMask.le { terminates := true, noUnwind := false, noAbort := true }
      (trTrap.liftEffects abortFreeEff) ∧
    EffectMask.le { terminates := true, noUnwind := true, noAbort := false }
      (trUnw.liftEffects mayAbortEff) ∧
    (¬ (withUnbridgedBoundary trTrap bridgedGuestModel).diverges () 0 ∧
     ∀ m, ¬ (withUnbridgedBoundary trTrap bridgedGuestModel).produces () 0
       (.aborted m)) ∧
    (trTrap.liftEffects mayAbortEff).noAbort = true ∧
    (trTrap.liftEffects mayAbortEff).terminates = false ∧
    ¬ EffectMask.le { terminates := true, noUnwind := false, noAbort := true }
        (trTrap.liftEffects mayAbortEff) ∧
    ¬ EffectMask.le mayAbortEff (trTrap.liftEffects mayAbortEff) ∧
    (trUnw.liftEffects (trAbtToUnw.liftEffects mayAbortEff)).terminates =
      false ∧
    (∀ (tr : BoundaryTransform Nat (Option Nat)),
      ¬ ((tr.liftEffects mayAbortEff).terminates = true ∧
         (tr.liftEffects mayAbortEff).noAbort = true)) := by
  intro abortFreeEff mayAbortEff trTrap trUnw trAbtToUnw
  have hSound0 :=
    withAttributedBoundary_liftEffects_sound noPinnedBoundaryRef
      bridgedGuestModel trTrap .unbridged True.intro 0
      bridgedGuestModel_admittedTotal True.intro True.intro abortFreeEff
      (fun _ h => h)
      (fun h => by cases h)
      (fun _ _ h => by cases h)
  exact ⟨⟨(fun h => h), (fun h => by cases h), (fun h => h)⟩,
    ⟨(fun h => h), (fun _ => rfl), (fun h => by cases h)⟩,
    ⟨hSound0.1 rfl, hSound0.2.2.1 rfl⟩,
    rfl,
    rfl,
    (fun hLe => Bool.noConfusion (hLe.1 rfl)),
    (fun hLe => Bool.noConfusion (hLe.1 rfl)),
    rfl,
    (fun tr ⟨hT, hA⟩ =>
      Bool.noConfusion
        (liftEffects_literal_termination_requires_guest tr _ hT hA).2)⟩

/-! ## 3. Multi-Hop Conservation & Provenance Canaries (`zerocopy` Anchor) -/

/-- Exact 64-bit mathematical specification (`usize::MAX = 2^64 - 1`) of
`zerocopy`'s `layout::add_scaled_metadata(base, metadata, multiple)`
(`zerocopy/src/layout.rs:1874`). -/
@[expose] def usizeMax64 : Nat := 18446744073709551615

@[expose] def addScaledMetadataSpec (q : Nat × Nat × Nat) : Nat :=
  q.1 + q.2.1 * q.2.2

@[expose] def AddScaledPre (q : Nat × Nat × Nat) : Prop :=
  addScaledMetadataSpec q ≤ usizeMax64

/-- Deterministic 2-body model (`defId = 0` local entry, `defId = 1` external
callee stub) over `(Nat × Nat × Nat)` queries. -/
@[expose] def mkCallerWithStubModel (pid localId stubId : String) :
    ExecutionModel Unit Bool Unit (Nat × Nat × Nat) Nat Unit where
  profileId        := pid
  oracleGrade      := .unbridged pid
  programAdmitted  := fun _ => true
  bodyAdmitted     := fun _ _ => true
  isPartialScope   := fun _ => false
  bodyAt           := fun _ idx =>
    match idx with
    | 0 => some false
    | 1 => some true
    | _ + 2 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun isStub => if isStub then stubId else localId
  bodyIsUnsafe     := fun _ => true
  bodyIsExternal   := fun isStub => isStub
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := []
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun p _ => p
  wellFormed       := fun _ q => AddScaledPre q
  produces         := fun _ q out =>
    out = .returned (addScaledMetadataSpec q) ()
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

theorem mkCallerWithStubModel_total (pid localId stubId : String) :
    ModelTotal (mkCallerWithStubModel pid localId stubId) :=
  fun _ _ _ q _ _ _ _ _ _ =>
    Or.inl ⟨.returned (addScaledMetadataSpec q) (), rfl⟩

/-- Deterministic 1-body leaf model (`defId = 0` local entry, zero stubs). -/
@[expose] def mkLeafModel (pid localId : String) :
    ExecutionModel Unit Unit Unit (Nat × Nat × Nat) Nat Unit where
  profileId        := pid
  oracleGrade      := .unbridged pid
  programAdmitted  := fun _ => true
  bodyAdmitted     := fun _ _ => true
  isPartialScope   := fun _ => false
  bodyAt           := fun _ idx =>
    match idx with
    | 0 => some ()
    | _ + 1 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun _ => localId
  bodyIsUnsafe     := fun _ => true
  bodyIsExternal   := fun _ => false
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := []
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun p _ => p
  wellFormed       := fun _ q => AddScaledPre q
  produces         := fun _ q out =>
    out = .returned (addScaledMetadataSpec q) ()
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

theorem mkLeafModel_total (pid localId : String) :
    ModelTotal (mkLeafModel pid localId) :=
  fun _ _ _ q _ _ _ _ _ _ =>
    Or.inl ⟨.returned (addScaledMetadataSpec q) (), rfl⟩

@[expose] def addScaledFnContract :
    FnContract (Nat × Nat × Nat) Nat Unit where
  safetyPre   := AddScaledPre
  behaviorPre := fun _ => True
  postReturn  := fun q r _ => r = addScaledMetadataSpec q ∧ r ≤ usizeMax64
  postUnwind  := fun _ _ => False
  postAbort   := fun _ _ => False
  effects     := { terminates := true, noUnwind := true, noAbort := true }

@[expose] def mkIdSimConv (cid : String) :
    SimConv Unit (Nat × Nat × Nat) Nat Unit
            Unit (Nat × Nat × Nat) Nat Unit Unit where
  convId    := cid
  grade     := .unbridged cid
  abiCompat := fun _ _ => true
  relQuery  := fun _ qa qb => qb = qa
  relReturn := fun _ rb mb ra ma => ra = rb ∧ ma = mb
  relUnwind := fun _ mb ma => ma = mb
  relAbort  := fun _ mb ma => ma = mb

private theorem proveCallerWithStubEnvelope (pid locId stubId : String)
    (hPid : (pid == "") = false)
    (hLoc : (locId == "") = false)
    (hStub : (stubId == "") = false)
    (hNe : (locId == stubId) = false) :
    EnvelopeTheorem
      (mkEnvelope (mkCallerWithStubModel pid locId stubId) ()
        [{ identity := locId, sig := (), contract := addScaledFnContract }]
        [{ identity := stubId, sig := (), contract := addScaledFnContract }]
        [] [.forallSafety, .termination]
        [.unbridgedSemantics pid, .assumedExternalCallee stubId]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨str_nonEmpty_of_beq_false hPid, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
      (fun _ h => by cases h)⟩
    intro cs hCs
    cases hCs with
    | head _ => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hTl =>
      cases hTl with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | head _ =>
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ hNil => cases hNil
  · refine ⟨str_nonEmpty_of_beq_false hLoc, ?_,
      str_nonEmpty_of_beq_false hStub, (fun _ h => by cases h), True.intro⟩
    intro _ hT
    cases hT with
    | head _ => exact str_ne_of_beq_false hNe
    | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head _ =>
      refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        (fun _ _ hS => hS rfl), ?_,
        Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
      intro q _ hBeh
      have hPre : AddScaledPre q := hBeh.1 rfl
      exact ⟨(fun _ h => h),
        (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hPre⟩),
        (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head _ =>
      refine ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        List.Mem.tail _ (List.Mem.head _), ?_⟩
      intro q _ hBeh
      exact Or.inr (Or.inl
        ⟨addScaledMetadataSpec q, (), True.intro, rfl, hBeh.1 rfl⟩)
  · intro _ hMem; cases hMem
  · intro idx _ hAt
    cases idx with
    | zero =>
      injection hAt with hB
      rw [← hB]
      exact List.Mem.head _
    | succ m =>
      cases m with
      | zero =>
        injection hAt with hB
        rw [← hB]
        exact List.Mem.tail _ (List.Mem.head _)
      | succ _ => cases hAt

private theorem proveLeafEnvelope (pid locId : String)
    (hPid : (pid == "") = false)
    (hLoc : (locId == "") = false) :
    EnvelopeTheorem
      (mkEnvelope (mkLeafModel pid locId) ()
        [{ identity := locId, sig := (), contract := addScaledFnContract }]
        [] [] [.forallSafety, .termination]
        [.unbridgedSemantics pid]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨str_nonEmpty_of_beq_false hPid, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
      (fun _ h => by cases h)⟩
    intro cs hCs
    cases hCs with
    | head _ => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hTl =>
      cases hTl with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | head _ =>
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ hNil => cases hNil
  · exact ⟨str_nonEmpty_of_beq_false hLoc, (fun _ h => by cases h), True.intro⟩
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head _ =>
      refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        (fun _ _ hS => hS rfl), ?_,
        Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
      intro q _ hBeh
      have hPre : AddScaledPre q := hBeh.1 rfl
      exact ⟨(fun _ h => h),
        (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hPre⟩),
        (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
  · intro _ hMem; cases hMem
  · intro _ hMem; cases hMem
  · intro idx _ hAt
    cases idx with
    | zero => exact List.Mem.head _
    | succ _ => cases hAt

private theorem proveIdStubDischarged (cid sym : String) :
    StubDischargedByVerifiedCallee
      (mkIdSimConv cid) true true
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      { identity := sym, sig := (), contract := addScaledFnContract }
      { identity := sym, sig := (), contract := addScaledFnContract } := by
  refine ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
  intro qa _ hSafe
  refine ⟨⟨(), qa, rfl⟩, ?_⟩
  intro _ qb hEq
  rw [hEq]
  refine ⟨True.intro, ⟨hSafe, True.intro⟩, ?_,
    (fun h => by cases h), (fun h => by cases h)⟩
  intro rb mb _ hPost
  refine ⟨⟨rb, mb, rfl, rfl⟩, fun ra _ hR => ⟨True.intro, ?_⟩⟩
  intro _
  rw [hR.1]
  exact hPost

/-- Sound 2-hop (`3`-node) conservation & provenance canary on
`layout::add_scaled_metadata` (`rust_layout -> c_shim -> asm_leaf`):
1. *Default unpinned Ring-0 state (`noRing0PinnedSim`):* Because `mkIdSimConv`
   is a local `theory/` definition rather than a `Trusted.*` constant,
   `SimProvenance.ring0Pinned` is **uninhabited**
   (`∀ prov, ¬ ∃ h, prov = .ring0Pinned h`), and linking both hops under
   `.callerAdapter` erases both `.assumedExternalCallee` entries while recording
   `.simAdapter` plugins so `classifyAssurance = .verifiedWithExtensions`
   (`≠ .coreVerified`).
2. *Explicit root-pinned registry (`isPinnedAB := (· = sim01)` and
   `isPinnedBC := (· = sim12)`):* Modeling a future `Trusted.*` root theorem
   that explicitly pins `sim01` and `sim12` in its signature,
   `.ring0Pinned rfl` discharges both hops with zero plugin residue
   (`classifyAssurance = .coreVerified`), while still rejecting any unpinned
   `SimConv` (`convId ≠ "c_abi"`).
3. *Anti-vacuity:* Replacing `c_shim` with an unadmitted or stuck callee is
   **rejected** by `AttributedSimLinkTheorem` across all provenances. -/
theorem canary_multi_hop_conservation_and_provenance :
    let m0 := mkCallerWithStubModel "mir_v2" "layout::add_scaled_metadata"
      "c_checked_mul_add"
    let m1 := mkCallerWithStubModel "cpp_c11" "c_checked_mul_add"
      "asm_mul_add_u64"
    let m2 := mkLeafModel "elf_x86" "asm_mul_add_u64"
    let e0 : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "layout::add_scaled_metadata", sig := (),
        contract := addScaledFnContract }
    let s01 : AssumedStub Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := addScaledFnContract }
    let e1 : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := addScaledFnContract }
    let s12 : AssumedStub Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "asm_mul_add_u64", sig := (),
        contract := addScaledFnContract }
    let e2 : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "asm_mul_add_u64", sig := (),
        contract := addScaledFnContract }
    let L0 : AssuranceLedger :=
      { effectiveGaps :=
          [.unbridgedSemantics "mir_v2",
           .assumedExternalCallee "c_checked_mul_add"]
        effectivePlugins := [] }
    let L1 : AssuranceLedger :=
      { effectiveGaps :=
          [.unbridgedSemantics "cpp_c11",
           .assumedExternalCallee "asm_mul_add_u64"]
        effectivePlugins := [] }
    let L2 : AssuranceLedger :=
      { effectiveGaps := [.unbridgedSemantics "elf_x86"]
        effectivePlugins := [] }
    let sim12 := mkIdSimConv "sysv_asm_abi"
    let sim01 := mkIdSimConv "c_abi"
    let hAd01 :
        SimProvenanceValid (isPinnedSim := noRing0PinnedSim) (sim := sim01)
          (.callerAdapter "c_abi" "sha256:c_abi_01") :=
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
    let hAd12 :
        SimProvenanceValid (isPinnedSim := noRing0PinnedSim) (sim := sim12)
          (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") :=
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
    let L01Unpinned :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (.callerAdapter "c_abi" "sha256:c_abi_01") hAd01 L0 L1
    let L12Unpinned :=
      withAttributedSimAdapter "asm_mul_add_u64" sim12
        (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") hAd12 L1 L2
    let L012Unpinned :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (.callerAdapter "c_abi" "sha256:c_abi_01") hAd01 L0 L12Unpinned
    let L01RootPin :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (isPinnedSim := fun s => s = sim01) (.ring0Pinned rfl) rfl L0 L1
    let L12RootPin :=
      withAttributedSimAdapter "asm_mul_add_u64" sim12
        (isPinnedSim := fun s => s = sim12) (.ring0Pinned rfl) rfl L1 L2
    let L012RootPin :=
      withAttributedSimAdapter "c_checked_mul_add" sim01
        (isPinnedSim := fun s => s = sim01) (.ring0Pinned rfl) rfl L0
        L12RootPin
    let mBad :=
      mkStuckCalleeModel "stuck_c" "c_checked_mul_add" true true false
    (∀ (prov : SimProvenance noRing0PinnedSim sim01),
      ¬ ∃ h, prov = .ring0Pinned h) ∧
    AttributedTwoHopLinkTheorem noRing0PinnedSim noRing0PinnedSim
      m0 () [e0] [s01] [] [.forallSafety, .termination] L0
      m1 () [e1] [s12] [] [.forallSafety, .termination] L1
      m2 () [e2] [] [] [.forallSafety, .termination] L2
      sim01 (.callerAdapter "c_abi" "sha256:c_abi_01") s01 e1
      sim12 (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") s12 e2
      L01Unpinned L12Unpinned L012Unpinned ∧
    classifyAssurance L012Unpinned = .verifiedWithExtensions ∧
    classifyAssurance L012Unpinned ≠ .coreVerified ∧
    AttributedTwoHopLinkTheorem (fun s => s = sim01) (fun s => s = sim12)
      m0 () [e0] [s01] [] [.forallSafety, .termination] L0
      m1 () [e1] [s12] [] [.forallSafety, .termination] L1
      m2 () [e2] [] [] [.forallSafety, .termination] L2
      sim01 (.ring0Pinned rfl) s01 e1
      sim12 (.ring0Pinned rfl) s12 e2
      L01RootPin L12RootPin L012RootPin ∧
    (∀ (prov : SimProvenance (fun s => s = sim01) sim12),
      ¬ ∃ h, prov = .ring0Pinned h) ∧
    (∀ (LBad LOut : AssuranceLedger)
       (simBad : SimConv Unit (Nat × Nat × Nat) Nat Unit Unit Nat Nat Unit
         Unit)
       (provBad : SimProvenance noRing0PinnedSim simBad),
      ¬ AttributedSimLinkTheorem noRing0PinnedSim
          m0 () [e0] [s01] [] [.forallSafety, .termination] L0
          mBad () [stuckImpossibleEntry] [] [] [.forallSafety, .termination]
            LBad
          simBad provBad s01 stuckImpossibleEntry LOut) ∧
    classifyAssurance L012RootPin = .coreVerified ∧
    ¬ (.assumedExternalCallee "c_checked_mul_add" ∈
        L012RootPin.effectiveGaps) ∧
    ¬ (.assumedExternalCallee "asm_mul_add_u64" ∈
        L012RootPin.effectiveGaps) ∧
    .unbridgedSemantics "mir_v2" ∈ L012RootPin.effectiveGaps ∧
    .unbridgedSemantics "cpp_c11" ∈ L012RootPin.effectiveGaps ∧
    .unbridgedSemantics "elf_x86" ∈ L012RootPin.effectiveGaps := by
  intro m0 m1 m2 e0 s01 e1 s12 e2 L0 L1 L2 sim12 sim01 hAd01 hAd12
    L01Unpinned L12Unpinned L012Unpinned L01RootPin L12RootPin L012RootPin mBad
  have hEnv0 := proveCallerWithStubEnvelope "mir_v2"
    "layout::add_scaled_metadata" "c_checked_mul_add" rfl rfl rfl rfl
  have hEnv1 := proveCallerWithStubEnvelope "cpp_c11" "c_checked_mul_add"
    "asm_mul_add_u64" rfl rfl rfl rfl
  have hEnv2 := proveLeafEnvelope "elf_x86" "asm_mul_add_u64" rfl rfl
  have hCross01 :
      CrossLangLinkedTheorem
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0.effectiveGaps
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1.effectiveGaps
        sim01 s01 e1 L01RootPin.effectiveGaps := by
    refine ⟨hEnv0, hEnv1, rfl, ?_, str_nonEmpty_of_beq_false rfl,
      str_ne_of_beq_false rfl, str_ne_of_beq_false rfl,
      ⟨rfl, List.Mem.head _⟩, ?_, ?_,
      (fun h => by cases h), ?_, List.Mem.head _, List.Mem.head _,
      not_mem_cons (str_ne_of_beq_false rfl) (fun h => by cases h),
      not_mem_cons (fun h => by cases h)
        (not_mem_cons
          (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
          (fun h => by cases h)),
      ?_, rfl⟩
    · exact not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
    · intro cs hCs
      cases hCs with
      | head _ => rfl
      | tail _ hTl =>
        cases hTl with
        | head _ => rfl
        | tail _ hNil => cases hNil
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _ h; cases h
    · refine ⟨1, true, 0, false, rfl, rfl, ?_,
        Or.inl (Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩),
        ?_, proveIdStubDischarged "c_abi" "c_checked_mul_add"⟩
      · exact ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.tail _ (List.Mem.head _),
          fun q _ hBeh => Or.inr (Or.inl
            ⟨addScaledMetadataSpec q, (), True.intro, rfl, hBeh.1 rfl⟩)⟩
      · refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro q _ hBeh
        have hPre : AddScaledPre q := hBeh.1 rfl
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hPre⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
  have hCross12 :
      CrossLangLinkedTheorem
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1.effectiveGaps
        m2 () [e2] [] [] [.forallSafety, .termination] L2.effectiveGaps
        sim12 s12 e2 L12RootPin.effectiveGaps := by
    refine ⟨hEnv1, hEnv2, rfl, ?_, str_nonEmpty_of_beq_false rfl,
      str_ne_of_beq_false rfl, str_ne_of_beq_false rfl,
      ⟨rfl, List.Mem.head _⟩, ?_, ?_,
      (fun h => by cases h), ?_, List.Mem.head _, List.Mem.head _,
      (fun h => by cases h),
      not_mem_cons (fun h => by cases h) (fun h => by cases h),
      ?_, rfl⟩
    · exact not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
    · intro cs hCs
      cases hCs with
      | head _ => rfl
      | tail _ hTl =>
        cases hTl with
        | head _ => rfl
        | tail _ hNil => cases hNil
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _ h; cases h
    · refine ⟨1, true, 0, (), rfl, rfl, ?_,
        Or.inl (Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩),
        ?_, proveIdStubDischarged "sysv_asm_abi" "asm_mul_add_u64"⟩
      · exact ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.tail _ (List.Mem.head _),
          fun q _ hBeh => Or.inr (Or.inl
            ⟨addScaledMetadataSpec q, (), True.intro, rfl, hBeh.1 rfl⟩)⟩
      · refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro q _ hBeh
        have hPre : AddScaledPre q := hBeh.1 rfl
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hPre⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
  have hLink01Unp :
      AttributedSimLinkTheorem noRing0PinnedSim
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        sim01 (.callerAdapter "c_abi" "sha256:c_abi_01") s01 e1 L01Unpinned :=
    ⟨mkCallerWithStubModel_total "cpp_c11" "c_checked_mul_add"
      "asm_mul_add_u64", ⟨hAd01, hCross01, rfl⟩⟩
  have hLink12Unp :
      AttributedSimLinkTheorem noRing0PinnedSim
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        m2 () [e2] [] [] [.forallSafety, .termination] L2
        sim12 (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") s12 e2
        L12Unpinned :=
    ⟨mkLeafModel_total "elf_x86" "asm_mul_add_u64", ⟨hAd12, hCross12, rfl⟩⟩
  have hLink01Root :
      AttributedSimLinkTheorem (fun s => s = sim01)
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        sim01 (.ring0Pinned rfl) s01 e1 L01RootPin :=
    ⟨mkCallerWithStubModel_total "cpp_c11" "c_checked_mul_add"
      "asm_mul_add_u64", ⟨rfl, hCross01, rfl⟩⟩
  have hLink12Root :
      AttributedSimLinkTheorem (fun s => s = sim12)
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        m2 () [e2] [] [] [.forallSafety, .termination] L2
        sim12 (.ring0Pinned rfl) s12 e2 L12RootPin :=
    ⟨mkLeafModel_total "elf_x86" "asm_mul_add_u64", ⟨rfl, hCross12, rfl⟩⟩
  have hNoABInBC :
      ¬ (DisclosedGap.assumedExternalCallee "c_checked_mul_add" ∈
          L12RootPin.effectiveGaps) :=
    not_mem_cons (fun h => by cases h)
      (not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h)))
  have hNoBCInA :
      ¬ (DisclosedGap.assumedExternalCallee "asm_mul_add_u64" ∈
          L0.effectiveGaps) :=
    not_mem_cons (fun h => by cases h)
      (not_mem_cons
        (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
        (fun h => by cases h))
  have hTwoUnp :
      AttributedTwoHopLinkTheorem noRing0PinnedSim noRing0PinnedSim
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        m2 () [e2] [] [] [.forallSafety, .termination] L2
        sim01 (.callerAdapter "c_abi" "sha256:c_abi_01") s01 e1
        sim12 (.callerAdapter "sysv_asm_abi" "sha256:asm_abi_01") s12 e2
        L01Unpinned L12Unpinned L012Unpinned :=
    ⟨hLink01Unp, hLink12Unp, (fun _ h => h), str_ne_of_beq_false rfl,
      hNoABInBC, ⟨hAd01, rfl⟩⟩
  have hTwoRoot :
      AttributedTwoHopLinkTheorem (fun s => s = sim01) (fun s => s = sim12)
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        m1 () [e1] [s12] [] [.forallSafety, .termination] L1
        m2 () [e2] [] [] [.forallSafety, .termination] L2
        sim01 (.ring0Pinned rfl) s01 e1
        sim12 (.ring0Pinned rfl) s12 e2
        L01RootPin L12RootPin L012RootPin :=
    ⟨hLink01Root, hLink12Root, (fun _ h => h), str_ne_of_beq_false rfl,
      hNoABInBC, ⟨rfl, rfl⟩⟩
  have hTwoCon := attributedTwoHopLink_conserves_ledger hTwoRoot hNoBCInA
  have hAdBlock :=
    withAttributedSimAdapter_callerAdapter_blocks_coreVerified
      "c_checked_mul_add" sim01 "c_abi" "sha256:c_abi_01" hAd01 L0
      L12Unpinned
  have hRejBad :
      ∀ (LBad LOut : AssuranceLedger)
        (simBad : SimConv Unit (Nat × Nat × Nat) Nat Unit Unit Nat Nat Unit
          Unit)
        (provBad : SimProvenance noRing0PinnedSim simBad),
        ¬ AttributedSimLinkTheorem noRing0PinnedSim
            m0 () [e0] [s01] [] [.forallSafety, .termination] L0
            mBad () [stuckImpossibleEntry] [] [] [.forallSafety, .termination]
              LBad
            simBad provBad s01 stuckImpossibleEntry LOut := by
    intro LBad LOut simBad provBad
    exact attributedSimLink_blocks_impossible_callee noRing0PinnedSim
      m0 () [e0] [s01] [] [.forallSafety, .termination] L0
      mBad () [stuckImpossibleEntry] [] [] [.forallSafety, .termination] LBad
      simBad provBad s01 stuckImpossibleEntry LOut rfl
      (fun _ _ _ _ => ⟨(0, 0, 0), True.intro, fun _ => Nat.zero_le usizeMax64⟩)
  refine ⟨(fun _ ⟨h, _⟩ => h), hTwoUnp, rfl, hAdBlock.2, hTwoRoot, ?_,
    hRejBad, rfl, hTwoCon.2.2.1, hTwoCon.2.2.2.1, ?_, ?_, ?_⟩
  · intro _ ⟨hEq, _⟩
    have hCid := congrArg SimConv.convId hEq
    exact str_ne_of_beq_false rfl hCid
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

/-- Constant-`0` leaf model used to demonstrate how an unpinned degenerate
`SimConv` can erase `.assumedExternalCallee` against a trivial `return 0` body
yet is universally caught in `effectivePlugins` and blocked from
`.coreVerified`. -/
@[expose] def mkConstZeroLeafModel (pid localId : String) :
    ExecutionModel Unit Unit Unit (Nat × Nat × Nat) Nat Unit :=
  { mkLeafModel pid localId with
    produces := fun _ _ out => out = .returned 0 () }

theorem mkConstZeroLeafModel_total (pid localId : String) :
    ModelTotal (mkConstZeroLeafModel pid localId) :=
  fun _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨.returned 0 (), rfl⟩

@[expose] def constZeroContract : FnContract (Nat × Nat × Nat) Nat Unit where
  safetyPre   := AddScaledPre
  behaviorPre := fun _ => True
  postReturn  := fun _ r _ => r = 0
  postUnwind  := fun _ _ => False
  postAbort   := fun _ _ => False
  effects     := { terminates := true, noUnwind := true, noAbort := true }

/-- Degenerate caller-chosen `SimConv` that stashes the caller query `qa` in
`Frame := Nat × Nat × Nat` and fabricates `ra = addScaledMetadataSpec frame`
inside `relReturn` while ignoring the callee's constant `0` return value. -/
@[expose] def degenConstReturnSim :
    SimConv Unit (Nat × Nat × Nat) Nat Unit
            Unit (Nat × Nat × Nat) Nat Unit (Nat × Nat × Nat) where
  convId    := "degen_const_sim"
  grade     := .unbridged "degen_const_sim"
  abiCompat := fun _ _ => true
  relQuery  := fun frame qa qb => frame = qa ∧ qb = qa
  relReturn := fun frame _rb mb ra ma =>
    ra = addScaledMetadataSpec frame ∧ ma = mb
  relUnwind := fun _ mb ma => ma = mb
  relAbort  := fun _ mb ma => ma = mb

/-- Honest frame-carried identity `SimConv` (`convId := "c_abi_framed"`) used
to verify that even when a root pins a specific `SimConv` of the same type,
`degenConstReturnSim` still cannot claim `.ring0Pinned` or reach
`.coreVerified`. -/
@[expose] def honestFramedSim :
    SimConv Unit (Nat × Nat × Nat) Nat Unit
            Unit (Nat × Nat × Nat) Nat Unit (Nat × Nat × Nat) where
  convId    := "c_abi_framed"
  grade     := .unbridged "c_abi_framed"
  abiCompat := fun _ _ => true
  relQuery  := fun frame qa qb => frame = qa ∧ qb = qa
  relReturn := fun _ rb mb ra ma => ra = rb ∧ ma = mb
  relUnwind := fun _ mb ma => ma = mb
  relAbort  := fun _ mb ma => ma = mb

@[expose] def addScaledSafetyContract :
    FnContract (Nat × Nat × Nat) Nat Unit where
  safetyPre   := AddScaledPre
  behaviorPre := fun _ => True
  postReturn  := fun q r _ => r = addScaledMetadataSpec q ∧ r ≤ usizeMax64
  postUnwind  := fun _ _ => False
  postAbort   := fun _ _ => False
  effects     := { terminates := false, noUnwind := true, noAbort := true }

/-- Degenerate constant-return `SimConv` universal provenance canary &
two-sided 2-hop `ClaimShape.subsetHyper` laundering rejection canary:
1. *Universal blocking of `degenConstReturnSim`:* Linking
   `layout::add_scaled_metadata` against `mkConstZeroLeafModel` (`return 0`) via
   `degenConstReturnSim`:
   - Satisfies `AttributedSimLinkTheorem noRing0PinnedSim` under
     `.callerAdapter "degen_const_sim" "sha256:degen_01"`, erasing
     `.assumedExternalCallee` into a `.simAdapter` `ExtAssumption`;
   - **Universally across ALL unpinned `prov` for `degenConstReturnSim` and ALL
     `outL`** (without assuming `prov` is `.callerAdapter`), NEVER reaches
     `.coreVerified`; and
   - **Even when a root theorem pins `(fun s => s = honestFramedSim)`**,
     `degenConstReturnSim` STILL cannot inhabit `.ring0Pinned` and NEVER reaches
     `.coreVerified` for ANY `prov`!
2. *Two-sided 2-hop `.subsetHyper` guard:* Hop 1 (`MA` `.biFaultEquiv` claiming
   `[.forallSafety, .subsetHyper]` → `MB` `.forwardSim` claiming
   `[.forallSafety]`) and Hop 2 (`MB` `[.forallSafety]` → `MC` `.unbridged`)
   each satisfy `AttributedSimLinkTheorem` individually when
   `shapesB = [.forallSafety]`, YET `AttributedTwoHopLinkTheorem` rejects
   **every** choice of `shapesB`, `shapesC`, `isPinnedAB`, and `isPinnedBC`
   because propagating `.subsetHyper` into `shapesB` forces Hop 2 to check
   `simUnb12.grade.licenses .subsetHyper = false`. -/
theorem canary_degen_constReturn_simAdapter_and_twoHop_subsetHyper :
    let m0 := mkCallerWithStubModel "mir_v2" "layout::add_scaled_metadata"
      "c_checked_mul_add"
    let mZero := mkConstZeroLeafModel "trivial_c" "c_checked_mul_add"
    let e0 : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "layout::add_scaled_metadata", sig := (),
        contract := addScaledFnContract }
    let s01 : AssumedStub Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := addScaledFnContract }
    let eZero : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := constZeroContract }
    let L0 : AssuranceLedger :=
      { effectiveGaps :=
          [.unbridgedSemantics "mir_v2",
           .assumedExternalCallee "c_checked_mul_add"]
        effectivePlugins := [] }
    let LZero : AssuranceLedger :=
      { effectiveGaps := [.unbridgedSemantics "trivial_c"]
        effectivePlugins := [] }
    let hDegenProv :
        SimProvenanceValid (isPinnedSim := noRing0PinnedSim)
          (sim := degenConstReturnSim)
          (.callerAdapter "degen_const_sim" "sha256:degen_01") :=
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
    let LDegen :=
      withAttributedSimAdapter "c_checked_mul_add" degenConstReturnSim
        (.callerAdapter "degen_const_sim" "sha256:degen_01") hDegenProv L0
        LZero
    let mBi0 : ExecutionModel Unit Bool Unit (Nat × Nat × Nat) Nat Unit :=
      { mkCallerWithStubModel "mir_bi" "layout::add_scaled_metadata"
          "c_checked_mul_add" with
        oracleGrade := .biFaultEquiv "lean_miri_v1" }
    let mFwd1 : ExecutionModel Unit Bool Unit (Nat × Nat × Nat) Nat Unit :=
      { mkCallerWithStubModel "cpp_fwd" "c_checked_mul_add"
          "asm_mul_add_u64" with
        oracleGrade := .forwardSim "c_oracle" }
    let mUnb2 := mkLeafModel "elf_x86" "asm_mul_add_u64"
    let e0S : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "layout::add_scaled_metadata", sig := (),
        contract := addScaledSafetyContract }
    let s01S : AssumedStub Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := addScaledSafetyContract }
    let e1S : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "c_checked_mul_add", sig := (),
        contract := addScaledSafetyContract }
    let s12S : AssumedStub Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "asm_mul_add_u64", sig := (),
        contract := addScaledSafetyContract }
    let e2S : VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit :=
      { identity := "asm_mul_add_u64", sig := (),
        contract := addScaledSafetyContract }
    let LA : AssuranceLedger :=
      { effectiveGaps := [.assumedExternalCallee "c_checked_mul_add"]
        effectivePlugins := [] }
    let LB : AssuranceLedger :=
      { effectiveGaps := [.assumedExternalCallee "asm_mul_add_u64"]
        effectivePlugins := [] }
    let LC : AssuranceLedger :=
      { effectiveGaps := [.unbridgedSemantics "elf_x86"]
        effectivePlugins := [] }
    let simFwd01 :
        SimConv Unit (Nat × Nat × Nat) Nat Unit
                Unit (Nat × Nat × Nat) Nat Unit Unit :=
      { mkIdSimConv "c_abi_fwd" with grade := .forwardSim "c_oracle" }
    let simUnb12 := mkIdSimConv "sysv_asm_abi"
    let hFwdAd :
        SimProvenanceValid (isPinnedSim := noRing0PinnedSim) (sim := simFwd01)
          (.callerAdapter "c_abi_fwd" "sha256:c_fwd_01") :=
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
    let hUnbAd :
        SimProvenanceValid (isPinnedSim := noRing0PinnedSim) (sim := simUnb12)
          (.callerAdapter "sysv_asm_abi" "sha256:asm_01") :=
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
    let LAB1 :=
      withAttributedSimAdapter "c_checked_mul_add" simFwd01
        (.callerAdapter "c_abi_fwd" "sha256:c_fwd_01") hFwdAd LA LB
    let LBC1 :=
      withAttributedSimAdapter "asm_mul_add_u64" simUnb12
        (.callerAdapter "sysv_asm_abi" "sha256:asm_01") hUnbAd LB LC
    AttributedSimLinkTheorem noRing0PinnedSim
      m0 () [e0] [s01] [] [.forallSafety, .termination] L0
      mZero () [eZero] [] [] [.forallSafety, .termination] LZero
      degenConstReturnSim
      (.callerAdapter "degen_const_sim" "sha256:degen_01")
      s01 eZero LDegen ∧
    ¬ (.assumedExternalCallee "c_checked_mul_add" ∈ LDegen.effectiveGaps) ∧
    (∀ (prov : SimProvenance noRing0PinnedSim degenConstReturnSim)
       (outL : AssuranceLedger),
      AttributedSimLinkTheorem noRing0PinnedSim
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        mZero () [eZero] [] [] [.forallSafety, .termination] LZero
        degenConstReturnSim prov s01 eZero outL →
      (∃ sha,
        sha ≠ "" ∧
        { kind := .simAdapter,
          adapterId := "degen_const_sim",
          coneSha256 := sha } ∈ outL.effectivePlugins) ∧
      classifyAssurance outL ≠ .coreVerified) ∧
    (∀ (prov : SimProvenance (fun s => s = honestFramedSim)
          degenConstReturnSim)
       (outL : AssuranceLedger),
      AttributedSimLinkTheorem (fun s => s = honestFramedSim)
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        mZero () [eZero] [] [] [.forallSafety, .termination] LZero
        degenConstReturnSim prov s01 eZero outL →
      classifyAssurance outL ≠ .coreVerified) ∧
    AttributedSimLinkTheorem noRing0PinnedSim
      mBi0 () [e0S] [s01S] [] [.forallSafety, .subsetHyper] LA
      mFwd1 () [e1S] [s12S] [] [.forallSafety] LB
      simFwd01 (.callerAdapter "c_abi_fwd" "sha256:c_fwd_01") s01S e1S LAB1 ∧
    AttributedSimLinkTheorem noRing0PinnedSim
      mFwd1 () [e1S] [s12S] [] [.forallSafety] LB
      mUnb2 () [e2S] [] [] [.forallSafety] LC
      simUnb12 (.callerAdapter "sysv_asm_abi" "sha256:asm_01") s12S e2S LBC1 ∧
    (∀ (isPinAB isPinBC :
          SimConv Unit (Nat × Nat × Nat) Nat Unit
                  Unit (Nat × Nat × Nat) Nat Unit Unit → Prop)
       (shapesB shapesC : List ClaimShape)
       (ledgerB ledgerC : AssuranceLedger)
       (provAB : SimProvenance isPinAB simFwd01)
       (provBC : SimProvenance isPinBC simUnb12)
       (ledgerABRaw ledgerBC outLedger : AssuranceLedger),
      ¬ AttributedTwoHopLinkTheorem isPinAB isPinBC
          mBi0 () [e0S] [s01S] [] [.forallSafety, .subsetHyper] LA
          mFwd1 () [e1S] [s12S] [] shapesB ledgerB
          mUnb2 () [e2S] [] [] shapesC ledgerC
          simFwd01 provAB s01S e1S
          simUnb12 provBC s12S e2S
          ledgerABRaw ledgerBC outLedger) := by
  intro m0 mZero e0 s01 eZero L0 LZero hDegenProv LDegen mBi0 mFwd1 mUnb2 e0S
    s01S e1S s12S e2S LA LB LC simFwd01 simUnb12 hFwdAd hUnbAd LAB1 LBC1
  have hEnv0 := proveCallerWithStubEnvelope "mir_v2"
    "layout::add_scaled_metadata" "c_checked_mul_add" rfl rfl rfl rfl
  have hEnvZero :
      EnvelopeTheorem
        (mkEnvelope mZero () [eZero] [] [] [.forallSafety, .termination]
          LZero.effectiveGaps) := by
    refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ =>
        exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro _ _ _
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hDegenLink :
      AttributedSimLinkTheorem noRing0PinnedSim
        m0 () [e0] [s01] [] [.forallSafety, .termination] L0
        mZero () [eZero] [] [] [.forallSafety, .termination] LZero
        degenConstReturnSim
        (.callerAdapter "degen_const_sim" "sha256:degen_01")
        s01 eZero LDegen := by
    refine ⟨mkConstZeroLeafModel_total "trivial_c" "c_checked_mul_add",
      ⟨hDegenProv, ?_, rfl⟩⟩
    refine ⟨hEnv0, hEnvZero, rfl, ?_, str_nonEmpty_of_beq_false rfl,
      str_ne_of_beq_false rfl, str_ne_of_beq_false rfl,
      ⟨rfl, List.Mem.head _⟩, ?_, ?_,
      (fun h => by cases h), ?_, List.Mem.head _, List.Mem.head _,
      (fun h => by cases h),
      not_mem_cons (fun h => by cases h) (fun h => by cases h),
      ?_, rfl⟩
    · exact not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
    · intro cs hCs
      cases hCs with
      | head _ => rfl
      | tail _ hTl =>
        cases hTl with
        | head _ => rfl
        | tail _ hNil => cases hNil
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _ h; cases h
    · refine ⟨1, true, 0, (), rfl, rfl, ?_,
        Or.inl (Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩),
        ?_, ?_⟩
      · exact ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.tail _ (List.Mem.head _),
          fun q _ hBeh => Or.inr (Or.inl
            ⟨addScaledMetadataSpec q, (), True.intro, rfl, hBeh.1 rfl⟩)⟩
      · refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro _ _ _
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
      · refine ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
        intro qa _ hSafe
        refine ⟨⟨qa, qa, rfl, rfl⟩, ?_⟩
        intro frame qb ⟨hFr, hQb⟩
        rw [hFr, hQb]
        refine ⟨True.intro, ⟨hSafe, True.intro⟩, ?_,
          (fun h => by cases h), (fun h => by cases h)⟩
        intro _ mb _ _
        refine ⟨⟨addScaledMetadataSpec qa, mb, rfl, rfl⟩,
          fun ra _ hR => ⟨True.intro, fun _ => ?_⟩⟩
        rw [hR.1]
        exact ⟨rfl, hSafe rfl⟩
  have hDegenCon := attributedSimLink_conserves_ledger hDegenLink
  have hDegenHonestPinBlock :
      ∀ (prov : SimProvenance (fun s => s = honestFramedSim)
            degenConstReturnSim)
        (outL : AssuranceLedger),
        AttributedSimLinkTheorem (fun s => s = honestFramedSim)
          m0 () [e0] [s01] [] [.forallSafety, .termination] L0
          mZero () [eZero] [] [] [.forallSafety, .termination] LZero
          degenConstReturnSim prov s01 eZero outL →
        classifyAssurance outL ≠ .coreVerified := by
    intro prov outL hL
    have ⟨hProv, _, hOutEq⟩ := hL.2
    cases prov with
    | ring0Pinned hEq =>
      have hCid := congrArg SimConv.convId hEq
      exact False.elim (str_ne_of_beq_false rfl hCid)
    | callerAdapter adapterId coneSha256 =>
      rw [hOutEq]
      exact (withAttributedSimAdapter_callerAdapter_blocks_coreVerified
        "c_checked_mul_add" degenConstReturnSim adapterId coneSha256 hProv L0
        LZero).2
  have hEnvBi0 :
      EnvelopeTheorem
        (mkEnvelope mBi0 () [e0S] [s01S] [] [.forallSafety, .subsetHyper]
          LA.effectiveGaps) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · refine ⟨str_nonEmpty_of_beq_false rfl, ?_,
        str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
      intro _ hT
      cases hT with
      | head _ => exact str_ne_of_beq_false rfl
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro q _ hBeh
        exact ⟨(fun h => by cases h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hBeh.1 rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        exact ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.head _, fun _ _ _ => Or.inl rfl⟩
    · intro idx _ hAt
      cases idx with
      | zero => injection hAt with hB; rw [← hB]; exact List.Mem.head _
      | succ k =>
        cases k with
        | zero =>
          injection hAt with hB
          rw [← hB]
          exact List.Mem.tail _ (List.Mem.head _)
        | succ _ => cases hAt
  have hEnvFwd1 :
      EnvelopeTheorem
        (mkEnvelope mFwd1 () [e1S] [s12S] [] [.forallSafety]
          LB.effectiveGaps) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · refine ⟨str_nonEmpty_of_beq_false rfl, ?_,
        str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
      intro _ hT
      cases hT with
      | head _ => exact str_ne_of_beq_false rfl
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro q _ hBeh
        exact ⟨(fun h => by cases h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hBeh.1 rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        exact ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.head _, fun _ _ _ => Or.inl rfl⟩
    · intro idx _ hAt
      cases idx with
      | zero => injection hAt with hB; rw [← hB]; exact List.Mem.head _
      | succ k =>
        cases k with
        | zero =>
          injection hAt with hB
          rw [← hB]
          exact List.Mem.tail _ (List.Mem.head _)
        | succ _ => cases hAt
  have hEnvUnb2 :
      EnvelopeTheorem
        (mkEnvelope mUnb2 () [e2S] [] [] [.forallSafety]
          LC.effectiveGaps) := by
    refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ hS => hS rfl), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
        intro q _ hBeh
        exact ⟨(fun h => by cases h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hBeh.1 rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hDischIdS :
      ∀ (sim : SimConv Unit (Nat × Nat × Nat) Nat Unit
                       Unit (Nat × Nat × Nat) Nat Unit Unit)
        (sym : String),
        sim.abiCompat () () = true →
        (∀ u a b, sim.relQuery u a b ↔ b = a) →
        (∀ u rb mb ra ma, sim.relReturn u rb mb ra ma ↔ ra = rb ∧ ma = mb) →
        StubDischargedByVerifiedCallee sim true true
          (fun _ => True) (fun _ _ => True) (fun _ => True)
          (fun _ => True) (fun _ _ => True) (fun _ => True)
          { identity := sym, sig := (), contract := addScaledSafetyContract }
          { identity := sym, sig := (),
            contract := addScaledSafetyContract } := by
    intro sim sym hAbi hRQ hRR
    refine ⟨rfl, hAbi, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
    intro qa _ hSafe
    refine ⟨⟨(), qa, (hRQ () qa qa).2 rfl⟩, ?_⟩
    intro u qb hRel
    rw [(hRQ u qa qb).1 hRel]
    refine ⟨True.intro, ⟨hSafe, True.intro⟩, ?_,
      (fun h => by cases h), (fun h => by cases h)⟩
    intro rb mb _ hPost
    refine ⟨⟨rb, mb, (hRR u rb mb rb mb).2 ⟨rfl, rfl⟩⟩,
      fun ra ma hRet => ⟨True.intro, fun _ => ?_⟩⟩
    rw [((hRR u rb mb ra ma).1 hRet).1]
    exact hPost
  have hHop1Ok :
      AttributedSimLinkTheorem noRing0PinnedSim
        mBi0 () [e0S] [s01S] [] [.forallSafety, .subsetHyper] LA
        mFwd1 () [e1S] [s12S] [] [.forallSafety] LB
        simFwd01 (.callerAdapter "c_abi_fwd" "sha256:c_fwd_01") s01S e1S
        LAB1 := by
    refine ⟨mkCallerWithStubModel_total "cpp_fwd" "c_checked_mul_add"
      "asm_mul_add_u64", ⟨hFwdAd, ?_, rfl⟩⟩
    refine ⟨hEnvBi0, hEnvFwd1, rfl, ?_, str_nonEmpty_of_beq_false rfl,
      str_ne_of_beq_false rfl, str_ne_of_beq_false rfl,
      str_nonEmpty_of_beq_false rfl, ?_, ?_,
      (fun h => by cases h), ?_, List.Mem.head _, List.Mem.head _,
      not_mem_cons (str_ne_of_beq_false rfl) (fun h => by cases h),
      not_mem_cons
        (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
        (fun h => by cases h),
      ?_, rfl⟩
    · exact not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
    · intro cs hCs
      cases hCs with
      | head _ => rfl
      | tail _ hTl =>
        cases hTl with
        | head _ => rfl
        | tail _ hNil => cases hNil
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head _ => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _ h; cases h
    · refine ⟨1, true, 0, false, rfl, rfl,
        ⟨rfl, rfl, rfl, (fun _ h => by cases h), List.Mem.head _,
          fun _ _ _ => Or.inl rfl⟩,
        Or.inl (Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩),
        ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ hS => hS rfl),
          (fun q _ hBeh => ⟨(fun h => by cases h),
            (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hBeh.1 rfl⟩),
            (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩),
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩,
        hDischIdS simFwd01 "c_checked_mul_add" rfl
          (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl)⟩
  have hHop2Ok :
      AttributedSimLinkTheorem noRing0PinnedSim
        mFwd1 () [e1S] [s12S] [] [.forallSafety] LB
        mUnb2 () [e2S] [] [] [.forallSafety] LC
        simUnb12 (.callerAdapter "sysv_asm_abi" "sha256:asm_01") s12S e2S
        LBC1 := by
    refine ⟨mkLeafModel_total "elf_x86" "asm_mul_add_u64",
      ⟨hUnbAd, ?_, rfl⟩⟩
    refine ⟨hEnvFwd1, hEnvUnb2, rfl, ?_, str_nonEmpty_of_beq_false rfl,
      str_ne_of_beq_false rfl, str_ne_of_beq_false rfl,
      ⟨rfl, List.Mem.head _⟩, ?_, ?_,
      (fun h => by cases h), ?_, List.Mem.head _, List.Mem.head _,
      (fun h => by cases h),
      not_mem_cons (fun h => by cases h) (fun h => by cases h),
      ?_, rfl⟩
    · exact not_mem_cons (fun h => by cases h) (fun h => by cases h)
    · intro cs hCs
      cases hCs with
      | head _ => rfl
      | tail _ hNil => cases hNil
    · intro cs hCs
      cases hCs with
      | head _ => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
    · intro _ _ h; cases h
    · refine ⟨1, true, 0, (), rfl, rfl,
        ⟨rfl, rfl, rfl, (fun _ h => by cases h), List.Mem.head _,
          fun _ _ _ => Or.inl rfl⟩,
        Or.inl (Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩),
        ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ hS => hS rfl),
          (fun q _ hBeh => ⟨(fun h => by cases h),
            (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl, hBeh.1 rfl⟩),
            (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩),
          Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
            fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩,
        hDischIdS simUnb12 "asm_mul_add_u64" rfl
          (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl)⟩
  refine ⟨hDegenLink, hDegenCon.1,
    (fun _ _ hL => unpinned_simLink_blocks_coreVerified hL),
    hDegenHonestPinBlock, hHop1Ok, hHop2Ok, ?_⟩
  intro isPinAB isPinBC shapesB shapesC ledgerB ledgerC provAB provBC
    ledgerABRaw ledgerBC outLedger hTwo
  have hSubInB : ClaimShape.subsetHyper ∈ shapesB :=
    hTwo.2.2.1 .subsetHyper (List.Mem.tail _ (List.Mem.head _))
  have ⟨_, hCrossBC, _⟩ := hTwo.2.1.2
  have ⟨_, _, _, _, _, _, _, _, hSimBCLic, _, _, _, _, _, _, _, _, _⟩ :=
    hCrossBC
  have hFalse : simUnb12.grade.licenses .subsetHyper = true :=
    hSimBCLic .subsetHyper hSubInB
  cases hFalse

/-- Negative safety-only abort & `existsWitness` link-rejection canaries:
1. A callee (`partialBehaviorCallee`) whose `effects.noAbort = true` guarantee
   is restricted to `behaviorPre := (q = 0)`—so safety-only calls (`q = 1`)
   remain permitted to abort under `BodySatisfiesEntry`—is **rejected** by
   `StubDischargedByVerifiedCallee` when `safeCallerStub` requires
   `noAbort = true` across `safetyPre := True`.
2. Any caller envelope claiming `ClaimShape.existsWitness` is **rejected** by
   `AttributedSimLinkTheorem` across all `isPinned` and `prov`. -/
theorem canary_safetyOnly_abort_and_existsWitness_rejected :
    let safeCallerStub : AssumedStub Unit Nat Nat Unit :=
      { identity := "c_fn", sig := (),
        contract :=
          { safetyPre   := fun _ => True
            behaviorPre := fun q => q = 0
            postReturn  := fun _ r _ => r = 0
            postUnwind  := fun _ _ => False
            postAbort   := fun _ _ => False
            effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let partialBehaviorCallee : VerifiedEntry Unit Nat Nat Unit :=
      { identity := "c_fn", sig := (),
        contract :=
          { safetyPre   := fun _ => True
            behaviorPre := fun q => q = 0
            postReturn  := fun _ r _ => r = 0
            postUnwind  := fun _ _ => False
            postAbort   := fun _ _ => False
            effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let idNatSim : SimConv Unit Nat Nat Unit Unit Nat Nat Unit Unit :=
      { convId := "nat_c", grade := .unbridged "nat_c",
        abiCompat := fun _ _ => true,
        relQuery := fun _ qa qb => qb = qa,
        relReturn := fun _ rb mb ra ma => ra = rb ∧ ma = mb,
        relUnwind := fun _ mb ma => ma = mb,
        relAbort := fun _ mb ma => ma = mb }
    ¬ StubDischargedByVerifiedCallee idNatSim false false
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        safeCallerStub partialBehaviorCallee ∧
    (∀ (isPin :
          SimConv Unit (Nat × Nat × Nat) Nat Unit
                  Unit (Nat × Nat × Nat) Nat Unit Unit → Prop)
       (prov : SimProvenance isPin (mkIdSimConv "c_abi"))
       (L0 L2 outL : AssuranceLedger),
      ¬ AttributedSimLinkTheorem isPin
          (mkLeafModel "mir_v1" "caller") () [] [] []
            [.forallSafety, .existsWitness] L0
          (mkLeafModel "elf_x86" "leaf") () [] [] [] [.forallSafety] L2
          (mkIdSimConv "c_abi") prov
          { identity := "leaf", sig := (), contract := addScaledFnContract }
          { identity := "leaf", sig := (), contract := addScaledFnContract }
          outL) := by
  intro safeCallerStub partialBehaviorCallee idNatSim
  refine ⟨?_, ?_⟩
  · intro hDisch
    have hStep := (hDisch.2.2.2 1 True.intro (fun _ => True.intro)).2 () 1 rfl
    have hZero : (1 : Nat) = 0 := hStep.2.1.2
    cases hZero
  · intro isPin prov L0 L2 outL hLink
    have ⟨_, hCross, _⟩ := hLink.2
    exact hCross.2.2.2.1 (List.Mem.tail _ (List.Mem.head _))

/-! ## 4. Call-Site-Bound `InPlaceCertGate` Canaries (`zerocopy` Layout) -/

/-- Collision-free call-site encoder for
`((a, b, d), y) : (Nat × Nat × Nat) × Nat` built from `pairTagStr` and
`natTagStr`. -/
@[expose] def encodeAddScaledCall (c : (Nat × Nat × Nat) × Nat) : String :=
  pairTagStr (natTagStr c.1.1)
    (pairTagStr (natTagStr c.1.2.1)
      (pairTagStr (natTagStr c.1.2.2) (natTagStr c.2)))

theorem encodeAddScaledCall_inj {c1 c2 : (Nat × Nat × Nat) × Nat}
    (h : encodeAddScaledCall c1 = encodeAddScaledCall c2) : c1 = c2 :=
  match c1, c2, h with
  | ((a1, b1, d1), y1), ((a2, b2, d2), y2), hEq => by
    have ⟨hA, hR1⟩ := pairTagStr_inj hEq
    have ⟨hB, hR2⟩ := pairTagStr_inj hR1
    have ⟨hD, hY⟩ := pairTagStr_inj hR2
    dsimp only at hA hB hD hY
    rw [natTagStr_inj hA, natTagStr_inj hB, natTagStr_inj hD, natTagStr_inj hY]

/-- Witness-bounded `InPlaceCertGate` for `zerocopy`'s
`layout::add_scaled_metadata` (`maxWitness := 1`, `wSize := id`). -/
@[expose] def zcAddScaledGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec where
  opId           := "zerocopy::layout::add_scaled_metadata"
  coneSha256     := "sha256:zc_layout_05"
  encodeCall     := encodeAddScaledCall
  encodeCall_inj := fun _ _ h => encodeAddScaledCall_inj h
  maxWitness     := fun _ => 1
  wSize          := fun w => w
  check          := fun q y _ => Nat.beq y (q.1 + q.2.1 * q.2.2)
  sound          := fun _ _ _ _ _ hChk => nat_eq_of_beq hChk

@[expose] def residualSimPlugin : ExtAssumption where
  kind       := .simAdapter
  adapterId  := "c_abi_shim"
  coneSha256 := "sha256:c_abi_01"

@[expose] def mismatchedBatchPlugin : ExtAssumption :=
  zcAddScaledGate.batchAssumption "other_call_batch" "goal_add_scaled_2calls"
    [((64, 12, 8), 160), ((32, 4, 8), 64)]

@[expose] def AddScaledSmallPre (q : Nat × Nat × Nat) : Prop :=
  addScaledMetadataSpec q ≤ 16

/-- Small-bound `InPlaceCertGate` variant used to verify in `O(1)` unary kernel
steps that an overflowing call batch containing `((10, 2, 4), 18)` passes raw
`inPlaceGateCheckCalls` yet violates `AllCallsPre AddScaledSmallPre`, blocking
`GateObligation` construction. -/
@[expose] def zcAddScaledSmallGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledSmallPre
      addScaledMetadataSpec where
  opId           := "zerocopy::layout::add_scaled_metadata_small"
  coneSha256     := "sha256:zc_layout_small_01"
  encodeCall     := encodeAddScaledCall
  encodeCall_inj := fun _ _ h => encodeAddScaledCall_inj h
  maxWitness     := fun _ => 1
  wSize          := fun w => w
  check          := fun q y _ => Nat.beq y (q.1 + q.2.1 * q.2.2)
  sound          := fun _ _ _ _ _ hChk => nat_eq_of_beq hChk

/-- Alternative external operation semantics agreeing with
`addScaledMetadataSpec` at `(64, 12, 8)` (`160`) while returning `0` on inputs
with `q.1 ≠ 64`, constructively refuting any attempt to prove a 2-call
obligation from a single-call `AllCallsSound` list. -/
@[expose] def partialExtSemCounterexample (q : Nat × Nat × Nat) : Nat :=
  match Nat.beq q.1 64 with
  | true  => addScaledMetadataSpec q
  | false => 0

/-- Forged `Unit × Unit` gate copying `zcAddScaledGate`'s `opId`, `coneSha256`,
and concrete call encoding for the false invocation `((64, 12, 8), 0)`
(`encodeCall_inj` holds trivially on `Unit × Unit`), exercising that
`noRing0PinnedGate` and `GateProvenance` preserve `forgedTargetAsm` intact and
block `.coreVerified`. -/
@[expose] def forgedUnitBadGate :
    InPlaceCertGate Unit Unit Unit (fun _ => True) (fun _ => ()) where
  opId           := zcAddScaledGate.opId
  coneSha256     := zcAddScaledGate.coneSha256
  encodeCall     := fun _ => encodeAddScaledCall ((64, 12, 8), 0)
  encodeCall_inj := fun u1 u2 _ =>
    Prod.casesOn u1 (fun a1 b1 =>
      PUnit.casesOn a1 (PUnit.casesOn b1
        (Prod.casesOn u2 (fun a2 b2 =>
          PUnit.casesOn a2 (PUnit.casesOn b2 rfl)))))
  maxWitness     := fun _ => 0
  wSize          := fun _ => 0
  check          := fun _ _ _ => true
  sound          := fun _ y _ _ _ _ => PUnit.casesOn y rfl

/-- Boolean test identifying `(64, 12, 8)` for the permuted-encoder canary. -/
@[expose] def isAddScaledTriple64_12_8 (q : Nat × Nat × Nat) : Bool :=
  Nat.beq q.1 64 && Nat.beq q.2.1 12 && Nat.beq q.2.2 8

/-- Involution on `((Nat × Nat × Nat) × Nat)` swapping `((64, 12, 8), 0)` and
`((64, 12, 8), 160)` while fixing all other pairs. -/
@[expose] def swapForgedAddScaledCall
    (c : (Nat × Nat × Nat) × Nat) : (Nat × Nat × Nat) × Nat :=
  match isAddScaledTriple64_12_8 c.1 with
  | false => c
  | true  =>
    match Nat.beq c.2 0 with
    | true  => (c.1, 160)
    | false =>
      match Nat.beq c.2 160 with
      | true  => (c.1, 0)
      | false => c

theorem swapForgedAddScaledCall_involutive
    (c : (Nat × Nat × Nat) × Nat) :
    swapForgedAddScaledCall (swapForgedAddScaledCall c) = c :=
  match c with
  | (q, y) => by
    unfold swapForgedAddScaledCall
    cases hQ : isAddScaledTriple64_12_8 q with
    | false =>
      dsimp only
      rw [hQ]
    | true =>
      dsimp only
      cases h0 : Nat.beq y 0 with
      | true =>
        dsimp only
        rw [hQ]
        have hY : y = 0 := nat_eq_of_beq h0
        rw [hY]
      | false =>
        dsimp only
        cases h160 : Nat.beq y 160 with
        | true =>
          dsimp only
          rw [hQ]
          have hY : y = 160 := nat_eq_of_beq h160
          rw [hY]
        | false =>
          dsimp only
          rw [hQ, h0, h160]

/-- Injective permuted call encoder mapping `((64, 12, 8), 160)` onto the wire
encoding of the false call `((64, 12, 8), 0)`. -/
@[expose] def encodePermutedAddScaledCall
    (c : (Nat × Nat × Nat) × Nat) : String :=
  encodeAddScaledCall (swapForgedAddScaledCall c)

theorem encodePermutedAddScaledCall_inj
    {c1 c2 : (Nat × Nat × Nat) × Nat}
    (h : encodePermutedAddScaledCall c1 = encodePermutedAddScaledCall c2) :
    c1 = c2 := by
  have hSwap := encodeAddScaledCall_inj h
  rw [← swapForgedAddScaledCall_involutive c1, hSwap,
      swapForgedAddScaledCall_involutive c2]

/-- Same-type `InPlaceCertGate` sharing `zcAddScaledGate`'s type parameters,
`AddScaledPre`, `addScaledMetadataSpec`, `opId`, and `coneSha256`, while
permuting `encodeCall` so the valid call `((64, 12, 8), 160)` produces the
exact same `batchAssumption` as `zcAddScaledGate` on the false call
`((64, 12, 8), 0)`. -/
@[expose] def zcPermutedBadGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec where
  opId           := zcAddScaledGate.opId
  coneSha256     := zcAddScaledGate.coneSha256
  encodeCall     := encodePermutedAddScaledCall
  encodeCall_inj := fun _ _ h => encodePermutedAddScaledCall_inj h
  maxWitness     := fun _ => 1
  wSize          := fun w => w
  check          := fun q y _ => Nat.beq y (q.1 + q.2.1 * q.2.2)
  sound          := fun _ _ _ _ _ hChk => nat_eq_of_beq hChk

theorem zcPermutedBadGate_ne_zcAddScaledGate :
    zcPermutedBadGate ≠ zcAddScaledGate := by
  intro hEq
  have hEnc :
      encodeAddScaledCall ((64, 12, 8), 160) =
        encodeAddScaledCall ((64, 12, 8), 0) :=
    congrArg (fun g => g.encodeCall ((64, 12, 8), 0)) hEq
  have h160 : (160 : Nat) = 0 :=
    congrArg Prod.snd (encodeAddScaledCall_inj hEnc)
  cases h160

theorem zcPermutedBadGate_batchAssumption_forged :
    zcPermutedBadGate.batchAssumption "layout_calls_01" "goal_forged"
      [((64, 12, 8), 160)] =
    zcAddScaledGate.batchAssumption "layout_calls_01" "goal_forged"
      [((64, 12, 8), 0)] := by
  have hSwap :
      swapForgedAddScaledCall ((64, 12, 8), 160) = ((64, 12, 8), 0) := rfl
  have hEnc :
      zcPermutedBadGate.encodeCall ((64, 12, 8), 160) =
        zcAddScaledGate.encodeCall ((64, 12, 8), 0) :=
    congrArg encodeAddScaledCall hSwap
  unfold InPlaceCertGate.batchAssumption InPlaceCertGate.encodeCalls
    mapEncodeCalls
  dsimp only [List.foldr]
  rw [hEnc]
  rfl

/-- Root-level gate-pinning predicate pinning strictly `zcAddScaledGate`. -/
@[expose] def isPinnedZcGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec → Prop :=
  fun cand => cand = zcAddScaledGate

/-- Two-sided call-site-, goal-, and provenance-bound `GateObligation`
delta-conservation canary on a multi-call
`zerocopy::layout::add_scaled_metadata` obligation
(`calls = [((64, 12, 8), 160), ((32, 4, 8), 64)]`):
1. *Full 2-call certification (`wits = [1, 1]`):* Proves `AssuredObligation` for
   both recorded calls; reduces `effectivePlugins` to `[residualSimPlugin]`
   (blocking `.coreVerified`) when `restPlugins` is non-empty, and upgrades to
   `.coreVerified` when `restPlugins = []` under `.ring0Pinned`.
2. *Single-point witness rejection (`wits = [1]`):* Passing a single witness for
   a 2-call `GateObligation` fails `inPlaceGateCheckCalls`, refutes
   `BoolCertCut`, leaves `preSolo` untouched, and blocks `.coreVerified`.
3. *Same-gate, cross-type, & permuted-encoder anti-spoofing:*
   - Reusing `"layout_calls_01"` with `calls := [(call1, 160)]` and `True`
     cannot inhabit `GateObligation` on `obSolo.preLedger` and preserves
     `batchAsm` (blocking `.coreVerified`) when `[spoofAsm, batchAsm]` is
     discharged with `[1]`.
   - Even though cross-type `forgedUnitBadGate` and same-type permuted
     `zcPermutedBadGate` both produce the **identical** `.opGate`
     `ExtAssumption` (`forgedTargetAsm`) as `zcAddScaledGate` on the false call
     `[((64, 12, 8), 0)]` and pass `inPlaceGateCheckCalls`, neither can erase
     `forgedTargetAsm` from `effectivePlugins` (`forgedTargetAsm` survives both
     discharges!) or reach `.coreVerified`, while under `isPinnedZcGate` any
     candidate gate `g'` reaching `.coreVerified` on `obSolo.preLedger` forces
     `g' = zcAddScaledGate`, `ob'.calls = calls`,
     `ob'.goalDigest = "goal_add_scaled_2calls"`, and
     `AllCallsSound addScaledMetadataSpec calls`.
4. *Duplicate `.opGate` assumption preservation:* When `effectivePlugins` holds
   two occurrences of `obSolo.assumption` (for example from caller + callee
   obligations), `eraseOneExtAssumption` removes only one occurrence and blocks
   `.coreVerified`.
5. *Unrecorded-call / hybrid refutation, bad output, oversized 2nd witness
   `[1, 2]`, mismatched batch ID, & out-of-domain `AllCallsPre`:* Every invalid
   case fails closed. -/
theorem canary_inPlaceCertGate_delta_conservation :
    let call1 := (64, 12, 8)
    let call2 := (32, 4, 8)
    let calls := [(call1, 160), (call2, 64)]
    let Goal : Prop :=
      (160 = addScaledMetadataSpec call1 ∧ 160 ≤ usizeMax64) ∧
      (64 = addScaledMetadataSpec call2 ∧ 64 ≤ usizeMax64)
    ∃ (hPre : AllCallsPre AddScaledPre calls),
      let goalDigest := "goal_add_scaled_2calls"
      let batchAsm :=
        zcAddScaledGate.batchAssumption "layout_calls_01" goalDigest calls
      let spoofSingleAsm :=
        zcAddScaledGate.batchAssumption "layout_calls_01" goalDigest
          [(call1, 160)]
      let forgedTargetAsm :=
        zcAddScaledGate.batchAssumption "layout_calls_01" "goal_forged"
          [(call1, 0)]
      let badOutAsm :=
        zcAddScaledGate.batchAssumption "layout_calls_01" "goal_bad_out"
          [(call1, 160), (call2, 65)]
      let coreGaps : List DisclosedGap :=
        [.selectedUnitScope, .unbridgedSemantics "mir_v2"]
      let hBatchNe : ("layout_calls_01" : String) ≠ "" :=
        str_nonEmpty_of_beq_false rfl
      let hGoalNe : goalDigest ≠ "" :=
        str_nonEmpty_of_beq_false rfl
      let hCallsNe : calls ≠ [] :=
        fun h => Nat.noConfusion (congrArg List.length h)
      let hClosed : AllCallsSound addScaledMetadataSpec calls → Goal :=
        fun hS =>
          ⟨⟨hS.1, by
              have hP1 : addScaledMetadataSpec call1 ≤ usizeMax64 := hPre.1
              have hE1 : 160 = addScaledMetadataSpec call1 := hS.1
              rw [← hE1] at hP1
              exact hP1⟩,
           ⟨hS.2.1, by
              have hP2 : addScaledMetadataSpec call2 ≤ usizeMax64 := hPre.2.1
              have hE2 : 64 = addScaledMetadataSpec call2 := hS.2.1
              rw [← hE2] at hP2
              exact hP2⟩⟩
      let obWithRest : GateObligation isPinnedZcGate zcAddScaledGate Goal :=
        { prov              := .ring0Pinned rfl
          prov_valid        := rfl
          callBatchId       := "layout_calls_01"
          goalDigest        := goalDigest
          calls             := calls
          preLedger         :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [batchAsm, residualSimPlugin] }
          batch_nonEmpty    := hBatchNe
          goal_nonEmpty     := hGoalNe
          calls_nonEmpty    := hCallsNe
          has_assumption    := List.Mem.head _
          calls_admissible  := hPre
          closed_over_calls := hClosed }
      let obAppended : GateObligation isPinnedZcGate zcAddScaledGate Goal :=
        { obWithRest with
          preLedger :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [residualSimPlugin, batchAsm] }
          has_assumption := List.Mem.tail _ (List.Mem.head _) }
      let obSolo : GateObligation isPinnedZcGate zcAddScaledGate Goal :=
        { obWithRest with
          preLedger :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [batchAsm] }
          has_assumption := List.Mem.head _ }
      let obDup : GateObligation isPinnedZcGate zcAddScaledGate Goal :=
        { obWithRest with
          preLedger :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [batchAsm, batchAsm] }
          has_assumption := List.Mem.head _ }
      let obWithOtherBatch :
          GateObligation isPinnedZcGate zcAddScaledGate Goal :=
        { obWithRest with
          preLedger :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [mismatchedBatchPlugin, batchAsm] }
          has_assumption := List.Mem.tail _ (List.Mem.head _) }
      let obSpoofSingleCall :
          GateObligation isPinnedZcGate zcAddScaledGate True :=
        { prov              := .ring0Pinned rfl
          prov_valid        := rfl
          callBatchId       := "layout_calls_01"
          goalDigest        := goalDigest
          calls             := [(call1, 160)]
          preLedger         :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [spoofSingleAsm, batchAsm] }
          batch_nonEmpty    := hBatchNe
          goal_nonEmpty     := hGoalNe
          calls_nonEmpty    := fun h => by cases h
          has_assumption    := List.Mem.head _
          calls_admissible  := ⟨hPre.1, True.intro⟩
          closed_over_calls := fun _ => True.intro }
      let obCallerForged :
          GateObligation noRing0PinnedGate forgedUnitBadGate True :=
        { prov              :=
            .callerGate forgedUnitBadGate.opId forgedUnitBadGate.coneSha256
          prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
          callBatchId       := "layout_calls_01"
          goalDigest        := "goal_forged"
          calls             := [((), ())]
          preLedger         :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [forgedTargetAsm] }
          batch_nonEmpty    := hBatchNe
          goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
          calls_nonEmpty    := fun h => by cases h
          has_assumption    := List.Mem.head _
          calls_admissible  := ⟨True.intro, True.intro⟩
          closed_over_calls := fun _ => True.intro }
      let obPermutedForged :
          GateObligation isPinnedZcGate zcPermutedBadGate True :=
        { prov              :=
            .callerGate zcPermutedBadGate.opId zcPermutedBadGate.coneSha256
          prov_valid        := ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
          callBatchId       := "layout_calls_01"
          goalDigest        := "goal_forged"
          calls             := [(call1, 160)]
          preLedger         :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [forgedTargetAsm] }
          batch_nonEmpty    := hBatchNe
          goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
          calls_nonEmpty    := fun h => by cases h
          has_assumption    := by
            change
              zcPermutedBadGate.batchAssumption "layout_calls_01"
                "goal_forged" [((64, 12, 8), 160)] ∈ [forgedTargetAsm]
            rw [zcPermutedBadGate_batchAssumption_forged]
            exact List.Mem.head _
          calls_admissible  := ⟨hPre.1, True.intro⟩
          closed_over_calls := fun _ => True.intro }
      let obBadSecondOut :
          GateObligation isPinnedZcGate zcAddScaledGate
            (65 = addScaledMetadataSpec call2) :=
        { prov              := .ring0Pinned rfl
          prov_valid        := rfl
          callBatchId       := "layout_calls_01"
          goalDigest        := "goal_bad_out"
          calls             := [(call1, 160), (call2, 65)]
          preLedger         :=
            { taintedRun       := false
              effectiveGaps    := coreGaps
              effectivePlugins := [badOutAsm] }
          batch_nonEmpty    := hBatchNe
          goal_nonEmpty     := str_nonEmpty_of_beq_false rfl
          calls_nonEmpty    := fun h => by cases h
          has_assumption    := List.Mem.head _
          calls_admissible  := hPre
          closed_over_calls := fun hS => hS.2.1 }
      let postWithRest := obWithRest.discharge [1, 1]
      let postAppended := obAppended.discharge [1, 1]
      let postSolo := obSolo.discharge [1, 1]
      let postSinglePoint := obSolo.discharge [1]
      let postDup := obDup.discharge [1, 1]
      let postOtherBatch := obWithOtherBatch.discharge [1, 1]
      let postSpoofSingle := obSpoofSingleCall.discharge [1]
      let postCallerForged := obCallerForged.discharge [()]
      let postPermutedForged := obPermutedForged.discharge [1]
      let postBadOut := obBadSecondOut.discharge [1, 1]
      let postOversized := obSolo.discharge [1, 2]
      AssuredObligation Goal postSolo ∧
      postWithRest.effectivePlugins = [residualSimPlugin] ∧
      postAppended.effectivePlugins = [residualSimPlugin] ∧
      classifyAssurance postWithRest = .verifiedWithExtensions ∧
      classifyAssurance postWithRest ≠ .coreVerified ∧
      classifyAssurance postAppended ≠ .coreVerified ∧
      classifyAssurance obSolo.preLedger = .verifiedWithExtensions ∧
      postSolo.effectivePlugins = [] ∧
      classifyAssurance postSolo = .coreVerified ∧
      ¬ BoolCertCut (inPlaceGateCheckCalls zcAddScaledGate calls) [1] ∧
      postSinglePoint = obSolo.preLedger ∧
      classifyAssurance postSinglePoint ≠ .coreVerified ∧
      (∀ (Goal' : Prop)
         (ob' : GateObligation isPinnedZcGate zcAddScaledGate Goal'),
        ob'.preLedger = obSolo.preLedger →
        ob'.calls = calls ∧ ob'.goalDigest = goalDigest ∧
          ob'.callBatchId = "layout_calls_01") ∧
      (∀ (g' : InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
            addScaledMetadataSpec)
         (Goal' : Prop)
         (ob' : GateObligation isPinnedZcGate g' Goal')
         (wits : List Nat),
        ob'.preLedger = obSolo.preLedger →
        classifyAssurance (ob'.discharge wits) = .coreVerified →
        g' = zcAddScaledGate ∧
        ob'.callBatchId = "layout_calls_01" ∧
        ob'.goalDigest = goalDigest ∧
        ob'.calls = calls ∧
        AllCallsSound addScaledMetadataSpec calls) ∧
      forgedUnitBadGate.batchAssumption "layout_calls_01" "goal_forged"
          [((), ())] = forgedTargetAsm ∧
      inPlaceGateCheckCalls forgedUnitBadGate [((), ())] [()] = true ∧
      forgedTargetAsm ∈ postCallerForged.effectivePlugins ∧
      classifyAssurance postCallerForged = .verifiedWithExtensions ∧
      classifyAssurance postCallerForged ≠ .coreVerified ∧
      (∀ (Goal' : Prop)
         (obForged : GateObligation noRing0PinnedGate forgedUnitBadGate Goal')
         (wits : List Unit),
        (∀ p, p ∈ obForged.preLedger.effectivePlugins →
          p ∈ (obForged.discharge wits).effectivePlugins) ∧
        classifyAssurance (obForged.discharge wits) ≠ .coreVerified) ∧
      zcPermutedBadGate.batchAssumption "layout_calls_01" "goal_forged"
          [(call1, 160)] = forgedTargetAsm ∧
      inPlaceGateCheckCalls zcPermutedBadGate [(call1, 160)] [1] = true ∧
      forgedTargetAsm ∈ postPermutedForged.effectivePlugins ∧
      classifyAssurance postPermutedForged ≠ .coreVerified ∧
      (∀ (Goal' : Prop)
         (obPerm : GateObligation isPinnedZcGate zcPermutedBadGate Goal')
         (wits : List Nat),
        (∀ p, p ∈ obPerm.preLedger.effectivePlugins →
          p ∈ (obPerm.discharge wits).effectivePlugins) ∧
        classifyAssurance (obPerm.discharge wits) ≠ .coreVerified) ∧
      batchAsm ∈ postSpoofSingle.effectivePlugins ∧
      classifyAssurance postSpoofSingle ≠ .coreVerified ∧
      batchAsm ∈ postDup.effectivePlugins ∧
      classifyAssurance postDup ≠ .coreVerified ∧
      postOtherBatch.effectivePlugins = [mismatchedBatchPlugin] ∧
      classifyAssurance postOtherBatch ≠ .coreVerified ∧
      ¬ BoolCertCut
          (inPlaceGateCheckCalls zcAddScaledGate [(call1, 160), (call2, 65)])
          [1, 1] ∧
      postBadOut = obBadSecondOut.preLedger ∧
      classifyAssurance postBadOut ≠ .coreVerified ∧
      zcAddScaledGate.check call2 64 2 = true ∧
      ¬ BoolCertCut (inPlaceGateCheckCalls zcAddScaledGate calls) [1, 2] ∧
      postOversized = obSolo.preLedger ∧
      classifyAssurance postOversized ≠ .coreVerified ∧
      ¬ (∀ (extSem : Nat × Nat × Nat → Nat),
          AllCallsSound extSem [(call1, 160)] →
          160 = extSem call1 ∧ 64 = extSem call2) ∧
      inPlaceGateCheckCalls zcAddScaledSmallGate
        [((2, 2, 2), 6), ((10, 2, 4), 18)] [1, 1] = true ∧
      ¬ AllCallsPre AddScaledSmallPre [((2, 2, 2), 6), ((10, 2, 4), 18)] := by
  intro call1 call2 calls Goal
  have hPre1 : AddScaledPre (64, 12, 8) := Nat.le_of_ble_eq_true rfl
  have hPre2 : AddScaledPre (32, 4, 8) := Nat.le_of_ble_eq_true rfl
  have hPre : AllCallsPre AddScaledPre calls := ⟨hPre1, hPre2, True.intro⟩
  refine ⟨hPre, ?_⟩
  intro goalDigest batchAsm spoofSingleAsm forgedTargetAsm badOutAsm coreGaps
    hBatchNe hGoalNe hCallsNe hClosed obWithRest obAppended obSolo obDup
    obWithOtherBatch obSpoofSingleCall obCallerForged obPermutedForged
    obBadSecondOut postWithRest postAppended postSolo postSinglePoint postDup
    postOtherBatch postSpoofSingle postCallerForged postPermutedForged
    postBadOut postOversized
  have hNoPreRest : ¬ (batchAsm ∈ [residualSimPlugin]) :=
    not_mem_cons
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
      (fun h => by cases h)
  have hNoPreNil : ¬ (batchAsm ∈ ([] : List ExtAssumption)) :=
    fun h => by cases h
  have hMisNe : batchAsm ≠ mismatchedBatchPlugin :=
    fun hEq =>
      str_ne_of_beq_false rfl (zcAddScaledGate.batchAssumption_inj hEq).1
  have hNoPreMis : ¬ (batchAsm ∈ [mismatchedBatchPlugin]) :=
    not_mem_cons hMisNe (fun h => by cases h)
  have hCut :
      BoolCertCut (inPlaceGateCheckCalls zcAddScaledGate calls) [1, 1] :=
    BoolCertCut.seal (inPlaceGateCheckCalls zcAddScaledGate calls) [1, 1] rfl
  have hDeltaRest :=
    inPlaceCertGate_discharge_conserves_delta obWithRest [residualSimPlugin]
      [1, 1] rfl hCut
  have hPostRestVerdict :
      classifyAssurance postWithRest = .verifiedWithExtensions := by
    have hTaintEq : postWithRest.taintedRun = false := by
      unfold postWithRest GateObligation.discharge
      have hC : inPlaceGateCheckCalls zcAddScaledGate calls [1, 1] = true := rfl
      rw [hC]
    unfold classifyAssurance
    rw [hTaintEq, hDeltaRest.2.2.1, hDeltaRest.2.1]
    rfl
  have hPostForgedVerdict :
      classifyAssurance postCallerForged = .verifiedWithExtensions := by
    have hTaintEq : postCallerForged.taintedRun = false := by
      unfold postCallerForged GateObligation.discharge
      have hC :
          inPlaceGateCheckCalls forgedUnitBadGate [((), ())] [()] = true := rfl
      rw [hC]
    have hGapsEq : postCallerForged.effectiveGaps = coreGaps := by
      unfold postCallerForged GateObligation.discharge
      have hC :
          inPlaceGateCheckCalls forgedUnitBadGate [((), ())] [()] = true := rfl
      rw [hC]
    have hPluginsEq :
        postCallerForged.effectivePlugins =
          [forgedTargetAsm,
           { kind := .opGate
             adapterId := forgedUnitBadGate.opId
             coneSha256 := forgedUnitBadGate.coneSha256 }] := by
      unfold postCallerForged GateObligation.discharge
      have hC :
          inPlaceGateCheckCalls forgedUnitBadGate [((), ())] [()] = true := rfl
      rw [hC]
      rfl
    unfold classifyAssurance
    rw [hTaintEq, hGapsEq, hPluginsEq]
    rfl
  have hForgedBlock :=
    unpinned_certGate_blocks_coreVerified obCallerForged [()]
  have hPermBlock :=
    inPlaceCertGate_crossGate_preserves_other_pinned_assumption zcAddScaledGate
      zcPermutedBadGate_ne_zcAddScaledGate obPermutedForged [1]
  have hSplitApp :=
    inPlaceCertGate_discharge_conserves_split obAppended [residualSimPlugin] []
      [1, 1] rfl hNoPreRest hCut
  have hSplitOther :=
    inPlaceCertGate_discharge_conserves_split obWithOtherBatch
      [mismatchedBatchPlugin] [] [1, 1] rfl hNoPreMis hCut
  have hResBlock :=
    inPlaceCertGate_residual_plugin_blocks_coreVerified obWithRest [1, 1]
      (List.Mem.tail _ (List.Mem.head _))
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
  have hAppBlock :=
    inPlaceCertGate_residual_plugin_blocks_coreVerified obAppended [1, 1]
      (List.Mem.head _)
      (fun h => ExtAssumptionKind.noConfusion (congrArg ExtAssumption.kind h))
  have hOtherBlock :=
    inPlaceCertGate_residual_plugin_blocks_coreVerified obWithOtherBatch [1, 1]
      (List.Mem.head _) hMisNe.symm
  have hSpoofBlock :=
    inPlaceCertGate_spoofed_batch_blocks_discharge "layout_calls_01" goalDigest
      calls obSpoofSingleCall [1] (List.Mem.tail _ (List.Mem.head _))
      (Or.inl (fun hEq => by
        have hL : (1 : Nat) = 2 := congrArg List.length hEq
        cases hL))
  have hSoloBind :
      ∀ (Goal' : Prop)
        (ob' : GateObligation isPinnedZcGate zcAddScaledGate Goal'),
        ob'.preLedger = obSolo.preLedger →
        ob'.calls = calls ∧ ob'.goalDigest = goalDigest ∧
          ob'.callBatchId = "layout_calls_01" := by
    intro Goal' ob' hPreEq
    have hMem : ob'.assumption ∈ [batchAsm] := by
      change ob'.assumption ∈ obSolo.preLedger.effectivePlugins
      rw [← hPreEq]
      exact ob'.has_assumption
    have ⟨hB, hGd, hC⟩ :=
      zcAddScaledGate.batchAssumption_inj (eq_of_mem_singleton hMem)
    exact ⟨hC, hGd, hB⟩
  have hSoloSound :
      ∀ (g' : InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
            addScaledMetadataSpec)
        (Goal' : Prop)
        (ob' : GateObligation isPinnedZcGate g' Goal')
        (wits : List Nat),
        ob'.preLedger = obSolo.preLedger →
        classifyAssurance (ob'.discharge wits) = .coreVerified →
        g' = zcAddScaledGate ∧
        ob'.callBatchId = "layout_calls_01" ∧
        ob'.goalDigest = goalDigest ∧
        ob'.calls = calls ∧
        AllCallsSound addScaledMetadataSpec calls := by
    intro g' Goal' ob' wits hPreEq hCore
    have hPl : ob'.preLedger.effectivePlugins = [batchAsm] := by
      rw [hPreEq]
    exact
      inPlaceCertGate_pinned_solo_coreVerified_implies_allCallsSound
        zcAddScaledGate "layout_calls_01" goalDigest calls ob' wits hPl hCore
  have hDupBlock :=
    inPlaceCertGate_duplicate_assumption_blocks_coreVerified obDup []
      [batchAsm] [1, 1] rfl hNoPreNil (List.Mem.head _)
  have hDeltaSolo :=
    inPlaceCertGate_discharge_conserves_delta obSolo [] [1, 1] rfl hCut
  have hSoloAssur : AssuredObligation Goal postSolo :=
    (hDeltaSolo.2.2.2 rfl).1
  have hSoloCore : classifyAssurance postSolo = .coreVerified :=
    (hDeltaSolo.2.2.2 rfl).2.2 ⟨rfl, rfl, rfl⟩
  have hSingle :=
    inPlaceCertGate_invalid_cert_preserves_ledger obSolo [1] rfl
  have hBad :=
    inPlaceCertGate_invalid_cert_preserves_ledger obBadSecondOut [1, 1] rfl
  have hOver :=
    inPlaceCertGate_invalid_cert_preserves_ledger obSolo [1, 2] rfl
  have hNoUnrecorded :
      ¬ (∀ (extSem : Nat × Nat × Nat → Nat),
          AllCallsSound extSem [(call1, 160)] →
          160 = extSem call1 ∧ 64 = extSem call2) := by
    intro hAll
    have hBoth :=
      hAll partialExtSemCounterexample ⟨rfl, True.intro⟩
    have h64Eq0 : (64 : Nat) = 0 := hBoth.2
    cases h64Eq0
  have hNoSmallPre :
      ¬ AllCallsPre AddScaledSmallPre [((2, 2, 2), 6), ((10, 2, 4), 18)] :=
    fun hAllPre => Bool.noConfusion (Nat.ble_eq_true_of_le hAllPre.2.1)
  exact ⟨hSoloAssur,
    hDeltaRest.2.1,
    hSplitApp.2.1,
    hPostRestVerdict,
    hResBlock.2,
    hAppBlock.2,
    rfl,
    hDeltaSolo.2.1,
    hSoloCore,
    hSingle.1,
    hSingle.2.1,
    hSingle.2.2.2,
    hSoloBind,
    hSoloSound,
    rfl,
    rfl,
    hForgedBlock.1 forgedTargetAsm (List.Mem.head _),
    hPostForgedVerdict,
    hForgedBlock.2,
    fun _ obF ws => unpinned_certGate_blocks_coreVerified obF ws,
    zcPermutedBadGate_batchAssumption_forged,
    rfl,
    hPermBlock.1 forgedTargetAsm (List.Mem.head _),
    hPermBlock.2,
    fun _ obP ws =>
      inPlaceCertGate_crossGate_preserves_other_pinned_assumption
        zcAddScaledGate zcPermutedBadGate_ne_zcAddScaledGate obP ws,
    hSpoofBlock.1,
    hSpoofBlock.2,
    hDupBlock.1,
    hDupBlock.2,
    hSplitOther.2.1,
    hOtherBlock.2,
    hBad.1,
    hBad.2.1,
    hBad.2.2.2,
    rfl,
    hOver.1,
    hOver.2.1,
    hOver.2.2.2,
    hNoUnrecorded,
    rfl,
    hNoSmallPre⟩

end Anneal.Framework.AssuranceConservation.Canaries

end
