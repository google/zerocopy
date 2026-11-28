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
public import Init.Data.UInt.BasicAux
public import Trusted.Framework
public import Anneal.PTree
public import Anneal.InitLemmas

public section

/-!
# Cross-Language FFI Trampolines, Region Epochs, and Handle Borrows
(`Anneal.Framework.BoundaryKit`)

Language-agnostic (`0`-TCB) proof combinators over `Trusted.Framework`,
`Anneal.PTree`, and `Anneal.InitLemmas` for cross-runtime FFI boundaries across
Rust, WebAssembly, C/C++, Go, Python, and JVM targets:

1. **Outcome-Boundary Trampolines:** `BoundaryOutcomePolicy`,
   `BoundaryDerivedFields`, `withOutcomeBoundary`, `withTrapToOption`,
   `withUnwindToResult`, and `withUnwindToAbort`, deriving wrapped `diverges`,
   `produces`, `oracleGrade`, `modelGaps`, `claimShapeGaps`, `liftEffects`, and
   `liftContract` from a single canonical hazard-routing specification so
   abort-remapping policies fold guest `.aborted` transitions into wrapped
   `diverges` and cannot manufacture literal-termination claims.
2. **Monotone `EpochRegionStore` with Pin Locks:** Models `(bytes, byteLen)`
   and `(epoch, pinCount)` with `pinRegion`, `unpinRegion`, and `growRegion`,
   proving `growRegion_blocked_when_pinned` and
   `copyInSlice_survives_grow_while_unpinnedView_invalidates`.
3. **Dynamic `HandleBorrowLedger` (`PTree BorrowState`):** Models `unborrowed`,
   `shared readers`, and `exclusive` states (`0` `._unsafe_rec`), proving
   `acquireExclusive_disjoint_from_all_active_handles` and
   `sameHandle_exclusiveAndShared_rejected`.
-/

namespace Anneal.Framework.BoundaryKit

open Trusted.Framework Anneal.PTree Anneal.InitLemmas

/-! ## 1. Outcome-Boundary Trampolines -/

/-- Memory-preserving boundary action for guest unwind or abort transitions. -/
inductive BoundaryAction (Ret' : Type) where
  | passReturn (val : Ret') | passUnwind | passAbort

/-- Apply `BoundaryAction` at terminal memory state `m`. -/
@[expose] def BoundaryAction.apply {Ret' Mem : Type}
    (act : BoundaryAction Ret') (m : Mem) : TerminalOutcome Ret' Mem :=
  match act with
  | .passReturn v => .returned v m | .passUnwind => .unwound m
  | .passAbort => .aborted m

@[expose] def BoundaryAction.isUnwind {Ret' : Type} : BoundaryAction Ret' → Bool
  | .passUnwind => true | .passReturn _ => false | .passAbort => false

@[expose] def BoundaryAction.isAbort {Ret' : Type} : BoundaryAction Ret' → Bool
  | .passAbort => true | .passReturn _ => false | .passUnwind => false

/-- Elementary guest transition kind classified before boundary remapping. -/
inductive GuestTransitionKind where
  | diverge | normalReturn | unwind | abort

/-- Total outcome-remapping policy across a cross-language FFI trampoline,
paired with `boundaryId`. `BoundaryOutcomePolicy.deriveBoundaryFields` and
`BoundaryOutcomePolicy.liftEffects` read from the same `causesBoundary*`
classifiers so wrapped `diverges`, `produces`, `terminates`, `noUnwind`,
`noAbort`, `oracleGrade`, `modelGaps`, and `claimShapeGaps` cannot diverge. -/
structure BoundaryOutcomePolicy (Ret Ret' : Type) where
  boundaryId : String
  onReturn   : Ret → Ret'
  onUnwind   : BoundaryAction Ret'
  onAbort    : BoundaryAction Ret'

/-- Remap a guest `TerminalOutcome Ret Mem` across `pol`, preserving `Mem`. -/
@[expose] def BoundaryOutcomePolicy.remap {Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret') :
    TerminalOutcome Ret Mem → TerminalOutcome Ret' Mem
  | .returned r m => .returned (pol.onReturn r) m
  | .unwound m => pol.onUnwind.apply m | .aborted m => pol.onAbort.apply m

/-- True iff `pol` remaps guest `.aborted` outcomes into a non-abort outcome
(`.passReturn _` or `.passUnwind`) rather than propagating `.passAbort`.
Because `.aborted` in `Trusted.Framework` models a pre-handler abort whose
unverified panic hook or abort runtime may diverge outside `M.diverges`,
remapping `.aborted` away from host `.aborted` turns guest `.aborted` into a
boundary divergence hazard unless the guest already excludes aborts. -/
@[expose] def BoundaryOutcomePolicy.remapsAbort {Ret Ret' : Type}
    (pol : BoundaryOutcomePolicy Ret Ret') : Bool :=
  !pol.onAbort.isAbort

/-- Canonical divergence-hazard routing for each `GuestTransitionKind`. -/
@[expose] def BoundaryOutcomePolicy.causesBoundaryDiverge {Ret Ret' : Type}
    (pol : BoundaryOutcomePolicy Ret Ret') : GuestTransitionKind → Bool
  | .diverge      => true
  | .normalReturn => false
  | .unwind       => false
  | .abort        => pol.remapsAbort

/-- Canonical unwind-hazard routing for each `GuestTransitionKind`. -/
@[expose] def BoundaryOutcomePolicy.causesBoundaryUnwind {Ret Ret' : Type}
    (pol : BoundaryOutcomePolicy Ret Ret') : GuestTransitionKind → Bool
  | .diverge      => false
  | .normalReturn => false
  | .unwind       => pol.onUnwind.isUnwind
  | .abort        => pol.onAbort.isUnwind

/-- Canonical abort-hazard routing for each `GuestTransitionKind`. -/
@[expose] def BoundaryOutcomePolicy.causesBoundaryAbort {Ret Ret' : Type}
    (pol : BoundaryOutcomePolicy Ret Ret') : GuestTransitionKind → Bool
  | .diverge      => false
  | .normalReturn => false
  | .unwind       => pol.onUnwind.isAbort
  | .abort        => pol.onAbort.isAbort

/-- Whether guest `EffectMask` `eff` excludes a given `GuestTransitionKind`. -/
@[expose] def effectMaskExcludes (eff : EffectMask) :
    GuestTransitionKind → Bool
  | .diverge      => eff.terminates
  | .normalReturn => false
  | .unwind       => eff.noUnwind
  | .abort        => eff.noAbort

/-- Universal quantifier over the four `GuestTransitionKind`s: `eff` excludes a
boundary hazard iff every guest transition kind capable of triggering `hazard`
is excluded by `eff`. -/
@[expose] def effectMaskExcludesHazard (eff : EffectMask)
    (hazard : GuestTransitionKind → Bool) : Bool :=
  (!hazard .diverge || effectMaskExcludes eff .diverge) &&
  (!hazard .normalReturn || effectMaskExcludes eff .normalReturn) &&
  (!hazard .unwind || effectMaskExcludes eff .unwind) &&
  (!hazard .abort || effectMaskExcludes eff .abort)

/-- Compute the host-visible `EffectMask` guaranteed by `pol` over `eff`,
derived directly from `causesBoundaryDiverge`, `causesBoundaryUnwind`, and
`causesBoundaryAbort` (`liftEffects_iff_withOutcomeBoundary` proves this mask
is both sound and maximal against `withOutcomeBoundary pol M`). -/
@[expose] def BoundaryOutcomePolicy.liftEffects {Ret Ret' : Type}
    (pol : BoundaryOutcomePolicy Ret Ret') (eff : EffectMask) : EffectMask where
  terminates := effectMaskExcludesHazard eff pol.causesBoundaryDiverge
  noUnwind   := effectMaskExcludesHazard eff pol.causesBoundaryUnwind
  noAbort    := effectMaskExcludesHazard eff pol.causesBoundaryAbort

/-- Lift a guest `FnContract` across `pol`, routing postconditions through
`onReturn`, `onUnwind`, and `onAbort` and deriving `effects` via
`pol.liftEffects`. -/
@[expose] def BoundaryOutcomePolicy.liftContract {Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (c : FnContract Query Ret Mem) : FnContract Query Ret' Mem where
  safetyPre   := c.safetyPre
  behaviorPre := c.behaviorPre
  postReturn  := fun q r' m =>
    (∃ r, pol.onReturn r = r' ∧ c.postReturn q r m) ∨
    (pol.onUnwind = .passReturn r' ∧ c.effects.noUnwind = false ∧
      c.postUnwind q m) ∨
    (pol.onAbort = .passReturn r' ∧ c.effects.noAbort = false ∧
      c.postAbort q m)
  postUnwind  := fun q m =>
    (pol.onUnwind = .passUnwind ∧ c.effects.noUnwind = false ∧
      c.postUnwind q m) ∨
    (pol.onAbort = .passUnwind ∧ c.effects.noAbort = false ∧
      c.postAbort q m)
  postAbort   := fun q m =>
    (pol.onAbort = .passAbort ∧ c.effects.noAbort = false ∧
      c.postAbort q m) ∨
    (pol.onUnwind = .passAbort ∧ c.effects.noUnwind = false ∧
      c.postUnwind q m)
  effects     := pol.liftEffects c.effects

/-- Lift a guest `VerifiedEntry` across `pol`. -/
@[expose] def BoundaryOutcomePolicy.liftVerifiedEntry
    {Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (e : VerifiedEntry Sig Query Ret Mem) :
    VerifiedEntry Sig Query Ret' Mem where
  identity         := e.identity
  sig              := e.sig
  contract         := pol.liftContract e.contract
  requireInhabited := e.requireInhabited

/-- Product lattice order on `EffectMask` (`m1 ≤ m2`; matches
`Anneal.Framework.effectMaskLe` without importing `Trusted.MirSemantics`). -/
@[expose] def boundaryEffectMaskLe (m1 m2 : EffectMask) : Prop :=
  (m1.terminates = true → m2.terminates = true) ∧
  (m1.noUnwind = true → m2.noUnwind = true) ∧
  (m1.noAbort = true → m2.noAbort = true)

/-- Outcome-completeness obligation for an `ExecutionModel`: every admitted
non-external body on a valid well-formed entry produces an outcome or diverges.
-/
@[expose] def BoundaryModelTotal {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem) : Prop :=
  ∀ (prog : Prog) (defId : Nat) (body : Body) (q : Query),
    M.programAdmitted prog = true →
    M.bodyAt prog defId = some body →
    M.bodyAdmitted prog body = true →
    M.bodyIsExternal body = false →
    M.entryDom body q →
    M.wellFormed (M.execForBody prog defId) q →
    (∃ out, M.produces (M.execForBody prog defId) q out) ∨
      M.diverges (M.execForBody prog defId) q

/-- Retain a guest model's `.unbridgedSemantics pid` disclosure when wrapping
`M` across an outcome boundary (`M.oracleGrade = .unbridged pid`). -/
@[expose] def prependInheritedGradeGaps (grade : OracleGrade)
    (rest : List DisclosedGap) : List DisclosedGap :=
  match grade with
  | .unbridged pid  => .unbridgedSemantics pid :: rest
  | .forwardSim _   => rest
  | .biFaultEquiv _ => rest

/-- Additional claim-shape gap disclosures required when wrapping `M` across an
outcome boundary: when `M.oracleGrade = .forwardSim oid`, `M` lacks divergence
reflection (`OracleGrade.licenses (.forwardSim oid) .termination = false`), so
claiming `ClaimShape.termination` over `(withOutcomeBoundary pol M).diverges`
must explicitly disclose both `.unbridgedSemantics M.profileId` (unbridged
guest divergence reflection) and `.configuredReferenceScope oid` (attributing
the unreflected forward-simulation oracle `oid`), in addition to
`M.claimShapeGaps cs`. -/
@[expose] def boundaryClaimShapeGaps (guestProfileId : String)
    (grade : OracleGrade) (baseGaps : ClaimShape → List DisclosedGap)
    (cs : ClaimShape) : List DisclosedGap :=
  match grade with
  | .forwardSim oid =>
    match cs with
    | .existsWitness => baseGaps cs
    | .forallSafety  => baseGaps cs
    | .generalHyper  => baseGaps cs
    | .subsetHyper   => baseGaps cs
    | .termination   =>
      .unbridgedSemantics guestProfileId ::
        .configuredReferenceScope oid :: baseGaps cs
  | .unbridged _    => baseGaps cs
  | .biFaultEquiv _ => baseGaps cs

/-- Single canonical bundle of all boundary-derived `ExecutionModel` fields
induced by `pol` over `M`. `withOutcomeBoundary` projects exclusively from this
bundle, and `diverges` / `produces` share `pol.causesBoundary*` with
`BoundaryOutcomePolicy.liftEffects` so model obligations and effect lifting
cannot disagree. -/
structure BoundaryDerivedFields (Prog Body Query Ret' Mem : Type) where
  profileId      : String
  oracleGrade    : OracleGrade
  modelGaps      : List DisclosedGap
  claimShapeGaps : ClaimShape → List DisclosedGap
  returnValid    : Body → Ret' → Mem → Prop
  produces       : Prog → Query → TerminalOutcome Ret' Mem → Prop
  diverges       : Prog → Query → Prop

/-- Derive all boundary-transformed model, disclosure, claim-shape, outcome,
and divergence fields from `pol` and `M` in one canonical definition. When
`pol.causesBoundaryDiverge .abort = true` (`pol.remapsAbort = true`), guest
`.aborted` transitions are included in `diverges` so no contract over the
wrapped model can claim `terminates = true` on inputs where the guest may
abort. -/
@[expose] def BoundaryOutcomePolicy.deriveBoundaryFields
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem) :
    BoundaryDerivedFields Prog Body Query Ret' Mem where
  profileId      := pol.boundaryId
  oracleGrade    := .unbridged pol.boundaryId
  modelGaps      :=
    .unbridgedSemantics pol.boundaryId ::
      .unverifiedDownstream pol.boundaryId ::
      prependInheritedGradeGaps M.oracleGrade M.modelGaps
  claimShapeGaps :=
    boundaryClaimShapeGaps M.profileId M.oracleGrade M.claimShapeGaps
  returnValid    := fun body r' m =>
    (∃ r, pol.onReturn r = r' ∧ M.returnValid body r m) ∨
    ((pol.onUnwind = .passReturn r' ∨ pol.onAbort = .passReturn r') ∧
      M.memValid m)
  produces       := fun ep q out' =>
    ∃ out, M.produces ep q out ∧ pol.remap out = out'
  diverges       := fun ep q =>
    M.diverges ep q ∨
      (pol.causesBoundaryDiverge .abort = true ∧
        ∃ m, M.produces ep q (.aborted m))

/-- Caller side condition requiring `pol.boundaryId` to differ from guest
`M.profileId` and from any unbridged or forward-simulation guest grade
identifier (matching `Trusted.Framework.Link` convention-ID distinctness; when
proved by the caller, guest and boundary disclosures are distinct `DisclosedGap`
entries). -/
@[expose] def BoundaryIdDisjoint {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem) : Prop :=
  pol.boundaryId ≠ M.profileId ∧
  (∀ pid, M.oracleGrade = .unbridged pid → pol.boundaryId ≠ pid) ∧
  (∀ oid, M.oracleGrade = .forwardSim oid → pol.boundaryId ≠ oid)

/-- Wrap `M` with outcome-boundary trampoline policy `pol` by projecting every
boundary-transformed field from `pol.deriveBoundaryFields M`. -/
@[expose] def withOutcomeBoundary {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem) :
    ExecutionModel Prog Body Sig Query Ret' Mem :=
  let b := pol.deriveBoundaryFields M
  { profileId        := b.profileId
    oracleGrade      := b.oracleGrade
    programAdmitted  := M.programAdmitted
    bodyAdmitted     := M.bodyAdmitted
    isPartialScope   := M.isPartialScope
    bodyAt           := M.bodyAt
    uniqueIdentities := M.uniqueIdentities
    bodyIdentity     := M.bodyIdentity
    bodyIsUnsafe     := M.bodyIsUnsafe
    bodyIsExternal   := M.bodyIsExternal
    bodyMatchesSig   := M.bodyMatchesSig
    modelGaps        := b.modelGaps
    requiredGaps     := M.requiredGaps
    claimShapeGaps   := b.claimShapeGaps
    entryDom         := M.entryDom
    returnValid      := b.returnValid
    memValid         := M.memValid
    execForBody      := M.execForBody
    wellFormed       := M.wellFormed
    produces         := b.produces
    diverges         := b.diverges
    faultsUB         := M.faultsUB }

/-- Sandbox trap-catching policy: `.aborted m ↦ .returned none m`. Because
`remapsAbort = true`, both `withOutcomeBoundary` (`diverges`) and `liftEffects`
(`terminates`) require guest `noAbort` before `terminates = true` can hold. -/
@[expose] def trapToOptionPolicy (Ret : Type) (boundaryId : String) :
    BoundaryOutcomePolicy Ret (Option Ret) :=
  { boundaryId := boundaryId
    onReturn := some, onUnwind := .passUnwind, onAbort := .passReturn none }

/-- Wrap `M` so guest `.aborted m` is caught as `.returned none m` while
recording potential pre-handler abort divergence in `diverges`. -/
@[expose] def withTrapToOption {Prog Body Sig Query Ret Mem : Type}
    (boundaryId : String)
    (M : ExecutionModel Prog Body Sig Query Ret Mem) :
    ExecutionModel Prog Body Sig Query (Option Ret) Mem :=
  withOutcomeBoundary (trapToOptionPolicy Ret boundaryId) M

/-- Unwind-catching landing-pad policy: `.unwound m ↦ .returned none m`. -/
@[expose] def unwindToResultPolicy (Ret : Type) (boundaryId : String) :
    BoundaryOutcomePolicy Ret (Option Ret) :=
  { boundaryId := boundaryId
    onReturn := some, onUnwind := .passReturn none, onAbort := .passAbort }

/-- Wrap `M` so guest `.unwound m` is caught as `.returned none m`. -/
@[expose] def withUnwindToResult {Prog Body Sig Query Ret Mem : Type}
    (boundaryId : String)
    (M : ExecutionModel Prog Body Sig Query Ret Mem) :
    ExecutionModel Prog Body Sig Query (Option Ret) Mem :=
  withOutcomeBoundary (unwindToResultPolicy Ret boundaryId) M

/-- Unwind-to-abort policy (`noexcept` / `cgo` export): `.unwound ↦ .aborted`.
-/
@[expose] def unwindToAbortPolicy (Ret : Type) (boundaryId : String) :
    BoundaryOutcomePolicy Ret Ret :=
  { boundaryId := boundaryId
    onReturn := fun r => r, onUnwind := .passAbort, onAbort := .passAbort }

/-- Wrap `M` so unrecovered guest `.unwound m` aborts at the boundary. -/
@[expose] def withUnwindToAbort {Prog Body Sig Query Ret Mem : Type}
    (boundaryId : String)
    (M : ExecutionModel Prog Body Sig Query Ret Mem) :
    ExecutionModel Prog Body Sig Query Ret Mem :=
  withOutcomeBoundary (unwindToAbortPolicy Ret boundaryId) M

/-- `withOutcomeBoundary pol M` downgrades `oracleGrade` to `.unbridged`, so
`existsWitness`, `subsetHyper`, and `generalHyper` are unlicensed and rejected
by `EnvelopeCommonValid` for every `program` and `gaps`. -/
theorem withOutcomeBoundary_rejects_unlicensed_claimShapes
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog) (claimShapes : List ClaimShape) (gaps : List DisclosedGap)
    (hValid : EnvelopeCommonValid (withOutcomeBoundary pol M) prog
      claimShapes gaps) :
    ¬ (ClaimShape.existsWitness ∈ claimShapes) ∧
    ¬ (ClaimShape.subsetHyper ∈ claimShapes) ∧
    ¬ (ClaimShape.generalHyper ∈ claimShapes) := by
  have hLic := hValid.2.2.2.2.2.2.1
  refine ⟨fun hMem => Bool.noConfusion (hLic .existsWitness hMem).1,
    fun hMem => Bool.noConfusion (hLic .subsetHyper hMem).1,
    fun hMem => Bool.noConfusion (hLic .generalHyper hMem).1⟩

/-- On a `.forwardSim oid` guest, any valid envelope over
`withOutcomeBoundary pol M` claiming `ClaimShape.termination` must disclose both
`.unbridgedSemantics M.profileId` (unbridged guest divergence reflection) and
`.configuredReferenceScope oid` (plus every entry of
`M.claimShapeGaps .termination`), and under `BoundaryIdDisjoint pol M` the guest
and boundary `.unbridgedSemantics` entries are distinct. -/
theorem withOutcomeBoundary_forwardSim_termination_requires_guest_disclosures
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (oid : String) (gaps : List DisclosedGap)
    (hFwd : M.oracleGrade = .forwardSim oid)
    (hCsSub : ∀ g,
      g ∈ (withOutcomeBoundary pol M).claimShapeGaps .termination → g ∈ gaps) :
    .unbridgedSemantics M.profileId ∈ gaps ∧
    .configuredReferenceScope oid ∈ gaps ∧
    (∀ g, g ∈ M.claimShapeGaps .termination → g ∈ gaps) ∧
    (BoundaryIdDisjoint pol M →
      DisclosedGap.unbridgedSemantics pol.boundaryId ≠
        DisclosedGap.unbridgedSemantics M.profileId) := by
  have hHead : .unbridgedSemantics M.profileId ∈
      (withOutcomeBoundary pol M).claimShapeGaps .termination := by
    dsimp only [withOutcomeBoundary, BoundaryOutcomePolicy.deriveBoundaryFields,
      boundaryClaimShapeGaps]
    rw [hFwd]
    exact List.Mem.head _
  have hOid : .configuredReferenceScope oid ∈
      (withOutcomeBoundary pol M).claimShapeGaps .termination := by
    dsimp only [withOutcomeBoundary, BoundaryOutcomePolicy.deriveBoundaryFields,
      boundaryClaimShapeGaps]
    rw [hFwd]
    exact List.Mem.tail _ (List.Mem.head _)
  refine ⟨hCsSub _ hHead, hCsSub _ hOid, ?_, ?_⟩
  · intro g hg
    apply hCsSub
    dsimp only [withOutcomeBoundary, BoundaryOutcomePolicy.deriveBoundaryFields,
      boundaryClaimShapeGaps]
    rw [hFwd]
    exact List.Mem.tail _ (List.Mem.tail _ hg)
  · intro hDisj hEq
    injection hEq with hIdEq
    exact hDisj.1 hIdEq

/-- `withOutcomeBoundary pol M` assigns `profileId := pol.boundaryId`,
downgrades `oracleGrade` to `.unbridged pol.boundaryId` (rejecting
`existsWitness`, `subsetHyper`, and `generalHyper` across the unverified outcome
remap), retains every entry of `M.modelGaps` plus any guest
`.unbridgedSemantics pid` from `M.oracleGrade`, and prepends both
`.unbridgedSemantics pol.boundaryId` and `.unverifiedDownstream pol.boundaryId`
to `modelGaps`. Under `BoundaryIdDisjoint pol M`, the boundary and guest
unbridged disclosures are distinct `DisclosedGap` entries. -/
theorem withOutcomeBoundary_enforces_boundary_disclosures
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (gaps : List DisclosedGap)
    (hSub : ∀ g, g ∈ (withOutcomeBoundary pol M).modelGaps → g ∈ gaps) :
    (withOutcomeBoundary pol M).profileId = pol.boundaryId ∧
    (withOutcomeBoundary pol M).oracleGrade = .unbridged pol.boundaryId ∧
    .unbridgedSemantics pol.boundaryId ∈ gaps ∧
    .unverifiedDownstream pol.boundaryId ∈ gaps ∧
    (∀ g, g ∈ M.modelGaps → g ∈ gaps) ∧
    (∀ pid, M.oracleGrade = .unbridged pid →
      .unbridgedSemantics pid ∈ gaps ∧
      (BoundaryIdDisjoint pol M →
        DisclosedGap.unbridgedSemantics pol.boundaryId ≠
          DisclosedGap.unbridgedSemantics pid)) := by
  refine ⟨rfl, rfl, hSub _ (List.Mem.head _),
    hSub _ (List.Mem.tail _ (List.Mem.head _)), ?_, ?_⟩
  · intro g hg
    apply hSub
    apply List.Mem.tail _ (List.Mem.tail _ _)
    cases M.oracleGrade with
    | unbridged pid => exact List.Mem.tail _ hg
    | forwardSim _ => exact hg
    | biFaultEquiv _ => exact hg
  · intro pid hGr
    refine ⟨?_, ?_⟩
    · apply hSub
      apply List.Mem.tail _ (List.Mem.tail _ _)
      dsimp only [prependInheritedGradeGaps]
      rw [hGr]
      exact List.Mem.head _
    · intro hDisj hEq
      injection hEq with hIdEq
      exact hDisj.2.1 pid hGr hIdEq

private theorem excludesHazard_elim (eff : EffectMask)
    (hazard : GuestTransitionKind → Bool) (k : GuestTransitionKind)
    (hEx : effectMaskExcludesHazard eff hazard = true)
    (hHaz : hazard k = true) :
    effectMaskExcludes eff k = true := by
  have h123 := bool_and_left hEx
  have h12 := bool_and_left h123
  cases k with
  | diverge =>
    have h1 := bool_and_left h12
    rw [hHaz] at h1; exact h1
  | normalReturn =>
    have h2 := bool_and_right h12
    rw [hHaz] at h2; nomatch h2
  | unwind =>
    have h3 := bool_and_right h123
    rw [hHaz] at h3; exact h3
  | abort =>
    have h4 := bool_and_right hEx
    rw [hHaz] at h4; exact h4

private theorem excludesHazard_false_witness (eff : EffectMask)
    (hazard : GuestTransitionKind → Bool)
    (hNorm : hazard .normalReturn = false)
    (hFalse : effectMaskExcludesHazard eff hazard = false) :
    (hazard .diverge = true ∧ eff.terminates = false) ∨
    (hazard .unwind = true ∧ eff.noUnwind = false) ∨
    (hazard .abort = true ∧ eff.noAbort = false) := by
  unfold effectMaskExcludesHazard effectMaskExcludes at hFalse
  rw [hNorm] at hFalse
  cases hD : hazard .diverge with
  | true =>
    cases hT : eff.terminates with
    | false => exact Or.inl ⟨rfl, rfl⟩
    | true =>
      rw [hD, hT] at hFalse
      cases hU : hazard .unwind with
      | true =>
        cases hNU : eff.noUnwind with
        | false => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | true =>
          rw [hU, hNU] at hFalse
          cases hA : hazard .abort with
          | true =>
            cases hNA : eff.noAbort with
            | false => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            | true => rw [hA, hNA] at hFalse; nomatch hFalse
          | false => rw [hA] at hFalse; nomatch hFalse
      | false =>
        rw [hU] at hFalse
        cases hA : hazard .abort with
        | true =>
          cases hNA : eff.noAbort with
          | false => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          | true => rw [hA, hNA] at hFalse; nomatch hFalse
        | false => rw [hA] at hFalse; nomatch hFalse
  | false =>
    rw [hD] at hFalse
    cases hU : hazard .unwind with
    | true =>
      cases hNU : eff.noUnwind with
      | false => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | true =>
        rw [hU, hNU] at hFalse
        cases hA : hazard .abort with
        | true =>
          cases hNA : eff.noAbort with
          | false => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          | true => rw [hA, hNA] at hFalse; nomatch hFalse
        | false => rw [hA] at hFalse; nomatch hFalse
    | false =>
      rw [hU] at hFalse
      cases hA : hazard .abort with
      | true =>
        cases hNA : eff.noAbort with
        | false => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        | true => rw [hA, hNA] at hFalse; nomatch hFalse
      | false => rw [hA] at hFalse; nomatch hFalse

private theorem remap_eq_unwound_implies_hazard {Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (out : TerminalOutcome Ret Mem) (m : Mem)
    (hMap : pol.remap out = .unwound m) :
    (out = .unwound m ∧ pol.causesBoundaryUnwind .unwind = true) ∨
    (out = .aborted m ∧ pol.causesBoundaryUnwind .abort = true) := by
  cases out with
  | returned _ _ => nomatch hMap
  | unwound m0 =>
    cases hAct : pol.onUnwind with
    | passReturn _ =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; nomatch hMap
    | passAbort =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; nomatch hMap
    | passUnwind =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; injection hMap with hEq; rw [hEq]
      refine Or.inl ⟨rfl, ?_⟩
      dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind]
      rw [hAct]; rfl
  | aborted m0 =>
    cases hAct : pol.onAbort with
    | passReturn _ =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; nomatch hMap
    | passAbort =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; nomatch hMap
    | passUnwind =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; injection hMap with hEq; rw [hEq]
      refine Or.inr ⟨rfl, ?_⟩
      dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind]
      rw [hAct]; rfl

private theorem remap_eq_aborted_implies_hazard {Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (out : TerminalOutcome Ret Mem) (m : Mem)
    (hMap : pol.remap out = .aborted m) :
    (out = .unwound m ∧ pol.causesBoundaryAbort .unwind = true) ∨
    (out = .aborted m ∧ pol.causesBoundaryAbort .abort = true) := by
  cases out with
  | returned _ _ => nomatch hMap
  | unwound m0 =>
    cases hAct : pol.onUnwind with
    | passReturn _ =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; nomatch hMap
    | passUnwind =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; nomatch hMap
    | passAbort =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; injection hMap with hEq; rw [hEq]
      refine Or.inl ⟨rfl, ?_⟩
      dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort]
      rw [hAct]; rfl
  | aborted m0 =>
    cases hAct : pol.onAbort with
    | passReturn _ =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; nomatch hMap
    | passUnwind =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; nomatch hMap
    | passAbort =>
      dsimp only [BoundaryOutcomePolicy.remap] at hMap
      rw [hAct] at hMap; injection hMap with hEq; rw [hEq]
      refine Or.inr ⟨rfl, ?_⟩
      dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort]
      rw [hAct]; rfl

/-- Pointwise guest effect-mask satisfaction at `(ep, q)`. -/
@[expose] def GuestExecSatisfiesMask {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (ep : Prog) (q : Query) (eff : EffectMask) : Prop :=
  (eff.terminates = true → ¬ M.diverges ep q) ∧
  (eff.noUnwind = true → ∀ m, ¬ M.produces ep q (.unwound m)) ∧
  (eff.noAbort = true → ∀ m, ¬ M.produces ep q (.aborted m))

/-- Semantic soundness of `BoundaryOutcomePolicy.liftEffects` against
`(withOutcomeBoundary pol M).produces` and `.diverges`. Because
`withOutcomeBoundary` includes remapped guest aborts in `.diverges`, proving
non-divergence directly requires the `.abort` clause of
`causesBoundaryDiverge`. -/
theorem liftEffects_sound_for_produces
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (eff : EffectMask) (ep : Prog) (q : Query)
    (hTerm : eff.terminates = true → ¬ M.diverges ep q)
    (hUnw : eff.noUnwind = true → ∀ m, ¬ M.produces ep q (.unwound m))
    (hAbt : eff.noAbort = true → ∀ m, ¬ M.produces ep q (.aborted m)) :
    ((pol.liftEffects eff).terminates = true →
      ¬ (withOutcomeBoundary pol M).diverges ep q) ∧
    ((pol.liftEffects eff).noUnwind = true →
      ∀ m, ¬ (withOutcomeBoundary pol M).produces ep q (.unwound m)) ∧
    ((pol.liftEffects eff).noAbort = true →
      ∀ m, ¬ (withOutcomeBoundary pol M).produces ep q (.aborted m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hLT hDivW
    cases hDivW with
    | inl hDivM =>
      exact hTerm
        (excludesHazard_elim eff pol.causesBoundaryDiverge .diverge hLT rfl)
        hDivM
    | inr hRemapAbt =>
      have ⟨m, hProdAbt⟩ := hRemapAbt.2
      exact hAbt
        (excludesHazard_elim eff pol.causesBoundaryDiverge .abort hLT
          hRemapAbt.1)
        m hProdAbt
  · intro hLU m ⟨out, hProd, hMap⟩
    cases remap_eq_unwound_implies_hazard pol out m hMap with
    | inl hU =>
      rw [hU.1] at hProd
      exact hUnw
        (excludesHazard_elim eff pol.causesBoundaryUnwind .unwind hLU hU.2)
        m hProd
    | inr hA =>
      rw [hA.1] at hProd
      exact hAbt
        (excludesHazard_elim eff pol.causesBoundaryUnwind .abort hLU hA.2)
        m hProd
  · intro hLA m ⟨out, hProd, hMap⟩
    cases remap_eq_aborted_implies_hazard pol out m hMap with
    | inl hU =>
      rw [hU.1] at hProd
      exact hUnw
        (excludesHazard_elim eff pol.causesBoundaryAbort .unwind hLA hU.2)
        m hProd
    | inr hA =>
      rw [hA.1] at hProd
      exact hAbt
        (excludesHazard_elim eff pol.causesBoundaryAbort .abort hLA hA.2)
        m hProd

private def witnessGuestModel (Ret : Type) (pid : String)
    (prod : TerminalOutcome Ret Unit → Prop) (div : Prop) :
    ExecutionModel Unit Unit Unit Unit Ret Unit where
  profileId        := pid
  oracleGrade      := .unbridged pid
  programAdmitted  := fun _ => true
  bodyAdmitted     := fun _ _ => true
  isPartialScope   := fun _ => false
  bodyAt           := fun _ _ => some ()
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun _ => pid
  bodyIsUnsafe     := fun _ => false
  bodyIsExternal   := fun _ => false
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := []
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun _ _ => ()
  wellFormed       := fun _ _ => True
  produces         := fun _ _ out => prod out
  diverges         := fun _ _ => div
  faultsUB         := fun _ _ => False

/-- Exactness (soundness and maximality) of `BoundaryOutcomePolicy.liftEffects`
against `withOutcomeBoundary`: each bit of `pol.liftEffects eff` is `true` if
and only if `withOutcomeBoundary pol M` satisfies the corresponding guarantee
across every guest model `M` satisfying `eff`. Consequently, `liftEffects` and
`withOutcomeBoundary` cannot disagree on `terminates`, `noUnwind`, or `noAbort`
under any `BoundaryOutcomePolicy`. -/
theorem liftEffects_iff_withOutcomeBoundary {Ret Ret' : Type}
    (pol : BoundaryOutcomePolicy Ret Ret') (eff : EffectMask) :
    ((pol.liftEffects eff).terminates = true ↔
      ∀ (M : ExecutionModel Unit Unit Unit Unit Ret Unit),
        GuestExecSatisfiesMask M () () eff →
        ¬ (withOutcomeBoundary pol M).diverges () ()) ∧
    ((pol.liftEffects eff).noUnwind = true ↔
      ∀ (M : ExecutionModel Unit Unit Unit Unit Ret Unit),
        GuestExecSatisfiesMask M () () eff →
        ∀ m, ¬ (withOutcomeBoundary pol M).produces () () (.unwound m)) ∧
    ((pol.liftEffects eff).noAbort = true ↔
      ∀ (M : ExecutionModel Unit Unit Unit Unit Ret Unit),
        GuestExecSatisfiesMask M () () eff →
        ∀ m, ¬ (withOutcomeBoundary pol M).produces () () (.aborted m)) := by
  refine ⟨⟨fun hLT M hSat =>
      (liftEffects_sound_for_produces pol M eff () ()
        hSat.1 hSat.2.1 hSat.2.2).1 hLT, ?_⟩,
    ⟨fun hLU M hSat =>
      (liftEffects_sound_for_produces pol M eff () ()
        hSat.1 hSat.2.1 hSat.2.2).2.1 hLU, ?_⟩,
    ⟨fun hLA M hSat =>
      (liftEffects_sound_for_produces pol M eff () ()
        hSat.1 hSat.2.1 hSat.2.2).2.2 hLA, ?_⟩⟩
  · intro hUniv
    cases hBit : (pol.liftEffects eff).terminates with
    | true => rfl
    | false =>
      cases excludesHazard_false_witness eff pol.causesBoundaryDiverge rfl
          hBit with
      | inl hDivCase =>
        let M0 := witnessGuestModel Ret pol.boundaryId (fun _ => False) True
        have hSat : GuestExecSatisfiesMask M0 () () eff :=
          ⟨(fun hT => by rw [hDivCase.2] at hT; cases hT),
           fun _ _ hP => hP, fun _ _ hP => hP⟩
        exact False.elim (hUniv M0 hSat (Or.inl True.intro))
      | inr hRest =>
        cases hRest with
        | inl hUnwCase => nomatch hUnwCase.1
        | inr hAbtCase =>
          let M0 := witnessGuestModel Ret pol.boundaryId
            (fun out => out = .aborted ()) False
          have hSat : GuestExecSatisfiesMask M0 () () eff :=
            ⟨fun _ hD => hD, (fun _ _ hP => by cases hP),
             (fun hA => by rw [hAbtCase.2] at hA; cases hA)⟩
          exact False.elim
            (hUniv M0 hSat (Or.inr ⟨hAbtCase.1, (), rfl⟩))
  · intro hUniv
    cases hBit : (pol.liftEffects eff).noUnwind with
    | true => rfl
    | false =>
      cases excludesHazard_false_witness eff pol.causesBoundaryUnwind rfl
          hBit with
      | inl hDivCase => nomatch hDivCase.1
      | inr hRest =>
        cases hRest with
        | inl hUnwCase =>
          let M0 := witnessGuestModel Ret pol.boundaryId
            (fun out => out = .unwound ()) False
          have hSat : GuestExecSatisfiesMask M0 () () eff :=
            ⟨fun _ hD => hD,
             (fun hU => by rw [hUnwCase.2] at hU; cases hU),
             (fun _ _ hP => by cases hP)⟩
          have hMap : pol.remap (.unwound () : TerminalOutcome Ret Unit) =
              .unwound () := by
            cases hAct : pol.onUnwind with
            | passUnwind =>
              dsimp only [BoundaryOutcomePolicy.remap]; rw [hAct]; rfl
            | passReturn _ =>
              have hC := hUnwCase.1
              dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind] at hC
              rw [hAct] at hC; nomatch hC
            | passAbort =>
              have hC := hUnwCase.1
              dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind] at hC
              rw [hAct] at hC; nomatch hC
          exact False.elim
            (hUniv M0 hSat () ⟨.unwound (), rfl, hMap⟩)
        | inr hAbtCase =>
          let M0 := witnessGuestModel Ret pol.boundaryId
            (fun out => out = .aborted ()) False
          have hSat : GuestExecSatisfiesMask M0 () () eff :=
            ⟨fun _ hD => hD, (fun _ _ hP => by cases hP),
             (fun hA => by rw [hAbtCase.2] at hA; cases hA)⟩
          have hMap : pol.remap (.aborted () : TerminalOutcome Ret Unit) =
              .unwound () := by
            cases hAct : pol.onAbort with
            | passUnwind =>
              dsimp only [BoundaryOutcomePolicy.remap]; rw [hAct]; rfl
            | passReturn _ =>
              have hC := hAbtCase.1
              dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind] at hC
              rw [hAct] at hC; nomatch hC
            | passAbort =>
              have hC := hAbtCase.1
              dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind] at hC
              rw [hAct] at hC; nomatch hC
          exact False.elim
            (hUniv M0 hSat () ⟨.aborted (), rfl, hMap⟩)
  · intro hUniv
    cases hBit : (pol.liftEffects eff).noAbort with
    | true => rfl
    | false =>
      cases excludesHazard_false_witness eff pol.causesBoundaryAbort rfl
          hBit with
      | inl hDivCase => nomatch hDivCase.1
      | inr hRest =>
        cases hRest with
        | inl hUnwCase =>
          let M0 := witnessGuestModel Ret pol.boundaryId
            (fun out => out = .unwound ()) False
          have hSat : GuestExecSatisfiesMask M0 () () eff :=
            ⟨fun _ hD => hD,
             (fun hU => by rw [hUnwCase.2] at hU; cases hU),
             (fun _ _ hP => by cases hP)⟩
          have hMap : pol.remap (.unwound () : TerminalOutcome Ret Unit) =
              .aborted () := by
            cases hAct : pol.onUnwind with
            | passAbort =>
              dsimp only [BoundaryOutcomePolicy.remap]; rw [hAct]; rfl
            | passReturn _ =>
              have hC := hUnwCase.1
              dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort] at hC
              rw [hAct] at hC; nomatch hC
            | passUnwind =>
              have hC := hUnwCase.1
              dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort] at hC
              rw [hAct] at hC; nomatch hC
          exact False.elim
            (hUniv M0 hSat () ⟨.unwound (), rfl, hMap⟩)
        | inr hAbtCase =>
          let M0 := witnessGuestModel Ret pol.boundaryId
            (fun out => out = .aborted ()) False
          have hSat : GuestExecSatisfiesMask M0 () () eff :=
            ⟨fun _ hD => hD, (fun _ _ hP => by cases hP),
             (fun hA => by rw [hAbtCase.2] at hA; cases hA)⟩
          have hMap : pol.remap (.aborted () : TerminalOutcome Ret Unit) =
              .aborted () := by
            cases hAct : pol.onAbort with
            | passAbort =>
              dsimp only [BoundaryOutcomePolicy.remap]; rw [hAct]; rfl
            | passReturn _ =>
              have hC := hAbtCase.1
              dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort] at hC
              rw [hAct] at hC; nomatch hC
            | passUnwind =>
              have hC := hAbtCase.1
              dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort] at hC
              rw [hAct] at hC; nomatch hC
          exact False.elim
            (hUniv M0 hSat () ⟨.aborted (), rfl, hMap⟩)

/-- Model-level literal-termination impossibility: for EVERY
`BoundaryOutcomePolicy` `pol` and EVERY `VerifiedEntry` `e` directly over
`withOutcomeBoundary pol M` (even when `e` is hand-written without calling
`liftEffects`), if the guest can produce `.aborted m` on any valid input `q`,
`BodySatisfiesEntry (withOutcomeBoundary pol M)` forces `terminates = false`
whenever `pol.remapsAbort = true` and forces `noAbort = false` whenever
`pol.remapsAbort = false`, so `terminates = true ∧ noAbort = true` is
unsatisfiable. -/
theorem withOutcomeBoundary_no_literal_termination_of_guest_abort
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog) (defId : Nat) (gaps : List DisclosedGap)
    (body : Body) (e : VerifiedEntry Sig Query Ret' Mem)
    (q : Query) (m : Mem)
    (hSat : BodySatisfiesEntry (withOutcomeBoundary pol M) prog defId gaps
      body e)
    (hDom : M.entryDom body q)
    (hBeh : e.contract.effectiveBehaviorPre (M.bodyIsUnsafe body) q)
    (hAbt : M.produces (M.execForBody prog defId) q (.aborted m)) :
    (pol.remapsAbort = true → e.contract.effects.terminates = false) ∧
    (pol.remapsAbort = false → e.contract.effects.noAbort = false) ∧
    ¬ (e.contract.effects.terminates = true ∧
       e.contract.effects.noAbort = true) := by
  have hQ := hSat.2.2.2.2.2.1 q hDom hBeh
  have hRemapTrue : pol.remapsAbort = true →
      e.contract.effects.terminates = false := by
    intro hRemap
    cases hT : e.contract.effects.terminates with
    | false => rfl
    | true =>
      exact False.elim (hQ.1 hT (Or.inr ⟨hRemap, m, hAbt⟩))
  have hRemapFalse : pol.remapsAbort = false →
      e.contract.effects.noAbort = false := by
    intro hNoRemap
    have hIsAbt : pol.onAbort = .passAbort := by
      unfold BoundaryOutcomePolicy.remapsAbort at hNoRemap
      cases hAct : pol.onAbort with
      | passAbort => rfl
      | passReturn _ => rw [hAct] at hNoRemap; nomatch hNoRemap
      | passUnwind => rw [hAct] at hNoRemap; nomatch hNoRemap
    have hProdW : (withOutcomeBoundary pol M).produces
        (M.execForBody prog defId) q (.aborted m) := by
      refine ⟨.aborted m, hAbt, ?_⟩
      dsimp only [BoundaryOutcomePolicy.remap]
      rw [hIsAbt]; rfl
    exact (hQ.2.2.2 m hProdW).2.1
  refine ⟨hRemapTrue, hRemapFalse, ?_⟩
  intro ⟨hT, hNA⟩
  cases hR : pol.remapsAbort with
  | true =>
    have hTF := hRemapTrue hR
    rw [hT] at hTF; nomatch hTF
  | false =>
    have hAF := hRemapFalse hR
    rw [hNA] at hAF; nomatch hAF

/-- End-to-end contract lifting: any `VerifiedEntry` satisfying
`BodySatisfiesEntry` on guest `M` lifts via `pol.liftVerifiedEntry` to satisfy
`BodySatisfiesEntry` on `withOutcomeBoundary pol M`. -/
theorem liftVerifiedEntry_satisfies_withOutcomeBoundary
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog) (defId : Nat) (gaps gaps' : List DisclosedGap)
    (body : Body) (e : VerifiedEntry Sig Query Ret Mem)
    (hGaps : ∀ g, g ∈ gaps → g ∈ gaps')
    (hSat : BodySatisfiesEntry M prog defId gaps body e) :
    BodySatisfiesEntry (withOutcomeBoundary pol M) prog defId gaps' body
      (pol.liftVerifiedEntry e) := by
  refine ⟨hSat.1, hSat.2.1, hSat.2.2.1,
    fun g hg => hGaps g (hSat.2.2.2.1 g hg), hSat.2.2.2.2.1, ?_, ?_⟩
  · intro q hDom hBeh
    have hQ := hSat.2.2.2.2.2.1 q hDom hBeh
    have hSnd := liftEffects_sound_for_produces pol M e.contract.effects
      (M.execForBody prog defId) q hQ.1
      (fun hNU m hP => Bool.noConfusion (Eq.trans (hQ.2.2.1 m hP).2.1.symm hNU))
      (fun hNA m hP => Bool.noConfusion (Eq.trans (hQ.2.2.2 m hP).2.1.symm hNA))
    refine ⟨hSnd.1, ?_, ?_, ?_⟩
    · intro r' m ⟨out, hProd, hMap⟩
      cases out with
      | returned r m0 =>
        dsimp only [BoundaryOutcomePolicy.remap] at hMap
        injection hMap with hR hM; rw [← hM]
        have ⟨hRV, hPR⟩ := hQ.2.1 r m0 hProd
        exact ⟨Or.inl ⟨r, hR, hRV⟩, Or.inl ⟨r, hR, hPR⟩⟩
      | unwound m0 =>
        cases hAct : pol.onUnwind with
        | passReturn v =>
          dsimp only [BoundaryOutcomePolicy.remap] at hMap
          rw [hAct] at hMap; injection hMap with hV hM; rw [← hV, ← hM]
          have ⟨hMV, hNU, hPU⟩ := hQ.2.2.1 m0 hProd
          exact ⟨Or.inr ⟨Or.inl hAct, hMV⟩,
            Or.inr (Or.inl ⟨hAct, hNU, hPU⟩)⟩
        | passUnwind =>
          dsimp only [BoundaryOutcomePolicy.remap] at hMap
          rw [hAct] at hMap; nomatch hMap
        | passAbort =>
          dsimp only [BoundaryOutcomePolicy.remap] at hMap
          rw [hAct] at hMap; nomatch hMap
      | aborted m0 =>
        cases hAct : pol.onAbort with
        | passReturn v =>
          dsimp only [BoundaryOutcomePolicy.remap] at hMap
          rw [hAct] at hMap; injection hMap with hV hM; rw [← hV, ← hM]
          have ⟨hMV, hNA, hPA⟩ := hQ.2.2.2 m0 hProd
          exact ⟨Or.inr ⟨Or.inr hAct, hMV⟩,
            Or.inr (Or.inr ⟨hAct, hNA, hPA⟩)⟩
        | passUnwind =>
          dsimp only [BoundaryOutcomePolicy.remap] at hMap
          rw [hAct] at hMap; nomatch hMap
        | passAbort =>
          dsimp only [BoundaryOutcomePolicy.remap] at hMap
          rw [hAct] at hMap; nomatch hMap
    · intro m hProdW
      have hNUFalse : (pol.liftEffects e.contract.effects).noUnwind = false :=
        by
          cases hB : (pol.liftEffects e.contract.effects).noUnwind with
          | false => rfl
          | true => exact False.elim (hSnd.2.1 hB m hProdW)
      have ⟨out, hProd, hMap⟩ := hProdW
      cases remap_eq_unwound_implies_hazard pol out m hMap with
      | inl hU =>
        rw [hU.1] at hProd
        have ⟨hMV, hNU, hPU⟩ := hQ.2.2.1 m hProd
        have hAct : pol.onUnwind = .passUnwind := by
          have hC := hU.2
          cases hA : pol.onUnwind with
          | passUnwind => rfl
          | passReturn _ =>
            dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind] at hC
            rw [hA] at hC; nomatch hC
          | passAbort =>
            dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind] at hC
            rw [hA] at hC; nomatch hC
        exact ⟨hMV, hNUFalse, Or.inl ⟨hAct, hNU, hPU⟩⟩
      | inr hA =>
        rw [hA.1] at hProd
        have ⟨hMV, hNA, hPA⟩ := hQ.2.2.2 m hProd
        have hAct : pol.onAbort = .passUnwind := by
          have hC := hA.2
          cases hB : pol.onAbort with
          | passUnwind => rfl
          | passReturn _ =>
            dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind] at hC
            rw [hB] at hC; nomatch hC
          | passAbort =>
            dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind] at hC
            rw [hB] at hC; nomatch hC
        exact ⟨hMV, hNUFalse, Or.inr ⟨hAct, hNA, hPA⟩⟩
    · intro m hProdW
      have hNAFalse : (pol.liftEffects e.contract.effects).noAbort = false :=
        by
          cases hB : (pol.liftEffects e.contract.effects).noAbort with
          | false => rfl
          | true => exact False.elim (hSnd.2.2 hB m hProdW)
      have ⟨out, hProd, hMap⟩ := hProdW
      cases remap_eq_aborted_implies_hazard pol out m hMap with
      | inl hU =>
        rw [hU.1] at hProd
        have ⟨hMV, hNU, hPU⟩ := hQ.2.2.1 m hProd
        have hAct : pol.onUnwind = .passAbort := by
          have hC := hU.2
          cases hA : pol.onUnwind with
          | passAbort => rfl
          | passReturn _ =>
            dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort] at hC
            rw [hA] at hC; nomatch hC
          | passUnwind =>
            dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort] at hC
            rw [hA] at hC; nomatch hC
        exact ⟨hMV, hNAFalse, Or.inr ⟨hAct, hNU, hPU⟩⟩
      | inr hA =>
        rw [hA.1] at hProd
        have ⟨hMV, hNA, hPA⟩ := hQ.2.2.2 m hProd
        have hAct : pol.onAbort = .passAbort := by
          have hC := hA.2
          cases hB : pol.onAbort with
          | passAbort => rfl
          | passReturn _ =>
            dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort] at hC
            rw [hB] at hC; nomatch hC
          | passUnwind =>
            dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort] at hC
            rw [hB] at hC; nomatch hC
        exact ⟨hMV, hNAFalse, Or.inl ⟨hAct, hNA, hPA⟩⟩
  · cases hSat.2.2.2.2.2.2 with
    | inl hInh => exact Or.inl hInh
    | inr hWaiv => exact Or.inr ⟨hWaiv.1, hGaps _ hWaiv.2⟩

/-- External callee stub realizability lifts across `withOutcomeBoundary` via
`pol.liftContract`. -/
theorem stubRealizable_liftContract_withOutcomeBoundary
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (body : Body) (c : FnContract Query Ret Mem)
    (hReal : StubRealizable M body c) :
    StubRealizable (withOutcomeBoundary pol M) body (pol.liftContract c) := by
  intro q hDom hBeh
  cases hReal q hDom hBeh with
  | inl hTF =>
    apply Or.inl
    cases hLT : (pol.liftEffects c.effects).terminates with
    | false => exact hLT
    | true =>
      have hGT := excludesHazard_elim c.effects pol.causesBoundaryDiverge
        .diverge hLT rfl
      dsimp only [effectMaskExcludes] at hGT
      rw [hTF] at hGT; nomatch hGT
  | inr hRest =>
    cases hRest with
    | inl hRet =>
      have ⟨r, m, hRV, hPR⟩ := hRet
      exact Or.inr (Or.inl ⟨pol.onReturn r, m, Or.inl ⟨r, rfl, hRV⟩,
        Or.inl ⟨r, rfl, hPR⟩⟩)
    | inr hRest2 =>
      cases hRest2 with
      | inl hUnw =>
        have ⟨hNUF, m, hMV, hPU⟩ := hUnw
        cases hAct : pol.onUnwind with
        | passReturn r' =>
          exact Or.inr (Or.inl ⟨r', m, Or.inr ⟨Or.inl hAct, hMV⟩,
            Or.inr (Or.inl ⟨hAct, hNUF, hPU⟩)⟩)
        | passUnwind =>
          refine Or.inr (Or.inr (Or.inl ⟨?_, m, hMV, Or.inl ⟨hAct, hNUF, hPU⟩⟩))
          cases hLU : (pol.liftEffects c.effects).noUnwind with
          | false => exact hLU
          | true =>
            have hHaz : pol.causesBoundaryUnwind .unwind = true := by
              dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind]
              rw [hAct]; rfl
            have hGU := excludesHazard_elim c.effects pol.causesBoundaryUnwind
              .unwind hLU hHaz
            dsimp only [effectMaskExcludes] at hGU
            rw [hNUF] at hGU; nomatch hGU
        | passAbort =>
          refine Or.inr (Or.inr (Or.inr ⟨?_, m, hMV, Or.inr ⟨hAct, hNUF, hPU⟩⟩))
          cases hLA : (pol.liftEffects c.effects).noAbort with
          | false => exact hLA
          | true =>
            have hHaz : pol.causesBoundaryAbort .unwind = true := by
              dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort]
              rw [hAct]; rfl
            have hGU := excludesHazard_elim c.effects pol.causesBoundaryAbort
              .unwind hLA hHaz
            dsimp only [effectMaskExcludes] at hGU
            rw [hNUF] at hGU; nomatch hGU
      | inr hAbt =>
        have ⟨hNAF, m, hMV, hPA⟩ := hAbt
        cases hAct : pol.onAbort with
        | passReturn r' =>
          exact Or.inr (Or.inl ⟨r', m, Or.inr ⟨Or.inr hAct, hMV⟩,
            Or.inr (Or.inr ⟨hAct, hNAF, hPA⟩)⟩)
        | passUnwind =>
          refine Or.inr (Or.inr (Or.inl ⟨?_, m, hMV, Or.inr ⟨hAct, hNAF, hPA⟩⟩))
          cases hLU : (pol.liftEffects c.effects).noUnwind with
          | false => exact hLU
          | true =>
            have hHaz : pol.causesBoundaryUnwind .abort = true := by
              dsimp only [BoundaryOutcomePolicy.causesBoundaryUnwind]
              rw [hAct]; rfl
            have hGA := excludesHazard_elim c.effects pol.causesBoundaryUnwind
              .abort hLU hHaz
            dsimp only [effectMaskExcludes] at hGA
            rw [hNAF] at hGA; nomatch hGA
        | passAbort =>
          refine Or.inr (Or.inr (Or.inr ⟨?_, m, hMV, Or.inl ⟨hAct, hNAF, hPA⟩⟩))
          cases hLA : (pol.liftEffects c.effects).noAbort with
          | false => exact hLA
          | true =>
            have hHaz : pol.causesBoundaryAbort .abort = true := by
              dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort]
              rw [hAct]; rfl
            have hGA := excludesHazard_elim c.effects pol.causesBoundaryAbort
              .abort hLA hHaz
            dsimp only [effectMaskExcludes] at hGA
            rw [hNAF] at hGA; nomatch hGA

/-- Pointwise `produces`/`diverges` totality lifts across `withOutcomeBoundary`.
-/
theorem outcomeTotal_withOutcomeBoundary
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem) (ep : Prog) (q : Query)
    (hTot : (∃ out, M.produces ep q out) ∨ M.diverges ep q) :
    (∃ out', (withOutcomeBoundary pol M).produces ep q out') ∨
      (withOutcomeBoundary pol M).diverges ep q := by
  cases hTot with
  | inl hProd =>
    cases hProd with
    | intro out hOut => exact Or.inl ⟨pol.remap out, ⟨out, hOut, rfl⟩⟩
  | inr hDiv => exact Or.inr (Or.inl hDiv)

/-- `BoundaryModelTotal` lifts automatically across `withOutcomeBoundary`. -/
theorem modelTotal_withOutcomeBoundary
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (pol : BoundaryOutcomePolicy Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (hTot : BoundaryModelTotal M) :
    BoundaryModelTotal (withOutcomeBoundary pol M) :=
  fun prog defId body q hP hAt hB hExt hDom hWf =>
    outcomeTotal_withOutcomeBoundary pol M (M.execForBody prog defId) q
      (hTot prog defId body q hP hAt hB hExt hDom hWf)

/-- No `BoundaryOutcomePolicy` can manufacture a literal-termination mask
(`terminates = true` and `noAbort = true`) from a guest mask with
`eff.noAbort = false`: whenever `pol.liftEffects eff` claims both
`terminates = true` and `noAbort = true`, the guest mask `eff` already had
`eff.terminates = true` and `eff.noAbort = true`. -/
theorem liftEffects_literal_termination_requires_guest
    {Ret Ret' : Type} (pol : BoundaryOutcomePolicy Ret Ret')
    (eff : EffectMask)
    (hTerm : (pol.liftEffects eff).terminates = true)
    (hNoAbt : (pol.liftEffects eff).noAbort = true) :
    eff.terminates = true ∧ eff.noAbort = true := by
  refine ⟨excludesHazard_elim eff pol.causesBoundaryDiverge .diverge hTerm rfl,
    ?_⟩
  cases hR : pol.remapsAbort with
  | true =>
    exact excludesHazard_elim eff pol.causesBoundaryDiverge .abort hTerm hR
  | false =>
    have hIsAbt : pol.causesBoundaryAbort .abort = true := by
      unfold BoundaryOutcomePolicy.remapsAbort at hR
      dsimp only [BoundaryOutcomePolicy.causesBoundaryAbort]
      exact bool_not_false_eq_true hR
    exact excludesHazard_elim eff pol.causesBoundaryAbort .abort hNoAbt hIsAbt

theorem trapToOption_noAbort_true (Ret : Type) (bid : String)
    (eff : EffectMask) :
    ((trapToOptionPolicy Ret bid).liftEffects eff).noAbort = true := by
  dsimp only [trapToOptionPolicy, BoundaryOutcomePolicy.liftEffects,
    effectMaskExcludesHazard, BoundaryOutcomePolicy.causesBoundaryAbort,
    BoundaryAction.isAbort, effectMaskExcludes]
  cases eff.noUnwind <;> cases eff.noAbort <;> rfl

theorem trapToOption_terminates_false_when_may_abort (Ret : Type) (bid : String)
    (eff : EffectMask) (hMayAbt : eff.noAbort = false) :
    ((trapToOptionPolicy Ret bid).liftEffects eff).terminates = false := by
  dsimp only [trapToOptionPolicy, BoundaryOutcomePolicy.liftEffects,
    effectMaskExcludesHazard, BoundaryOutcomePolicy.causesBoundaryDiverge,
    BoundaryOutcomePolicy.remapsAbort, BoundaryAction.isAbort,
    effectMaskExcludes]
  rw [hMayAbt]
  cases eff.terminates <;> rfl

theorem trapToOption_discharges_effectMaskLe (Ret : Type) (bid : String)
    (callerEff guestEff : EffectMask)
    (hTerm : callerEff.terminates = true →
      guestEff.terminates = true ∧ guestEff.noAbort = true)
    (hUnw : callerEff.noUnwind = true → guestEff.noUnwind = true) :
    boundaryEffectMaskLe callerEff
      ((trapToOptionPolicy Ret bid).liftEffects guestEff) := by
  refine ⟨?_, ?_, fun _ => trapToOption_noAbort_true Ret bid guestEff⟩
  · intro hCT
    have ⟨hGT, hGA⟩ := hTerm hCT
    dsimp only [trapToOptionPolicy, BoundaryOutcomePolicy.liftEffects,
      effectMaskExcludesHazard, BoundaryOutcomePolicy.causesBoundaryDiverge,
      BoundaryOutcomePolicy.remapsAbort, BoundaryAction.isAbort,
      effectMaskExcludes]
    rw [hGT, hGA]; rfl
  · intro hCU
    have hGU := hUnw hCU
    dsimp only [trapToOptionPolicy, BoundaryOutcomePolicy.liftEffects,
      effectMaskExcludesHazard, BoundaryOutcomePolicy.causesBoundaryUnwind,
      BoundaryAction.isUnwind, effectMaskExcludes]
    rw [hGU]
    cases guestEff.noAbort <;> rfl

theorem withTrapToOption_never_aborts {Prog Body Sig Query Ret Mem : Type}
    (bid : String) (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (ep : Prog) (q : Query) (m : Mem) :
    ¬ (withTrapToOption bid M).produces ep q (.aborted m) := by
  intro ⟨out, _, hMap⟩; cases out <;> nomatch hMap

theorem unwindToResult_noUnwind_true (Ret : Type) (bid : String)
    (eff : EffectMask) :
    ((unwindToResultPolicy Ret bid).liftEffects eff).noUnwind = true := by
  dsimp only [unwindToResultPolicy, BoundaryOutcomePolicy.liftEffects,
    effectMaskExcludesHazard, BoundaryOutcomePolicy.causesBoundaryUnwind,
    BoundaryAction.isUnwind, effectMaskExcludes]
  cases eff.noUnwind <;> cases eff.noAbort <;> rfl

theorem unwindToResult_discharges_effectMaskLe (Ret : Type) (bid : String)
    (eff : EffectMask) :
    boundaryEffectMaskLe eff
      ((unwindToResultPolicy Ret bid).liftEffects eff) := by
  refine ⟨?_, fun _ => unwindToResult_noUnwind_true Ret bid eff, ?_⟩
  · intro hTerm
    dsimp only [unwindToResultPolicy, BoundaryOutcomePolicy.liftEffects,
      effectMaskExcludesHazard, BoundaryOutcomePolicy.causesBoundaryDiverge,
      BoundaryOutcomePolicy.remapsAbort, BoundaryAction.isAbort,
      effectMaskExcludes]
    rw [hTerm]
    cases eff.noAbort <;> rfl
  · intro hAbt
    dsimp only [unwindToResultPolicy, BoundaryOutcomePolicy.liftEffects,
      effectMaskExcludesHazard, BoundaryOutcomePolicy.causesBoundaryAbort,
      BoundaryAction.isAbort, effectMaskExcludes]
    rw [hAbt]
    cases eff.noUnwind <;> rfl

theorem withUnwindToResult_never_unwinds {Prog Body Sig Query Ret Mem : Type}
    (bid : String) (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (ep : Prog) (q : Query) (m : Mem) :
    ¬ (withUnwindToResult bid M).produces ep q (.unwound m) := by
  intro ⟨out, _, hMap⟩; cases out <;> nomatch hMap

theorem unwindToAbort_noUnwind_true (Ret : Type) (bid : String)
    (eff : EffectMask) :
    ((unwindToAbortPolicy Ret bid).liftEffects eff).noUnwind = true := by
  dsimp only [unwindToAbortPolicy, BoundaryOutcomePolicy.liftEffects,
    effectMaskExcludesHazard, BoundaryOutcomePolicy.causesBoundaryUnwind,
    BoundaryAction.isUnwind, effectMaskExcludes]
  cases eff.noUnwind <;> cases eff.noAbort <;> rfl

theorem unwindToAbort_discharges_effectMaskLe (Ret : Type) (bid : String)
    (callerEff guestEff : EffectMask)
    (hTerm : callerEff.terminates = true → guestEff.terminates = true)
    (hAbt : callerEff.noAbort = true →
      guestEff.noAbort = true ∧ guestEff.noUnwind = true) :
    boundaryEffectMaskLe callerEff
      ((unwindToAbortPolicy Ret bid).liftEffects guestEff) := by
  refine ⟨?_, fun _ => unwindToAbort_noUnwind_true Ret bid guestEff, ?_⟩
  · intro hCT
    have hGT := hTerm hCT
    dsimp only [unwindToAbortPolicy, BoundaryOutcomePolicy.liftEffects,
      effectMaskExcludesHazard, BoundaryOutcomePolicy.causesBoundaryDiverge,
      BoundaryOutcomePolicy.remapsAbort, BoundaryAction.isAbort,
      effectMaskExcludes]
    rw [hGT]
    cases guestEff.noAbort <;> rfl
  · intro hCA
    have ⟨hGA, hGU⟩ := hAbt hCA
    dsimp only [unwindToAbortPolicy, BoundaryOutcomePolicy.liftEffects,
      effectMaskExcludesHazard, BoundaryOutcomePolicy.causesBoundaryAbort,
      BoundaryAction.isAbort, effectMaskExcludes]
    rw [hGA, hGU]; rfl

theorem withUnwindToAbort_never_unwinds {Prog Body Sig Query Ret Mem : Type}
    (bid : String) (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (ep : Prog) (q : Query) (m : Mem) :
    ¬ (withUnwindToAbort bid M).produces ep q (.unwound m) := by
  intro ⟨out, _, hMap⟩; cases out <;> nomatch hMap

/-! ## 2. Monotone `EpochRegionStore` with Pin Locks -/

/-- Monotone byte-addressed region paired with relocation `epoch` and
`pinCount`. -/
structure EpochRegionStore where
  bytes    : PTree UInt8
  byteLen  : Nat
  epoch    : Nat
  pinCount : Nat

@[expose] def EpochRegionStore.empty (initLen : Nat := 0) : EpochRegionStore :=
  { bytes := PTree.empty, byteLen := initLen, epoch := 0, pinCount := 0 }

/-- Read byte at `idx` (defaulting unset keys in `s.bytes` to `0` within
`idx < s.byteLen`, `none` OOB). -/
@[expose] noncomputable def readRegionByte (s : EpochRegionStore) (idx : Nat) :
    Option UInt8 :=
  match Nat.blt idx s.byteLen with
  | false => none
  | true  => some ((s.bytes.get (natToPos idx)).getD 0)

/-- Write `val` at `idx` when `idx < s.byteLen`. -/
@[expose] noncomputable def writeRegionByte (s : EpochRegionStore)
    (idx : Nat) (val : UInt8) : Option EpochRegionStore :=
  match Nat.blt idx s.byteLen with
  | false => none
  | true  => some { s with bytes := s.bytes.set (natToPos idx) val }

@[expose] def pinRegion (s : EpochRegionStore) : EpochRegionStore :=
  { s with pinCount := s.pinCount + 1 }

@[expose] def unpinRegion (s : EpochRegionStore) : Option EpochRegionStore :=
  match s.pinCount with
  | 0 => none | n + 1 => some { s with pinCount := n }

/-- Grow region capacity by `delta` when `pinCount = 0`, advancing
`byteLen + delta` and `epoch + 1` while preserving existing bytes. -/
@[expose] def growRegion (s : EpochRegionStore) (delta : Nat) :
    Option EpochRegionStore :=
  match Nat.beq s.pinCount 0 with
  | false => none
  | true  => some { s with byteLen := s.byteLen + delta, epoch := s.epoch + 1 }

/-- Offset-addressed guest byte slice `(off, len)`. -/
structure GuestOffsetSlice where
  off : Nat
  len : Nat

@[expose] def GuestOffsetSlice.inBounds (sl : GuestOffsetSlice)
    (s : EpochRegionStore) : Bool :=
  Nat.ble (sl.off + sl.len) s.byteLen

/-- Host base-pointer view bound to a specific `EpochRegionStore.epoch`. -/
structure EpochBoundView where
  bindEpoch : Nat
  off       : Nat
  len       : Nat

@[expose] def EpochBoundView.liveIn (vw : EpochBoundView)
    (s : EpochRegionStore) : Bool :=
  Nat.beq vw.bindEpoch s.epoch && Nat.ble (vw.off + vw.len) s.byteLen

@[expose] def bindEpochView (s : EpochRegionStore) (off len : Nat) :
    Option EpochBoundView :=
  match Nat.ble (off + len) s.byteLen with
  | false => none
  | true  => some { bindEpoch := s.epoch, off := off, len := len }

/-- `growRegion` fails closed (`none`) whenever `s.pinCount ≠ 0`. -/
theorem growRegion_blocked_when_pinned (s : EpochRegionStore) (delta : Nat)
    (hPinned : s.pinCount ≠ 0) : growRegion s delta = none := by
  unfold growRegion
  cases hBeq : Nat.beq s.pinCount 0 with
  | false => rfl
  | true  => exact False.elim (hPinned (nat_eq_of_beq hBeq))

theorem growRegion_pinRegion_none (s : EpochRegionStore) (delta : Nat) :
    growRegion (pinRegion s) delta = none :=
  growRegion_blocked_when_pinned (pinRegion s) delta (Nat.succ_ne_zero _)

/-- Successful `growRegion` proves `pinCount = 0`, advances `byteLen` and
`epoch`, and preserves every existing byte `< s.byteLen`. -/
theorem growRegion_preserves_existing_bytes {s s' : EpochRegionStore}
    {delta : Nat} (hGrow : growRegion s delta = some s') :
    s.pinCount = 0 ∧ s'.byteLen = s.byteLen + delta ∧
    s'.epoch = s.epoch + 1 ∧ s'.pinCount = 0 ∧
    ∀ idx, idx < s.byteLen → readRegionByte s' idx = readRegionByte s idx := by
  unfold growRegion at hGrow
  cases hPin : Nat.beq s.pinCount 0 with
  | false => rw [hPin] at hGrow; nomatch hGrow
  | true =>
    rw [hPin] at hGrow; injection hGrow with hEq
    have hZero : s.pinCount = 0 := nat_eq_of_beq hPin
    rw [← hEq]
    refine ⟨hZero, rfl, rfl, hZero, ?_⟩
    intro idx hLt
    have hLt' : idx < s.byteLen + delta :=
      Nat.lt_of_lt_of_le hLt (Nat.le_add_right s.byteLen delta)
    unfold readRegionByte; dsimp only
    rw [(nat_blt_iff idx (s.byteLen + delta)).mpr hLt',
        (nat_blt_iff idx s.byteLen).mpr hLt]

/-- Offset-addressed `GuestOffsetSlice` ranges survive `growRegion` with
identical bytes, while any cached `EpochBoundView` bound at `s.epoch` is
invalidated (`liveIn = false`). -/
theorem copyInSlice_survives_grow_while_unpinnedView_invalidates
    {s s' : EpochRegionStore} {delta : Nat}
    (sl : GuestOffsetSlice) (vw : EpochBoundView)
    (hSl : sl.inBounds s = true) (hVw : vw.liveIn s = true)
    (hGrow : growRegion s delta = some s') :
    sl.inBounds s' = true ∧
    (∀ k, k < sl.len →
      readRegionByte s' (sl.off + k) = readRegionByte s (sl.off + k)) ∧
    vw.liveIn s' = false := by
  have ⟨_, hLen, hEp, _, hBytes⟩ := growRegion_preserves_existing_bytes hGrow
  have hBound : sl.off + sl.len ≤ s.byteLen := (nat_ble_iff _ _).mp hSl
  have hBound' : sl.off + sl.len ≤ s'.byteLen := by
    rw [hLen]; exact Nat.le_trans hBound (Nat.le_add_right s.byteLen delta)
  have hVwEp : vw.bindEpoch = s.epoch := nat_eq_of_beq (bool_and_left hVw)
  refine ⟨(nat_ble_iff _ _).mpr hBound', ?_, ?_⟩
  · intro k hk
    exact hBytes (sl.off + k)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk sl.off) hBound)
  · unfold EpochBoundView.liveIn; rw [hVwEp, hEp]
    cases hBeq : Nat.beq s.epoch (s.epoch + 1) with
    | false => rfl
    | true =>
      exact False.elim
        (Nat.ne_of_lt (Nat.lt_succ_self s.epoch) (nat_eq_of_beq hBeq))

/-! ## 3. Dynamic `HandleBorrowLedger` (`PTree BorrowState`) -/

/-- Dynamic per-handle borrow state (`RefCell` / FFI object-unwrap discipline).
-/
inductive BorrowState where
  | unborrowed | shared (readers : Nat) | exclusive

@[expose] def BorrowState.isActive : BorrowState → Bool
  | .unborrowed => false | .shared _ => true | .exclusive => true

/-- Canonical radix-trie ledger tracking active handle borrows by `Nat` ID. -/
abbrev HandleBorrowLedger := PTree BorrowState

@[expose] noncomputable def lookupBorrow (l : HandleBorrowLedger) (h : Nat) :
    BorrowState :=
  match l.get (natToPos h) with | none => .unborrowed | some st => st

@[expose] noncomputable def isHandleActive (l : HandleBorrowLedger) (h : Nat) :
    Bool := (lookupBorrow l h).isActive

@[expose] noncomputable def tryAcquireShared (l : HandleBorrowLedger)
    (h : Nat) : Option HandleBorrowLedger :=
  match lookupBorrow l h with
  | .unborrowed => some (l.set (natToPos h) (.shared 1))
  | .shared r   => some (l.set (natToPos h) (.shared (r + 1)))
  | .exclusive  => none

@[expose] noncomputable def tryAcquireExclusive (l : HandleBorrowLedger)
    (h : Nat) : Option HandleBorrowLedger :=
  match lookupBorrow l h with
  | .unborrowed => some (l.set (natToPos h) .exclusive)
  | .shared _   => none
  | .exclusive  => none

@[expose] noncomputable def releaseShared (l : HandleBorrowLedger) (h : Nat) :
    Option HandleBorrowLedger :=
  match lookupBorrow l h with
  | .shared 0       => none
  | .shared 1       => some (l.remove (natToPos h))
  | .shared (k + 2) => some (l.set (natToPos h) (.shared (k + 1)))
  | .unborrowed     => none
  | .exclusive      => none

@[expose] noncomputable def releaseExclusive (l : HandleBorrowLedger)
    (h : Nat) : Option HandleBorrowLedger :=
  match lookupBorrow l h with
  | .exclusive => some (l.remove (natToPos h))
  | .unborrowed => none | .shared _ => none

/-- Atomically acquire exclusive `hMut` and shared `hSh`, rejecting `hMut = hSh`
and any existing borrow conflict. -/
@[expose] noncomputable def tryAcquireExclusiveAndShared
    (l : HandleBorrowLedger) (hMut hSh : Nat) : Option HandleBorrowLedger :=
  match tryAcquireExclusive l hMut with
  | none => none | some l1 => tryAcquireShared l1 hSh

/-- Acquiring exclusive access on `hMut` marks `hMut` `.exclusive`, leaves every
active handle in `l` unchanged, and proves `hMut` disjoint from all active
handles. -/
theorem acquireExclusive_disjoint_from_all_active_handles
    {l l' : HandleBorrowLedger} {hMut : Nat}
    (hAcq : tryAcquireExclusive l hMut = some l') :
    lookupBorrow l' hMut = .exclusive ∧
    ∀ h : Nat, isHandleActive l h = true →
      hMut ≠ h ∧ lookupBorrow l' h = lookupBorrow l h := by
  unfold tryAcquireExclusive at hAcq
  cases hSt : lookupBorrow l hMut with
  | shared _  => rw [hSt] at hAcq; nomatch hAcq
  | exclusive => rw [hSt] at hAcq; nomatch hAcq
  | unborrowed =>
    rw [hSt] at hAcq; injection hAcq with hEq; rw [← hEq]
    refine ⟨by unfold lookupBorrow; rw [ptree_get_set_same], ?_⟩
    intro h hAct
    have hNe : hMut ≠ h := by
      intro hSame; rw [← hSame] at hAct
      unfold isHandleActive at hAct; rw [hSt] at hAct; nomatch hAct
    refine ⟨hNe, ?_⟩
    unfold lookupBorrow
    rw [ptree_get_set_other l (natToPos hMut) (natToPos h) .exclusive
          (fun hp => hNe (natToPos_inj hp))]

/-- Same-handle exclusive-plus-shared acquisition (`hMut = hSh`) returns `none`.
-/
theorem sameHandle_exclusiveAndShared_rejected (l : HandleBorrowLedger)
    (h : Nat) : tryAcquireExclusiveAndShared l h h = none := by
  unfold tryAcquireExclusiveAndShared
  cases hEx : tryAcquireExclusive l h with
  | none => rfl
  | some l1 =>
    dsimp only [tryAcquireShared]
    rw [(acquireExclusive_disjoint_from_all_active_handles hEx).1]

theorem exclusiveAndShared_implies_ne
    {l l' : HandleBorrowLedger} {hMut hSh : Nat}
    (hAcq : tryAcquireExclusiveAndShared l hMut hSh = some l') :
    hMut ≠ hSh := by
  intro hEq
  rw [hEq, sameHandle_exclusiveAndShared_rejected l hSh] at hAcq
  nomatch hAcq

end Anneal.Framework.BoundaryKit

end
