-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.List.Basic
public import Trusted.Framework
public import Trusted.Framework.Instances
public import Trusted.MirSemantics.Boundary

@[expose] public section

namespace Trusted.Framework

open Trusted.MirAst Trusted.MirSemantics

/-!
# Oracle Certificate Interface & `@[reducible]` Compatibility Bridges
(`Trusted.Framework.Bridge`)

1. **Offline Pass-2 oracle certificate (`OracleCertificate`):** Parameterizes
   reference-oracle certification over `forwardSimClaim` and
   `biFaultEquivClaim` propositions so offline Pass-2 correspondence binds
   `MirProfileV1` to `Trusted.Correspondence.CorrespondenceClaim` and
   `Trusted.Correspondence.FaultEquivalenceClaim` without importing
   `vendor/lean-miri` into the runtime Pass-1 bundle. Because those two claim
   parameters are free `Prop` arguments here, `OracleCertificate` carries force
   only when instantiated against concrete Pass-2 correspondence claims.
2. **Model-pinned structured Pass-1 roots (`MirEnvelopeTheoremV1`,
   `MirEnvelopeTheoremV2`) and legacy `@[reducible]` compatibility bridges
   (`CrateEnvelopeTheorem`, `UnitEnvelopeTheorem`, `CrateEnvelopeTheoremV2`,
   `UnitEnvelopeTheoremV2`):** Fixes `ExecutionModel` inside `Trusted.*` to
   `MirProfileV1` or `MirProfileV2` so neither specification nor proof modules
   can substitute a synthetic `ExecutionModel`. Wraps existing `Crate`
   (`Specs`) and `CrateV2` (`SpecsV2`) obligations into `VerificationEnvelope`
   with explicit profile, downstream-stage, scope, raw-pointer aliasing, and
   `rawLegacySpec` gap disclosures, unfolding directly to
   `WellFormed`/`WellFormedV2` and `specs.property` over `(Query, CallerMemory)`
   and proved propositionally equivalent to `CrateTheorem`, `UnitTheorem`,
   `CrateTheoremV2`, and `UnitTheoremV2` in `Anneal.Framework`.
-/

/-- Pass-2 correspondence certificate record associating an `ExecutionModel`'s
declared `oracleGrade` with `forwardSimClaim` and (when `biFaultEquiv`)
`biFaultEquivClaim`, while rejecting `.unbridged` grades fail-closed. Because
`forwardSimClaim` and `biFaultEquivClaim` are free `Prop` parameters, the bare
structure guarantees nothing until a Pass-2 root instantiates them with
concrete correspondence propositions (such as `CorrespondenceClaim` and
`FaultEquivalenceClaim`). -/
structure OracleCertificate {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (grade : OracleGrade)
    (forwardSimClaim : Prop)
    (biFaultEquivClaim : Prop) : Prop where
  grade_eq      : M.oracleGrade = grade
  non_unbridged : ∀ pid : String, grade ≠ .unbridged pid
  forward_sim   : forwardSimClaim
  fault_equiv   : (∃ oid : String, grade = .biFaultEquiv oid) →
                    biFaultEquivClaim

/-- Default disclosed gaps for a legacy whole-crate `Crate` verification. -/
@[reducible] def legacyCrateGaps : List DisclosedGap :=
  .rawLegacySpec :: defaultMirDownstreamGaps

/-- Default disclosed gaps for a legacy selected-unit `Crate` verification. -/
@[reducible] def legacyUnitGaps : List DisclosedGap :=
  .selectedUnitScope :: .rawLegacySpec :: defaultMirDownstreamGaps

/-- Wrap a Profile v1 whole-crate `Crate` into a `MirVerificationEnvelope`. -/
@[reducible] noncomputable def legacyCrateEnvelope (c : Crate) :
    MirVerificationEnvelope :=
  mkLegacyEnvelope
    MirProfileV1
    c.program
    (fun id q => c.specs.safety id q.args)
    c.specs.property
    [.forallSafety]
    legacyCrateGaps

/-- Wrap a Profile v1 selected-unit `Crate` into a `MirVerificationEnvelope`. -/
@[reducible] noncomputable def legacyUnitEnvelope (c : Crate) :
    MirVerificationEnvelope :=
  mkLegacyEnvelope
    MirProfileV1
    c.program
    (fun id q => c.specs.safety id q.args)
    c.specs.property
    [.forallSafety]
    legacyUnitGaps

/-- `@[reducible]` whole-crate envelope obligation equivalent to
`Trusted.MirSemantics.CrateTheorem`. -/
@[reducible] def CrateEnvelopeTheorem (c : Crate) : Prop :=
  c.program.scope = .crate ∧ EnvelopeTheorem (legacyCrateEnvelope c)

/-- `@[reducible]` selected-unit envelope obligation equivalent to
`Trusted.MirSemantics.UnitTheorem`. -/
@[reducible] def UnitEnvelopeTheorem (c : Crate) : Prop :=
  c.program.scope = .unit ∧ EnvelopeTheorem (legacyUnitEnvelope c)

/-- Program-level semantic, thread-isolation, and raw-pointer aliasing gap
disclosures for Profile v2 (`unbridgedSemantics` and
`callerMemoryThreadIsolation` unconditionally, plus `callerRawPtrAliasing`
whenever any body contains a non-fake raw-pointer local, checked via
`bodyHasRawPtrLocalV2`). -/
@[reducible] noncomputable def profileV2ProgramGaps (p : Program) :
    List DisclosedGap :=
  if p.bodies.any bodyHasRawPtrLocalV2 then
    [.unbridgedSemantics "mir_profile_v2",
     .callerMemoryThreadIsolation "mir_profile_v2",
     .callerRawPtrAliasing "mir_profile_v2"]
  else
    [.unbridgedSemantics "mir_profile_v2",
     .callerMemoryThreadIsolation "mir_profile_v2"]

/-- Default disclosed gaps for a legacy Profile v2 whole-crate `CrateV2`
verification. -/
@[reducible] noncomputable def legacyCrateGapsV2 (p : Program) :
    List DisclosedGap :=
  profileV2ProgramGaps p ++ legacyCrateGaps

/-- Default disclosed gaps for a legacy Profile v2 selected-unit `CrateV2`
verification. -/
@[reducible] noncomputable def legacyUnitGapsV2 (p : Program) :
    List DisclosedGap :=
  profileV2ProgramGaps p ++ legacyUnitGaps

/-- Wrap a Profile v2 whole-crate `CrateV2` into a
`MirVerificationEnvelope`. -/
@[reducible] noncomputable def legacyCrateEnvelopeV2 (c : CrateV2) :
    MirVerificationEnvelope :=
  mkLegacyEnvelope
    MirProfileV2
    c.program
    c.specs.safety
    c.specs.property
    [.forallSafety]
    (legacyCrateGapsV2 c.program)

/-- Wrap a Profile v2 selected-unit `CrateV2` into a
`MirVerificationEnvelope`. -/
@[reducible] noncomputable def legacyUnitEnvelopeV2 (c : CrateV2) :
    MirVerificationEnvelope :=
  mkLegacyEnvelope
    MirProfileV2
    c.program
    c.specs.safety
    c.specs.property
    [.forallSafety]
    (legacyUnitGapsV2 c.program)

/-- `@[reducible]` Profile v2 whole-crate envelope obligation equivalent to
`Trusted.MirSemantics.CrateTheoremV2`. -/
@[reducible] def CrateEnvelopeTheoremV2 (c : CrateV2) : Prop :=
  c.program.scope = .crate ∧ EnvelopeTheorem (legacyCrateEnvelopeV2 c)

/-- `@[reducible]` Profile v2 selected-unit envelope obligation equivalent to
`Trusted.MirSemantics.UnitTheoremV2`. -/
@[reducible] def UnitEnvelopeTheoremV2 (c : CrateV2) : Prop :=
  c.program.scope = .unit ∧ EnvelopeTheorem (legacyUnitEnvelopeV2 c)

/-- Model-pinned structured Profile v1 Pass-1 root obligation, fixing
`ExecutionModel` to `MirProfileV1` inside `Trusted.*` so neither specification
nor proof modules can substitute a synthetic `ExecutionModel`. -/
@[reducible] def MirEnvelopeTheoremV1
    (program : Program)
    (entries : List MirVerifiedEntry)
    (stubs : List MirAssumedStub)
    (refutations : List MirRefutationEntry)
    (claimShapes : List ClaimShape)
    (gaps : List DisclosedGap) : Prop :=
  EnvelopeTheorem
    (mkEnvelope MirProfileV1 program entries stubs refutations
      claimShapes gaps)

/-- Model-pinned structured Profile v2 Pass-1 root obligation, fixing
`ExecutionModel` to `MirProfileV2` inside `Trusted.*` so neither specification
nor proof modules can substitute a synthetic `ExecutionModel`. -/
@[reducible] def MirEnvelopeTheoremV2
    (program : Program)
    (entries : List MirVerifiedEntry)
    (stubs : List MirAssumedStub)
    (refutations : List MirRefutationEntry)
    (claimShapes : List ClaimShape)
    (gaps : List DisclosedGap) : Prop :=
  EnvelopeTheorem
    (mkEnvelope MirProfileV2 program entries stubs refutations
      claimShapes gaps)

/-- Noncomputable conjunction of specification obligations (`0` `._unsafe_rec`).
-/
noncomputable def AllSpecLaws : List Prop → Prop
  | [] => True
  | p :: rest => p ∧ AllSpecLaws rest

/-- Profile-unified structured specification bundle
(`TargetRole::Specification`). Program-independent `laws` has no default so
explicit law lists cannot be omitted silently, while `stepBounds` defaults to
`fun _ => []` so `laws` transfers unchanged to future open-crate bundles. -/
structure MirEnvelopeSpec where
  entries     : List MirVerifiedEntry := []
  stubs       : List MirAssumedStub := []
  refutations : List MirRefutationEntry := []
  claimShapes : List ClaimShape
  gaps        : List DisclosedGap
  laws        : List Prop
  stepBounds  : Program → List Prop := fun _ => []

/-- Canonical 2-field bundle (`MirEnvelope.mk Captured.program Spec.specs`). -/
structure MirEnvelope where
  program : Program
  specs   : MirEnvelopeSpec

/-- Select the MIR `ExecutionModel` matching `p.mirProfileVersion`:
`MirProfileV1` for Profile v1 captures (`p.mirProfileVersion = 1`, retaining
Pass-2 `lean-miri` correspondence and intra-crate `.call`/`.sysrootCall`
semantics), and `MirProfileV2` otherwise (where `MirProfileV2.programAdmitted`
enforces `p.mirProfileVersion = 2`, rejecting `0` or `≥ 3` fail-closed). -/
@[reducible] noncomputable def mirEnvelopeModel (p : Program) :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  if Nat.beq p.mirProfileVersion 1 then MirProfileV1 else MirProfileV2

/-- Scope-pinned envelope predicate over `mirEnvelopeModel c.program`
(`.selectedUnitScope` is defense-in-depth alongside `EnvelopeCommonValid` +
`mirProgramIsPartialScope`). -/
@[reducible] def MirEnvelopeHolds
    (scope : VerificationScope) (c : MirEnvelope) : Prop :=
  c.program.scope = scope ∧
  (scope = .unit → .selectedUnitScope ∈ c.specs.gaps) ∧
  EnvelopeTheorem
    (mkEnvelope (mirEnvelopeModel c.program) c.program c.specs.entries
      c.specs.stubs c.specs.refutations c.specs.claimShapes c.specs.gaps) ∧
  AllSpecLaws c.specs.laws ∧
  AllSpecLaws (c.specs.stepBounds c.program)

/-- Model-pinned whole-crate structured Pass-1 root obligation. -/
@[reducible] def CrateMirEnvelopeTheorem : MirEnvelope → Prop :=
  MirEnvelopeHolds .crate

/-- Model-pinned selected-unit structured Pass-1 root obligation. -/
@[reducible] def UnitMirEnvelopeTheorem : MirEnvelope → Prop :=
  MirEnvelopeHolds .unit

/-- Profile v2 value, caller-memory, and entry-argument validity. -/
@[reducible] def SpecValidValV2 (ty : MirTy) (v : Val) (cm : CallerMemory) :=
  checkValV2 v ty = true ∧ validCallerMemory cm = true ∧
  refsStayInCallerMem cm ty v = true ∧
  refsValidInMem (entryMemoryWithCaller cm) ty v = true ∧
  spansPairwiseDisjoint (refAccessSpans ty v) = true
noncomputable def specRefsStayInCallerMemList (cm : CallerMemory) :
    List MirTy → List Val → Bool
  | [], [] => true
  | t :: ts, v :: vs =>
    refsStayInCallerMem cm t v && specRefsStayInCallerMemList cm ts vs
  | _, _ => false
@[reducible] def SpecValidEntryArgsV2 (tys : List MirTy) (vs : List Val)
    (cm : CallerMemory) : Prop :=
  ValidEntryArgsV2 ⟨tys.length, .unit :: tys, [], false, ""⟩ ⟨vs, cm⟩ ∧
  specRefsStayInCallerMemList cm tys vs = true
/-- Ring-0 `Type 0` model view and signature contract realizability laws. -/
structure ModelView (M : Type) : Type where
  ty : MirTy
  dec : Val → CallerMemory → Option M
  inv : M → Prop
  totalDec : Bool
@[reducible] noncomputable def ModelView.decodeAt {M : Type} (V : ModelView M)
    (v : Val) (cm : CallerMemory) : Option M :=
  if checkValV2 v V.ty then V.dec v cm else none
def ModelLawMulti {M : Type} (V : ModelView M) : Prop :=
  (∃ cm v₁ m₁ v₂ m₂, SpecValidValV2 V.ty v₁ cm ∧ V.decodeAt v₁ cm = some m₁ ∧
    V.inv m₁ ∧ SpecValidValV2 V.ty v₂ cm ∧ V.decodeAt v₂ cm = some m₂ ∧
    V.inv m₂ ∧ m₁ ≠ m₂) ∧
  ((!(tyHasRefV2 V.ty || tyHasRawPtrV2 V.ty) = true) →
    ∀ v cm₁ cm₂, V.decodeAt v cm₁ = V.decodeAt v cm₂) ∧
  (V.totalDec = true → ∀ v cm, SpecValidValV2 V.ty v cm →
    ∃ m, V.decodeAt v cm = some m)
def ModelLawSingleton {M : Type} (V : ModelView M) : Prop :=
  (∃ cm v m, SpecValidValV2 V.ty v cm ∧ V.decodeAt v cm = some m ∧ V.inv m) ∧
  (∀ cm₁ v₁ m₁ cm₂ v₂ m₂, SpecValidValV2 V.ty v₁ cm₁ →
    V.decodeAt v₁ cm₁ = some m₁ → V.inv m₁ → SpecValidValV2 V.ty v₂ cm₂ →
    V.decodeAt v₂ cm₂ = some m₂ → V.inv m₂ → m₁ = m₂ ∧
      ((∃ ld, layoutOfTyV2 V.ty = some ld ∧ ld.size = 0) ∨ v₁ = v₂)) ∧
  (V.totalDec = true → ∀ v cm, SpecValidValV2 V.ty v cm →
    ∃ m, V.decodeAt v cm = some m)
def ModelLawEmpty {M : Type} (V : ModelView M) : Prop :=
  (∀ v cm, ¬ SpecValidValV2 V.ty v cm) ∧ (∀ m : M, ¬ V.inv m)
def SigStubRealizableV2 (sig : MirSignature)
    (c : FnContract Query Val CallerMemory) : Prop :=
  ∀ q : Query, SpecValidEntryArgsV2 sig.params q.args q.callerMem →
    c.effectiveBehaviorPre sig.isUnsafe q → c.effects.terminates = false ∨
    (∃ r m, SpecValidValV2 sig.ret r m ∧ c.postReturn q r m) ∨
    (c.effects.noUnwind = false ∧ ∃ m, validCallerMemory m = true ∧
      c.postUnwind q m) ∨
    (c.effects.noAbort = false ∧ ∃ m, validCallerMemory m = true ∧
      c.postAbort q m)

end Trusted.Framework

namespace Trusted

/-- Top-level model-pinned structured Profile v1 envelope obligation alias. -/
abbrev MirEnvelopeTheoremV1 :=
  Trusted.Framework.MirEnvelopeTheoremV1

/-- Top-level model-pinned structured Profile v2 envelope obligation alias. -/
abbrev MirEnvelopeTheoremV2 :=
  Trusted.Framework.MirEnvelopeTheoremV2

/-- Top-level `@[reducible]` whole-crate envelope obligation alias. -/
abbrev CrateEnvelopeTheorem :=
  Trusted.Framework.CrateEnvelopeTheorem

/-- Top-level `@[reducible]` selected-unit envelope obligation alias. -/
abbrev UnitEnvelopeTheorem :=
  Trusted.Framework.UnitEnvelopeTheorem

/-- Top-level `@[reducible]` Profile v2 whole-crate envelope obligation
alias. -/
abbrev CrateEnvelopeTheoremV2 :=
  Trusted.Framework.CrateEnvelopeTheoremV2

/-- Top-level `@[reducible]` Profile v2 selected-unit envelope obligation
alias. -/
abbrev UnitEnvelopeTheoremV2 :=
  Trusted.Framework.UnitEnvelopeTheoremV2

end Trusted

end
