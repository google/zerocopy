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
public import Anneal.InitLemmas
public import Anneal.Framework.StepWp

public section

/-!
# Multi-Hop DAG Linking, Outcome Totality, and Zero-Rewrite Graduation
(`Anneal.Framework.ExtensibleLink`)

Zero-TCB Pass-1 proof combinators over `Trusted.Framework` and
`Anneal.Framework.StepWp` supporting multi-language linking, non-stuck
execution-model totality, and post-support extension graduation without
modifying `anneal/trusted/`:

1. **Orthogonal Scope vs. Extension Ledger (`isBoundaryAssumption`,
   `ExtPluginDisclosure`, `ConeDisclosed`, `ConeExactDisclosed`,
   `classifyExtVerdict`, `cone_graduation_upgrades_verdict`):** Separates
   built-in Ring-0 scope and profile disclosures (`selectedUnitScope`,
   `unbridgedSemantics`, `unverifiedDownstream`) from external-callee and
   out-of-tree plugin assumptions (`cone_completeness_prevents_core_spoofing`,
   `core_scope_disclosures_preserve_core_verified`,
   `cone_graduation_blocked_by_ext_gate`).
2. **Non-Stuck Semantics Guard (`ModelTotal`):** Requires every well-formed
   non-external entry query in an `ExecutionModel` to either produce a terminal
   outcome or diverge, ruling out vacuous `postReturn := False` proofs caused by
   missing small-step transition branches
   (`modelTotal_blocks_false_post_entry`).
3. **Rank-Ordered Multi-Hop DAG Linking (`ExtSimConv`, `ExtStubDischarged`,
   `NodeBackedByEnvelope`, `EdgeBackedBySimConv`, `ThreeHopLinkedEnvelopes`):**
   Couples `ModelTotal` `EnvelopeTheorem` nodes and safety-admissible ABI
   simulation discharges along strictly forward topological edges
   (`callerIdx < calleeIdx`) with base-link caller/callee side conditions
   (`refsA = []`, `ClaimShape.existsWitness ∉ shapesA`, transitive callee
   claim-shape licensing and `claimShapeGaps` disclosure, rejection of
   model/shape-forced callee gaps, and constructive stub non-vacuity) and
   per-node localized `.assumedExternalCallee` erasure
   (`no_mutual_discharge_cycle`,
   `extStubDischarged_blocked_of_related_callee_behaviorPre_false`,
   `extStubDischarged_blocked_of_safetyOnly_invalid_return`,
   `edgeBackedBySimConv_witnesses_callee_execution`,
   `edgeBackedBySimConv_blocks_impossible_callee`,
   `dagLinkedEnvelope_edge_prevents_core_verified`,
   `dagLinkedEnvelope_callee_gap_never_core_verified`,
   `threeHopLinkedEnvelopes_to_dag`).
4. **Zero-Rewrite Graduation (`InPlaceCertGate`,
   `inPlaceCertGate_certCut_sound`, `ModelContains`, `EnvelopeModelRefines`,
   `graduate_envelope_zero_rewrite`):**
   Discharges operations via bounded `BoolCertCut` witnesses and transports
   proved `BodySatisfiesEntry` and `EnvelopeTheorem` claims from `M_ext` to a
   refining `M_core` (once `M_core` supports the target program) with zero edits
   to authored specifications.

Every recursive helper uses `List.foldr` (`0` `._unsafe_rec`), exhaustive
constructor matching (`0` `_sparseCasesOn`), and at most `propext`.
-/

namespace Anneal.Framework.ExtensibleLink

open Trusted.Framework Anneal.InitLemmas Anneal.Framework.StepWp

private theorem mem_append_left {α : Type} {x : α} :
    ∀ {l1 l2 : List α}, x ∈ l1 → x ∈ l1 ++ l2
  | [], _, h => by cases h
  | _ :: _, _, h => by
    cases h with
    | head _ => exact List.Mem.head _
    | tail _ hTl => exact List.Mem.tail _ (mem_append_left hTl)

private theorem mem_append_right {α : Type} {x : α} :
    ∀ (l1 : List α) {l2 : List α}, x ∈ l2 → x ∈ l1 ++ l2
  | [], _, h => h
  | _ :: tl, _, h => List.Mem.tail _ (mem_append_right tl h)

private theorem mem_of_mem_append {α : Type} {x : α} :
    ∀ {l1 l2 : List α}, x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
    cases h with
    | head _ => exact Or.inl (List.Mem.head _)
    | tail _ hTl =>
      cases mem_of_mem_append hTl with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

/-! ## 1. Orthogonal Scope vs. Extension Verdict Classification -/

/-- Extension category tag for out-of-tree semantic cartridges and adapters. -/
inductive ExtPluginKind where
  | opPlug
  | executionModel
  | simConv
  | captureAdapter

/-- Out-of-tree extension plugin record pairing extension category, stable ID,
and transitive dependency-cone SHA-256 digest. -/
structure ExtPluginDisclosure where
  kind       : ExtPluginKind
  extId      : String
  coneSha256 : String

/-- Six-way dependency-cone origin tag extending the five standard Anneal
origins (`foundation`, `model`, `capture`, `specification`, `proof`) with a
Pass-1 `.extensionModel` tag for out-of-tree semantic cartridges. -/
inductive OriginTag where
  | foundation
  | model
  | capture
  | specification
  | extensionModel (extId : String) (coneSha256 : String)
  | proof

/-- Exhaustive 9-arm classifier distinguishing Ring-0 scope/profile disclosures
(`false`) from boundary assumptions requiring `verifiedWithExtensions` (`true`).
-/
@[expose] def isBoundaryAssumption : DisclosedGap → Bool
  | .unbridgedSemantics _          => false
  | .callerRawPtrAliasing _        => false
  | .callerMemoryThreadIsolation _ => false
  | .configuredReferenceScope _    => false
  | .assumedExternalCallee _       => true
  | .waivedInhabitation _          => true
  | .selectedUnitScope             => false
  | .rawLegacySpec                 => false
  | .unverifiedDownstream _        => false

/-- Return `true` iff `gaps` contains at least one `isBoundaryAssumption` entry
(`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def hasBoundaryAssumption (gaps : List DisclosedGap) : Bool :=
  List.foldr (fun g acc => isBoundaryAssumption g || acc) false gaps

/-- Three-tier verification verdict separating operational run taint (`tainted`)
from clean core proofs (`coreVerified`) and clean extension-backed proofs
(`verifiedWithExtensions`). -/
inductive ExtVerdict where
  | coreVerified
  | verifiedWithExtensions
  | tainted

/-- Classify a verification run from operational taint, Ring-0 `DisclosedGap`
entries, and out-of-tree `ExtPluginDisclosure` records. -/
@[expose] def classifyExtVerdict (taintedRun : Bool)
    (gaps : List DisclosedGap)
    (extPlugins : List ExtPluginDisclosure) : ExtVerdict :=
  match taintedRun with
  | true => .tainted
  | false =>
    match hasBoundaryAssumption gaps || !extPlugins.isEmpty with
    | false => .coreVerified
    | true => .verifiedWithExtensions

/-- Cone-to-ledger completeness (`cone → extPlugins`): every
`OriginTag.extensionModel` in `cone` is disclosed in `extPlugins`. -/
@[expose] def ConeDisclosed (cone : List OriginTag)
    (extPlugins : List ExtPluginDisclosure) : Prop :=
  ∀ extId sha,
    OriginTag.extensionModel extId sha ∈ cone →
    ∃ k, { kind := k, extId := extId, coneSha256 := sha } ∈ extPlugins

/-- Ledger-to-cone soundness (`extPlugins → cone`): every disclosure record in
`extPlugins` is backed by an `OriginTag.extensionModel` entry in `cone`. -/
@[expose] def LedgerBackedByCone (cone : List OriginTag)
    (extPlugins : List ExtPluginDisclosure) : Prop :=
  ∀ p : ExtPluginDisclosure,
    p ∈ extPlugins →
    OriginTag.extensionModel p.extId p.coneSha256 ∈ cone

/-- Bidirectional cone-to-ledger correspondence (`cone ↔ extPlugins`). -/
@[expose] def ConeExactDisclosed (cone : List OriginTag)
    (extPlugins : List ExtPluginDisclosure) : Prop :=
  ConeDisclosed cone extPlugins ∧ LedgerBackedByCone cone extPlugins

/-- Return `true` iff `tag` is `OriginTag.extensionModel` (exhaustive 6-arm
match, `0` `_sparseCasesOn`). -/
@[expose] def isExtensionOrigin : OriginTag → Bool
  | .foundation         => false
  | .model              => false
  | .capture            => false
  | .specification      => false
  | .extensionModel _ _ => true
  | .proof              => false

/-- Return `true` iff `cone` contains any `OriginTag.extensionModel` tag
(`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def coneHasExtension (cone : List OriginTag) : Bool :=
  List.foldr (fun t acc => isExtensionOrigin t || acc) false cone

/-- Splice `replacementCone` in place of every
`OriginTag.extensionModel targetId targetSha` occurrence in `cone`
(`List.foldr`, `0` `._unsafe_rec`, exhaustive 6-arm match). -/
@[expose] def spliceExtOriginCone (targetId targetSha : String)
    (replacementCone cone : List OriginTag) : List OriginTag :=
  List.foldr
    (fun t acc =>
      match t with
      | .foundation => .foundation :: acc
      | .model => .model :: acc
      | .capture => .capture :: acc
      | .specification => .specification :: acc
      | .extensionModel id sha =>
        match (id == targetId) && (sha == targetSha) with
        | true => replacementCone ++ acc
        | false => .extensionModel id sha :: acc
      | .proof => .proof :: acc)
    [] cone

/-- Erase disclosures matching `(targetId, targetSha)` from `extPlugins`
(`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def eraseGraduatedPlugin (targetId targetSha : String)
    (extPlugins : List ExtPluginDisclosure) : List ExtPluginDisclosure :=
  List.foldr
    (fun p acc =>
      match (p.extId == targetId) && (p.coneSha256 == targetSha) with
      | true => acc
      | false => p :: acc)
    [] extPlugins

theorem hasBoundaryAssumption_of_mem :
    ∀ {gaps : List DisclosedGap} {g : DisclosedGap},
      g ∈ gaps → isBoundaryAssumption g = true →
      hasBoundaryAssumption gaps = true
  | [], _, hMem, _ => by cases hMem
  | hd :: tl, _, hMem, hB => by
    change (isBoundaryAssumption hd || hasBoundaryAssumption tl) = true
    cases hMem with
    | head _ =>
      rw [hB]
      rfl
    | tail _ hTl =>
      rw [hasBoundaryAssumption_of_mem hTl hB]
      cases isBoundaryAssumption hd with
      | true => rfl
      | false => rfl

theorem extPlugins_nonEmpty_of_mem :
    ∀ {ps : List ExtPluginDisclosure} {p : ExtPluginDisclosure},
      p ∈ ps → (!ps.isEmpty) = true
  | [], _, hMem => by cases hMem
  | _ :: _, _, _ => rfl

theorem coneHasExtension_of_mem :
    ∀ {cone : List OriginTag} {extId sha : String},
      OriginTag.extensionModel extId sha ∈ cone →
      coneHasExtension cone = true
  | [], _, _, hMem => by cases hMem
  | hd :: tl, _, _, hMem => by
    change (isExtensionOrigin hd || coneHasExtension tl) = true
    cases hMem with
    | head _ => rfl
    | tail _ hTl =>
      rw [coneHasExtension_of_mem hTl]
      cases isExtensionOrigin hd with
      | true => rfl
      | false => rfl

theorem extPlugins_empty_of_coreCone {cone : List OriginTag}
    {extPlugins : List ExtPluginDisclosure}
    (hCore : coneHasExtension cone = false)
    (hBack : LedgerBackedByCone cone extPlugins) :
    extPlugins = [] := by
  cases extPlugins with
  | nil => rfl
  | cons p _ =>
    have hExt := coneHasExtension_of_mem (hBack p (List.Mem.head _))
    rw [hCore] at hExt
    cases hExt

/-- Any dependency cone touching `OriginTag.extensionModel` under
`ConeDisclosed` can never be classified `.coreVerified`. -/
theorem cone_completeness_prevents_core_spoofing (taintedRun : Bool)
    (cone : List OriginTag) (gaps : List DisclosedGap)
    (extPlugins : List ExtPluginDisclosure) (extId sha : String)
    (hInCone : OriginTag.extensionModel extId sha ∈ cone)
    (hComplete : ConeDisclosed cone extPlugins) :
    classifyExtVerdict taintedRun gaps extPlugins ≠ .coreVerified := by
  have ⟨_, hMem⟩ := hComplete extId sha hInCone
  have hNonEmpty : (!extPlugins.isEmpty) = true :=
    extPlugins_nonEmpty_of_mem hMem
  cases taintedRun with
  | true => intro h; cases h
  | false =>
    dsimp only [classifyExtVerdict]
    rw [hNonEmpty]
    cases hasBoundaryAssumption gaps with
    | true => intro h; cases h
    | false => intro h; cases h

/-- Any undischarged `.assumedExternalCallee` or `.waivedInhabitation` gap
prevents `.coreVerified`. -/
theorem boundary_gap_prevents_core_verified (taintedRun : Bool)
    (gaps : List DisclosedGap) (extPlugins : List ExtPluginDisclosure)
    (g : DisclosedGap) (hMem : g ∈ gaps)
    (hBound : isBoundaryAssumption g = true) :
    classifyExtVerdict taintedRun gaps extPlugins ≠ .coreVerified := by
  have hHas : hasBoundaryAssumption gaps = true :=
    hasBoundaryAssumption_of_mem hMem hBound
  cases taintedRun with
  | true => intro h; cases h
  | false =>
    dsimp only [classifyExtVerdict]
    rw [hHas]
    intro h
    cases h

/-- Standard Ring-0 scope and profile disclosures (`selectedUnitScope`,
`unbridgedSemantics`, `unverifiedDownstream`) preserve `.coreVerified` when no
extension plugins or boundary assumptions are present. -/
theorem core_scope_disclosures_preserve_core_verified
    (profileId stage : String) :
    classifyExtVerdict false
      [ .selectedUnitScope,
        .unbridgedSemantics profileId,
        .unverifiedDownstream stage ]
      [] = .coreVerified :=
  rfl

theorem mem_spliceExtOriginCone_of_inReplacement
    {targetId targetSha : String} {replacementCone : List OriginTag}
    {t : OriginTag} :
    ∀ {preCone : List OriginTag},
      OriginTag.extensionModel targetId targetSha ∈ preCone →
      t ∈ replacementCone →
      t ∈ spliceExtOriginCone targetId targetSha replacementCone preCone
  | [], hIn, _ => by cases hIn
  | hd :: _, hIn, hRep => by
    cases hIn with
    | head _ =>
      dsimp only [spliceExtOriginCone, List.foldr]
      have hId : (targetId == targetId) = true := decide_eq_true rfl
      have hSha : (targetSha == targetSha) = true := decide_eq_true rfl
      rw [hId, hSha]
      exact mem_append_left hRep
    | tail _ hTl =>
      have ih := mem_spliceExtOriginCone_of_inReplacement hTl hRep
      cases hd with
      | foundation => exact List.Mem.tail _ ih
      | model => exact List.Mem.tail _ ih
      | capture => exact List.Mem.tail _ ih
      | specification => exact List.Mem.tail _ ih
      | proof => exact List.Mem.tail _ ih
      | extensionModel id0 sha0 =>
        dsimp only [spliceExtOriginCone, List.foldr]
        cases (id0 == targetId) && (sha0 == targetSha) with
        | true => exact mem_append_right replacementCone ih
        | false => exact List.Mem.tail _ ih

private theorem ext_mem_pre_of_mem_splice
    {targetId targetSha id sha : String}
    {replacementCone : List OriginTag}
    (hCore : coneHasExtension replacementCone = false) :
    ∀ {preCone : List OriginTag},
      OriginTag.extensionModel id sha ∈
        spliceExtOriginCone targetId targetSha replacementCone preCone →
      OriginTag.extensionModel id sha ∈ preCone ∧
        ((id == targetId) && (sha == targetSha)) = false
  | [], hMem => by cases hMem
  | hd :: _, hMem => by
    cases hd with
    | foundation =>
      cases hMem with
      | tail _ hTl =>
        have ⟨hP, hNe⟩ := ext_mem_pre_of_mem_splice hCore hTl
        exact ⟨List.Mem.tail _ hP, hNe⟩
    | model =>
      cases hMem with
      | tail _ hTl =>
        have ⟨hP, hNe⟩ := ext_mem_pre_of_mem_splice hCore hTl
        exact ⟨List.Mem.tail _ hP, hNe⟩
    | capture =>
      cases hMem with
      | tail _ hTl =>
        have ⟨hP, hNe⟩ := ext_mem_pre_of_mem_splice hCore hTl
        exact ⟨List.Mem.tail _ hP, hNe⟩
    | specification =>
      cases hMem with
      | tail _ hTl =>
        have ⟨hP, hNe⟩ := ext_mem_pre_of_mem_splice hCore hTl
        exact ⟨List.Mem.tail _ hP, hNe⟩
    | proof =>
      cases hMem with
      | tail _ hTl =>
        have ⟨hP, hNe⟩ := ext_mem_pre_of_mem_splice hCore hTl
        exact ⟨List.Mem.tail _ hP, hNe⟩
    | extensionModel id0 sha0 =>
      dsimp only [spliceExtOriginCone, List.foldr] at hMem
      cases hEq : (id0 == targetId) && (sha0 == targetSha) with
      | true =>
        rw [hEq] at hMem
        cases mem_of_mem_append hMem with
        | inl hInRep =>
          have hExt := coneHasExtension_of_mem hInRep
          rw [hCore] at hExt
          cases hExt
        | inr hInRest =>
          have ⟨hP, hNe⟩ := ext_mem_pre_of_mem_splice hCore hInRest
          exact ⟨List.Mem.tail _ hP, hNe⟩
      | false =>
        rw [hEq] at hMem
        cases hMem with
        | head _ => exact ⟨List.Mem.head _, hEq⟩
        | tail _ hTl =>
          have ⟨hP, hNe⟩ := ext_mem_pre_of_mem_splice hCore hTl
          exact ⟨List.Mem.tail _ hP, hNe⟩

private theorem ext_mem_splice_of_ne
    {targetId targetSha id sha : String}
    (replacementCone : List OriginTag)
    (hNe : ((id == targetId) && (sha == targetSha)) = false) :
    ∀ {preCone : List OriginTag},
      OriginTag.extensionModel id sha ∈ preCone →
      OriginTag.extensionModel id sha ∈
        spliceExtOriginCone targetId targetSha replacementCone preCone
  | [], hMem => by cases hMem
  | hd :: _, hMem => by
    cases hMem with
    | head _ =>
      dsimp only [spliceExtOriginCone, List.foldr]
      rw [hNe]
      exact List.Mem.head _
    | tail _ hTl =>
      have ih := ext_mem_splice_of_ne replacementCone hNe hTl
      cases hd with
      | foundation => exact List.Mem.tail _ ih
      | model => exact List.Mem.tail _ ih
      | capture => exact List.Mem.tail _ ih
      | specification => exact List.Mem.tail _ ih
      | proof => exact List.Mem.tail _ ih
      | extensionModel id0 sha0 =>
        dsimp only [spliceExtOriginCone, List.foldr]
        cases (id0 == targetId) && (sha0 == targetSha) with
        | true => exact mem_append_right replacementCone ih
        | false => exact List.Mem.tail _ ih

private theorem mem_eraseGraduatedPlugin_of_ne
    {targetId targetSha : String} {p : ExtPluginDisclosure}
    (hNe : ((p.extId == targetId) && (p.coneSha256 == targetSha)) = false) :
    ∀ {ps : List ExtPluginDisclosure},
      p ∈ ps →
      p ∈ eraseGraduatedPlugin targetId targetSha ps
  | [], hMem => by cases hMem
  | hd :: _, hMem => by
    cases hMem with
    | head _ =>
      dsimp only [eraseGraduatedPlugin, List.foldr]
      rw [hNe]
      exact List.Mem.head _
    | tail _ hTl =>
      have ih := mem_eraseGraduatedPlugin_of_ne hNe hTl
      dsimp only [eraseGraduatedPlugin, List.foldr]
      cases (hd.extId == targetId) && (hd.coneSha256 == targetSha) with
      | true => exact ih
      | false => exact List.Mem.tail _ ih

private theorem mem_pre_of_mem_eraseGraduatedPlugin
    {targetId targetSha : String} {p : ExtPluginDisclosure} :
    ∀ {ps : List ExtPluginDisclosure},
      p ∈ eraseGraduatedPlugin targetId targetSha ps →
      p ∈ ps ∧ ((p.extId == targetId) && (p.coneSha256 == targetSha)) = false
  | [], hMem => by cases hMem
  | hd :: _, hMem => by
    dsimp only [eraseGraduatedPlugin, List.foldr] at hMem
    cases hEq : (hd.extId == targetId) && (hd.coneSha256 == targetSha) with
    | true =>
      rw [hEq] at hMem
      have ⟨hP, hNe⟩ := mem_pre_of_mem_eraseGraduatedPlugin hMem
      exact ⟨List.Mem.tail _ hP, hNe⟩
    | false =>
      rw [hEq] at hMem
      cases hMem with
      | head _ => exact ⟨List.Mem.head _, hEq⟩
      | tail _ hTl =>
        have ⟨hP, hNe⟩ := mem_pre_of_mem_eraseGraduatedPlugin hTl
        exact ⟨List.Mem.tail _ hP, hNe⟩

/-- Splicing a core-only `replacementCone` (`coneHasExtension = false`) in place
of `(targetId, targetSha)` preserves bidirectional `ConeExactDisclosed` under
`eraseGraduatedPlugin`. -/
theorem spliceExtOriginCone_preserves_coneExactDisclosed
    (targetId targetSha : String)
    {preCone replacementCone : List OriginTag}
    {prePlugins : List ExtPluginDisclosure}
    (hExact : ConeExactDisclosed preCone prePlugins)
    (hCore : coneHasExtension replacementCone = false) :
    ConeExactDisclosed
      (spliceExtOriginCone targetId targetSha replacementCone preCone)
      (eraseGraduatedPlugin targetId targetSha prePlugins) := by
  refine ⟨?_, ?_⟩
  · intro id sha hInPost
    have ⟨hInPre, hNe⟩ := ext_mem_pre_of_mem_splice hCore hInPost
    have ⟨k, hInPlugins⟩ := hExact.1 id sha hInPre
    exact ⟨k, mem_eraseGraduatedPlugin_of_ne hNe hInPlugins⟩
  · intro p hInPostPlugins
    have ⟨hInPrePlugins, hNe⟩ :=
      mem_pre_of_mem_eraseGraduatedPlugin hInPostPlugins
    exact ext_mem_splice_of_ne replacementCone hNe (hExact.2 p hInPrePlugins)

/-! ## 2. Outcome Totality (`ModelTotal`) and Anti-Vacuity Guards -/

/-- Outcome-completeness obligation for an `ExecutionModel`: every admitted,
non-external body invoked on a valid, well-formed entry query must either
produce at least one `TerminalOutcome` or diverge. -/
@[expose] def ModelTotal {Prog Body Sig Query Ret Mem : Type}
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

/-- Impossible total contract (`terminates`, `noUnwind`, `noAbort`, and
`postReturn := False`) used to test vacuity resistance. -/
@[expose] def impossibleTotalContract (Query Ret Mem : Type) :
    FnContract Query Ret Mem where
  safetyPre   := fun _ => True
  behaviorPre := fun _ => True
  postReturn  := fun _ _ _ => False
  postUnwind  := fun _ _ => False
  postAbort   := fun _ _ => False
  effects     := { terminates := true, noUnwind := true, noAbort := true }

/-- Under `ModelTotal`, no admitted non-external body with an inhabited
`entryDom` can satisfy `impossibleTotalContract`. -/
theorem modelTotal_blocks_false_post_entry
    {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog) (defId : Nat) (gaps : List DisclosedGap)
    (body : Body) (q0 : Query)
    (e : VerifiedEntry Sig Query Ret Mem)
    (hTot : ModelTotal M)
    (hProgAdm : M.programAdmitted prog = true)
    (hAt : M.bodyAt prog defId = some body)
    (hBodyAdm : M.bodyAdmitted prog body = true)
    (hDom : M.entryDom body q0)
    (hCon : e.contract = impossibleTotalContract Query Ret Mem)
    (hSat : BodySatisfiesEntry M prog defId gaps body e) :
    False := by
  have hNotExt : M.bodyIsExternal body = false := hSat.1
  have hSafe0 : e.contract.effectiveSafetyPre (M.bodyIsUnsafe body) q0 := by
    rw [hCon]
    exact fun _ => True.intro
  have hBeh0 : e.contract.effectiveBehaviorPre (M.bodyIsUnsafe body) q0 := by
    rw [hCon]
    exact ⟨fun _ => True.intro, True.intro⟩
  have hWf : M.wellFormed (M.execForBody prog defId) q0 :=
    hSat.2.2.2.2.1 q0 hDom hSafe0
  have hBeh := hSat.2.2.2.2.2.1 q0 hDom hBeh0
  cases hTot prog defId body q0 hProgAdm hAt hBodyAdm hNotExt hDom hWf with
  | inr hDiv =>
    have hTermTrue : e.contract.effects.terminates = true := by
      rw [hCon]
      rfl
    exact hBeh.1 hTermTrue hDiv
  | inl hProd =>
    cases hProd with
    | intro out hOut =>
      cases out with
      | returned r m =>
        have hPost := (hBeh.2.1 r m hOut).2
        rw [hCon] at hPost
        exact hPost
      | unwound m =>
        have hUnw := (hBeh.2.2.1 m hOut).2.1
        rw [hCon] at hUnw
        cases hUnw
      | aborted m =>
        have hAbt := (hBeh.2.2.2 m hOut).2.1
        rw [hCon] at hAbt
        cases hAbt

/-- Envelope-level corollary: `ModelTotal` blocks any `EnvelopeTheorem`
containing an `impossibleTotalContract` entry on an inhabited `entryDom`. -/
theorem modelTotal_blocks_false_post_envelope
    {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog)
    (entries : List (VerifiedEntry Sig Query Ret Mem))
    (stubs : List (AssumedStub Sig Query Ret Mem))
    (refs : List (RefutationEntry Sig Query))
    (shapes : List ClaimShape)
    (gaps : List DisclosedGap)
    (e : VerifiedEntry Sig Query Ret Mem)
    (hTot : ModelTotal M)
    (hMem : e ∈ entries)
    (hCon : e.contract = impossibleTotalContract Query Ret Mem)
    (hInh : ∀ defId body,
      M.bodyAt prog defId = some body →
      M.bodyIdentity body = e.identity →
      ∃ q0, M.entryDom body q0) :
    ¬ EnvelopeTheorem (mkEnvelope M prog entries stubs refs shapes gaps) := by
  intro hEnv
  have hCommon := hEnv.1
  have hProgAdm : M.programAdmitted prog = true := hCommon.2.1
  have hBodiesAdm := hCommon.2.2.1
  have ⟨defId, body, hAt, hSat⟩ := hEnv.2.2.2.1 e hMem
  have ⟨q0, hDom⟩ := hInh defId body hAt hSat.2.1
  exact modelTotal_blocks_false_post_entry M prog defId gaps body q0 e hTot
    hProgAdm hAt (hBodiesAdm defId body hAt) hDom hCon hSat

/-! ## 3. Language-Parametric ABI Simulation and Coupled DAG Linking -/

/-- Product lattice order on `EffectMask` (`m1 ≤ m2` iff `m2` guarantees every
effect restriction guaranteed by `m1`).

Defined directly over `Trusted.Framework.EffectMask` (matching
`Anneal.Framework.effectMaskLe` definitionally) so `ExtensibleLink` stays
language-agnostic without importing MIR-coupled `Anneal.Framework`. -/
@[expose] def effectMaskLe (m1 m2 : EffectMask) : Prop :=
  (m1.terminates = true → m2.terminates = true) ∧
  (m1.noUnwind = true → m2.noUnwind = true) ∧
  (m1.noAbort = true → m2.noAbort = true)

/-- Frame-parametric cross-language ABI simulation convention relating a caller
stub profile `(SigA, QA, RA, MA)` to a verified callee profile
`(SigB, QB, RB, MB)`.

Unlike Ring-0 `Trusted.Framework.SimConv` (pinned inside `Trusted.*` for
`CrossLangLinkedTheorem`), `ExtSimConv` is a Pass-1 extension convention
(`ExtPluginKind.simConv`). Every `DagLinkEdge` discharged via `ExtSimConv`
records `{ kind := .simConv, extId := sim.extId, coneSha256 := sim.coneSha256 }`
in `effectivePlugins` (`dagEdgeSimPlugins`), ensuring `classifyExtVerdict`
yields `.verifiedWithExtensions` (`≠ .coreVerified`) until the convention is
graduated into `Trusted.*`. -/
structure ExtSimConv (SigA QA RA MA SigB QB RB MB Frame : Type) where
  extId      : String
  coneSha256 : String
  abiCompat  : SigA → SigB → Bool
  relQuery   : Frame → QA → QB → Prop
  relReturn  : Frame → RB → MB → RA → MA → Prop
  relUnwind  : Frame → MB → MA → Prop
  relAbort   : Frame → MB → MA → Prop

/-- Demonic cross-language stub-discharge judgment proving that verified callee
entry `e` refines caller stub `s` under simulation convention `sim`
(matching `Trusted.Framework.StubDischargedByVerifiedCallee` 1-for-1):
1. Identical symbol identities (`s.identity = e.identity`);
2. Compatible calling-convention signatures
   (`sim.abiCompat s.sig e.sig = true`);
3. Monotonic effect guarantees
   (`effectMaskLe s.contract.effects e.contract.effects`); and
4. Demonic safety and behavioral transfer: every valid caller query `qa`
   satisfying `s.contract.effectiveSafetyPre` relates to at least one callee
   query, and every related `(frame, qb)` satisfies `calleeEntryDom qb` and
   `e.contract.effectiveBehaviorPre` (so `BodySatisfiesEntry` enforces callee
   fault-freedom, `terminates`/`noUnwind`/`noAbort` bounds, and outcome validity
   even on safety-only calls outside `s.contract.behaviorPre`), while mapping
   every permitted callee outcome to valid caller outcomes satisfying `s`'s
   postconditions whenever `s.contract.behaviorPre qa` holds. -/
@[expose] def ExtStubDischarged
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (sim : ExtSimConv SigA QA RA MA SigB QB RB MB Frame)
    (callerStubIsUnsafe calleeIsUnsafe : Bool)
    (callerEntryDom : QA → Prop)
    (callerReturnValid : RA → MA → Prop)
    (callerMemValid : MA → Prop)
    (calleeEntryDom : QB → Prop)
    (calleeReturnValid : RB → MB → Prop)
    (calleeMemValid : MB → Prop)
    (s : AssumedStub SigA QA RA MA)
    (e : VerifiedEntry SigB QB RB MB) : Prop :=
  s.identity = e.identity ∧
  sim.abiCompat s.sig e.sig = true ∧
  effectMaskLe s.contract.effects e.contract.effects ∧
  (∀ qa : QA,
    callerEntryDom qa →
    s.contract.effectiveSafetyPre callerStubIsUnsafe qa →
    (∃ (frame : Frame) (qb : QB), sim.relQuery frame qa qb) ∧
    (∀ (frame : Frame) (qb : QB),
      sim.relQuery frame qa qb →
      calleeEntryDom qb ∧
      e.contract.effectiveBehaviorPre calleeIsUnsafe qb ∧
      (∀ rb mb,
        calleeReturnValid rb mb →
        e.contract.postReturn qb rb mb →
        (∃ ra ma, sim.relReturn frame rb mb ra ma) ∧
        (∀ ra ma,
          sim.relReturn frame rb mb ra ma →
          callerReturnValid ra ma ∧
          (s.contract.behaviorPre qa → s.contract.postReturn qa ra ma))) ∧
      (e.contract.effects.noUnwind = false →
        ∀ mb,
          calleeMemValid mb →
          e.contract.postUnwind qb mb →
          (∃ ma, sim.relUnwind frame mb ma) ∧
          (∀ ma,
            sim.relUnwind frame mb ma →
            callerMemValid ma ∧
            (s.contract.behaviorPre qa → s.contract.postUnwind qa ma))) ∧
      (e.contract.effects.noAbort = false →
        ∀ mb,
          calleeMemValid mb →
          e.contract.postAbort qb mb →
          (∃ ma, sim.relAbort frame mb ma) ∧
          (∀ ma,
            sim.relAbort frame mb ma →
            callerMemValid ma ∧
            (s.contract.behaviorPre qa → s.contract.postAbort qa ma)))))

/-- Negative refutation: if a safety-admissible caller query relates via `sim`
to any callee query violating `e.contract.behaviorPre` (leaving callee
unwinding, aborting, divergence, and outcome validity unconstrained by
`BodySatisfiesEntry`), stub discharge is blocked. -/
theorem extStubDischarged_blocked_of_related_callee_behaviorPre_false
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (sim : ExtSimConv SigA QA RA MA SigB QB RB MB Frame)
    (callerStubIsUnsafe calleeIsUnsafe : Bool)
    (callerEntryDom : QA → Prop)
    (callerReturnValid : RA → MA → Prop)
    (callerMemValid : MA → Prop)
    (calleeEntryDom : QB → Prop)
    (calleeReturnValid : RB → MB → Prop)
    (calleeMemValid : MB → Prop)
    (s : AssumedStub SigA QA RA MA)
    (e : VerifiedEntry SigB QB RB MB)
    (qa : QA) (frame : Frame) (qb : QB)
    (hDom : callerEntryDom qa)
    (hSafe : s.contract.effectiveSafetyPre callerStubIsUnsafe qa)
    (hRel : sim.relQuery frame qa qb)
    (hBad : ¬ e.contract.behaviorPre qb) :
    ¬ ExtStubDischarged sim callerStubIsUnsafe calleeIsUnsafe callerEntryDom
        callerReturnValid callerMemValid calleeEntryDom calleeReturnValid
        calleeMemValid s e := by
  intro hDisch
  exact hBad (((hDisch.2.2.2 qa hDom hSafe).2 frame qb hRel).2.1).2

/-- Negative refutation: even on a safety-only call where
`s.contract.behaviorPre qa` does not hold, if a callee return permitted by `e`
relates via `sim` to an invalid caller return (`¬ callerReturnValid ra ma`),
stub discharge is blocked. -/
theorem extStubDischarged_blocked_of_safetyOnly_invalid_return
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (sim : ExtSimConv SigA QA RA MA SigB QB RB MB Frame)
    (callerStubIsUnsafe calleeIsUnsafe : Bool)
    (callerEntryDom : QA → Prop)
    (callerReturnValid : RA → MA → Prop)
    (callerMemValid : MA → Prop)
    (calleeEntryDom : QB → Prop)
    (calleeReturnValid : RB → MB → Prop)
    (calleeMemValid : MB → Prop)
    (s : AssumedStub SigA QA RA MA)
    (e : VerifiedEntry SigB QB RB MB)
    (qa : QA) (frame : Frame) (qb : QB) (rb : RB) (mb : MB) (ra : RA) (ma : MA)
    (hDom : callerEntryDom qa)
    (hSafe : s.contract.effectiveSafetyPre callerStubIsUnsafe qa)
    (hRel : sim.relQuery frame qa qb)
    (hValB : calleeReturnValid rb mb)
    (hPostB : e.contract.postReturn qb rb mb)
    (hRelR : sim.relReturn frame rb mb ra ma)
    (hBadValA : ¬ callerReturnValid ra ma) :
    ¬ ExtStubDischarged sim callerStubIsUnsafe calleeIsUnsafe callerEntryDom
        callerReturnValid callerMemValid calleeEntryDom calleeReturnValid
        calleeMemValid s e := by
  intro hDisch
  exact hBadValA
    ((((hDisch.2.2.2 qa hDom hSafe).2 frame qb hRel).2.2.1
      rb mb hValB hPostB).2 ra ma hRelR).1

/-- Concrete return-postcondition transfer across a discharged cross-language
stub edge: whenever callee `MB` produces a `.returned rb mb` outcome on a
related query `(frame, qb)`, there exists a related caller return `(ra, ma)`
satisfying `MA.returnValid` and `stub.contract.postReturn qa`. -/
theorem extStubDischarged_transfers_return
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (progB : ProgB) (calleeDefId : Nat) (gapsB : List DisclosedGap)
    (stubBody : BodyA) (calleeBody : BodyB)
    (sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem)
    (hCallee : BodySatisfiesEntry MB progB calleeDefId gapsB calleeBody
      calleeEntry)
    (hDis : ExtStubDischarged sim (MA.bodyIsUnsafe stubBody)
      (MB.bodyIsUnsafe calleeBody) (MA.entryDom stubBody)
      (MA.returnValid stubBody) MA.memValid (MB.entryDom calleeBody)
      (MB.returnValid calleeBody) MB.memValid stub calleeEntry)
    (qa : QA)
    (hDomA : MA.entryDom stubBody qa)
    (hBehA : stub.contract.effectiveBehaviorPre (MA.bodyIsUnsafe stubBody) qa)
    (frame : Frame) (qb : QB) (rb : RB) (mb : MB_Mem)
    (hRelQ : sim.relQuery frame qa qb)
    (hProdB : MB.produces (MB.execForBody progB calleeDefId) qb
      (.returned rb mb)) :
    ∃ (ra : RA) (ma : MA_Mem),
      sim.relReturn frame rb mb ra ma ∧
      MA.returnValid stubBody ra ma ∧
      stub.contract.postReturn qa ra ma := by
  have hStep := (hDis.2.2.2 qa hDomA hBehA.1).2 frame qb hRelQ
  have hDomB := hStep.1
  have hBehB := hStep.2.1
  have ⟨hRetValB, hPostB⟩ :=
    (hCallee.2.2.2.2.2.1 qb hDomB hBehB).2.1 rb mb hProdB
  have ⟨⟨ra, ma, hRelR⟩, hAllR⟩ := hStep.2.2.1 rb mb hRetValB hPostB
  have ⟨hRetValA, hPostA⟩ := hAllR ra ma hRelR
  exact ⟨ra, ma, hRelR, hRetValA, hPostA hBehA.2⟩

/-- Injective 5-arm tag for `ClaimShape` (`0` `_sparseCasesOn`). -/
@[expose] def claimShapeTag : ClaimShape → Nat
  | .existsWitness => 0
  | .forallSafety  => 1
  | .generalHyper  => 2
  | .subsetHyper   => 3
  | .termination   => 4

/-- Exhaustive decidable equality on `ClaimShape` (`0` `_sparseCasesOn`). -/
@[expose] def claimShapeEq (a b : ClaimShape) : Bool :=
  Nat.beq (claimShapeTag a) (claimShapeTag b)

/-- Check whether `cs` occurs in `xs` (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def claimShapeListContains (cs : ClaimShape)
    (xs : List ClaimShape) : Bool :=
  List.foldr (fun x acc => claimShapeEq x cs || acc) false xs

/-- Check whether every shape in `xs` occurs in `ys` (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] def claimShapesSubset (xs ys : List ClaimShape) : Bool :=
  List.foldr (fun x acc => claimShapeListContains x ys && acc) true xs

/-- Universe-monomorphic (`Type 0`) summary of one language node in a multi-hop
verification DAG so heterogeneous languages (`MirProfileV2`, `CppProfileRung0`,
`Wasm`, `Go`) compose inside a single list without `Type 1` packing. -/
structure DagNodeSummary where
  profileId   : String
  entryIds    : List String
  stubIds     : List String
  refIds      : List String := []
  claimShapes : List ClaimShape := []
  gaps        : List DisclosedGap

/-- Witness that `node` is backed by a proved `EnvelopeTheorem` over a
`ModelTotal` execution model `M`, pinning `profileId`, `entryIds`, `stubIds`,
`refIds`, and `claimShapes` to the backing envelope. -/
@[expose] def NodeBackedByEnvelope {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog)
    (entries : List (VerifiedEntry Sig Query Ret Mem))
    (stubs : List (AssumedStub Sig Query Ret Mem))
    (refs : List (RefutationEntry Sig Query))
    (shapes : List ClaimShape)
    (node : DagNodeSummary) : Prop :=
  ModelTotal M ∧
  node.profileId = M.profileId ∧
  node.entryIds = entries.map VerifiedEntry.identity ∧
  node.stubIds = stubs.map AssumedStub.identity ∧
  node.refIds = refs.map RefutationEntry.identity ∧
  node.claimShapes = shapes ∧
  EnvelopeTheorem (mkEnvelope M prog entries stubs refs shapes node.gaps)

/-- Directed call-discharge edge from `callerIdx` to `calleeIdx` on `sym`,
pinned to the `ExtPluginKind.simConv` plugin identifier and dependency-cone
digest of its backing `ExtSimConv`. -/
structure DagLinkEdge where
  callerIdx     : Nat
  calleeIdx     : Nat
  sym           : String
  simExtId      : String
  simConeSha256 : String

/-- Witness that `edge` discharges `edge.sym` from caller `(MA, progA)` against
verified, `ModelTotal` callee `(MB, progB)` under `sim` without self-assuming
`edge.sym`. Enforces `ModelTotal MB`, caller and callee admission, the base-link
caller/callee side conditions (`refsA = []`,
`ClaimShape.existsWitness ∉ shapesA`, transitive `shapesA ⊆ shapesB`
propagation, callee `MB.oracleGrade` licensing and `MB.claimShapeGaps`
disclosure, rejection of `MA.modelGaps` and `MA.claimShapeGaps` forcing
`.assumedExternalCallee`, and constructive stub non-vacuity unless waived via
`.waivedInhabitation`), and `ExtPluginKind.simConv` provenance pinning
(`edge.simExtId` and `edge.simConeSha256`). -/
structure EdgeBackedBySimConv
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem)
    (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape)
    (gapsA : List DisclosedGap)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (shapesB : List ClaimShape)
    (gapsB : List DisclosedGap)
    (sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem)
    (edge : DagLinkEdge) : Prop where
  modelTotalB        : ModelTotal MB
  progAdmittedA      : MA.programAdmitted progA = true
  progAdmittedB      : MB.programAdmitted progB = true
  refsA_empty        : refsA = []
  no_existsWitnessA  : ¬ (ClaimShape.existsWitness ∈ shapesA)
  shapes_sub         : ∀ cs, cs ∈ shapesA → cs ∈ shapesB
  callee_licenses    : ∀ cs, cs ∈ shapesA →
    MB.oracleGrade.licenses cs = true ∧
    (∀ g, g ∈ MB.claimShapeGaps cs → g ∈ gapsB)
  no_caller_modelGap :
    ¬ (DisclosedGap.assumedExternalCallee stub.identity ∈ MA.modelGaps)
  no_caller_shapeGap : ∀ cs, cs ∈ shapesA →
    ¬ (DisclosedGap.assumedExternalCallee stub.identity ∈
        MA.claimShapeGaps cs)
  extId_nonEmpty     : sim.extId ≠ ""
  coneSha_nonEmpty   : sim.coneSha256 ≠ ""
  edge_extId         : edge.simExtId = sim.extId
  edge_coneSha       : edge.simConeSha256 = sim.coneSha256
  caller_lt_callee   : edge.callerIdx < edge.calleeIdx
  stub_id            : stub.identity = edge.sym
  callee_id          : calleeEntry.identity = edge.sym
  stub_mem           : stub ∈ stubsA
  callee_mem         : calleeEntry ∈ entriesB
  callee_no_selfStub : ¬ (edge.sym ∈ stubsB.map AssumedStub.identity)
  callee_no_selfGap  : ¬ (DisclosedGap.assumedExternalCallee edge.sym ∈ gapsB)
  witness            :
    ∃ (stubDefId : Nat) (stubBody : BodyA)
      (calleeDefId : Nat) (calleeBody : BodyB),
      MA.bodyAt progA stubDefId = some stubBody ∧
      MA.bodyAdmitted progA stubBody = true ∧
      MB.bodyAt progB calleeDefId = some calleeBody ∧
      MB.bodyAdmitted progB calleeBody = true ∧
      BodySatisfiesStub MA gapsA stubBody stub ∧
      (NonVacuousEntry MA stubBody
          (stub.contract.effectiveBehaviorPre (MA.bodyIsUnsafe stubBody)) ∨
        DisclosedGap.waivedInhabitation stub.identity ∈ gapsA) ∧
      BodySatisfiesEntry MB progB calleeDefId gapsB calleeBody calleeEntry ∧
      ExtStubDischarged sim
        (MA.bodyIsUnsafe stubBody)
        (MB.bodyIsUnsafe calleeBody)
        (MA.entryDom stubBody)
        (MA.returnValid stubBody)
        MA.memValid
        (MB.entryDom calleeBody)
        (MB.returnValid calleeBody)
        MB.memValid
        stub
        calleeEntry

/-- Every `EdgeBackedBySimConv` witness backs the caller stub with genuine,
demonic callee executions across all safety-admissible calls: for the witnessed
`(stubBody, calleeDefId, calleeBody)` and every caller query `qa` satisfying
`MA.entryDom stubBody qa` and `stub.contract.effectiveSafetyPre`, at least one
`sim.relQuery`-related callee query exists, and every related `(frame, qb)` is
well-formed on `MB` and either diverges (only when `stub` permits
non-termination) or produces a terminal outcome permitted by `stub.contract`'s
effect mask whose validity and `behaviorPre`-guarded postconditions transfer
demonically back to `(MA, stub)`. -/
theorem edgeBackedBySimConv_witnesses_callee_execution
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape}
    {gapsA : List DisclosedGap}
    {MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem} {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB RB MB_Mem)}
    {shapesB : List ClaimShape}
    {gapsB : List DisclosedGap}
    {sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagLinkEdge}
    (hEdge : EdgeBackedBySimConv MA progA stubsA refsA shapesA gapsA MB progB
      entriesB stubsB shapesB gapsB sim stub calleeEntry edge) :
    ∃ (stubDefId : Nat) (stubBody : BodyA)
      (calleeDefId : Nat) (calleeBody : BodyB),
      MA.bodyAt progA stubDefId = some stubBody ∧
      MB.bodyAt progB calleeDefId = some calleeBody ∧
      BodySatisfiesStub MA gapsA stubBody stub ∧
      (NonVacuousEntry MA stubBody
          (stub.contract.effectiveBehaviorPre (MA.bodyIsUnsafe stubBody)) ∨
        DisclosedGap.waivedInhabitation stub.identity ∈ gapsA) ∧
      BodySatisfiesEntry MB progB calleeDefId gapsB calleeBody calleeEntry ∧
      (∀ qa : QA,
        MA.entryDom stubBody qa →
        stub.contract.effectiveSafetyPre (MA.bodyIsUnsafe stubBody) qa →
        (∃ (frame : Frame) (qb : QB), sim.relQuery frame qa qb) ∧
        (∀ (frame : Frame) (qb : QB),
          sim.relQuery frame qa qb →
          MB.entryDom calleeBody qb ∧
          MB.wellFormed (MB.execForBody progB calleeDefId) qb ∧
          ((stub.contract.effects.terminates = false ∧
              MB.diverges (MB.execForBody progB calleeDefId) qb) ∨
           (∃ rb mb,
              MB.produces (MB.execForBody progB calleeDefId) qb
                (.returned rb mb) ∧
              (∃ ra ma, sim.relReturn frame rb mb ra ma) ∧
              (∀ ra ma,
                sim.relReturn frame rb mb ra ma →
                MA.returnValid stubBody ra ma ∧
                (stub.contract.behaviorPre qa →
                  stub.contract.postReturn qa ra ma))) ∨
           (stub.contract.effects.noUnwind = false ∧
              ∃ mb,
                MB.produces (MB.execForBody progB calleeDefId) qb
                  (.unwound mb) ∧
                (∃ ma, sim.relUnwind frame mb ma) ∧
                (∀ ma,
                  sim.relUnwind frame mb ma →
                  MA.memValid ma ∧
                  (stub.contract.behaviorPre qa →
                    stub.contract.postUnwind qa ma))) ∨
           (stub.contract.effects.noAbort = false ∧
              ∃ mb,
                MB.produces (MB.execForBody progB calleeDefId) qb
                  (.aborted mb) ∧
                (∃ ma, sim.relAbort frame mb ma) ∧
                (∀ ma,
                  sim.relAbort frame mb ma →
                  MA.memValid ma ∧
                  (stub.contract.behaviorPre qa →
                    stub.contract.postAbort qa ma)))))) := by
  have hTotB := hEdge.modelTotalB
  have hProgAdmB := hEdge.progAdmittedB
  have ⟨stubDefId, stubBody, calleeDefId, calleeBody, hAtA, _, hAtB, hBodyAdmB,
    hStubA, hNonVacA, hCalleeB, hDis⟩ := hEdge.witness
  refine ⟨stubDefId, stubBody, calleeDefId, calleeBody, hAtA, hAtB, hStubA,
    hNonVacA, hCalleeB, ?_⟩
  intro qa hDomA hSafeA
  have hEff := hDis.2.2.1
  have ⟨hExQ, hStep⟩ := hDis.2.2.2 qa hDomA hSafeA
  refine ⟨hExQ, ?_⟩
  intro frame qb hRelQ
  have ⟨hDomB, hBehB, hRetStep, hUnwStep, hAbtStep⟩ := hStep frame qb hRelQ
  have hNotExtB : MB.bodyIsExternal calleeBody = false := hCalleeB.1
  have hWfB : MB.wellFormed (MB.execForBody progB calleeDefId) qb :=
    hCalleeB.2.2.2.2.1 qb hDomB hBehB.1
  have hBehCallee := hCalleeB.2.2.2.2.2.1 qb hDomB hBehB
  refine ⟨hDomB, hWfB, ?_⟩
  cases hTotB progB calleeDefId calleeBody qb hProgAdmB hAtB hBodyAdmB
      hNotExtB hDomB hWfB with
  | inr hDiv =>
    refine Or.inl ⟨?_, hDiv⟩
    cases hST : stub.contract.effects.terminates with
    | false => rfl
    | true => exact False.elim (hBehCallee.1 (hEff.1 hST) hDiv)
  | inl hProd =>
    cases hProd with
    | intro out hOut =>
      cases out with
      | returned rb mb =>
        have ⟨hRetValB, hPostB⟩ := hBehCallee.2.1 rb mb hOut
        have ⟨hExR, hAllR⟩ := hRetStep rb mb hRetValB hPostB
        exact Or.inr (Or.inl ⟨rb, mb, hOut, hExR, hAllR⟩)
      | unwound mb =>
        have ⟨hMemValB, hUnwFalseB, hPostUnwB⟩ := hBehCallee.2.2.1 mb hOut
        have ⟨hExU, hAllU⟩ := hUnwStep hUnwFalseB mb hMemValB hPostUnwB
        have hSU : stub.contract.effects.noUnwind = false := by
          cases hB : stub.contract.effects.noUnwind with
          | false => rfl
          | true =>
            have hC := hEff.2.1 hB
            rw [hUnwFalseB] at hC
            cases hC
        exact Or.inr (Or.inr (Or.inl ⟨hSU, mb, hOut, hExU, hAllU⟩))
      | aborted mb =>
        have ⟨hMemValB, hAbtFalseB, hPostAbtB⟩ := hBehCallee.2.2.2 mb hOut
        have ⟨hExA, hAllA⟩ := hAbtStep hAbtFalseB mb hMemValB hPostAbtB
        have hSA : stub.contract.effects.noAbort = false := by
          cases hB : stub.contract.effects.noAbort with
          | false => rfl
          | true =>
            have hC := hEff.2.2 hB
            rw [hAbtFalseB] at hC
            cases hC
        exact Or.inr (Or.inr (Or.inr ⟨hSA, mb, hOut, hExA, hAllA⟩))

/-- Anti-vacuity corollary for `EdgeBackedBySimConv`: no callee entry carrying
`impossibleTotalContract` can discharge an unwaived caller stub whose matching
external body has an inhabited `entryDom` (stub `effectiveBehaviorPre`
inhabitation follows automatically from `EdgeBackedBySimConv`'s built-in
`NonVacuousEntry` guard). -/
theorem edgeBackedBySimConv_blocks_impossible_callee
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape)
    (gapsA : List DisclosedGap)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (shapesB : List ClaimShape)
    (gapsB : List DisclosedGap)
    (sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem)
    (edge : DagLinkEdge)
    (hImp : calleeEntry.contract = impossibleTotalContract QB RB MB_Mem)
    (hUnwaived : ¬ (DisclosedGap.waivedInhabitation stub.identity ∈ gapsA))
    (hDomInhA : ∀ stubDefId stubBody,
      MA.bodyAt progA stubDefId = some stubBody →
      MA.bodyIdentity stubBody = stub.identity →
      ∃ qa0, MA.entryDom stubBody qa0) :
    ¬ EdgeBackedBySimConv MA progA stubsA refsA shapesA gapsA MB progB entriesB
        stubsB shapesB gapsB sim stub calleeEntry edge := by
  intro hEdge
  have hTotB := hEdge.modelTotalB
  have hProgAdmB := hEdge.progAdmittedB
  have ⟨stubDefId, stubBody, calleeDefId, calleeBody, hAtA, _, hAtB, hBodyAdmB,
    hStubA, hNonVacOrWaiv, hCalleeB, hDis⟩ := hEdge.witness
  cases hNonVacOrWaiv with
  | inr hWaiv => exact hUnwaived hWaiv
  | inl hNonVac =>
    cases hNonVac with
    | inr hEmpty =>
      have ⟨qa0, hDom0⟩ := hDomInhA stubDefId stubBody hAtA hStubA.2.1
      exact hEmpty qa0 hDom0
    | inl hInh =>
      have ⟨qa, hDomA, hBehA⟩ := hInh
      have ⟨⟨frame, qb, hRelQ⟩, hStep⟩ := hDis.2.2.2 qa hDomA hBehA.1
      have hDomB := (hStep frame qb hRelQ).1
      exact modelTotal_blocks_false_post_entry MB progB calleeDefId gapsB
        calleeBody qb calleeEntry hTotB hProgAdmB hAtB hBodyAdmB hDomB hImp
        hCalleeB

/-- Negative refutation: caller envelopes claiming `ClaimShape.existsWitness`
cannot discharge stubs via `EdgeBackedBySimConv`. -/
theorem edgeBackedBySimConv_blocked_of_existsWitness
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem) (edge : DagLinkEdge)
    (hExists : ClaimShape.existsWitness ∈ shapesA) :
    ¬ EdgeBackedBySimConv MA progA stubsA refsA shapesA gapsA MB progB entriesB
        stubsB shapesB gapsB sim stub calleeEntry edge :=
  fun hEdge => hEdge.no_existsWitnessA hExists

/-- Negative refutation: caller envelopes carrying existential UB refutations
(`refsA ≠ []`) cannot discharge stubs via `EdgeBackedBySimConv`. -/
theorem edgeBackedBySimConv_blocked_of_nonempty_refsA
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem) (edge : DagLinkEdge)
    (hNonEmpty : refsA ≠ []) :
    ¬ EdgeBackedBySimConv MA progA stubsA refsA shapesA gapsA MB progB entriesB
        stubsB shapesB gapsB sim stub calleeEntry edge :=
  fun hEdge => hNonEmpty hEdge.refsA_empty

/-- Negative refutation: caller claim shapes unlicensed by `MB.oracleGrade`
block `EdgeBackedBySimConv`. -/
theorem edgeBackedBySimConv_blocked_of_unlicensed_callee_claimShape
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem) (edge : DagLinkEdge)
    (cs : ClaimShape) (hMemCs : cs ∈ shapesA)
    (hUnlicensed : MB.oracleGrade.licenses cs = false) :
    ¬ EdgeBackedBySimConv MA progA stubsA refsA shapesA gapsA MB progB entriesB
        stubsB shapesB gapsB sim stub calleeEntry edge := by
  intro hEdge
  have hLic := (hEdge.callee_licenses cs hMemCs).1
  rw [hUnlicensed] at hLic
  exact Bool.noConfusion hLic

/-- Negative refutation: omitting a callee per-shape gap
`g ∈ MB.claimShapeGaps cs` from `gapsB` when `cs ∈ shapesA` blocks
`EdgeBackedBySimConv`. -/
theorem edgeBackedBySimConv_blocked_of_missing_callee_claimShapeGap
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem) (edge : DagLinkEdge)
    (cs : ClaimShape) (g : DisclosedGap)
    (hMemCs : cs ∈ shapesA)
    (hShapeGap : g ∈ MB.claimShapeGaps cs)
    (hMissing : ¬ (g ∈ gapsB)) :
    ¬ EdgeBackedBySimConv MA progA stubsA refsA shapesA gapsA MB progB entriesB
        stubsB shapesB gapsB sim stub calleeEntry edge :=
  fun hEdge => hMissing ((hEdge.callee_licenses cs hMemCs).2 g hShapeGap)

/-- Negative refutation: a caller model whose `MA.modelGaps` forces
`.assumedExternalCallee stub.identity` cannot erase that gap via
`EdgeBackedBySimConv`. -/
theorem edgeBackedBySimConv_blocked_of_caller_modelGap
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem) (edge : DagLinkEdge)
    (hModelGap :
      DisclosedGap.assumedExternalCallee stub.identity ∈ MA.modelGaps) :
    ¬ EdgeBackedBySimConv MA progA stubsA refsA shapesA gapsA MB progB entriesB
        stubsB shapesB gapsB sim stub calleeEntry edge :=
  fun hEdge => hEdge.no_caller_modelGap hModelGap

/-- Negative refutation: a caller model whose `MA.claimShapeGaps cs` forces
`.assumedExternalCallee stub.identity` for a claimed `cs ∈ shapesA` cannot erase
that gap via `EdgeBackedBySimConv`. -/
theorem edgeBackedBySimConv_blocked_of_caller_claimShapeGap
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem) (edge : DagLinkEdge)
    (cs : ClaimShape) (hMemCs : cs ∈ shapesA)
    (hShapeGap :
      DisclosedGap.assumedExternalCallee stub.identity ∈
        MA.claimShapeGaps cs) :
    ¬ EdgeBackedBySimConv MA progA stubsA refsA shapesA gapsA MB progB entriesB
        stubsB shapesB gapsB sim stub calleeEntry edge :=
  fun hEdge => hEdge.no_caller_shapeGap cs hMemCs hShapeGap

/-- Negative refutation: a caller stub whose `effectiveBehaviorPre` is
contradictory across an inhabited `entryDom` cannot be discharged via
`EdgeBackedBySimConv` unless `.waivedInhabitation stub.identity` is disclosed in
`gapsA`. -/
theorem edgeBackedBySimConv_blocked_of_vacuous_stub
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (sim : ExtSimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem) (edge : DagLinkEdge)
    (hUnwaived : ¬ (DisclosedGap.waivedInhabitation stub.identity ∈ gapsA))
    (hDomInhA : ∀ stubDefId stubBody,
      MA.bodyAt progA stubDefId = some stubBody →
      MA.bodyIdentity stubBody = stub.identity →
      (∃ qa0, MA.entryDom stubBody qa0) ∧
      (∀ qa, MA.entryDom stubBody qa →
        ¬ stub.contract.effectiveBehaviorPre (MA.bodyIsUnsafe stubBody) qa)) :
    ¬ EdgeBackedBySimConv MA progA stubsA refsA shapesA gapsA MB progB entriesB
        stubsB shapesB gapsB sim stub calleeEntry edge := by
  intro hEdge
  have ⟨stubDefId, stubBody, _, _, hAtA, _, _, _, hStubA, hNonVacOrWaiv, _,
    _⟩ := hEdge.witness
  cases hNonVacOrWaiv with
  | inr hWaiv => exact hUnwaived hWaiv
  | inl hNonVac =>
    have ⟨⟨qa0, hDom0⟩, hNoBeh⟩ := hDomInhA stubDefId stubBody hAtA hStubA.2.1
    cases hNonVac with
    | inl hEx =>
      have ⟨qa, hDom, hBeh⟩ := hEx
      exact hNoBeh qa hDom hBeh
    | inr hEmpty =>
      exact hEmpty qa0 hDom0

/-- Structural list indexing via `List.foldr` (`0` `._unsafe_rec`). -/
@[expose] def dagNthOpt {α : Type} (xs0 : List α) (n0 : Nat) : Option α :=
  List.foldr
    (fun x ih n =>
      match n with
      | 0 => some x
      | k + 1 => ih k)
    (fun _ => none)
    xs0 n0

/-- Check whether `s` occurs in `xs` (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def strListContains (s : String) (xs : List String) : Bool :=
  List.foldr (fun x acc => (x == s) || acc) false xs

/-- Check strict forward topological ordering (`callerIdx < calleeIdx < n`),
non-empty `simConv` provenance, caller non-existential claim discipline
(`refIds.isEmpty` and `existsWitness ∉ callerNode.claimShapes`), transitive
claim-shape propagation (`callerNode.claimShapes ⊆ calleeNode.claimShapes`), and
per-endpoint stub/entry membership across an edge. -/
@[expose] def checkDagEdgeValid (nodes : List DagNodeSummary)
    (e : DagLinkEdge) : Bool :=
  (Nat.blt e.callerIdx e.calleeIdx &&
   Nat.blt e.calleeIdx nodes.length) &&
  match dagNthOpt nodes e.callerIdx with
  | none => false
  | some callerNode =>
    match dagNthOpt nodes e.calleeIdx with
    | none => false
    | some calleeNode =>
      !(e.simExtId == "") &&
      !(e.simConeSha256 == "") &&
      callerNode.refIds.isEmpty &&
      !claimShapeListContains .existsWitness callerNode.claimShapes &&
      claimShapesSubset callerNode.claimShapes calleeNode.claimShapes &&
      strListContains e.sym callerNode.stubIds &&
      strListContains e.sym calleeNode.entryIds &&
      !strListContains e.sym calleeNode.stubIds

/-- Check that every edge in `edges` satisfies `checkDagEdgeValid nodes`. -/
@[expose] def checkDagEdgesValid (nodes : List DagNodeSummary)
    (edges : List DagLinkEdge) : Bool :=
  List.foldr (fun e acc => checkDagEdgeValid nodes e && acc) true edges

/-- `true` iff `edges` contains a discharge edge originating at `nodeIdx` for
symbol `sym`. -/
@[expose] def dischargedForNode (nodeIdx : Nat) (sym : String)
    (edges : List DagLinkEdge) : Bool :=
  List.foldr
    (fun e acc => (Nat.beq e.callerIdx nodeIdx && (e.sym == sym)) || acc)
    false edges

/-- Exhaustive 9-arm single-gap filter erasing `.assumedExternalCallee id`
strictly when `dischargedForNode nodeIdx id edges = true`. -/
@[expose] def filterLocalGap (nodeIdx : Nat) (edges : List DagLinkEdge)
    (g : DisclosedGap) (acc : List DisclosedGap) : List DisclosedGap :=
  match g with
  | .unbridgedSemantics p => .unbridgedSemantics p :: acc
  | .callerRawPtrAliasing p => .callerRawPtrAliasing p :: acc
  | .callerMemoryThreadIsolation p => .callerMemoryThreadIsolation p :: acc
  | .configuredReferenceScope o => .configuredReferenceScope o :: acc
  | .assumedExternalCallee id =>
    match dischargedForNode nodeIdx id edges with
    | true => acc
    | false => .assumedExternalCallee id :: acc
  | .waivedInhabitation i => .waivedInhabitation i :: acc
  | .selectedUnitScope => .selectedUnitScope :: acc
  | .rawLegacySpec => .rawLegacySpec :: acc
  | .unverifiedDownstream s => .unverifiedDownstream s :: acc

/-- Compute remaining disclosed gaps for node `nodeIdx` after local stub
erasure. -/
@[expose] def localRemainingGaps (nodeIdx : Nat) (edges : List DagLinkEdge)
    (gaps : List DisclosedGap) : List DisclosedGap :=
  List.foldr (filterLocalGap nodeIdx edges) [] gaps

/-- Aggregate `localRemainingGaps` across `nodes` starting at index `idx0`. -/
@[expose] def dagEffectiveGapsFrom (edges : List DagLinkEdge)
    (nodes0 : List DagNodeSummary) (idx0 : Nat) : List DisclosedGap :=
  List.foldr
    (fun node ih idx =>
      localRemainingGaps idx edges node.gaps ++ ih (idx + 1))
    (fun _ => [])
    nodes0 idx0

/-- Total remaining disclosed gaps across a multi-hop verification DAG. -/
@[expose] def dagEffectiveGaps (nodes : List DagNodeSummary)
    (edges : List DagLinkEdge) : List DisclosedGap :=
  dagEffectiveGapsFrom edges nodes 0

/-- Machine-readable `ExtPluginKind.simConv` disclosure ledger emitted by
discharged `ExtSimConv` edges (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def dagEdgeSimPlugins (edges : List DagLinkEdge) :
    List ExtPluginDisclosure :=
  List.foldr
    (fun e acc =>
      { kind := .simConv,
        extId := e.simExtId,
        coneSha256 := e.simConeSha256 } :: acc)
    [] edges

theorem mem_dagEdgeSimPlugins :
    ∀ {edges : List DagLinkEdge} {e : DagLinkEdge},
      e ∈ edges →
      { kind := .simConv,
        extId := e.simExtId,
        coneSha256 := e.simConeSha256 } ∈ dagEdgeSimPlugins edges
  | [], _, hMem => by cases hMem
  | _ :: _, _, hMem => by
    cases hMem with
    | head _ => exact List.Mem.head _
    | tail _ hTl => exact List.Mem.tail _ (mem_dagEdgeSimPlugins hTl)

/-- $N$-hop acyclic graph invariant pairing validated topological edges
(`checkDagEdgesValid`) with indexed node and edge obligations (`NodesHold`,
`EdgesHold`), `dagEffectiveGaps`, and `dagEdgeSimPlugins` appended onto
`nodePlugins`. Concrete multi-language chains should instantiate `NodesHold` and
`EdgesHold` via `NodeBackedByEnvelope` and `EdgeBackedBySimConv` (as
`ThreeHopLinkedEnvelopes` does below) rather than unconstrained predicates. -/
@[expose] def DagLinkedEnvelope (nodes : List DagNodeSummary)
    (edges : List DagLinkEdge)
    (NodesHold : Nat → DagNodeSummary → Prop)
    (EdgesHold : DagLinkEdge → Prop)
    (nodePlugins : List ExtPluginDisclosure)
    (effectiveGaps : List DisclosedGap)
    (effectivePlugins : List ExtPluginDisclosure) : Prop :=
  nodes ≠ [] ∧
  checkDagEdgesValid nodes edges = true ∧
  (∀ (idx : Nat) (node : DagNodeSummary),
    dagNthOpt nodes idx = some node → NodesHold idx node) ∧
  (∀ edge : DagLinkEdge, edge ∈ edges → EdgesHold edge) ∧
  effectiveGaps = dagEffectiveGaps nodes edges ∧
  effectivePlugins = nodePlugins ++ dagEdgeSimPlugins edges

/-- Any `DagLinkedEnvelope` discharging at least one edge `edge ∈ edges` via a
Pass-1 `ExtSimConv` retains `{ kind := .simConv, ... }` in `effectivePlugins`
and therefore can never classify as `.coreVerified`. -/
theorem dagLinkedEnvelope_edge_prevents_core_verified
    {nodes : List DagNodeSummary} {edges : List DagLinkEdge}
    {NodesHold : Nat → DagNodeSummary → Prop}
    {EdgesHold : DagLinkEdge → Prop}
    {nodePlugins effectivePlugins : List ExtPluginDisclosure}
    {effectiveGaps : List DisclosedGap}
    (taintedRun : Bool)
    (edge : DagLinkEdge)
    (hMem : edge ∈ edges)
    (hDag : DagLinkedEnvelope nodes edges NodesHold EdgesHold nodePlugins
      effectiveGaps effectivePlugins) :
    { kind := .simConv,
      extId := edge.simExtId,
      coneSha256 := edge.simConeSha256 } ∈ effectivePlugins ∧
    classifyExtVerdict taintedRun effectiveGaps effectivePlugins ≠
      .coreVerified := by
  have hPlugs := hDag.2.2.2.2.2
  have hInPlugs :
      { kind := .simConv,
        extId := edge.simExtId,
        coneSha256 := edge.simConeSha256 } ∈ effectivePlugins := by
    rw [hPlugs]
    exact mem_append_right nodePlugins (mem_dagEdgeSimPlugins hMem)
  refine ⟨hInPlugs, ?_⟩
  have hNonEmpty : (!effectivePlugins.isEmpty) = true :=
    extPlugins_nonEmpty_of_mem hInPlugs
  cases taintedRun with
  | true => intro h; cases h
  | false =>
    dsimp only [classifyExtVerdict]
    rw [hNonEmpty]
    cases hasBoundaryAssumption effectiveGaps with
    | true => intro h; cases h
    | false => intro h; cases h

private theorem exists_edge_of_dischargedForNode {nodeIdx : Nat}
    {sym : String} :
    ∀ {edges : List DagLinkEdge},
      dischargedForNode nodeIdx sym edges = true →
      ∃ e, e ∈ edges
  | [], h => by cases h
  | hd :: _, _ => ⟨hd, List.Mem.head _⟩

private theorem mem_filterLocalGap_tail {nodeIdx : Nat}
    {edges : List DagLinkEdge} {x g : DisclosedGap}
    {acc : List DisclosedGap} (h : x ∈ acc) :
    x ∈ filterLocalGap nodeIdx edges g acc := by
  cases g with
  | unbridgedSemantics _ => exact List.Mem.tail _ h
  | callerRawPtrAliasing _ => exact List.Mem.tail _ h
  | callerMemoryThreadIsolation _ => exact List.Mem.tail _ h
  | configuredReferenceScope _ => exact List.Mem.tail _ h
  | assumedExternalCallee id =>
    dsimp only [filterLocalGap]
    cases dischargedForNode nodeIdx id edges with
    | true => exact h
    | false => exact List.Mem.tail _ h
  | waivedInhabitation _ => exact List.Mem.tail _ h
  | selectedUnitScope => exact List.Mem.tail _ h
  | rawLegacySpec => exact List.Mem.tail _ h
  | unverifiedDownstream _ => exact List.Mem.tail _ h

private theorem mem_localRemainingGaps_of_undischarged {nodeIdx : Nat}
    {edges : List DagLinkEdge} {sym : String}
    (hUndis : dischargedForNode nodeIdx sym edges = false) :
    ∀ {gaps : List DisclosedGap},
      .assumedExternalCallee sym ∈ gaps →
      .assumedExternalCallee sym ∈ localRemainingGaps nodeIdx edges gaps
  | [], hMem => by cases hMem
  | _ :: _, hMem => by
    cases hMem with
    | head _ =>
      dsimp only [localRemainingGaps, List.foldr, filterLocalGap]
      rw [hUndis]
      exact List.Mem.head _
    | tail _ hTl =>
      exact mem_filterLocalGap_tail
        (mem_localRemainingGaps_of_undischarged hUndis hTl)

private theorem mem_dagEffectiveGapsFrom_of_nth
    {edges : List DagLinkEdge} {g : DisclosedGap} :
    ∀ {nodes : List DagNodeSummary} {idx : Nat} {node : DagNodeSummary}
      (base : Nat),
      dagNthOpt nodes idx = some node →
      g ∈ localRemainingGaps (base + idx) edges node.gaps →
      g ∈ dagEffectiveGapsFrom edges nodes base
  | [], _, _, _, hNth, _ => by cases hNth
  | hd :: _, idx, _, base, hNth, hInLoc => by
    cases idx with
    | zero =>
      dsimp only [dagNthOpt, List.foldr] at hNth
      injection hNth with hEq
      rw [← hEq] at hInLoc
      have hAdd0 : base + 0 = base := Nat.add_zero base
      rw [hAdd0] at hInLoc
      dsimp only [dagEffectiveGapsFrom, List.foldr]
      exact mem_append_left hInLoc
    | succ k =>
      dsimp only [dagNthOpt, List.foldr] at hNth
      have hShift : base + (k + 1) = (base + 1) + k := by
        rw [Nat.add_comm k 1, ← Nat.add_assoc base 1 k]
      rw [hShift] at hInLoc
      have ih := mem_dagEffectiveGapsFrom_of_nth (base + 1) hNth hInLoc
      dsimp only [dagEffectiveGapsFrom, List.foldr]
      exact mem_append_right (localRemainingGaps base edges hd.gaps) ih

/-- Complete boundary-preservation guarantee for `DagLinkedEnvelope`: if any
node `dagNthOpt nodes idx = some node` starts with `.assumedExternalCallee sym`
in `node.gaps`, then whether `sym` remains undischarged or is discharged via any
Pass-1 `ExtSimConv` edge, the linked ledger never classifies as
`.coreVerified`. -/
theorem dagLinkedEnvelope_callee_gap_never_core_verified
    {nodes : List DagNodeSummary} {edges : List DagLinkEdge}
    {NodesHold : Nat → DagNodeSummary → Prop}
    {EdgesHold : DagLinkEdge → Prop}
    {nodePlugins effectivePlugins : List ExtPluginDisclosure}
    {effectiveGaps : List DisclosedGap}
    (taintedRun : Bool)
    {idx : Nat} {node : DagNodeSummary} {sym : String}
    (hNth : dagNthOpt nodes idx = some node)
    (hGap : .assumedExternalCallee sym ∈ node.gaps)
    (hDag : DagLinkedEnvelope nodes edges NodesHold EdgesHold nodePlugins
      effectiveGaps effectivePlugins) :
    classifyExtVerdict taintedRun effectiveGaps effectivePlugins ≠
      .coreVerified := by
  cases hDis : dischargedForNode idx sym edges with
  | true =>
    have ⟨e, hMemE⟩ := exists_edge_of_dischargedForNode hDis
    exact (dagLinkedEnvelope_edge_prevents_core_verified taintedRun e hMemE
      hDag).2
  | false =>
    have hInLoc :
        .assumedExternalCallee sym ∈ localRemainingGaps idx edges node.gaps :=
      mem_localRemainingGaps_of_undischarged hDis hGap
    have hZero : 0 + idx = idx := Nat.zero_add idx
    rw [← hZero] at hInLoc
    have hInEff : .assumedExternalCallee sym ∈ effectiveGaps := by
      rw [hDag.2.2.2.2.1]
      exact mem_dagEffectiveGapsFrom_of_nth 0 hNth hInLoc
    exact boundary_gap_prevents_core_verified taintedRun effectiveGaps
      effectivePlugins (.assumedExternalCallee sym) hInEff rfl

/-- Concrete 3-hop heterogeneous cross-language DAG
(`Node 0 -> Node 1 -> Node 2`) binding every node to `NodeBackedByEnvelope` and
every hop edge to `EdgeBackedBySimConv` on the exact backing models, programs,
stubs, entries, refutations, claim shapes, gap ledgers, and
`ExtPluginKind.simConv` plugin disclosures. -/
@[expose] def ThreeHopLinkedEnvelopes
    {P0 B0 S0 Q0 R0 M0_Mem : Type}
    {P1 B1 S1 Q1 R1 M1_Mem : Type}
    {P2 B2 S2 Q2 R2 M2_Mem F01 F12 : Type}
    (M0 : ExecutionModel P0 B0 S0 Q0 R0 M0_Mem) (prog0 : P0)
    (entries0 : List (VerifiedEntry S0 Q0 R0 M0_Mem))
    (stubs0 : List (AssumedStub S0 Q0 R0 M0_Mem))
    (refs0 : List (RefutationEntry S0 Q0)) (shapes0 : List ClaimShape)
    (M1 : ExecutionModel P1 B1 S1 Q1 R1 M1_Mem) (prog1 : P1)
    (entries1 : List (VerifiedEntry S1 Q1 R1 M1_Mem))
    (stubs1 : List (AssumedStub S1 Q1 R1 M1_Mem))
    (refs1 : List (RefutationEntry S1 Q1)) (shapes1 : List ClaimShape)
    (M2 : ExecutionModel P2 B2 S2 Q2 R2 M2_Mem) (prog2 : P2)
    (entries2 : List (VerifiedEntry S2 Q2 R2 M2_Mem))
    (stubs2 : List (AssumedStub S2 Q2 R2 M2_Mem))
    (refs2 : List (RefutationEntry S2 Q2)) (shapes2 : List ClaimShape)
    (sim01 : ExtSimConv S0 Q0 R0 M0_Mem S1 Q1 R1 M1_Mem F01)
    (stub01 : AssumedStub S0 Q0 R0 M0_Mem)
    (entry1 : VerifiedEntry S1 Q1 R1 M1_Mem)
    (sim12 : ExtSimConv S1 Q1 R1 M1_Mem S2 Q2 R2 M2_Mem F12)
    (stub12 : AssumedStub S1 Q1 R1 M1_Mem)
    (entry2 : VerifiedEntry S2 Q2 R2 M2_Mem)
    (n0 n1 n2 : DagNodeSummary)
    (e01 e12 : DagLinkEdge)
    (nodePlugins : List ExtPluginDisclosure)
    (effectiveGaps : List DisclosedGap)
    (effectivePlugins : List ExtPluginDisclosure) : Prop :=
  e01.callerIdx = 0 ∧ e01.calleeIdx = 1 ∧
  e12.callerIdx = 1 ∧ e12.calleeIdx = 2 ∧
  checkDagEdgesValid [n0, n1, n2] [e01, e12] = true ∧
  NodeBackedByEnvelope M0 prog0 entries0 stubs0 refs0 shapes0 n0 ∧
  NodeBackedByEnvelope M1 prog1 entries1 stubs1 refs1 shapes1 n1 ∧
  NodeBackedByEnvelope M2 prog2 entries2 stubs2 refs2 shapes2 n2 ∧
  EdgeBackedBySimConv M0 prog0 stubs0 refs0 shapes0 n0.gaps M1 prog1 entries1
    stubs1 shapes1 n1.gaps sim01 stub01 entry1 e01 ∧
  EdgeBackedBySimConv M1 prog1 stubs1 refs1 shapes1 n1.gaps M2 prog2 entries2
    stubs2 shapes2 n2.gaps sim12 stub12 entry2 e12 ∧
  effectiveGaps = dagEffectiveGaps [n0, n1, n2] [e01, e12] ∧
  effectivePlugins = nodePlugins ++ dagEdgeSimPlugins [e01, e12]

/-- Every `ThreeHopLinkedEnvelopes` witness induces a coupled
`DagLinkedEnvelope` whose node and edge predicates enforce the exact per-index
`NodeBackedByEnvelope` and per-edge `EdgeBackedBySimConv` obligations alongside
`dagEdgeSimPlugins`. -/
theorem threeHopLinkedEnvelopes_to_dag
    {P0 B0 S0 Q0 R0 M0_Mem : Type}
    {P1 B1 S1 Q1 R1 M1_Mem : Type}
    {P2 B2 S2 Q2 R2 M2_Mem F01 F12 : Type}
    {M0 : ExecutionModel P0 B0 S0 Q0 R0 M0_Mem} {prog0 : P0}
    {entries0 : List (VerifiedEntry S0 Q0 R0 M0_Mem)}
    {stubs0 : List (AssumedStub S0 Q0 R0 M0_Mem)}
    {refs0 : List (RefutationEntry S0 Q0)} {shapes0 : List ClaimShape}
    {M1 : ExecutionModel P1 B1 S1 Q1 R1 M1_Mem} {prog1 : P1}
    {entries1 : List (VerifiedEntry S1 Q1 R1 M1_Mem)}
    {stubs1 : List (AssumedStub S1 Q1 R1 M1_Mem)}
    {refs1 : List (RefutationEntry S1 Q1)} {shapes1 : List ClaimShape}
    {M2 : ExecutionModel P2 B2 S2 Q2 R2 M2_Mem} {prog2 : P2}
    {entries2 : List (VerifiedEntry S2 Q2 R2 M2_Mem)}
    {stubs2 : List (AssumedStub S2 Q2 R2 M2_Mem)}
    {refs2 : List (RefutationEntry S2 Q2)} {shapes2 : List ClaimShape}
    {sim01 : ExtSimConv S0 Q0 R0 M0_Mem S1 Q1 R1 M1_Mem F01}
    {stub01 : AssumedStub S0 Q0 R0 M0_Mem}
    {entry1 : VerifiedEntry S1 Q1 R1 M1_Mem}
    {sim12 : ExtSimConv S1 Q1 R1 M1_Mem S2 Q2 R2 M2_Mem F12}
    {stub12 : AssumedStub S1 Q1 R1 M1_Mem}
    {entry2 : VerifiedEntry S2 Q2 R2 M2_Mem}
    {n0 n1 n2 : DagNodeSummary} {e01 e12 : DagLinkEdge}
    {nodePlugins effectivePlugins : List ExtPluginDisclosure}
    {effectiveGaps : List DisclosedGap}
    (hChain : ThreeHopLinkedEnvelopes M0 prog0 entries0 stubs0 refs0 shapes0
      M1 prog1 entries1 stubs1 refs1 shapes1
      M2 prog2 entries2 stubs2 refs2 shapes2
      sim01 stub01 entry1 sim12 stub12 entry2 n0 n1 n2 e01 e12 nodePlugins
      effectiveGaps effectivePlugins) :
    DagLinkedEnvelope [n0, n1, n2] [e01, e12]
      (fun idx nd =>
        match idx with
        | 0 => NodeBackedByEnvelope M0 prog0 entries0 stubs0 refs0 shapes0 nd
        | 1 => NodeBackedByEnvelope M1 prog1 entries1 stubs1 refs1 shapes1 nd
        | _ => NodeBackedByEnvelope M2 prog2 entries2 stubs2 refs2 shapes2 nd)
      (fun ed =>
        (ed = e01 ∧
          EdgeBackedBySimConv M0 prog0 stubs0 refs0 shapes0 n0.gaps M1 prog1
            entries1 stubs1 shapes1 n1.gaps sim01 stub01 entry1 ed) ∨
        (ed = e12 ∧
          EdgeBackedBySimConv M1 prog1 stubs1 refs1 shapes1 n1.gaps M2 prog2
            entries2 stubs2 shapes2 n2.gaps sim12 stub12 entry2 ed))
      nodePlugins effectiveGaps effectivePlugins := by
  have hValid := hChain.2.2.2.2.1
  have hN0 := hChain.2.2.2.2.2.1
  have hN1 := hChain.2.2.2.2.2.2.1
  have hN2 := hChain.2.2.2.2.2.2.2.1
  have hE01 := hChain.2.2.2.2.2.2.2.2.1
  have hE12 := hChain.2.2.2.2.2.2.2.2.2.1
  have hGaps := hChain.2.2.2.2.2.2.2.2.2.2.1
  have hPlugs := hChain.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨(fun h => by cases h), hValid, ?_, ?_, hGaps, hPlugs⟩
  · intro idx nd hNth
    cases idx with
    | zero =>
      injection hNth with hEq
      rw [← hEq]
      exact hN0
    | succ k =>
      cases k with
      | zero =>
        injection hNth with hEq
        rw [← hEq]
        exact hN1
      | succ m =>
        cases m with
        | zero =>
          injection hNth with hEq
          rw [← hEq]
          exact hN2
        | succ _ =>
          cases hNth
  · intro ed hMem
    cases hMem with
    | head => exact Or.inl ⟨rfl, hE01⟩
    | tail _ hTl =>
      cases hTl with
      | head => exact Or.inr ⟨rfl, hE12⟩
      | tail _ hNil => cases hNil

theorem dagEdge_acyclic_of_valid {nodes : List DagNodeSummary}
    {e : DagLinkEdge} (hVal : checkDagEdgeValid nodes e = true) :
    e.callerIdx < e.calleeIdx ∧ e.calleeIdx < nodes.length := by
  dsimp only [checkDagEdgeValid] at hVal
  have hLeft := bool_and_left hVal
  have h1 := (nat_blt_iff e.callerIdx e.calleeIdx).1 (bool_and_left hLeft)
  have h2 := (nat_blt_iff e.calleeIdx nodes.length).1 (bool_and_right hLeft)
  exact ⟨h1, h2⟩

theorem dagEdge_valid_of_mem {nodes : List DagNodeSummary} :
    ∀ {edges : List DagLinkEdge} {e : DagLinkEdge},
      checkDagEdgesValid nodes edges = true →
      e ∈ edges →
      checkDagEdgeValid nodes e = true
  | [], _, _, hMem => by cases hMem
  | _ :: _, _, hAll, hMem => by
    cases hMem with
    | head _ => exact bool_and_left hAll
    | tail _ hTl =>
      exact dagEdge_valid_of_mem (bool_and_right hAll) hTl

/-- Strict topological ordering `callerIdx < calleeIdx` rules out any 2-hop
mutual stub-discharge cycle (`A <-> B`). -/
theorem no_mutual_discharge_cycle {nodes : List DagNodeSummary}
    {edges : List DagLinkEdge} {e1 e2 : DagLinkEdge}
    (hValid : checkDagEdgesValid nodes edges = true)
    (hMem1 : e1 ∈ edges) (hMem2 : e2 ∈ edges)
    (h12 : e1.callerIdx = e2.calleeIdx)
    (h21 : e2.callerIdx = e1.calleeIdx) :
    False := by
  have hLt1 := (dagEdge_acyclic_of_valid (dagEdge_valid_of_mem hValid hMem1)).1
  have hLt2 := (dagEdge_acyclic_of_valid (dagEdge_valid_of_mem hValid hMem2)).1
  have hBack : e1.calleeIdx < e1.callerIdx := by
    rw [← h21, h12]
    exact hLt2
  exact Nat.lt_irrefl e1.callerIdx (Nat.lt_trans hLt1 hBack)

/-- Strict topological ordering rules out any 3-hop circular discharge chain
(`A -> B -> C -> A`). -/
theorem no_three_hop_discharge_cycle {nodes : List DagNodeSummary}
    {edges : List DagLinkEdge} {e1 e2 e3 : DagLinkEdge}
    (hValid : checkDagEdgesValid nodes edges = true)
    (hMem1 : e1 ∈ edges) (hMem2 : e2 ∈ edges) (hMem3 : e3 ∈ edges)
    (h12 : e1.calleeIdx = e2.callerIdx)
    (h23 : e2.calleeIdx = e3.callerIdx)
    (h31 : e3.calleeIdx = e1.callerIdx) :
    False := by
  have hLt1 := (dagEdge_acyclic_of_valid (dagEdge_valid_of_mem hValid hMem1)).1
  have hLt2 := (dagEdge_acyclic_of_valid (dagEdge_valid_of_mem hValid hMem2)).1
  have hLt3 := (dagEdge_acyclic_of_valid (dagEdge_valid_of_mem hValid hMem3)).1
  have h13 : e1.callerIdx < e3.callerIdx := by
    rw [← h23]
    have h12' : e1.callerIdx < e2.calleeIdx := by
      rw [h12] at hLt1
      exact Nat.lt_trans hLt1 hLt2
    exact h12'
  have hCycle : e1.callerIdx < e1.callerIdx := by
    have h31' : e3.callerIdx < e1.callerIdx := by
      rw [← h31]
      exact hLt3
    exact Nat.lt_trans h13 h31'
  exact Nat.lt_irrefl e1.callerIdx hCycle

/-! ## 4. Zero-Rewrite Graduation Combinators -/

/-- Bounded Boolean witness gate proving exact agreement `y = extSem x` for an
external or intrinsic operation.

Defined directly over `StepWp.BoolCertCut` rather than importing
`Anneal.Hybrid` so `Anneal.Framework.ExtensibleLink` stays language-agnostic and
does not pull Rust MIR modules (`Anneal.MirTotal.Ops`) into non-Rust language
cartridges; see `Anneal.Hybrid.ExtGateKit` for `CertifiedGate` builders. -/
structure InPlaceCertGate (In Out Wit : Type) (Pre : In → Prop)
    (extSem : In → Out) where
  maxWitness : In → Nat
  wSize      : Wit → Nat
  check      : In → Out → Wit → Bool
  sound      : ∀ x y w, Pre x → wSize w ≤ maxWitness x →
    check x y w = true → y = extSem x

/-- Complete bounded acceptance predicate (`wSize w ≤ maxWitness x && check`)
for an `InPlaceCertGate`. -/
@[expose] def inPlaceGateBoundedCheck {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out} (g : InPlaceCertGate In Out Wit Pre extSem)
    (p : In × Out × Wit) : Bool :=
  Nat.ble (g.wSize p.2.2) (g.maxWitness p.1) && g.check p.1 p.2.1 p.2.2

/-- Discharging an operation via a sealed `BoolCertCut` over an
`InPlaceCertGate` establishes exact `extSem x` behavior and any downstream
property `P x y` implied by `Pre x`. -/
theorem inPlaceCertGate_certCut_sound {In Out Wit : Type}
    {Pre : In → Prop} {extSem : In → Out}
    (g : InPlaceCertGate In Out Wit Pre extSem)
    (P : In → Out → Prop)
    (hSpec : ∀ x, Pre x → P x (extSem x))
    {x : In} {y : Out} {w : Wit}
    (hPre : Pre x)
    (hCut : BoolCertCut (inPlaceGateBoundedCheck g) (x, y, w)) :
    y = extSem x ∧ P x y := by
  have h0 := BoolCertCut.unseal hCut
  have h : (Nat.ble (g.wSize w) (g.maxWitness x) && g.check x y w) = true :=
    h0
  cases hB : Nat.ble (g.wSize w) (g.maxWitness x) with
  | false =>
    rw [hB] at h
    cases h
  | true =>
    rw [hB] at h
    have hEq : y = extSem x :=
      g.sound x y w hPre (Nat.le_of_ble_eq_true hB) h
    rw [hEq]
    exact ⟨rfl, hSpec x hPre⟩

/-- No `BoolCertCut` can seal a candidate `(x, y, w)` rejected by
`inPlaceGateBoundedCheck g` (whether due to witness-budget overflow or failed
checker evaluation). -/
theorem inPlaceCertGate_blocks_invalid_certCut {In Out Wit : Type}
    {Pre : In → Prop} {extSem : In → Out}
    (g : InPlaceCertGate In Out Wit Pre extSem)
    (x : In) (y : Out) (w : Wit)
    (hRej : inPlaceGateBoundedCheck g (x, y, w) = false) :
    ¬ BoolCertCut (inPlaceGateBoundedCheck g) (x, y, w) := by
  intro hCut
  have hTrue := BoolCertCut.unseal hCut
  rw [hRej] at hTrue
  cases hTrue

private theorem exists_ext_of_coneHasExtension :
    ∀ {cone : List OriginTag},
      coneHasExtension cone = true →
      ∃ extId sha, OriginTag.extensionModel extId sha ∈ cone
  | [], h => by cases h
  | hd :: tl, h => by
    change (isExtensionOrigin hd || coneHasExtension tl) = true at h
    cases hd with
    | foundation =>
      have ⟨id0, sha0, hTl⟩ := exists_ext_of_coneHasExtension h
      exact ⟨id0, sha0, List.Mem.tail _ hTl⟩
    | model =>
      have ⟨id0, sha0, hTl⟩ := exists_ext_of_coneHasExtension h
      exact ⟨id0, sha0, List.Mem.tail _ hTl⟩
    | capture =>
      have ⟨id0, sha0, hTl⟩ := exists_ext_of_coneHasExtension h
      exact ⟨id0, sha0, List.Mem.tail _ hTl⟩
    | specification =>
      have ⟨id0, sha0, hTl⟩ := exists_ext_of_coneHasExtension h
      exact ⟨id0, sha0, List.Mem.tail _ hTl⟩
    | proof =>
      have ⟨id0, sha0, hTl⟩ := exists_ext_of_coneHasExtension h
      exact ⟨id0, sha0, List.Mem.tail _ hTl⟩
    | extensionModel id0 sha0 =>
      exact ⟨id0, sha0, List.Mem.head _⟩

/-- Replacing an out-of-tree extension dependency `(targetId, targetSha)` in
`preCone` with a core-only `gateCone` (`coneHasExtension postCone = false`)
preserves bidirectional `ConeExactDisclosed` under `eraseGraduatedPlugin` and,
when no other extension dependencies or boundary assumptions remain, upgrades
the verdict from `.verifiedWithExtensions` to `.coreVerified`. -/
theorem cone_graduation_upgrades_verdict
    (targetId targetSha : String)
    (preCone gateCone : List OriginTag)
    (prePlugins : List ExtPluginDisclosure)
    (gaps : List DisclosedGap)
    (hInPre : OriginTag.extensionModel targetId targetSha ∈ preCone)
    (hExactPre : ConeExactDisclosed preCone prePlugins)
    (hPostCore :
      coneHasExtension
        (spliceExtOriginCone targetId targetSha gateCone preCone) = false)
    (hNoBoundary : hasBoundaryAssumption gaps = false) :
    let postCone := spliceExtOriginCone targetId targetSha gateCone preCone
    let postPlugins := eraseGraduatedPlugin targetId targetSha prePlugins
    ConeExactDisclosed postCone postPlugins ∧
    classifyExtVerdict false gaps prePlugins = .verifiedWithExtensions ∧
    classifyExtVerdict false gaps postPlugins = .coreVerified := by
  have hGateCore : coneHasExtension gateCone = false := by
    cases hGC : coneHasExtension gateCone with
    | false => rfl
    | true =>
      have ⟨id2, sha2, hInGate⟩ := exists_ext_of_coneHasExtension hGC
      have hInPost := mem_spliceExtOriginCone_of_inReplacement hInPre hInGate
      have hTrue := coneHasExtension_of_mem hInPost
      rw [hPostCore] at hTrue
      cases hTrue
  have hExactPost :=
    spliceExtOriginCone_preserves_coneExactDisclosed targetId targetSha
      hExactPre hGateCore
  have ⟨_, hMemPre⟩ := hExactPre.1 targetId targetSha hInPre
  have hNonEmpty : (!prePlugins.isEmpty) = true :=
    extPlugins_nonEmpty_of_mem hMemPre
  have hPreVerdict :
      classifyExtVerdict false gaps prePlugins = .verifiedWithExtensions := by
    dsimp only [classifyExtVerdict]
    rw [hNonEmpty]
    cases hasBoundaryAssumption gaps with
    | true => rfl
    | false => rfl
  have hEmptyPost :
      eraseGraduatedPlugin targetId targetSha prePlugins = [] :=
    extPlugins_empty_of_coreCone hPostCore hExactPost.2
  have hPostVerdict :
      classifyExtVerdict false gaps
        (eraseGraduatedPlugin targetId targetSha prePlugins) =
        .coreVerified := by
    rw [hEmptyPost]
    dsimp only [classifyExtVerdict]
    rw [hNoBoundary]
    rfl
  exact ⟨hExactPost, hPreVerdict, hPostVerdict⟩

/-- Conversely, if `gateCone` itself still depends on an
`OriginTag.extensionModel extId2 sha2` (for instance, because `extSem` is
defined in an extension model rather than over core origins), splicing
`gateCone` in place of `(targetId, targetSha)` cannot classify as
`.coreVerified` under any `ConeDisclosed` plugin ledger. -/
theorem cone_graduation_blocked_by_ext_gate
    (taintedRun : Bool)
    (targetId targetSha extId2 sha2 : String)
    (preCone gateCone : List OriginTag)
    (gaps : List DisclosedGap)
    (postPlugins : List ExtPluginDisclosure)
    (hInPre : OriginTag.extensionModel targetId targetSha ∈ preCone)
    (hExtInGate : OriginTag.extensionModel extId2 sha2 ∈ gateCone)
    (hPostDisc :
      ConeDisclosed
        (spliceExtOriginCone targetId targetSha gateCone preCone)
        postPlugins) :
    classifyExtVerdict taintedRun gaps postPlugins ≠ .coreVerified := by
  have hInPost :
      OriginTag.extensionModel extId2 sha2 ∈
        spliceExtOriginCone targetId targetSha gateCone preCone :=
    mem_spliceExtOriginCone_of_inReplacement hInPre hExtInGate
  exact cone_completeness_prevents_core_spoofing taintedRun
    (spliceExtOriginCone targetId targetSha gateCone preCone) gaps
    postPlugins extId2 sha2 hInPost hPostDisc

/-- Post-support model refinement relation (`M_core` refines `M_ext` on the
target program): once `M_core` supports the operations used by `prog` so every
`M_ext`-well-formed entry query is also `M_core`-well-formed and `M_core`
produces no outcomes or divergences beyond `M_ext`, contracts proved over
`M_ext` transfer to `M_core` without modification. (Programs exercising
operations that `M_core` still rejects as `.unsupported` fail `wellFormed_imp`
and cannot graduate until `M_core` supports them.) -/
structure ModelContains {Prog Body Sig Query Ret Mem : Type}
    (M_core M_ext : ExecutionModel Prog Body Sig Query Ret Mem)
    (coreGaps : List DisclosedGap) : Prop where
  bodyIsExternal_eq : ∀ b, M_core.bodyIsExternal b = M_ext.bodyIsExternal b
  bodyIdentity_eq   : ∀ b, M_core.bodyIdentity b = M_ext.bodyIdentity b
  bodyIsUnsafe_eq   : ∀ b, M_core.bodyIsUnsafe b = M_ext.bodyIsUnsafe b
  bodyMatchesSig_eq : ∀ b s,
    M_core.bodyMatchesSig b s = M_ext.bodyMatchesSig b s
  requiredGaps_sub  : ∀ b g, g ∈ M_core.requiredGaps b → g ∈ coreGaps
  entryDom_iff      : ∀ b q, M_core.entryDom b q ↔ M_ext.entryDom b q
  wellFormed_imp    : ∀ prog defId q,
    M_ext.wellFormed (M_ext.execForBody prog defId) q →
    M_core.wellFormed (M_core.execForBody prog defId) q
  produces_sub      : ∀ prog defId q out,
    M_core.produces (M_core.execForBody prog defId) q out →
    M_ext.produces (M_ext.execForBody prog defId) q out
  diverges_sub      : ∀ prog defId q,
    M_core.diverges (M_core.execForBody prog defId) q →
    M_ext.diverges (M_ext.execForBody prog defId) q
  returnValid_imp   : ∀ b r m,
    M_ext.returnValid b r m → M_core.returnValid b r m
  memValid_imp      : ∀ m, M_ext.memValid m → M_core.memValid m

/-- Body-level zero-rewrite graduation: transfers `BodySatisfiesEntry` from
`M_ext` to a refining `M_core` with zero edits to `e : VerifiedEntry`. -/
theorem graduate_entry_zero_rewrite {Prog Body Sig Query Ret Mem : Type}
    {M_core M_ext : ExecutionModel Prog Body Sig Query Ret Mem}
    {prog : Prog} {defId : Nat}
    {extGaps coreGaps : List DisclosedGap}
    {body : Body} {e : VerifiedEntry Sig Query Ret Mem}
    (hCont : ModelContains M_core M_ext coreGaps)
    (hWaiv : .waivedInhabitation e.identity ∈ extGaps →
      .waivedInhabitation e.identity ∈ coreGaps)
    (hExt : BodySatisfiesEntry M_ext prog defId extGaps body e) :
    BodySatisfiesEntry M_core prog defId coreGaps body e := by
  have hNotExt : M_core.bodyIsExternal body = false := by
    rw [hCont.bodyIsExternal_eq body]
    exact hExt.1
  have hId : M_core.bodyIdentity body = e.identity := by
    rw [hCont.bodyIdentity_eq body]
    exact hExt.2.1
  have hSig : M_core.bodyMatchesSig body e.sig = true := by
    rw [hCont.bodyMatchesSig_eq body e.sig]
    exact hExt.2.2.1
  have hU : M_core.bodyIsUnsafe body = M_ext.bodyIsUnsafe body :=
    hCont.bodyIsUnsafe_eq body
  refine ⟨hNotExt, hId, hSig, hCont.requiredGaps_sub body, ?_, ?_, ?_⟩
  · intro q hDomC hSafeC
    rw [hU] at hSafeC
    exact hCont.wellFormed_imp prog defId q
      (hExt.2.2.2.2.1 q ((hCont.entryDom_iff body q).1 hDomC) hSafeC)
  · intro q hDomC hBehC
    rw [hU] at hBehC
    have hEB := hExt.2.2.2.2.2.1 q ((hCont.entryDom_iff body q).1 hDomC) hBehC
    refine ⟨fun hTerm hDivC =>
      hEB.1 hTerm (hCont.diverges_sub prog defId q hDivC), ?_, ?_, ?_⟩
    · intro r m hProdC
      have ⟨hRV, hPost⟩ :=
        hEB.2.1 r m (hCont.produces_sub prog defId q (.returned r m) hProdC)
      exact ⟨hCont.returnValid_imp body r m hRV, hPost⟩
    · intro m hProdC
      have ⟨hMV, hUnw, hPost⟩ :=
        hEB.2.2.1 m (hCont.produces_sub prog defId q (.unwound m) hProdC)
      exact ⟨hCont.memValid_imp m hMV, hUnw, hPost⟩
    · intro m hProdC
      have ⟨hMV, hAbt, hPost⟩ :=
        hEB.2.2.2 m (hCont.produces_sub prog defId q (.aborted m) hProdC)
      exact ⟨hCont.memValid_imp m hMV, hAbt, hPost⟩
  · cases hExt.2.2.2.2.2.2 with
    | inl hInh =>
      refine Or.inl ⟨hInh.1, ?_⟩
      rw [hU]
      cases hInh.2 with
      | inl hEx =>
        cases hEx with
        | intro q0 hQ0 =>
          exact Or.inl ⟨q0, (hCont.entryDom_iff body q0).2 hQ0.1, hQ0.2⟩
      | inr hEmpty =>
        exact Or.inr
          (fun q hDomC => hEmpty q ((hCont.entryDom_iff body q).1 hDomC))
    | inr hW =>
      exact Or.inr ⟨hW.1, hWaiv hW.2⟩

/-- Envelope-level refinement pairing `ModelContains` with `EnvelopeCommonValid`
on `M_core`, identical `bodyAt` indexing, and fault/stub preservation so a full
structured `EnvelopeTheorem` graduates from `M_ext` to `M_core`. -/
structure EnvelopeModelRefines {Prog Body Sig Query Ret Mem : Type}
    (M_core M_ext : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog) (claimShapes : List ClaimShape)
    (extGaps coreGaps : List DisclosedGap) : Prop where
  contains   : ModelContains M_core M_ext coreGaps
  commonCore : EnvelopeCommonValid M_core prog claimShapes coreGaps
  bodyAt_eq  : ∀ defId, M_core.bodyAt prog defId = M_ext.bodyAt prog defId
  faults_imp : ∀ defId q,
    M_ext.faultsUB (M_ext.execForBody prog defId) q →
    M_core.faultsUB (M_core.execForBody prog defId) q
  waived_sub : ∀ id, .waivedInhabitation id ∈ extGaps →
    .waivedInhabitation id ∈ coreGaps
  callee_sub : ∀ id, .assumedExternalCallee id ∈ extGaps →
    .assumedExternalCallee id ∈ coreGaps

/-- Full `EnvelopeTheorem` zero-rewrite graduation: transports a proved
structured `EnvelopeTheorem` from `M_ext` to `M_core` with zero modifications to
authored `entries`, `stubs`, or `refutations`. -/
theorem graduate_envelope_zero_rewrite {Prog Body Sig Query Ret Mem : Type}
    {M_core M_ext : ExecutionModel Prog Body Sig Query Ret Mem}
    {prog : Prog}
    {entries : List (VerifiedEntry Sig Query Ret Mem)}
    {stubs : List (AssumedStub Sig Query Ret Mem)}
    {refs : List (RefutationEntry Sig Query)}
    {claimShapes : List ClaimShape}
    {extGaps coreGaps : List DisclosedGap}
    (hRef : EnvelopeModelRefines M_core M_ext prog claimShapes extGaps coreGaps)
    (hEnv : EnvelopeTheorem
      (mkEnvelope M_ext prog entries stubs refs claimShapes extGaps)) :
    EnvelopeTheorem
      (mkEnvelope M_core prog entries stubs refs claimShapes coreGaps) := by
  have hCont := hRef.contains
  refine ⟨hRef.commonCore, hEnv.2.1, hEnv.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro e hMem
    have ⟨defId, body, hAtE, hSatE⟩ := hEnv.2.2.2.1 e hMem
    refine ⟨defId, body, ?_,
      graduate_entry_zero_rewrite hCont (hRef.waived_sub e.identity) hSatE⟩
    rw [hRef.bodyAt_eq defId]
    exact hAtE
  · intro s hMem
    have ⟨defId, body, hAtE, hStubE⟩ := hEnv.2.2.2.2.1 s hMem
    refine ⟨defId, body, ?_, ?_⟩
    · rw [hRef.bodyAt_eq defId]
      exact hAtE
    · have hExtB : M_core.bodyIsExternal body = true := by
        rw [hCont.bodyIsExternal_eq body]
        exact hStubE.1
      have hIdB : M_core.bodyIdentity body = s.identity := by
        rw [hCont.bodyIdentity_eq body]
        exact hStubE.2.1
      have hSigB : M_core.bodyMatchesSig body s.sig = true := by
        rw [hCont.bodyMatchesSig_eq body s.sig]
        exact hStubE.2.2.1
      refine ⟨hExtB, hIdB, hSigB, hCont.requiredGaps_sub body,
        hRef.callee_sub s.identity hStubE.2.2.2.2.1, ?_⟩
      intro q hDomC hBehC
      rw [hCont.bodyIsUnsafe_eq body] at hBehC
      have hR := hStubE.2.2.2.2.2 q ((hCont.entryDom_iff body q).1 hDomC) hBehC
      cases hR with
      | inl hT => exact Or.inl hT
      | inr h1 =>
        cases h1 with
        | inl hRet =>
          cases hRet with
          | intro r hRm =>
            cases hRm with
            | intro m hBoth =>
              exact Or.inr (Or.inl
                ⟨r, m, hCont.returnValid_imp body r m hBoth.1, hBoth.2⟩)
        | inr h2 =>
          cases h2 with
          | inl hUnw =>
            cases hUnw.2 with
            | intro m hBoth =>
              exact Or.inr (Or.inr (Or.inl
                ⟨hUnw.1, m, hCont.memValid_imp m hBoth.1, hBoth.2⟩))
          | inr hAbt =>
            cases hAbt.2 with
            | intro m hBoth =>
              exact Or.inr (Or.inr (Or.inr
                ⟨hAbt.1, m, hCont.memValid_imp m hBoth.1, hBoth.2⟩))
  · intro r hMem
    have ⟨hShape, defId, body, hAtE, hRefE⟩ := hEnv.2.2.2.2.2.1 r hMem
    refine ⟨hShape, defId, body, ?_, ?_⟩
    · rw [hRef.bodyAt_eq defId]
      exact hAtE
    · have hNotExt : M_core.bodyIsExternal body = false := by
        rw [hCont.bodyIsExternal_eq body]
        exact hRefE.1
      have hId : M_core.bodyIdentity body = r.identity := by
        rw [hCont.bodyIdentity_eq body]
        exact hRefE.2.1
      have hSig : M_core.bodyMatchesSig body r.sig = true := by
        rw [hCont.bodyMatchesSig_eq body r.sig]
        exact hRefE.2.2.1
      cases hRefE.2.2.2.2 with
      | intro q hQ =>
        refine ⟨hNotExt, hId, hSig, hCont.requiredGaps_sub body, q,
          (hCont.entryDom_iff body q).2 hQ.1, ?_, hQ.2.2.1,
          hRef.faults_imp defId q hQ.2.2.2⟩
        rw [hCont.bodyIsUnsafe_eq body]
        exact hQ.2.1
  · intro defId body hAtC
    rw [hCont.bodyIdentity_eq body]
    rw [hRef.bodyAt_eq defId] at hAtC
    exact hEnv.2.2.2.2.2.2 defId body hAtC

end Anneal.Framework.ExtensibleLink

end
