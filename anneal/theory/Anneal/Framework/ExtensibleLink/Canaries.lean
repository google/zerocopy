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
public import Trusted.Framework
public import Anneal.InitLemmas
public import Anneal.Framework.StepWp
public import Anneal.Framework.ExtensibleLink

public section

/-!
# Soundness Canaries and Counterexamples
(`Anneal.Framework.ExtensibleLink.Canaries`)

Exercises every soundness guard and negative counterexample in
`Anneal.Framework.ExtensibleLink`:

1. **Trap 1 (`silentStuckExecModel`):** Without `ModelTotal`, a small-step
   semantics with a missing branch (`produces := False`, `diverges := False`,
   `wellFormed := True`) satisfies `EnvelopeTheorem` for
   `impossibleTotalContract` (`postReturn := False`); `ModelTotal` blocks this.
2. **Trap 2 (2-Hop Mutual Cycle & Homonym Stub Laundering):** Naive global
   erasure wipes both mutual-recursion stubs (`foo <-> bar`) and undischarged
   homonym stubs (`"memcpy"` on Node 2), whereas `checkDagEdgesValid` and
   `dagEffectiveGaps` reject cycles and preserve Node 2's gap.
3. **Coupled 3-Hop Cross-Language DAG, Safety-Only Outcome Bounds, Side
   Conditions, & Stuck-Callee Edge Rejection Canaries:** Constructs three proved
   `NodeBackedByEnvelope` witnesses (`mir_caller -> c11_shim -> c11_leaf`) and
   two proved `EdgeBackedBySimConv` witnesses, while two-sidedly proving that
   safety-only aborting or invalid-returning callees, caller existential
   refutations, caller model/shape-forced callee gaps, unlicensed or
   missing-gap callee claim shapes (both direct and transitively across 3 hops),
   vacuous unwaived caller stubs, and silent-stuck or unadmitted callees are all
   rejected.
4. **Two-Sided `add_scaled_metadata` Gate, Cone Graduation, & Envelope
   Graduation Canaries:** Exercises `InPlaceCertGate` (`BoolCertCut.seal` vs.
   `¬ BoolCertCut` on bad outputs and oversized witnesses), before/after
   `ConeExactDisclosed` verdict graduation (plus blocking when `gateCone` still
   references `OriginTag.extensionModel`), and `graduate_envelope_zero_rewrite`
   on `zerocopy::layout::add_scaled_metadata`.
-/

namespace Anneal.Framework.ExtensibleLink.Canaries

open Trusted.Framework Anneal.InitLemmas Anneal.Framework.StepWp
open Anneal.Framework.ExtensibleLink

private theorem str_nonEmpty_of_beq_false {s : String}
    (h : (s == "") = false) : s ≠ "" := by
  intro hEq
  rw [hEq] at h
  cases h

private theorem str_ne_of_beq_false {a b : String}
    (h : (a == b) = false) : a ≠ b := by
  intro hEq
  rw [hEq] at h
  have hRefl : (b == b) = true := decide_eq_true rfl
  rw [hRefl] at h
  cases h

private theorem not_mem_cons {α : Type} {x y : α} {ys : List α}
    (hNe : x ≠ y) (hTl : ¬ (x ∈ ys)) (hMem : x ∈ y :: ys) : False := by
  cases hMem with
  | head => exact hNe rfl
  | tail _ h => exact hTl h

/-! ## 1. Trap 1 Counterexample: Stuck `ExecutionModel` Proves `False` Post -/

/-- A defective out-of-tree `ExecutionModel` whose step relation forgot an arm:
`wellFormed` holds, `diverges` is `False`, and `produces` is `False`. -/
@[expose] def mkSilentStuckModel (pid fnId : String) :
    ExecutionModel Unit Unit Unit Nat Nat Unit where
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
  bodyIdentity     := fun _ => fnId
  bodyIsUnsafe     := fun _ => false
  bodyIsExternal   := fun _ => false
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

@[expose] def silentStuckExecModel :
    ExecutionModel Unit Unit Unit Nat Nat Unit :=
  mkSilentStuckModel "stuck_ext" "stuck_fn"

@[expose] def stuckImpossibleEntry : VerifiedEntry Unit Nat Nat Unit where
  identity         := "stuck_fn"
  sig              := ()
  contract         := impossibleTotalContract Nat Nat Unit
  requireInhabited := true

private theorem proveStuckEnvelope (pid fnId : String)
    (hPid : (pid == "") = false)
    (hFn : (fnId == "") = false) :
    EnvelopeTheorem
      (mkEnvelope (mkSilentStuckModel pid fnId) ()
        [{ identity := fnId, sig := (),
           contract := impossibleTotalContract Nat Nat Unit,
           requireInhabited := true }]
        [] [] [.forallSafety, .termination]
        [.unbridgedSemantics pid]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨str_nonEmpty_of_beq_false hPid, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
      (fun _ h => by cases h)⟩
    intro cs hCs
    cases hCs with
    | head => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hTl =>
      cases hTl with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | head =>
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ hNil => cases hNil
  · exact ⟨str_nonEmpty_of_beq_false hFn, (fun _ h => by cases h), True.intro⟩
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head =>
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

/-- Without `ModelTotal`, `silentStuckExecModel` satisfies the full
`EnvelopeTheorem` for `impossibleTotalContract` (`postReturn := False`)! -/
theorem stuck_model_vacuously_proves_false_envelope :
    EnvelopeTheorem
      (mkEnvelope silentStuckExecModel () [stuckImpossibleEntry] [] []
        [.forallSafety, .termination] [.unbridgedSemantics "stuck_ext"]) :=
  proveStuckEnvelope "stuck_ext" "stuck_fn" rfl rfl

/-- Conversely, `mkSilentStuckModel` fails `ModelTotal`. -/
theorem mkSilentStuckModel_not_modelTotal (pid fnId : String) :
    ¬ ModelTotal (mkSilentStuckModel pid fnId) := by
  intro hTot
  cases hTot () 0 () 0 rfl rfl rfl rfl True.intro True.intro with
  | inl hOut =>
    cases hOut with
    | intro _ hP => exact hP
  | inr hDiv => exact hDiv

theorem silentStuckExecModel_not_modelTotal :
    ¬ ModelTotal silentStuckExecModel :=
  mkSilentStuckModel_not_modelTotal "stuck_ext" "stuck_fn"

/-! ## 2. Trap 2 Counterexamples: Naive Global Erasure vs. `dagEffectiveGaps` -/

/-- Naive unordered global stub erasure across concatenated gap lists. -/
@[expose] def eraseGlobalStub (sym : String) (gaps : List DisclosedGap) :
    List DisclosedGap :=
  List.foldr
    (fun g acc =>
      match g with
      | .assumedExternalCallee id =>
        match id == sym with
        | true => acc
        | false => .assumedExternalCallee id :: acc
      | other => other :: acc)
    [] gaps

theorem cyclic_two_hop_global_erase_unsound :
    let gapsA : List DisclosedGap := [.assumedExternalCallee "bar"]
    let gapsB : List DisclosedGap := [.assumedExternalCallee "foo"]
    eraseGlobalStub "foo" (eraseGlobalStub "bar" (gapsA ++ gapsB)) = [] :=
  rfl

theorem global_erase_launders_homonym_stub :
    let gaps0 : List DisclosedGap := [.assumedExternalCallee "memcpy"]
    let gaps1 : List DisclosedGap := []
    let gaps2 : List DisclosedGap := [.assumedExternalCallee "memcpy"]
    eraseGlobalStub "memcpy" (gaps0 ++ gaps1 ++ gaps2) = [] :=
  rfl

theorem dagEffectiveGaps_preserves_homonym_and_rejects_cycle :
    let homonymNodes : List DagNodeSummary :=
      [ { profileId := "mir_v2", entryIds := ["caller"],
          stubIds := ["memcpy"], gaps := [.assumedExternalCallee "memcpy"] },
        { profileId := "cpp_c11", entryIds := ["memcpy"],
          stubIds := [], gaps := [] },
        { profileId := "wasm_m0", entryIds := ["other"],
          stubIds := ["memcpy"], gaps := [.assumedExternalCallee "memcpy"] } ]
    let fwdEdge : DagLinkEdge :=
      { callerIdx := 0, calleeIdx := 1, sym := "memcpy",
        simExtId := "c_abi", simConeSha256 := "sha256:abi0" }
    let cycleNodes : List DagNodeSummary :=
      [ { profileId := "mir_v2", entryIds := ["foo"],
          stubIds := ["bar"], gaps := [.assumedExternalCallee "bar"] },
        { profileId := "cpp_c11", entryIds := ["bar"],
          stubIds := ["foo"], gaps := [.assumedExternalCallee "foo"] } ]
    let cycleFwd : DagLinkEdge :=
      { callerIdx := 0, calleeIdx := 1, sym := "bar",
        simExtId := "c_abi", simConeSha256 := "sha256:abi0" }
    let cycleBack : DagLinkEdge :=
      { callerIdx := 1, calleeIdx := 0, sym := "foo",
        simExtId := "c_abi", simConeSha256 := "sha256:abi0" }
    checkDagEdgesValid homonymNodes [fwdEdge] = true ∧
    dagEffectiveGaps homonymNodes [fwdEdge] =
      [.assumedExternalCallee "memcpy"] ∧
    checkDagEdgeValid cycleNodes cycleFwd = true ∧
    checkDagEdgeValid cycleNodes cycleBack = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 3. Coupled 3-Hop Cross-Language DAG & Stuck-Callee Edge Canaries -/

/-- Deterministic 1-local + 1-stub model (`idx = 0` local, `idx = 1` stub). -/
@[expose] def mkTwoBodyDetModel (pid localName stubName : String)
    (fn : Nat → Nat) : ExecutionModel Unit Bool Unit Nat Nat Unit where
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
  bodyIdentity     := fun isStub => if isStub then stubName else localName
  bodyIsUnsafe     := fun _ => false
  bodyIsExternal   := fun isStub => isStub
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := []
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun p _ => p
  wellFormed       := fun _ _ => True
  produces         := fun _ q out => out = .returned (fn q) ()
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

theorem mkTwoBodyDetModel_modelTotal (pid localName stubName : String)
    (fn : Nat → Nat) :
    ModelTotal (mkTwoBodyDetModel pid localName stubName fn) :=
  fun _ _ _ q _ _ _ _ _ _ => Or.inl ⟨.returned (fn q) (), rfl⟩

/-- Deterministic 1-local leaf model (`idx = 0` local, zero external stubs). -/
@[expose] def mkOneBodyDetModel (pid localName : String)
    (fn : Nat → Nat) : ExecutionModel Unit Unit Unit Nat Nat Unit where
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
  bodyIdentity     := fun _ => localName
  bodyIsUnsafe     := fun _ => false
  bodyIsExternal   := fun _ => false
  bodyMatchesSig   := fun _ _ => true
  modelGaps        := []
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ _ => True
  returnValid      := fun _ _ _ => True
  memValid         := fun _ => True
  execForBody      := fun p _ => p
  wellFormed       := fun _ _ => True
  produces         := fun _ q out => out = .returned (fn q) ()
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

theorem mkOneBodyDetModel_modelTotal (pid localName : String)
    (fn : Nat → Nat) :
    ModelTotal (mkOneBodyDetModel pid localName fn) :=
  fun _ _ _ q _ _ _ _ _ _ => Or.inl ⟨.returned (fn q) (), rfl⟩

@[expose] def addConstContract (k : Nat) : FnContract Nat Nat Unit where
  safetyPre   := fun _ => True
  behaviorPre := fun _ => True
  postReturn  := fun q r _ => r = q + k
  postUnwind  := fun _ _ => False
  postAbort   := fun _ _ => False
  effects     := { terminates := true, noUnwind := true, noAbort := true }

@[expose] def identityNatSimConv :
    ExtSimConv Unit Nat Nat Unit Unit Nat Nat Unit Unit where
  extId      := "nat_id_abi"
  coneSha256 := "sha256:nat_id_01"
  abiCompat  := fun _ _ => true
  relQuery   := fun _ qa qb => qb = qa
  relReturn  := fun _ rb mb ra ma => ra = rb ∧ ma = mb
  relUnwind  := fun _ mb ma => ma = mb
  relAbort   := fun _ mb ma => ma = mb

@[expose] def node0Model :=
  mkTwoBodyDetModel "mir_v2" "rust_caller" "c11_shim" (fun q => q + 4)
@[expose] def node1Model :=
  mkTwoBodyDetModel "cpp_c11" "c11_shim" "c11_leaf" (fun q => q + 3)
@[expose] def node2Model :=
  mkOneBodyDetModel "cpp_c11" "c11_leaf" (fun q => q + 1)

@[expose] def entry0 : VerifiedEntry Unit Nat Nat Unit :=
  { identity := "rust_caller", sig := (), contract := addConstContract 4 }
@[expose] def stub01 : AssumedStub Unit Nat Nat Unit :=
  { identity := "c11_shim", sig := (), contract := addConstContract 3 }
@[expose] def entry1 : VerifiedEntry Unit Nat Nat Unit :=
  { identity := "c11_shim", sig := (), contract := addConstContract 3 }
@[expose] def stub12 : AssumedStub Unit Nat Nat Unit :=
  { identity := "c11_leaf", sig := (), contract := addConstContract 1 }
@[expose] def entry2 : VerifiedEntry Unit Nat Nat Unit :=
  { identity := "c11_leaf", sig := (), contract := addConstContract 1 }

@[expose] def summary0 : DagNodeSummary :=
  { profileId := "mir_v2", entryIds := ["rust_caller"], stubIds := ["c11_shim"],
    refIds := [], claimShapes := [.forallSafety, .termination],
    gaps := [.unbridgedSemantics "mir_v2", .assumedExternalCallee "c11_shim"] }
@[expose] def summary1 : DagNodeSummary :=
  { profileId := "cpp_c11", entryIds := ["c11_shim"], stubIds := ["c11_leaf"],
    refIds := [], claimShapes := [.forallSafety, .termination],
    gaps := [.unbridgedSemantics "cpp_c11", .assumedExternalCallee "c11_leaf"] }
@[expose] def summary2 : DagNodeSummary :=
  { profileId := "cpp_c11", entryIds := ["c11_leaf"], stubIds := [],
    refIds := [], claimShapes := [.forallSafety, .termination],
    gaps := [.unbridgedSemantics "cpp_c11"] }

private theorem proveTwoBodyNode (pid locId stubId : String) (kLoc kStub : Nat)
    (hPid : (pid == "") = false)
    (hLoc : (locId == "") = false)
    (hStub : (stubId == "") = false)
    (hNe : (locId == stubId) = false) :
    NodeBackedByEnvelope
      (mkTwoBodyDetModel pid locId stubId (fun q => q + kLoc)) ()
      [{ identity := locId, sig := (), contract := addConstContract kLoc }]
      [{ identity := stubId, sig := (), contract := addConstContract kStub }]
      [] [.forallSafety, .termination]
      { profileId := pid, entryIds := [locId], stubIds := [stubId],
        refIds := [], claimShapes := [.forallSafety, .termination],
        gaps := [.unbridgedSemantics pid, .assumedExternalCallee stubId] } := by
  refine ⟨mkTwoBodyDetModel_modelTotal pid locId stubId (fun q => q + kLoc),
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨str_nonEmpty_of_beq_false hPid, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
      (fun _ h => by cases h)⟩
    intro cs hCs
    cases hCs with
    | head => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hTl =>
      cases hTl with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | head =>
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ hNil => cases hNil
  · refine ⟨str_nonEmpty_of_beq_false hLoc, ?_,
      str_nonEmpty_of_beq_false hStub, (fun _ h => by cases h), True.intro⟩
    intro _ hT
    cases hT with
    | head => exact str_ne_of_beq_false hNe
    | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head =>
      refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        (fun _ _ _ => True.intro), ?_,
        Or.inl ⟨rfl,
          Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
      intro _ _ _
      exact ⟨(fun _ h => h),
        (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
        (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head =>
      refine ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        List.Mem.tail _ (List.Mem.head _), ?_⟩
      intro q _ _
      exact Or.inr (Or.inl ⟨q + kStub, (), True.intro, rfl⟩)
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

private theorem twoShapeSubSelf :
    ∀ cs, cs ∈ ([.forallSafety, .termination] : List ClaimShape) →
      cs ∈ ([.forallSafety, .termination] : List ClaimShape) :=
  fun _ h => h

private theorem unbridgedLicensesSafetyTerm (pid : String)
    (gaps : List DisclosedGap)
    (M : ExecutionModel Unit Bool Unit Nat Nat Unit)
    (hGrade : M.oracleGrade = .unbridged pid)
    (hShapeGaps : M.claimShapeGaps = fun _ => []) :
    ∀ cs, cs ∈ ([.forallSafety, .termination] : List ClaimShape) →
      M.oracleGrade.licenses cs = true ∧
      (∀ g, g ∈ M.claimShapeGaps cs → g ∈ gaps) := by
  intro cs hCs
  rw [hGrade, hShapeGaps]
  cases hCs with
  | head => exact ⟨rfl, fun _ h => by cases h⟩
  | tail _ hTl =>
    cases hTl with
    | head => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hNil => cases hNil

private theorem unbridgedLicensesSafetyTermUnit (pid : String)
    (gaps : List DisclosedGap)
    (M : ExecutionModel Unit Unit Unit Nat Nat Unit)
    (hGrade : M.oracleGrade = .unbridged pid)
    (hShapeGaps : M.claimShapeGaps = fun _ => []) :
    ∀ cs, cs ∈ ([.forallSafety, .termination] : List ClaimShape) →
      M.oracleGrade.licenses cs = true ∧
      (∀ g, g ∈ M.claimShapeGaps cs → g ∈ gaps) := by
  intro cs hCs
  rw [hGrade, hShapeGaps]
  cases hCs with
  | head => exact ⟨rfl, fun _ h => by cases h⟩
  | tail _ hTl =>
    cases hTl with
    | head => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hNil => cases hNil

/-- Coupled 3-hop canary: constructs genuine `NodeBackedByEnvelope` proofs on
all three nodes and genuine `EdgeBackedBySimConv` proofs on both edges (`0 -> 1`
and `1 -> 2`), deriving `DagLinkedEnvelope` via
`threeHopLinkedEnvelopes_to_dag`, transferring return outcomes across both hops
(`stub12` and `stub01`), and recording `ExtPluginKind.simConv` disclosures so
`classifyExtVerdict` yields `.verifiedWithExtensions` (`≠ .coreVerified`). -/
theorem three_hop_coupled_dag_canary :
    let e01 : DagLinkEdge :=
      { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
        simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
    let e12 : DagLinkEdge :=
      { callerIdx := 1, calleeIdx := 2, sym := "c11_leaf",
        simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
    let effGaps : List DisclosedGap :=
      [ .unbridgedSemantics "mir_v2",
        .unbridgedSemantics "cpp_c11",
        .unbridgedSemantics "cpp_c11" ]
    let effPlugins : List ExtPluginDisclosure :=
      dagEdgeSimPlugins [e01, e12]
    ThreeHopLinkedEnvelopes
      node0Model () [entry0] [stub01] [] [.forallSafety, .termination]
      node1Model () [entry1] [stub12] [] [.forallSafety, .termination]
      node2Model () [entry2] [] [] [.forallSafety, .termination]
      identityNatSimConv stub01 entry1
      identityNatSimConv stub12 entry2
      summary0 summary1 summary2 e01 e12 [] effGaps effPlugins ∧
    classifyExtVerdict false effGaps effPlugins = .verifiedWithExtensions ∧
    (∃ r1 m1 r0 m0,
      identityNatSimConv.relReturn () 43 () r1 m1 ∧
      stub12.contract.postReturn 42 r1 m1 ∧
      identityNatSimConv.relReturn () 46 () r0 m0 ∧
      stub01.contract.postReturn 43 r0 m0) := by
  have hN0 := proveTwoBodyNode "mir_v2" "rust_caller" "c11_shim" 4 3
    rfl rfl rfl rfl
  have hN1 := proveTwoBodyNode "cpp_c11" "c11_shim" "c11_leaf" 3 1
    rfl rfl rfl rfl
  have hN2 : NodeBackedByEnvelope node2Model () [entry2] [] []
      [.forallSafety, .termination] summary2 := by
    refine ⟨mkOneBodyDetModel_modelTotal "cpp_c11" "c11_leaf" (fun q => q + 1),
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head =>
        exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ hNil => cases hNil
    · exact
        ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl,
            Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
        intro _ _ _
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro _ hMem; cases hMem
    · intro _ hMem; cases hMem
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hEntry1 :
      BodySatisfiesEntry node1Model () 0 summary1.gaps false entry1 :=
    ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ _ => True.intro),
      (fun _ _ _ => ⟨(fun _ h => h),
        (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
        (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩),
      Or.inl ⟨rfl, Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
  have hEntry2 : BodySatisfiesEntry node2Model () 0 summary2.gaps () entry2 :=
    ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ _ => True.intro),
      (fun _ _ _ => ⟨(fun _ h => h),
        (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
        (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩),
      Or.inl ⟨rfl, Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
  have hDis01 : ExtStubDischarged identityNatSimConv false false
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True) stub01 entry1 := by
    refine ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
    intro qa _ _
    refine ⟨⟨(), qa, rfl⟩, fun _ qb hEq => ⟨True.intro,
      ⟨fun _ => True.intro, True.intro⟩, ?_, (fun h => by cases h),
      (fun h => by cases h)⟩⟩
    intro rb mb _ hPost
    dsimp only [entry1, addConstContract] at hPost
    rw [hEq] at hPost
    refine ⟨⟨rb, mb, rfl, rfl⟩, fun ra _ hR => ⟨True.intro, fun _ => ?_⟩⟩
    dsimp only [stub01, addConstContract]
    rw [hR.1, hPost]
  have hDis12 : ExtStubDischarged identityNatSimConv false false
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True) stub12 entry2 := by
    refine ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
    intro qa _ _
    refine ⟨⟨(), qa, rfl⟩, fun _ qb hEq => ⟨True.intro,
      ⟨fun _ => True.intro, True.intro⟩, ?_, (fun h => by cases h),
      (fun h => by cases h)⟩⟩
    intro rb mb _ hPost
    dsimp only [entry2, addConstContract] at hPost
    rw [hEq] at hPost
    refine ⟨⟨rb, mb, rfl, rfl⟩, fun ra _ hR => ⟨True.intro, fun _ => ?_⟩⟩
    dsimp only [stub12, addConstContract]
    rw [hR.1, hPost]
  have hE01 : EdgeBackedBySimConv node0Model () [stub01] []
      [.forallSafety, .termination] summary0.gaps
      node1Model () [entry1] [stub12] [.forallSafety, .termination]
      summary1.gaps identityNatSimConv stub01 entry1
      { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
        simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" } :=
    { modelTotalB :=
        mkTwoBodyDetModel_modelTotal "cpp_c11" "c11_shim" "c11_leaf"
          (fun q => q + 3)
      progAdmittedA := rfl
      progAdmittedB := rfl
      refsA_empty := rfl
      no_existsWitnessA := not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
      shapes_sub := twoShapeSubSelf
      callee_licenses :=
        unbridgedLicensesSafetyTerm "cpp_c11" summary1.gaps node1Model rfl rfl
      no_caller_modelGap := fun h => by cases h
      no_caller_shapeGap := fun _ _ h => by cases h
      extId_nonEmpty := str_nonEmpty_of_beq_false rfl
      coneSha_nonEmpty := str_nonEmpty_of_beq_false rfl
      edge_extId := rfl
      edge_coneSha := rfl
      caller_lt_callee := Nat.zero_lt_succ 0
      stub_id := rfl
      callee_id := rfl
      stub_mem := List.Mem.head _
      callee_mem := List.Mem.head _
      callee_no_selfStub :=
        not_mem_cons (str_ne_of_beq_false rfl) (fun h => by cases h)
      callee_no_selfGap :=
        not_mem_cons (fun h => by cases h)
          (not_mem_cons
            (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
            (fun h => by cases h))
      witness :=
        ⟨1, true, 0, false, rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, rfl, (fun _ h => by cases h),
            List.Mem.tail _ (List.Mem.head _),
            fun q _ _ => Or.inr (Or.inl ⟨q + 3, (), True.intro, rfl⟩)⟩,
          Or.inl (Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩),
          hEntry1, hDis01⟩ }
  have hE12 : EdgeBackedBySimConv node1Model () [stub12] []
      [.forallSafety, .termination] summary1.gaps
      node2Model () [entry2] [] [.forallSafety, .termination] summary2.gaps
      identityNatSimConv stub12 entry2
      { callerIdx := 1, calleeIdx := 2, sym := "c11_leaf",
        simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" } :=
    { modelTotalB :=
        mkOneBodyDetModel_modelTotal "cpp_c11" "c11_leaf" (fun q => q + 1)
      progAdmittedA := rfl
      progAdmittedB := rfl
      refsA_empty := rfl
      no_existsWitnessA := not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
      shapes_sub := twoShapeSubSelf
      callee_licenses :=
        unbridgedLicensesSafetyTermUnit "cpp_c11" summary2.gaps node2Model rfl
          rfl
      no_caller_modelGap := fun h => by cases h
      no_caller_shapeGap := fun _ _ h => by cases h
      extId_nonEmpty := str_nonEmpty_of_beq_false rfl
      coneSha_nonEmpty := str_nonEmpty_of_beq_false rfl
      edge_extId := rfl
      edge_coneSha := rfl
      caller_lt_callee := Nat.succ_lt_succ (Nat.zero_lt_succ 0)
      stub_id := rfl
      callee_id := rfl
      stub_mem := List.Mem.head _
      callee_mem := List.Mem.head _
      callee_no_selfStub := fun h => by cases h
      callee_no_selfGap :=
        not_mem_cons (fun h => by cases h) (fun h => by cases h)
      witness :=
        ⟨1, true, 0, (), rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, rfl, (fun _ h => by cases h),
            List.Mem.tail _ (List.Mem.head _),
            fun q _ _ => Or.inr (Or.inl ⟨q + 1, (), True.intro, rfl⟩)⟩,
          Or.inl (Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩),
          hEntry2, hDis12⟩ }
  have hTrans12 := extStubDischarged_transfers_return node1Model node2Model ()
    0 summary2.gaps true () identityNatSimConv stub12 entry2 hEntry2 hDis12
    42 True.intro ⟨fun _ => True.intro, True.intro⟩ () 42 43 () rfl rfl
  have hTrans01 := extStubDischarged_transfers_return node0Model node1Model ()
    0 summary1.gaps true false identityNatSimConv stub01 entry1 hEntry1 hDis01
    43 True.intro ⟨fun _ => True.intro, True.intro⟩ () 43 46 () rfl rfl
  cases hTrans12 with
  | intro r1 hR1 =>
    cases hR1 with
    | intro m1 hM1 =>
      cases hTrans01 with
      | intro r0 hR0 =>
        cases hR0 with
        | intro m0 hM0 =>
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, hN0, hN1, hN2, hE01, hE12, rfl,
            rfl⟩, rfl, ⟨r1, m1, r0, m0, hM1.1, hM1.2.2, hM0.1, hM0.2.2⟩⟩

/-- Degenerate non-identity `ExtSimConv` ignoring callee return `rb` and
relating caller return `ra = frame + 1000`. -/
@[expose] def degenerateConstReturnSimConv :
    ExtSimConv Unit Nat Nat Unit Unit Nat Nat Unit Nat where
  extId      := "deg_const_return_sim"
  coneSha256 := "sha256:deg_sim_99"
  abiCompat  := fun _ _ => true
  relQuery   := fun f qa qb => f = qa ∧ qb = qa
  relReturn  := fun f _ mb ra ma => ra = f + 1000 ∧ ma = mb
  relUnwind  := fun _ mb ma => ma = mb
  relAbort   := fun _ mb ma => ma = mb

@[expose] def stubDeg01 : AssumedStub Unit Nat Nat Unit :=
  { identity := "c11_shim", sig := (), contract := addConstContract 1000 }

/-- Two-sided `ExtSimConv` disclosure canary inside a full coupled
`ThreeHopLinkedEnvelopes`:
1. *Sensitivity:* Even on admitted, `ModelTotal` models across all three hops,
   an unconstrained caller-chosen `ExtSimConv` (`degenerateConstReturnSimConv`)
   satisfies `ThreeHopLinkedEnvelopes` between `stubDeg01` (`q + 1000`),
   `entry1` (`q + 3`), and `entry2` (`q + 1`), erasing `.assumedExternalCallee`
   from `effGaps`.
2. *Machine-ledger guard:* `threeHopLinkedEnvelopes_to_dag`,
   `dagLinkedEnvelope_edge_prevents_core_verified`, and
   `dagLinkedEnvelope_callee_gap_never_core_verified` record
   `{ kind := .simConv, extId := "deg_const_return_sim", ... }` in `effPlugins`
   and block `.coreVerified`, forcing `classifyExtVerdict` to evaluate to
   `.verifiedWithExtensions`. -/
theorem degenerate_simConv_disclosed_blocks_coreVerified_canary :
    let degNode0 :=
      mkTwoBodyDetModel "mir_v2" "rust_caller" "c11_shim" (fun q => q + 1000)
    let degEntry0 : VerifiedEntry Unit Nat Nat Unit :=
      { identity := "rust_caller", sig := (),
        contract := addConstContract 1000 }
    let degEdge : DagLinkEdge :=
      { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
        simExtId := "deg_const_return_sim",
        simConeSha256 := "sha256:deg_sim_99" }
    let e12 : DagLinkEdge :=
      { callerIdx := 1, calleeIdx := 2, sym := "c11_leaf",
        simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
    let effGaps := dagEffectiveGaps [summary0, summary1, summary2]
      [degEdge, e12]
    let effPlugins := dagEdgeSimPlugins [degEdge, e12]
    ThreeHopLinkedEnvelopes
      degNode0 () [degEntry0] [stubDeg01] [] [.forallSafety, .termination]
      node1Model () [entry1] [stub12] [] [.forallSafety, .termination]
      node2Model () [entry2] [] [] [.forallSafety, .termination]
      degenerateConstReturnSimConv stubDeg01 entry1
      identityNatSimConv stub12 entry2
      summary0 summary1 summary2 degEdge e12 [] effGaps effPlugins ∧
    hasBoundaryAssumption effGaps = false ∧
    { kind := .simConv,
      extId := "deg_const_return_sim",
      coneSha256 := "sha256:deg_sim_99" } ∈ effPlugins ∧
    classifyExtVerdict false effGaps effPlugins = .verifiedWithExtensions ∧
    classifyExtVerdict false effGaps effPlugins ≠ .coreVerified := by
  intro degNode0 degEntry0 degEdge e12 effGaps effPlugins
  have hN0 := proveTwoBodyNode "mir_v2" "rust_caller" "c11_shim" 1000 1000
    rfl rfl rfl rfl
  have hN1 := proveTwoBodyNode "cpp_c11" "c11_shim" "c11_leaf" 3 1
    rfl rfl rfl rfl
  have hN2 : NodeBackedByEnvelope node2Model () [entry2] [] []
      [.forallSafety, .termination] summary2 := by
    refine ⟨mkOneBodyDetModel_modelTotal "cpp_c11" "c11_leaf" (fun q => q + 1),
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), ⟨rfl, List.Mem.head _⟩, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head =>
        exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ hNil => cases hNil
    · exact
        ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl,
            Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
        intro _ _ _
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro _ hMem; cases hMem
    · intro _ hMem; cases hMem
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => cases hAt
  have hEntry1 :
      BodySatisfiesEntry node1Model () 0 summary1.gaps false entry1 :=
    ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ _ => True.intro),
      (fun _ _ _ => ⟨(fun _ h => h),
        (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
        (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩),
      Or.inl ⟨rfl, Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
  have hEntry2 : BodySatisfiesEntry node2Model () 0 summary2.gaps () entry2 :=
    ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ _ => True.intro),
      (fun _ _ _ => ⟨(fun _ h => h),
        (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
        (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩),
      Or.inl ⟨rfl, Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
  have hDisDeg : ExtStubDischarged degenerateConstReturnSimConv false false
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True) stubDeg01 entry1 := by
    refine ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
    intro qa _ _
    refine ⟨⟨qa, qa, rfl, rfl⟩, fun f _ hRelQ => ⟨True.intro,
      ⟨fun _ => True.intro, True.intro⟩, ?_, (fun h => by cases h),
      (fun h => by cases h)⟩⟩
    intro _ mb _ _
    refine ⟨⟨f + 1000, mb, rfl, rfl⟩, fun ra _ hR => ⟨True.intro, fun _ => ?_⟩⟩
    dsimp only [stubDeg01, addConstContract]
    rw [hR.1, hRelQ.1]
  have hDis12 : ExtStubDischarged identityNatSimConv false false
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True) stub12 entry2 := by
    refine ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
    intro qa _ _
    refine ⟨⟨(), qa, rfl⟩, fun _ qb hEq => ⟨True.intro,
      ⟨fun _ => True.intro, True.intro⟩, ?_, (fun h => by cases h),
      (fun h => by cases h)⟩⟩
    intro rb mb _ hPost
    dsimp only [entry2, addConstContract] at hPost
    rw [hEq] at hPost
    refine ⟨⟨rb, mb, rfl, rfl⟩, fun ra _ hR => ⟨True.intro, fun _ => ?_⟩⟩
    dsimp only [stub12, addConstContract]
    rw [hR.1, hPost]
  have hEdgeDeg :
      EdgeBackedBySimConv
        (mkTwoBodyDetModel "mir_v2" "rust_caller" "c11_shim"
          (fun q => q + 1000))
        () [stubDeg01] [] [.forallSafety, .termination] summary0.gaps
        node1Model () [entry1] [stub12] [.forallSafety, .termination]
        summary1.gaps degenerateConstReturnSimConv stubDeg01 entry1
        { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
          simExtId := "deg_const_return_sim",
          simConeSha256 := "sha256:deg_sim_99" } :=
    { modelTotalB :=
        mkTwoBodyDetModel_modelTotal "cpp_c11" "c11_shim" "c11_leaf"
          (fun q => q + 3)
      progAdmittedA := rfl
      progAdmittedB := rfl
      refsA_empty := rfl
      no_existsWitnessA := not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
      shapes_sub := twoShapeSubSelf
      callee_licenses :=
        unbridgedLicensesSafetyTerm "cpp_c11" summary1.gaps node1Model rfl rfl
      no_caller_modelGap := fun h => by cases h
      no_caller_shapeGap := fun _ _ h => by cases h
      extId_nonEmpty := str_nonEmpty_of_beq_false rfl
      coneSha_nonEmpty := str_nonEmpty_of_beq_false rfl
      edge_extId := rfl
      edge_coneSha := rfl
      caller_lt_callee := Nat.zero_lt_succ 0
      stub_id := rfl
      callee_id := rfl
      stub_mem := List.Mem.head _
      callee_mem := List.Mem.head _
      callee_no_selfStub :=
        not_mem_cons (str_ne_of_beq_false rfl) (fun h => by cases h)
      callee_no_selfGap :=
        not_mem_cons (fun h => by cases h)
          (not_mem_cons
            (fun h => by injection h with hS; exact str_ne_of_beq_false rfl hS)
            (fun h => by cases h))
      witness :=
        ⟨1, true, 0, false, rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, rfl, (fun _ h => by cases h),
            List.Mem.tail _ (List.Mem.head _),
            fun q _ _ => Or.inr (Or.inl ⟨q + 1000, (), True.intro, rfl⟩)⟩,
          Or.inl (Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩),
          hEntry1, hDisDeg⟩ }
  have hE12 : EdgeBackedBySimConv node1Model () [stub12] []
      [.forallSafety, .termination] summary1.gaps
      node2Model () [entry2] [] [.forallSafety, .termination] summary2.gaps
      identityNatSimConv stub12 entry2
      { callerIdx := 1, calleeIdx := 2, sym := "c11_leaf",
        simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" } :=
    { modelTotalB :=
        mkOneBodyDetModel_modelTotal "cpp_c11" "c11_leaf" (fun q => q + 1)
      progAdmittedA := rfl
      progAdmittedB := rfl
      refsA_empty := rfl
      no_existsWitnessA := not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
      shapes_sub := twoShapeSubSelf
      callee_licenses :=
        unbridgedLicensesSafetyTermUnit "cpp_c11" summary2.gaps node2Model rfl
          rfl
      no_caller_modelGap := fun h => by cases h
      no_caller_shapeGap := fun _ _ h => by cases h
      extId_nonEmpty := str_nonEmpty_of_beq_false rfl
      coneSha_nonEmpty := str_nonEmpty_of_beq_false rfl
      edge_extId := rfl
      edge_coneSha := rfl
      caller_lt_callee := Nat.succ_lt_succ (Nat.zero_lt_succ 0)
      stub_id := rfl
      callee_id := rfl
      stub_mem := List.Mem.head _
      callee_mem := List.Mem.head _
      callee_no_selfStub := fun h => by cases h
      callee_no_selfGap :=
        not_mem_cons (fun h => by cases h) (fun h => by cases h)
      witness :=
        ⟨1, true, 0, (), rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, rfl, (fun _ h => by cases h),
            List.Mem.tail _ (List.Mem.head _),
            fun q _ _ => Or.inr (Or.inl ⟨q + 1, (), True.intro, rfl⟩)⟩,
          Or.inl (Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩),
          hEntry2, hDis12⟩ }
  have hChain :
      ThreeHopLinkedEnvelopes
        degNode0 () [degEntry0] [stubDeg01] [] [.forallSafety, .termination]
        node1Model () [entry1] [stub12] [] [.forallSafety, .termination]
        node2Model () [entry2] [] [] [.forallSafety, .termination]
        degenerateConstReturnSimConv stubDeg01 entry1
        identityNatSimConv stub12 entry2
        summary0 summary1 summary2 degEdge e12 [] effGaps effPlugins :=
    ⟨rfl, rfl, rfl, rfl, rfl, hN0, hN1, hN2, hEdgeDeg, hE12, rfl, rfl⟩
  have hDag := threeHopLinkedEnvelopes_to_dag hChain
  have hPrev := dagLinkedEnvelope_edge_prevents_core_verified false
    degEdge (List.Mem.head _) hDag
  have hGapBlock := dagLinkedEnvelope_callee_gap_never_core_verified false
    (idx := 0) (node := summary0) (sym := "c11_shim") rfl
    (List.Mem.tail _ (List.Mem.head _)) hDag
  exact ⟨hChain, rfl, hPrev.1, rfl, hGapBlock⟩

@[expose] def silentStuckShimModel :
    ExecutionModel Unit Unit Unit Nat Nat Unit :=
  mkSilentStuckModel "stuck_shim" "c11_shim"

@[expose] def stuckShimImpossibleEntry : VerifiedEntry Unit Nat Nat Unit where
  identity         := "c11_shim"
  sig              := ()
  contract         := impossibleTotalContract Nat Nat Unit
  requireInhabited := true

@[expose] def stuckShimSummary : DagNodeSummary :=
  { profileId := "stuck_shim", entryIds := ["c11_shim"], stubIds := [],
    refIds := [], claimShapes := [.forallSafety, .termination],
    gaps := [.unbridgedSemantics "stuck_shim"] }

/-- Two-sided stuck-callee linking canary:
1. *Sensitivity:* Without `ModelTotal`, `silentStuckShimModel` satisfies
   `EnvelopeTheorem` on `stuckShimImpossibleEntry` AND vacuously discharges
   realizable caller stub `stub01` under raw `ExtStubDischarged`.
2. *Guard blocks discharge:* `EdgeBackedBySimConv`, `NodeBackedByEnvelope`, and
   `ThreeHopLinkedEnvelopes` all reject `silentStuckShimModel`! -/
theorem stuck_callee_blocked_from_dag_discharge_canary :
    (EnvelopeTheorem
      (mkEnvelope silentStuckShimModel () [stuckShimImpossibleEntry] [] []
        [.forallSafety, .termination] [.unbridgedSemantics "stuck_shim"]) ∧
     ExtStubDischarged identityNatSimConv false false
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      stub01 stuckShimImpossibleEntry) ∧
    (¬ EdgeBackedBySimConv node0Model () [stub01] []
        [.forallSafety, .termination] summary0.gaps
        silentStuckShimModel () [stuckShimImpossibleEntry] []
        [.forallSafety, .termination] stuckShimSummary.gaps identityNatSimConv
        stub01 stuckShimImpossibleEntry
        { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
          simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }) ∧
    (¬ NodeBackedByEnvelope silentStuckShimModel () [stuckShimImpossibleEntry]
        [] [] [.forallSafety, .termination] stuckShimSummary) ∧
    (∀ effGaps effPlugins,
      ¬ ThreeHopLinkedEnvelopes
          node0Model () [entry0] [stub01] [] [.forallSafety, .termination]
          silentStuckShimModel () [stuckShimImpossibleEntry] [] []
            [.forallSafety, .termination]
          node2Model () [entry2] [] [] [.forallSafety, .termination]
          identityNatSimConv stub01 stuckShimImpossibleEntry
          identityNatSimConv stub12 entry2
          summary0 stuckShimSummary summary2
          { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
            simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
          { callerIdx := 1, calleeIdx := 2, sym := "c11_leaf",
            simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
          [] effGaps effPlugins) := by
  have hEnv := proveStuckEnvelope "stuck_shim" "c11_shim" rfl rfl
  have hRawDis : ExtStubDischarged identityNatSimConv false false
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      stub01 stuckShimImpossibleEntry := by
    refine ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
    intro qa _ _
    refine ⟨⟨(), qa, rfl⟩, fun _ _ _ => ⟨True.intro,
      ⟨fun _ => True.intro, True.intro⟩,
      (fun _ _ _ hFalse => False.elim hFalse),
      (fun h => by cases h),
      (fun h => by cases h)⟩⟩
  have hNoEdge :
      ¬ EdgeBackedBySimConv node0Model () [stub01] []
          [.forallSafety, .termination] summary0.gaps
          silentStuckShimModel () [stuckShimImpossibleEntry] []
          [.forallSafety, .termination] stuckShimSummary.gaps
          identityNatSimConv stub01 stuckShimImpossibleEntry
          { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
            simExtId := "nat_id_abi",
            simConeSha256 := "sha256:nat_id_01" } := by
    apply edgeBackedBySimConv_blocks_impossible_callee
    · rfl
    · exact not_mem_cons (fun h => by cases h)
        (not_mem_cons (fun h => by cases h) (fun h => by cases h))
    · intro _ _ _ _
      exact ⟨0, True.intro⟩
  have hNoNode :
      ¬ NodeBackedByEnvelope silentStuckShimModel () [stuckShimImpossibleEntry]
          [] [] [.forallSafety, .termination] stuckShimSummary :=
    fun hNode =>
      mkSilentStuckModel_not_modelTotal "stuck_shim" "c11_shim" hNode.1
  have hNoChain :
      ∀ effGaps effPlugins,
        ¬ ThreeHopLinkedEnvelopes
            node0Model () [entry0] [stub01] [] [.forallSafety, .termination]
            silentStuckShimModel () [stuckShimImpossibleEntry] [] []
              [.forallSafety, .termination]
            node2Model () [entry2] [] [] [.forallSafety, .termination]
            identityNatSimConv stub01 stuckShimImpossibleEntry
            identityNatSimConv stub12 entry2
            summary0 stuckShimSummary summary2
            { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
              simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
            { callerIdx := 1, calleeIdx := 2, sym := "c11_leaf",
              simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
            [] effGaps effPlugins :=
    fun _ _ hChain => hNoEdge hChain.2.2.2.2.2.2.2.2.1
  exact ⟨⟨hEnv, hRawDis⟩, hNoEdge, hNoNode, hNoChain⟩

/-- Stuck callee with `programAdmitted := false` (so `ModelTotal` holds
vacuously!) and `bodyAdmitted := false` variant, testing standalone
`EdgeBackedBySimConv` admission guards. -/
@[expose] def unadmittedProgStuckShimModel :
    ExecutionModel Unit Unit Unit Nat Nat Unit :=
  { silentStuckShimModel with programAdmitted := fun _ => false }

@[expose] def unadmittedBodyStuckShimModel :
    ExecutionModel Unit Unit Unit Nat Nat Unit :=
  { silentStuckShimModel with bodyAdmitted := fun _ _ => false }

/-- Two-sided non-admitted stuck-callee canary:
1. *Sensitivity:* Both `unadmittedProgStuckShimModel` and
   `unadmittedBodyStuckShimModel` vacuously satisfy `ModelTotal` AND
   `BodySatisfiesEntry` on `stuckShimImpossibleEntry`.
2. *Admission guards block discharge:* `EdgeBackedBySimConv` rejects both
   models even when invoked standalone outside `ThreeHopLinkedEnvelopes`! -/
theorem unadmitted_stuck_callee_blocked_canary :
    ModelTotal unadmittedProgStuckShimModel ∧
    ModelTotal unadmittedBodyStuckShimModel ∧
    BodySatisfiesEntry unadmittedProgStuckShimModel () 0
      stuckShimSummary.gaps () stuckShimImpossibleEntry ∧
    (¬ EdgeBackedBySimConv node0Model () [stub01] []
        [.forallSafety, .termination] summary0.gaps
        unadmittedProgStuckShimModel () [stuckShimImpossibleEntry] []
        [.forallSafety, .termination] stuckShimSummary.gaps identityNatSimConv
        stub01 stuckShimImpossibleEntry
        { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
          simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }) ∧
    (¬ EdgeBackedBySimConv node0Model () [stub01] []
        [.forallSafety, .termination] summary0.gaps
        unadmittedBodyStuckShimModel () [stuckShimImpossibleEntry] []
        [.forallSafety, .termination] stuckShimSummary.gaps identityNatSimConv
        stub01 stuckShimImpossibleEntry
        { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
          simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }) := by
  have hTotP : ModelTotal unadmittedProgStuckShimModel :=
    fun _ _ _ _ hAdm => nomatch hAdm
  have hTotB : ModelTotal unadmittedBodyStuckShimModel :=
    fun _ _ _ _ _ _ hBodyAdm => nomatch hBodyAdm
  have hSatP :
      BodySatisfiesEntry unadmittedProgStuckShimModel () 0
        stuckShimSummary.gaps () stuckShimImpossibleEntry :=
    ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ _ => True.intro),
      (fun _ _ _ => ⟨(fun _ h => h), (fun _ _ h => False.elim h),
        (fun _ h => False.elim h), (fun _ h => False.elim h)⟩),
      Or.inl ⟨rfl, Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
  have hRejP :
      ¬ EdgeBackedBySimConv node0Model () [stub01] []
          [.forallSafety, .termination] summary0.gaps
          unadmittedProgStuckShimModel () [stuckShimImpossibleEntry] []
          [.forallSafety, .termination] stuckShimSummary.gaps
          identityNatSimConv stub01 stuckShimImpossibleEntry
          { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
            simExtId := "nat_id_abi",
            simConeSha256 := "sha256:nat_id_01" } :=
    fun hEdge => Bool.noConfusion hEdge.progAdmittedB
  have hRejB :
      ¬ EdgeBackedBySimConv node0Model () [stub01] []
          [.forallSafety, .termination] summary0.gaps
          unadmittedBodyStuckShimModel () [stuckShimImpossibleEntry] []
          [.forallSafety, .termination] stuckShimSummary.gaps
          identityNatSimConv stub01 stuckShimImpossibleEntry
          { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
            simExtId := "nat_id_abi",
            simConeSha256 := "sha256:nat_id_01" } := by
    intro hEdge
    have ⟨_, _, _, _, _, _, _, hBAdm, _, _, _, _⟩ := hEdge.witness
    exact Bool.noConfusion hBAdm
  exact ⟨hTotP, hTotB, hSatP, hRejP, hRejB⟩

/-- `ModelTotal` callee returning `0` on `q = 0` and aborting on `q = k + 1`. -/
@[expose] def abortOutsideZeroModel :
    ExecutionModel Unit Unit Unit Nat Nat Unit :=
  { mkOneBodyDetModel "c11_abort_nz" "c11_shim" (fun _ => 0) with
    produces := fun _ q out =>
      match q with
      | 0 => out = .returned 0 ()
      | _ + 1 => out = .aborted () }

@[expose] def zeroOnlyNoAbortContract : FnContract Nat Nat Unit where
  safetyPre   := fun _ => True
  behaviorPre := fun q => q = 0
  postReturn  := fun _ r _ => r = 0
  postUnwind  := fun _ _ => False
  postAbort   := fun _ _ => False
  effects     := { terminates := true, noUnwind := true, noAbort := true }

@[expose] def zeroOnlyStub : AssumedStub Unit Nat Nat Unit :=
  { identity := "c11_shim", sig := (), contract := zeroOnlyNoAbortContract }

@[expose] def zeroOnlyEntry : VerifiedEntry Unit Nat Nat Unit :=
  { identity := "c11_shim", sig := (), contract := zeroOnlyNoAbortContract }

/-- Two-sided safety-only outcome and return-validity canary:
1. *Sensitivity:* `abortOutsideZeroModel` is genuinely `ModelTotal` and
   satisfies `BodySatisfiesEntry` on `zeroOnlyEntry` (`behaviorPre := q = 0`,
   `noAbort := true`), because `BodySatisfiesEntry` binds effect masks only
   under `effectiveBehaviorPre`. Likewise, `node2Model` (`q + 1`) is
   `ModelTotal` and satisfies `BodySatisfiesEntry` on `entry2`.
2. *Guard blocks safety-only violations:* Discharging `zeroOnlyStub` against
   `zeroOnlyEntry` is blocked on safety-admissible `qa = 1` (since `1 ≠ 0`
   violates `zeroOnlyEntry.contract.behaviorPre`), and discharging a
   `callerReturnValid := (r = 1)` safety-only stub (`behaviorPre := q = 0`)
   against `entry2` is blocked on `qa = 1` (`rb = 2 ≠ 1`), so both
   `ExtStubDischarged`, `EdgeBackedBySimConv`, and `ThreeHopLinkedEnvelopes`
   reject discharge! -/
theorem safetyOnly_abort_and_invalid_return_blocked_canary :
    let abortSummary : DagNodeSummary :=
      { profileId := "c11_abort_nz", entryIds := ["c11_shim"], stubIds := [],
        refIds := [], claimShapes := [.forallSafety, .termination],
        gaps := [.unbridgedSemantics "c11_abort_nz"] }
    let strictRetCaller : ExecutionModel Unit Bool Unit Nat Nat Unit :=
      { mkTwoBodyDetModel "mir_strict" "rust_caller" "c11_leaf"
          (fun _ => 1) with
        returnValid := fun _ r _ => r = 1 }
    let strictStub : AssumedStub Unit Nat Nat Unit :=
      { identity := "c11_leaf", sig := (),
        contract := { zeroOnlyNoAbortContract with
                      postReturn := fun _ r _ => r = 1 } }
    ModelTotal abortOutsideZeroModel ∧
    BodySatisfiesEntry abortOutsideZeroModel () 0 abortSummary.gaps ()
      zeroOnlyEntry ∧
    (¬ ExtStubDischarged identityNatSimConv false false
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        zeroOnlyStub zeroOnlyEntry) ∧
    (¬ EdgeBackedBySimConv node0Model () [zeroOnlyStub] []
        [.forallSafety, .termination] summary0.gaps
        abortOutsideZeroModel () [zeroOnlyEntry] []
        [.forallSafety, .termination] abortSummary.gaps identityNatSimConv
        zeroOnlyStub zeroOnlyEntry
        { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
          simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }) ∧
    (∀ effGaps effPlugins,
      ¬ ThreeHopLinkedEnvelopes
          node0Model () [entry0] [zeroOnlyStub] [] [.forallSafety, .termination]
          abortOutsideZeroModel () [zeroOnlyEntry] [] []
            [.forallSafety, .termination]
          node2Model () [entry2] [] [] [.forallSafety, .termination]
          identityNatSimConv zeroOnlyStub zeroOnlyEntry
          identityNatSimConv stub12 entry2
          summary0 abortSummary summary2
          { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
            simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
          { callerIdx := 1, calleeIdx := 2, sym := "c11_leaf",
            simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
          [] effGaps effPlugins) ∧
    (¬ ExtStubDischarged identityNatSimConv false false
        (fun _ => True) (fun r _ => r = 1) (fun _ => True)
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        strictStub entry2) ∧
    (¬ EdgeBackedBySimConv strictRetCaller () [strictStub] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "mir_strict", .assumedExternalCallee "c11_leaf"]
        node2Model () [entry2] [] [.forallSafety, .termination] summary2.gaps
        identityNatSimConv strictStub entry2
        { callerIdx := 0, calleeIdx := 1, sym := "c11_leaf",
          simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }) := by
  intro abortSummary strictRetCaller strictStub
  have hTotAb : ModelTotal abortOutsideZeroModel := by
    intro _ _ _ q _ _ _ _ _ _
    cases q with
    | zero => exact Or.inl ⟨.returned 0 (), rfl⟩
    | succ _ => exact Or.inl ⟨.aborted (), rfl⟩
  have hSatAb :
      BodySatisfiesEntry abortOutsideZeroModel () 0 abortSummary.gaps ()
        zeroOnlyEntry := by
    refine ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ _ => True.intro),
      ?_, Or.inl ⟨rfl, Or.inl ⟨0, True.intro, fun _ => True.intro, rfl⟩⟩⟩
    intro q _ hBeh
    have hQ0 : q = 0 := hBeh.2
    rw [hQ0]
    exact ⟨(fun _ h => h),
      (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
      (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
  have hNoDisAb :
      ¬ ExtStubDischarged identityNatSimConv false false
          (fun _ => True) (fun _ _ => True) (fun _ => True)
          (fun _ => True) (fun _ _ => True) (fun _ => True)
          zeroOnlyStub zeroOnlyEntry :=
    extStubDischarged_blocked_of_related_callee_behaviorPre_false
      identityNatSimConv false false
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      zeroOnlyStub zeroOnlyEntry 1 () 1 True.intro (fun _ => True.intro) rfl
      (fun h => by cases h)
  have hNoEdgeAb :
      ¬ EdgeBackedBySimConv node0Model () [zeroOnlyStub] []
          [.forallSafety, .termination] summary0.gaps
          abortOutsideZeroModel () [zeroOnlyEntry] []
          [.forallSafety, .termination] abortSummary.gaps identityNatSimConv
          zeroOnlyStub zeroOnlyEntry
          { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
            simExtId := "nat_id_abi",
            simConeSha256 := "sha256:nat_id_01" } := by
    intro hEdge
    have ⟨_, _, _, _, _, _, _, _, _, _, _, hDis⟩ := hEdge.witness
    exact hNoDisAb hDis
  have hNoChainAb :
      ∀ effGaps effPlugins,
        ¬ ThreeHopLinkedEnvelopes
            node0Model () [entry0] [zeroOnlyStub] []
              [.forallSafety, .termination]
            abortOutsideZeroModel () [zeroOnlyEntry] [] []
              [.forallSafety, .termination]
            node2Model () [entry2] [] [] [.forallSafety, .termination]
            identityNatSimConv zeroOnlyStub zeroOnlyEntry
            identityNatSimConv stub12 entry2
            summary0 abortSummary summary2
            { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
              simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
            { callerIdx := 1, calleeIdx := 2, sym := "c11_leaf",
              simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
            [] effGaps effPlugins :=
    fun _ _ hChain => hNoEdgeAb hChain.2.2.2.2.2.2.2.2.1
  have hNoDisRet :
      ¬ ExtStubDischarged identityNatSimConv false false
          (fun _ => True) (fun r _ => r = 1) (fun _ => True)
          (fun _ => True) (fun _ _ => True) (fun _ => True)
          strictStub entry2 :=
    extStubDischarged_blocked_of_safetyOnly_invalid_return
      identityNatSimConv false false
      (fun _ => True) (fun r _ => r = 1) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      strictStub entry2 1 () 1 2 () 2 () True.intro (fun _ => True.intro) rfl
      True.intro rfl ⟨rfl, rfl⟩ (fun h => by cases h)
  have hNoEdgeRet :
      ¬ EdgeBackedBySimConv strictRetCaller () [strictStub] []
          [.forallSafety, .termination]
          [.unbridgedSemantics "mir_strict", .assumedExternalCallee "c11_leaf"]
          node2Model () [entry2] [] [.forallSafety, .termination] summary2.gaps
          identityNatSimConv strictStub entry2
          { callerIdx := 0, calleeIdx := 1, sym := "c11_leaf",
            simExtId := "nat_id_abi",
            simConeSha256 := "sha256:nat_id_01" } := by
    intro hEdge
    have ⟨_, _, _, _, _, _, _, _, _, _, _, hDis⟩ := hEdge.witness
    exact hNoDisRet hDis
  exact ⟨hTotAb, hSatAb, hNoDisAb, hNoEdgeAb, hNoChainAb, hNoDisRet,
    hNoEdgeRet⟩

/-- Two-sided caller side-condition and stub non-vacuity canary:
1. *Existential UB refutations (`biFaultEquiv` caller with `RefutationEntry`):*
   `biCaller` satisfies `NodeBackedByEnvelope` with `refs = [ubRef]` and
   `shapes = [.forallSafety, .termination, .existsWitness]`, yet
   `checkDagEdgeValid`, `EdgeBackedBySimConv`, and `ThreeHopLinkedEnvelopes`
   all reject discharging `"c11_shim"`.
2. *Caller `modelGaps` / `claimShapeGaps` forcing callee gap:* `modelGapCaller`
   and `shapeGapCaller` satisfy `NodeBackedByEnvelope`, yet
   `EdgeBackedBySimConv` rejects erasing `.assumedExternalCallee "c11_shim"`.
3. *Stub non-vacuity:* `vacStub01` (`behaviorPre := False`, unwaived) satisfies
   both `NodeBackedByEnvelope` on `node0Model` and raw `ExtStubDischarged`
   against `entry1`, yet `EdgeBackedBySimConv` rejects discharge unless
   `.waivedInhabitation "c11_shim"` is disclosed! -/
theorem caller_refutation_and_forced_gap_blocked_canary :
    let biCaller : ExecutionModel Unit Bool Unit Nat Nat Unit :=
      { mkTwoBodyDetModel "mir_bi" "ub_caller" "c11_shim" (fun q => q + 4) with
        oracleGrade := .biFaultEquiv "miri_oracle"
        faultsUB := fun _ q => q = 7 }
    let ubRef : RefutationEntry Unit Nat :=
      { identity := "ub_caller", sig := (), safetyPre := fun _ => True }
    let biSummary : DagNodeSummary :=
      { profileId := "mir_bi", entryIds := [], stubIds := ["c11_shim"],
        refIds := ["ub_caller"],
        claimShapes := [.forallSafety, .termination, .existsWitness],
        gaps := [.assumedExternalCallee "c11_shim"] }
    let modelGapCaller : ExecutionModel Unit Bool Unit Nat Nat Unit :=
      { node0Model with modelGaps := [.assumedExternalCallee "c11_shim"] }
    let shapeGapCaller : ExecutionModel Unit Bool Unit Nat Nat Unit :=
      { node0Model with
        claimShapeGaps := fun cs =>
          match cs with
          | .forallSafety => [.assumedExternalCallee "c11_shim"]
          | _ => [] }
    let vacStub01 : AssumedStub Unit Nat Nat Unit :=
      { identity := "c11_shim", sig := (),
        contract := { addConstContract 3 with behaviorPre := fun _ => False } }
    let e01 : DagLinkEdge :=
      { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
        simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
    (NodeBackedByEnvelope biCaller () [] [stub01] [ubRef]
        [.forallSafety, .termination, .existsWitness] biSummary ∧
     checkDagEdgeValid [biSummary, summary1] e01 = false ∧
     ¬ EdgeBackedBySimConv biCaller () [stub01] [ubRef]
         [.forallSafety, .termination, .existsWitness] biSummary.gaps
         node1Model () [entry1] [stub12] [.forallSafety, .termination]
         summary1.gaps identityNatSimConv stub01 entry1 e01) ∧
    (NodeBackedByEnvelope modelGapCaller () [entry0] [stub01] []
        [.forallSafety, .termination] summary0 ∧
     ¬ EdgeBackedBySimConv modelGapCaller () [stub01] []
         [.forallSafety, .termination] summary0.gaps
         node1Model () [entry1] [stub12] [.forallSafety, .termination]
         summary1.gaps identityNatSimConv stub01 entry1 e01 ∧
     ¬ EdgeBackedBySimConv shapeGapCaller () [stub01] []
         [.forallSafety, .termination] summary0.gaps
         node1Model () [entry1] [stub12] [.forallSafety, .termination]
         summary1.gaps identityNatSimConv stub01 entry1 e01) ∧
    (NodeBackedByEnvelope node0Model () [entry0] [vacStub01] []
        [.forallSafety, .termination] summary0 ∧
     ExtStubDischarged identityNatSimConv false false
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        (fun _ => True) (fun _ _ => True) (fun _ => True) vacStub01 entry1 ∧
     ¬ EdgeBackedBySimConv node0Model () [vacStub01] []
         [.forallSafety, .termination] summary0.gaps
         node1Model () [entry1] [stub12] [.forallSafety, .termination]
         summary1.gaps identityNatSimConv vacStub01 entry1 e01) := by
  intro biCaller ubRef biSummary modelGapCaller shapeGapCaller vacStub01 e01
  have hBiNode :
      NodeBackedByEnvelope biCaller () [] [stub01] [ubRef]
        [.forallSafety, .termination, .existsWitness] biSummary := by
    refine ⟨mkTwoBodyDetModel_modelTotal "mir_bi" "ub_caller" "c11_shim"
        (fun q => q + 4),
      rfl, rfl, rfl, rfl, rfl, ?_, (fun _ h => by cases h), ?_,
      (fun _ h => by cases h), ?_, ?_, ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ h1 =>
        cases h1 with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ h2 =>
          cases h2 with
          | head => exact ⟨rfl, fun _ h => by cases h⟩
          | tail _ hNil => cases hNil
    · refine ⟨str_nonEmpty_of_beq_false rfl, ?_,
        str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
      intro _ hT
      cases hT with
      | head => exact str_ne_of_beq_false rfl
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head =>
        exact ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.head _,
          fun q _ _ => Or.inr (Or.inl ⟨q + 3, (), True.intro, rfl⟩)⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head =>
        exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
          0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          7, True.intro, (fun _ => True.intro), True.intro, rfl⟩
    · intro idx _ hAt
      cases idx with
      | zero =>
        injection hAt with hB
        rw [← hB]
        exact List.Mem.tail _ (List.Mem.head _)
      | succ m =>
        cases m with
        | zero =>
          injection hAt with hB
          rw [← hB]
          exact List.Mem.head _
        | succ _ => cases hAt
  have hMgNode :
      NodeBackedByEnvelope modelGapCaller () [entry0] [stub01] []
        [.forallSafety, .termination] summary0 := by
    have hN0 := proveTwoBodyNode "mir_v2" "rust_caller" "c11_shim" 4 3
      rfl rfl rfl rfl
    refine ⟨hN0.1, rfl, rfl, rfl, rfl, rfl, ?_, hN0.2.2.2.2.2.2.2.1,
      hN0.2.2.2.2.2.2.2.2.1, hN0.2.2.2.2.2.2.2.2.2.1,
      hN0.2.2.2.2.2.2.2.2.2.2.1, hN0.2.2.2.2.2.2.2.2.2.2.2.1,
      hN0.2.2.2.2.2.2.2.2.2.2.2.2⟩
    refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
      (fun h => by cases h), ⟨rfl, List.Mem.head _⟩,
      hN0.2.2.2.2.2.2.1.2.2.2.2.2.2.1, ?_⟩
    intro _ hG
    cases hG with
    | head => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ hNil => cases hNil
  have hVacNode :
      NodeBackedByEnvelope node0Model () [entry0] [vacStub01] []
        [.forallSafety, .termination] summary0 := by
    have hN0 := proveTwoBodyNode "mir_v2" "rust_caller" "c11_shim" 4 3
      rfl rfl rfl rfl
    refine ⟨hN0.1, rfl, rfl, rfl, rfl, rfl, hN0.2.2.2.2.2.2.1,
      hN0.2.2.2.2.2.2.2.1, hN0.2.2.2.2.2.2.2.2.1, hN0.2.2.2.2.2.2.2.2.2.1,
      ?_, hN0.2.2.2.2.2.2.2.2.2.2.2.1, hN0.2.2.2.2.2.2.2.2.2.2.2.2⟩
    intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head =>
      exact ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        List.Mem.tail _ (List.Mem.head _),
        fun _ _ hBeh => False.elim hBeh.2⟩
  have hVacRawDis :
      ExtStubDischarged identityNatSimConv false false
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        (fun _ => True) (fun _ _ => True) (fun _ => True) vacStub01 entry1 := by
    refine ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩
    intro qa _ _
    exact ⟨⟨(), qa, rfl⟩, fun _ _ _ => ⟨True.intro,
      ⟨fun _ => True.intro, True.intro⟩,
      (fun rb mb _ _ =>
        ⟨⟨rb, mb, rfl, rfl⟩,
          fun _ _ _ => ⟨True.intro, fun hF => False.elim hF⟩⟩),
      (fun h => by cases h), (fun h => by cases h)⟩⟩
  refine ⟨⟨hBiNode, rfl,
      edgeBackedBySimConv_blocked_of_nonempty_refsA biCaller () [stub01]
        [ubRef] [.forallSafety, .termination, .existsWitness] biSummary.gaps
        node1Model () [entry1] [stub12] [.forallSafety, .termination]
        summary1.gaps identityNatSimConv stub01 entry1 e01
        (fun h => by cases h)⟩,
    ⟨hMgNode,
      edgeBackedBySimConv_blocked_of_caller_modelGap modelGapCaller () [stub01]
        [] [.forallSafety, .termination] summary0.gaps node1Model () [entry1]
        [stub12] [.forallSafety, .termination] summary1.gaps
        identityNatSimConv stub01 entry1 e01 (List.Mem.head _),
      edgeBackedBySimConv_blocked_of_caller_claimShapeGap shapeGapCaller ()
        [stub01] [] [.forallSafety, .termination] summary0.gaps node1Model ()
        [entry1] [stub12] [.forallSafety, .termination] summary1.gaps
        identityNatSimConv stub01 entry1 e01 .forallSafety (List.Mem.head _)
        (List.Mem.head _)⟩,
    ⟨hVacNode, hVacRawDis,
      edgeBackedBySimConv_blocked_of_vacuous_stub node0Model () [vacStub01] []
        [.forallSafety, .termination] summary0.gaps node1Model () [entry1]
        [stub12] [.forallSafety, .termination] summary1.gaps
        identityNatSimConv vacStub01 entry1 e01
        (not_mem_cons (fun h => by cases h)
          (not_mem_cons (fun h => by cases h) (fun h => by cases h)))
        (fun _ _ _ _ => ⟨⟨0, True.intro⟩, fun _ _ hBeh => hBeh.2⟩)⟩⟩

/-- Two-sided callee claim-shape licensing, `claimShapeGaps`, and 3-hop
transitivity canary:
1. *Direct unlicensed & missing-gap rejection:* `fsimCaller` (`forwardSim`,
   claiming `.subsetHyper`) satisfies `NodeBackedByEnvelope`, yet
   `EdgeBackedBySimConv` rejects linking against `node1Model` (`unbridged` does
   not license `.subsetHyper`) AND against `fsimShimGap` (`forwardSim` with
   `claimShapeGaps .subsetHyper = [.configuredReferenceScope "shim_ref"]` when
   omitted from `gapsB`).
2. *Transitive 3-hop rejection:* Even when `Node 1` (`fsimShim`, `forwardSim`)
   licenses `.subsetHyper`, linking `fsimCaller -> fsimShim -> node2Model`
   (`unbridged` leaf) is rejected by `ThreeHopLinkedEnvelopes` for EVERY choice
   of intermediate `shapes1` (`shapes_sub` propagates `.subsetHyper ∈ shapes1`,
   which `node2Model.oracleGrade` rejects on hop `1 -> 2`). -/
theorem callee_claimShape_and_transitive_threeHop_blocked_canary :
    let noTermContract : FnContract Nat Nat Unit :=
      { addConstContract 4 with
        effects := { terminates := false, noUnwind := true, noAbort := true } }
    let fsimCaller : ExecutionModel Unit Bool Unit Nat Nat Unit :=
      { mkTwoBodyDetModel "mir_fsim" "rust_caller" "c11_shim"
          (fun q => q + 4) with
        oracleGrade := .forwardSim "miri_fsim" }
    let fsimEntry0 : VerifiedEntry Unit Nat Nat Unit :=
      { identity := "rust_caller", sig := (), contract := noTermContract }
    let fsimSummary0 : DagNodeSummary :=
      { profileId := "mir_fsim", entryIds := ["rust_caller"],
        stubIds := ["c11_shim"], refIds := [],
        claimShapes := [.forallSafety, .subsetHyper],
        gaps := [.assumedExternalCallee "c11_shim"] }
    let fsimShim : ExecutionModel Unit Bool Unit Nat Nat Unit :=
      { node1Model with oracleGrade := .forwardSim "c11_fsim" }
    let fsimShimGap : ExecutionModel Unit Bool Unit Nat Nat Unit :=
      { fsimShim with
        claimShapeGaps := fun cs =>
          match cs with
          | .subsetHyper => [.configuredReferenceScope "shim_ref"]
          | _ => [] }
    let e01 : DagLinkEdge :=
      { callerIdx := 0, calleeIdx := 1, sym := "c11_shim",
        simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
    let e12 : DagLinkEdge :=
      { callerIdx := 1, calleeIdx := 2, sym := "c11_leaf",
        simExtId := "nat_id_abi", simConeSha256 := "sha256:nat_id_01" }
    NodeBackedByEnvelope fsimCaller () [fsimEntry0] [stub01] []
      [.forallSafety, .subsetHyper] fsimSummary0 ∧
    (¬ EdgeBackedBySimConv fsimCaller () [stub01] []
        [.forallSafety, .subsetHyper] fsimSummary0.gaps
        node1Model () [entry1] [stub12] [.forallSafety, .subsetHyper]
        summary1.gaps identityNatSimConv stub01 entry1 e01) ∧
    (¬ EdgeBackedBySimConv fsimCaller () [stub01] []
        [.forallSafety, .subsetHyper] fsimSummary0.gaps
        fsimShimGap () [entry1] [stub12] [.forallSafety, .subsetHyper]
        [.assumedExternalCallee "c11_leaf"] identityNatSimConv stub01 entry1
        e01) ∧
    (∀ shapes1 n1 effGaps effPlugins,
      ¬ ThreeHopLinkedEnvelopes
          fsimCaller () [fsimEntry0] [stub01] [] [.forallSafety, .subsetHyper]
          fsimShim () [entry1] [stub12] [] shapes1
          node2Model () [entry2] [] [] [.forallSafety, .termination]
          identityNatSimConv stub01 entry1
          identityNatSimConv stub12 entry2
          fsimSummary0 n1 summary2 e01 e12 [] effGaps effPlugins) := by
  intro noTermContract fsimCaller fsimEntry0 fsimSummary0 fsimShim fsimShimGap
    e01 e12
  have hFsimNode :
      NodeBackedByEnvelope fsimCaller () [fsimEntry0] [stub01] []
        [.forallSafety, .subsetHyper] fsimSummary0 := by
    refine ⟨mkTwoBodyDetModel_modelTotal "mir_fsim" "rust_caller" "c11_shim"
        (fun q => q + 4),
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
    · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
        (fun h => by cases h), str_nonEmpty_of_beq_false rfl, ?_,
        (fun _ h => by cases h)⟩
      intro cs hCs
      cases hCs with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hTl =>
        cases hTl with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | head => exact ⟨List.Mem.head _, fun h => by cases h⟩
      | tail _ hNil => cases hNil
    · refine ⟨str_nonEmpty_of_beq_false rfl, ?_,
        str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
      intro _ hT
      cases hT with
      | head => exact str_ne_of_beq_false rfl
      | tail _ hNil => cases hNil
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head =>
        refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl,
            Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
        intro _ _ _
        exact ⟨(fun _ h => h),
          (fun _ _ hP => by cases hP; exact ⟨True.intro, rfl⟩),
          (fun _ hP => by cases hP), (fun _ hP => by cases hP)⟩
    · intro _ hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head =>
        exact ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
          List.Mem.head _,
          fun q _ _ => Or.inr (Or.inl ⟨q + 3, (), True.intro, rfl⟩)⟩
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
  have hSubMem :
      ClaimShape.subsetHyper ∈
        ([.forallSafety, .subsetHyper] : List ClaimShape) :=
    List.Mem.tail _ (List.Mem.head _)
  refine ⟨hFsimNode,
    edgeBackedBySimConv_blocked_of_unlicensed_callee_claimShape fsimCaller ()
      [stub01] [] [.forallSafety, .subsetHyper] fsimSummary0.gaps node1Model ()
      [entry1] [stub12] [.forallSafety, .subsetHyper] summary1.gaps
      identityNatSimConv stub01 entry1 e01 .subsetHyper hSubMem rfl,
    edgeBackedBySimConv_blocked_of_missing_callee_claimShapeGap fsimCaller ()
      [stub01] [] [.forallSafety, .subsetHyper] fsimSummary0.gaps fsimShimGap ()
      [entry1] [stub12] [.forallSafety, .subsetHyper]
      [.assumedExternalCallee "c11_leaf"] identityNatSimConv stub01 entry1 e01
      .subsetHyper (.configuredReferenceScope "shim_ref") hSubMem
      (List.Mem.head _)
      (not_mem_cons (fun h => by cases h) (fun h => by cases h)),
    ?_⟩
  intro shapes1 n1 _ _ hChain
  have hE01 := hChain.2.2.2.2.2.2.2.2.1
  have hE12 := hChain.2.2.2.2.2.2.2.2.2.1
  have hSub1 : ClaimShape.subsetHyper ∈ shapes1 :=
    hE01.shapes_sub .subsetHyper hSubMem
  exact edgeBackedBySimConv_blocked_of_unlicensed_callee_claimShape fsimShim ()
    [stub12] [] shapes1 n1.gaps node2Model () [entry2] []
    [.forallSafety, .termination] summary2.gaps identityNatSimConv stub12 entry2
    e12 .subsetHyper hSub1 rfl hE12

/-! ## 4. Two-Sided Gate, Cone Graduation, & Envelope Graduation Canaries -/

@[expose] def usizeMax64 : Nat := 18446744073709551615

@[expose] def addScaledMetadataSpec (t : Nat × Nat × Nat) : Nat :=
  t.1 + t.2.1 * t.2.2

@[expose] def AddScaledPre (t : Nat × Nat × Nat) : Prop :=
  addScaledMetadataSpec t ≤ usizeMax64

/-- Witness-carrying `InPlaceCertGate` for `add_scaled_metadata`
(`maxWitness := 1`, `wSize := id`, so `w = 0` and `w = 1` pass the budget while
`w = 2` is rejected even when `y` equals the exact specification). -/
@[expose] def zcAddScaledMetadataGate :
    InPlaceCertGate (Nat × Nat × Nat) Nat Nat AddScaledPre
      addScaledMetadataSpec where
  maxWitness := fun _ => 1
  wSize      := fun w => w
  check      := fun t y _ => Nat.beq y (t.1 + t.2.1 * t.2.2)
  sound      := fun _ _ _ _ _ hChk => nat_eq_of_beq hChk

/-- Two-sided `InPlaceCertGate` canary:
1. *Positive:* Valid `(160, 1)` seals via `BoolCertCut.seal` and proves both
   exact `addScaledMetadataSpec` agreement and `160 ≤ usizeMax64`.
2. *Negative (wrong output):* `(161, 1)` cannot inhabit `BoolCertCut`.
3. *Negative (oversized witness):* `(160, 2)` satisfies `check = true` yet
   exceeds `maxWitness = 1` and cannot inhabit `BoolCertCut`. -/
theorem zcAddScaledMetadata_certCut_two_sided_canary :
    let input := (64, 12, 8)
    (160 = addScaledMetadataSpec input ∧ 160 ≤ usizeMax64) ∧
    (¬ BoolCertCut (inPlaceGateBoundedCheck zcAddScaledMetadataGate)
        (input, 161, 1)) ∧
    (zcAddScaledMetadataGate.check input 160 2 = true ∧
      ¬ BoolCertCut (inPlaceGateBoundedCheck zcAddScaledMetadataGate)
          (input, 160, 2)) :=
  ⟨inPlaceCertGate_certCut_sound zcAddScaledMetadataGate
      (fun _ y => y ≤ usizeMax64)
      (fun _ h => h)
      (Nat.le_of_ble_eq_true rfl)
      (BoolCertCut.seal (inPlaceGateBoundedCheck zcAddScaledMetadataGate)
        ((64, 12, 8), 160, 1) rfl),
   inPlaceCertGate_blocks_invalid_certCut zcAddScaledMetadataGate
      (64, 12, 8) 161 1 rfl,
   ⟨rfl,
    inPlaceCertGate_blocks_invalid_certCut zcAddScaledMetadataGate
      (64, 12, 8) 160 2 rfl⟩⟩

@[expose] def preLayoutCone : List OriginTag :=
  [ .foundation,
    .specification,
    .extensionModel "ext_layout" "sha256:a1b2c3" ]

@[expose] def preLayoutPlugins : List ExtPluginDisclosure :=
  [ { kind := .opPlug, extId := "ext_layout", coneSha256 := "sha256:a1b2c3" } ]

@[expose] def coreGateCone : List OriginTag :=
  [ .foundation, .specification, .proof ]

@[expose] def extBackedGateCone : List OriginTag :=
  [ .foundation,
    .extensionModel "ext_layout_sem" "sha256:d4e5f6",
    .proof ]

private theorem preLayout_coneExactDisclosed :
    ConeExactDisclosed preLayoutCone preLayoutPlugins := by
  refine ⟨?_, ?_⟩
  · intro extId sha hIn
    cases hIn with
    | tail _ h1 =>
      cases h1 with
      | tail _ h2 =>
        cases h2 with
        | head _ => exact ⟨.opPlug, List.Mem.head _⟩
        | tail _ hNil => cases hNil
  · intro p hMem
    cases hMem with
    | head _ =>
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | tail _ hNil => cases hNil

/-- Two-sided cone-and-ledger graduation canary:
1. *Positive graduation:* Before splicing, `preLayoutCone` forces
   `.verifiedWithExtensions`; splicing core-only `coreGateCone` preserves
   `ConeExactDisclosed` and upgrades the verdict to `.coreVerified`.
2. *Negative spoofing block:* Splicing `extBackedGateCone` (whose `extSem` still
   depends on `OriginTag.extensionModel "ext_layout_sem"`) can NEVER classify as
   `.coreVerified` under any `ConeDisclosed` ledger! -/
theorem zcAddScaledMetadata_cone_graduation_two_sided_canary :
    let gaps : List DisclosedGap :=
      [.selectedUnitScope, .unbridgedSemantics "core_layout"]
    let postCone :=
      spliceExtOriginCone "ext_layout" "sha256:a1b2c3" coreGateCone
        preLayoutCone
    let postPlugins :=
      eraseGraduatedPlugin "ext_layout" "sha256:a1b2c3" preLayoutPlugins
    (ConeExactDisclosed postCone postPlugins ∧
     classifyExtVerdict false gaps preLayoutPlugins =
       .verifiedWithExtensions ∧
     classifyExtVerdict false gaps postPlugins = .coreVerified) ∧
    (∀ badPostPlugins : List ExtPluginDisclosure,
      ConeDisclosed
        (spliceExtOriginCone "ext_layout" "sha256:a1b2c3" extBackedGateCone
          preLayoutCone)
        badPostPlugins →
      classifyExtVerdict false gaps badPostPlugins ≠ .coreVerified) := by
  have hInPre :
      OriginTag.extensionModel "ext_layout" "sha256:a1b2c3" ∈ preLayoutCone :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hPos :=
    cone_graduation_upgrades_verdict "ext_layout" "sha256:a1b2c3"
      preLayoutCone coreGateCone preLayoutPlugins
      [.selectedUnitScope, .unbridgedSemantics "core_layout"]
      hInPre preLayout_coneExactDisclosed rfl rfl
  refine ⟨hPos, ?_⟩
  intro badPostPlugins hDisc
  exact cone_graduation_blocked_by_ext_gate false
    "ext_layout" "sha256:a1b2c3" "ext_layout_sem" "sha256:d4e5f6"
    preLayoutCone extBackedGateCone
    [.selectedUnitScope, .unbridgedSemantics "core_layout"]
    badPostPlugins
    hInPre
    (List.Mem.tail _ (List.Mem.head _))
    hDisc

/-- Permissive extension model for `add_scaled_metadata`: either returns the
exact sum or nondeterministically aborts when `usizeMax64 < base + m * k`. -/
@[expose] def addScaledExtModel :
    ExecutionModel Unit Unit Unit (Nat × Nat × Nat) Nat Unit where
  profileId        := "ext_layout"
  oracleGrade      := .unbridged "ext_layout"
  programAdmitted  := fun _ => true
  bodyAdmitted     := fun _ _ => true
  isPartialScope   := fun _ => true
  bodyAt           := fun _ idx =>
    match idx with
    | 0 => some ()
    | _ + 1 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun _ => "layout::add_scaled_metadata"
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
  wellFormed       := fun _ t => AddScaledPre t
  produces         := fun _ t out =>
    out = .returned (addScaledMetadataSpec t) () ∨
      (usizeMax64 < addScaledMetadataSpec t ∧ out = .aborted ())
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

/-- Narrower core model refining `addScaledExtModel` (`produces` is a strict
subset of `addScaledExtModel.produces`). -/
@[expose] def addScaledCoreModel :
    ExecutionModel Unit Unit Unit (Nat × Nat × Nat) Nat Unit where
  profileId        := "core_layout"
  oracleGrade      := .unbridged "core_layout"
  programAdmitted  := fun _ => true
  bodyAdmitted     := fun _ _ => true
  isPartialScope   := fun _ => true
  bodyAt           := fun _ idx =>
    match idx with
    | 0 => some ()
    | _ + 1 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun _ => "layout::add_scaled_metadata"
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
  wellFormed       := fun _ t => AddScaledPre t
  produces         := fun _ t out =>
    out = .returned (addScaledMetadataSpec t) ()
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

@[expose] def addScaledVerifiedEntry :
    VerifiedEntry Unit (Nat × Nat × Nat) Nat Unit where
  identity := "layout::add_scaled_metadata"
  sig      := ()
  contract :=
    { safetyPre   := AddScaledPre
      behaviorPre := fun _ => True
      postReturn  := fun t r _ => r = addScaledMetadataSpec t ∧ r ≤ usizeMax64
      postUnwind  := fun _ _ => False
      postAbort   := fun _ _ => False
      effects     := { terminates := true, noUnwind := true, noAbort := true } }

/-- Full `EnvelopeTheorem` graduation canary on `addScaledVerifiedEntry`: proves
the envelope over `addScaledExtModel` and transports it verbatim (`0` edits to
`addScaledVerifiedEntry`) to `addScaledCoreModel` via
`graduate_envelope_zero_rewrite`. -/
theorem zcAddScaledMetadata_envelope_graduation_canary :
    EnvelopeTheorem
      (mkEnvelope addScaledCoreModel () [addScaledVerifiedEntry] [] []
        [.forallSafety, .termination]
        [.selectedUnitScope, .unbridgedSemantics "core_layout"]) := by
  have hCommonCore : EnvelopeCommonValid addScaledCoreModel ()
      [.forallSafety, .termination]
      [.selectedUnitScope, .unbridgedSemantics "core_layout"] := by
    refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
      (fun _ => List.Mem.head _), ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩,
      ?_, (fun _ h => by cases h)⟩
    intro cs hCs
    cases hCs with
    | head => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hTl =>
      cases hTl with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  have hRef : EnvelopeModelRefines addScaledCoreModel addScaledExtModel ()
      [.forallSafety, .termination]
      [.selectedUnitScope, .unbridgedSemantics "ext_layout"]
      [.selectedUnitScope, .unbridgedSemantics "core_layout"] :=
    { contains :=
        { bodyIsExternal_eq := fun _ => rfl
          bodyIdentity_eq   := fun _ => rfl
          bodyIsUnsafe_eq   := fun _ => rfl
          bodyMatchesSig_eq := fun _ _ => rfl
          requiredGaps_sub  := fun _ _ h => by cases h
          entryDom_iff      := fun _ _ => Iff.rfl
          wellFormed_imp    := fun _ _ _ h => h
          produces_sub      := fun _ _ _ _ h => Or.inl h
          diverges_sub      := fun _ _ _ h => h
          returnValid_imp   := fun _ _ _ h => h
          memValid_imp      := fun _ h => h }
      commonCore := hCommonCore
      bodyAt_eq  := fun _ => rfl
      faults_imp := fun _ _ h => h
      waived_sub := fun _ h =>
        False.elim
          (not_mem_cons (fun h1 => by cases h1)
            (not_mem_cons (fun h2 => by cases h2) (fun h3 => by cases h3)) h)
      callee_sub := fun _ h =>
        False.elim
          (not_mem_cons (fun h1 => by cases h1)
            (not_mem_cons (fun h2 => by cases h2) (fun h3 => by cases h3)) h) }
  apply graduate_envelope_zero_rewrite hRef
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨str_nonEmpty_of_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
      (fun _ => List.Mem.head _), ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩,
      ?_, (fun _ h => by cases h)⟩
    intro cs hCs
    cases hCs with
    | head => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ hTl =>
      cases hTl with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  · intro _ hMem
    cases hMem with
    | head =>
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ hNil => cases hNil
  · exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
  · intro _ hMem
    cases hMem with
    | tail _ hNil => cases hNil
    | head =>
      refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        (fun _ _ hS => hS rfl), ?_,
        Or.inl ⟨rfl, Or.inl ⟨(0, 0, 0), True.intro,
          fun _ => Nat.zero_le usizeMax64, True.intro⟩⟩⟩
      intro t _ hBeh
      have hPre : AddScaledPre t := hBeh.1 rfl
      refine ⟨(fun _ h => h), ?_, ?_, ?_⟩
      · intro _ _ hProd
        cases hProd with
        | inl hOk =>
          cases hOk
          exact ⟨True.intro, rfl, hPre⟩
        | inr hAb => cases hAb.2
      · intro _ hProd
        cases hProd with
        | inl hOk => cases hOk
        | inr hAb => cases hAb.2
      · intro _ hProd
        cases hProd with
        | inl hOk => cases hOk
        | inr hAb => exact absurd hPre (Nat.not_le_of_gt hAb.1)
  · intro _ hMem; cases hMem
  · intro _ hMem; cases hMem
  · intro idx _ hAt
    cases idx with
    | zero => exact List.Mem.head _
    | succ _ => cases hAt

end Anneal.Framework.ExtensibleLink.Canaries

end
