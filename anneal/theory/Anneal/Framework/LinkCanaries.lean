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
public import Anneal.Framework.Link

public section

namespace Anneal.Framework.LinkCanaries

open Trusted.Framework Anneal.Framework.Link

/-!
# Cross-Language Linking Pass-1 Canaries (`Anneal.Framework.LinkCanaries`)

Decoupled Pass-1 canary fixtures and `0`-hypothesis positive and negative
instantiation theorems for `Trusted.Framework.Link` and `Anneal.Framework.Link`.
Kept in a `*Canaries*` module so synthetic toy execution models stay excluded
from `theory/bundle-manifest.json` while remaining audited by `scan_lean_tree`.
-/

private theorem nat_ne_of_beq_false {m n : Nat} (h : Nat.beq m n = false) :
    m ≠ n := by
  intro hEq
  subst hEq
  have hRefl : ∀ k : Nat, Nat.beq k k = true := by
    intro k
    induction k with
    | zero => rfl
    | succ _ ih => exact ih
  rw [hRefl m] at h
  exact Bool.noConfusion h

private theorem ne_string_of_len_beq_false {a b : String}
    (h : Nat.beq a.toByteArray.data.toList.length
           b.toByteArray.data.toList.length = false) :
    a ≠ b := by
  intro hEq
  exact nat_ne_of_beq_false h
    (congrArg (fun s => s.toByteArray.data.toList.length) hEq)

/-- Concrete caller `ExecutionModel` for `canary_cross_lang_link_inhabited`,
containing a local verified body (`false` -> `"caller_fn"`) and an external
callee stub (`true` -> `"ext_callee"`). -/
def canaryCallerModel : ExecutionModel Unit Bool Unit Unit Unit Unit :=
  { profileId        := "toy_caller_v1"
    oracleGrade      := .biFaultEquiv "toy_caller_ref"
    programAdmitted  := fun _ => true
    bodyAdmitted     := fun _ _ => true
    isPartialScope   := fun _ => false
    bodyAt           := fun _ n =>
      match n with
      | 0 => some false
      | 1 => some true
      | _ => none
    uniqueIdentities := fun _ => true
    bodyIdentity     := fun b =>
      match b with
      | false => "caller_fn"
      | true  => "ext_callee"
    bodyIsUnsafe     := fun _ => false
    bodyIsExternal   := fun b => b
    bodyMatchesSig   := fun _ _ => true
    modelGaps        := []
    requiredGaps     := fun _ => []
    claimShapeGaps   := fun _ => []
    entryDom         := fun _ _ => True
    returnValid      := fun _ _ _ => True
    memValid         := fun _ => True
    execForBody      := fun p _ => p
    wellFormed       := fun _ _ => True
    produces         := fun _ _ out => out = .returned () ()
    diverges         := fun _ _ => False
    faultsUB         := fun _ _ => False }

/-- Concrete callee `ExecutionModel` for `canary_cross_lang_link_inhabited`,
implementing `"ext_callee"` as a verified local entry under an unbridged
target-language profile. -/
def canaryCalleeModel : ExecutionModel Unit Unit Unit Unit Unit Unit :=
  { profileId        := "toy_callee_v1"
    oracleGrade      := .unbridged "toy_callee_v1"
    programAdmitted  := fun _ => true
    bodyAdmitted     := fun _ _ => true
    isPartialScope   := fun _ => false
    bodyAt           := fun _ n =>
      match n with
      | 0 => some ()
      | _ => none
    uniqueIdentities := fun _ => true
    bodyIdentity     := fun _ => "ext_callee"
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
    produces         := fun _ _ out => out = .returned () ()
    diverges         := fun _ _ => False
    faultsUB         := fun _ _ => False }

/-- Concrete unbridged ABI `SimConv` for `canary_cross_lang_link_inhabited`. -/
def canarySimConv : SimConv Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { convId    := "toy_c_abi_v1"
    grade     := .unbridged "toy_c_abi_v1"
    abiCompat := fun _ _ => true
    relQuery  := fun _ _ _ => True
    relReturn := fun _ _ _ _ _ => True
    relUnwind := fun _ _ _ => True
    relAbort  := fun _ _ _ => True }

/-- Concrete caller `VerifiedEntry` for `canary_cross_lang_link_inhabited`. -/
def canaryCallerEntry : VerifiedEntry Unit Unit Unit Unit :=
  { identity := "caller_fn"
    sig      := ()
    contract := {
      effects := { terminates := true, noUnwind := true, noAbort := true } } }

/-- Concrete caller `AssumedStub` for `canary_cross_lang_link_inhabited`. -/
def canaryStub : AssumedStub Unit Unit Unit Unit :=
  { identity := "ext_callee"
    sig      := ()
    contract := {
      effects := { terminates := true, noUnwind := true, noAbort := true } } }

/-- Concrete callee `VerifiedEntry` for `canary_cross_lang_link_inhabited`. -/
def canaryCalleeEntry : VerifiedEntry Unit Unit Unit Unit :=
  { identity := "ext_callee"
    sig      := ()
    contract := {
      effects := { terminates := true, noUnwind := true, noAbort := true } } }

/-- Constructive `0`-hypothesis positive canary proving
`CrossLangLinkedTheorem` is jointly satisfiable across two concrete execution
models, erasing `.assumedExternalCallee "ext_callee"` while preserving both the
callee model's `.unbridgedSemantics` gap and `canarySimConv.disclosedGaps`. -/
theorem canary_cross_lang_link_inhabited :
    CrossLangLinkedTheorem
      canaryCallerModel ()
      [canaryCallerEntry] [canaryStub] []
      [.forallSafety, .termination]
      [.assumedExternalCallee "ext_callee"]
      canaryCalleeModel ()
      [canaryCalleeEntry] [] []
      [.forallSafety, .termination]
      [.unbridgedSemantics "toy_callee_v1"]
      canarySimConv canaryStub canaryCalleeEntry
      [.unbridgedSemantics "toy_callee_v1",
       .unbridgedSemantics "toy_c_abi_v1"] := by
  refine ⟨?_, ?_, rfl, ?_, ne_string_of_len_beq_false rfl,
          ne_string_of_len_beq_false rfl, ne_string_of_len_beq_false rfl,
          ⟨rfl, List.Mem.head _⟩, ?_, ?_,
          (fun h => by cases h), (fun _ _ h => by cases h),
          List.Mem.head _, List.Mem.head _,
          (fun h => by cases h), ?_, ?_, ?_⟩
  · refine ⟨⟨ne_string_of_len_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
             (fun h => Bool.noConfusion h), ne_string_of_len_beq_false rfl,
             ?_, (fun _ h => by cases h)⟩,
            ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
    · intro cs hMem
      cases hMem with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    · refine ⟨ne_string_of_len_beq_false rfl, ?_,
              ne_string_of_len_beq_false rfl, (fun _ h => by cases h),
              True.intro⟩
      intro t hMem
      cases hMem with
      | head => exact ne_string_of_len_beq_false rfl
      | tail _ hNil => cases hNil
    · intro e hMem
      cases hMem with
      | head =>
        refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
                (fun _ _ _ => True.intro), ?_, ?_⟩
        · intro _ _ _
          refine ⟨(fun _ hDiv => hDiv),
                  (fun _ _ _ => ⟨True.intro, True.intro⟩),
                  (fun _ h => by cases h),
                  (fun _ h => by cases h)⟩
        · exact Or.inl ⟨rfl, Or.inl ⟨(), True.intro,
            ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩⟩
      | tail _ hNil => cases hNil
    · intro s hMem
      cases hMem with
      | head =>
        refine ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
                List.Mem.head _, ?_⟩
        intro _ _ _
        exact Or.inr (Or.inl ⟨(), (), True.intro, True.intro⟩)
      | tail _ hNil => cases hNil
    · intro defId _ hGet
      cases defId with
      | zero =>
        injection hGet with hEq
        subst hEq
        exact List.Mem.head _
      | succ n =>
        cases n with
        | zero =>
          injection hGet with hEq
          subst hEq
          exact List.Mem.tail _ (List.Mem.head _)
        | succ _ => cases hGet
  · refine ⟨⟨ne_string_of_len_beq_false rfl, rfl, (fun _ _ _ => rfl), rfl,
             (fun h => Bool.noConfusion h), ⟨rfl, List.Mem.head _⟩,
             ?_, (fun _ h => by cases h)⟩,
            ?_, ⟨ne_string_of_len_beq_false rfl, (fun _ h => by cases h),
                 True.intro⟩,
            ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    · intro cs hMem
      cases hMem with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    · intro e hMem
      cases hMem with
      | head =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
                (fun _ _ _ => True.intro), ?_, ?_⟩
        · intro _ _ _
          refine ⟨(fun _ hDiv => hDiv),
                  (fun _ _ _ => ⟨True.intro, True.intro⟩),
                  (fun _ h => by cases h),
                  (fun _ h => by cases h)⟩
        · exact Or.inl ⟨rfl, Or.inl ⟨(), True.intro,
            ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩⟩
      | tail _ hNil => cases hNil
    · intro defId _ hGet
      cases defId with
      | zero => exact List.Mem.head _
      | succ _ => cases hGet
  · intro hMem
    cases hMem with
    | tail _ h2 =>
      cases h2 with
      | tail _ hNil => cases hNil
  · intro cs hMem
    cases hMem with
    | head => rfl
    | tail _ h2 =>
      cases h2 with
      | head => rfl
      | tail _ hNil => cases hNil
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  · intro hGapB
    cases hGapB with
    | tail _ hNil => cases hNil
  · refine ⟨1, true, 0, (), rfl, rfl,
            ⟨rfl, rfl, rfl, (fun _ h => by cases h), List.Mem.head _,
             (fun _ _ _ => Or.inr (Or.inl ⟨(), (), True.intro, True.intro⟩))⟩,
            Or.inl (Or.inl ⟨(), True.intro,
              ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩),
            ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ _ => True.intro),
             (fun _ _ _ => ⟨(fun _ hDiv => hDiv),
                            (fun _ _ _ => ⟨True.intro, True.intro⟩),
                            (fun _ h => by cases h),
                            (fun _ h => by cases h)⟩),
             Or.inl ⟨rfl, Or.inl ⟨(), True.intro,
               ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩⟩⟩,
            ⟨rfl, rfl, ⟨(fun h => h), (fun h => h), (fun h => h)⟩, ?_⟩⟩
    intro _ _ _
    refine ⟨⟨(), (), True.intro⟩, ?_⟩
    intro _ _ _
    refine ⟨True.intro, ⟨(fun h => Bool.noConfusion h), True.intro⟩,
            (fun _ _ _ _ =>
              ⟨⟨(), (), True.intro⟩,
               (fun _ _ _ => ⟨True.intro, (fun _ => True.intro)⟩)⟩),
            (fun hNoUnw => Bool.noConfusion hNoUnw),
            (fun hNoAbt => Bool.noConfusion hNoAbt)⟩
  · unfold canaryStub eraseDischargedStubGap
    dsimp only
    rw [string_beq_self "ext_callee"]
    rfl

/-- Concrete `forwardSim` callee `ExecutionModel` whose `claimShapeGaps`
mandates `.configuredReferenceScope "toy_callee_ref"` on `.subsetHyper`. -/
def canaryForwardSimCalleeModel :
    ExecutionModel Unit Unit Unit Unit Unit Unit :=
  { canaryCalleeModel with
    oracleGrade    := .forwardSim "toy_callee_ref"
    claimShapeGaps := fun cs =>
      match cs with
      | .subsetHyper => [.configuredReferenceScope "toy_callee_ref"]
      | _ => [] }

/-- Concrete `forwardSim` `SimConv` for negative `subsetHyper` gap-omission
canary. -/
def canaryForwardSimConv :
    SimConv Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { canarySimConv with
    grade := .forwardSim "toy_c_abi_ref" }

/-- Concrete negative `0`-hypothesis canary proving that a caller claiming
`.subsetHyper` cannot omit the callee model's `claimShapeGaps` for
`.subsetHyper` from `gapsB` even when `shapesB = [.forallSafety]`. -/
theorem canary_subsetHyper_claimShapeGap_blocked :
    ¬ CrossLangLinkedTheorem
        canaryCallerModel ()
        [{ canaryCallerEntry with
             contract := {
               effects :=
                 { terminates := false, noUnwind := true, noAbort := true } } }]
        [{ canaryStub with
             contract := {
               effects :=
                 { terminates := false, noUnwind := true, noAbort := true } } }]
        []
        [.forallSafety, .subsetHyper]
        [.assumedExternalCallee "ext_callee"]
        canaryForwardSimCalleeModel ()
        [{ canaryCalleeEntry with
             contract := {
               effects :=
                 { terminates := false, noUnwind := true, noAbort := true } } }]
        [] []
        [.forallSafety]
        []
        canaryForwardSimConv
        { canaryStub with
            contract := {
              effects :=
                { terminates := false, noUnwind := true, noAbort := true } } }
        { canaryCalleeEntry with
            contract := {
              effects :=
                { terminates := false, noUnwind := true, noAbort := true } } }
        [] := by
  exact link_blocked_of_missing_callee_claimShapeGap
    canaryCallerModel () _ _ [] [.forallSafety, .subsetHyper]
    [.assumedExternalCallee "ext_callee"]
    canaryForwardSimCalleeModel () _ [] [] [.forallSafety] []
    canaryForwardSimConv _ _ []
    .subsetHyper (.configuredReferenceScope "toy_callee_ref")
    (List.Mem.tail _ (List.Mem.head _))
    (List.Mem.head _)
    (fun h => by cases h)

end Anneal.Framework.LinkCanaries

end
