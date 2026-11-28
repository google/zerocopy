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
public import Anneal.Framework.BoundaryKit

public section

/-!
# Positive and Negative Canaries (`Anneal.Framework.BoundaryKit.Canaries`)

Exercises primitives and two-sided positive/negative guards across
`Anneal.Framework.BoundaryKit`:
1. Outcome-boundary trampolines (`withTrapToOption`, `withUnwindToResult`,
   `withUnwindToAbort`), totality lifting, and positive + negative model-level
   (`BodySatisfiesEntry`, `EnvelopeCommonValid`, `EnvelopeTheorem`) and
   effect-level (`liftEffects`, `liftVerifiedEntry`) canaries for every derived
   field (`diverges`, `terminates`, `noAbort`, `noUnwind`, and `claimShapes` /
   `claimShapeGaps`).
2. `zerocopy::SplitByteSlice::split_at` (`zerocopy/src/byte_slice.rs`) packet
   offset survival across `growRegion` vs. stale `EpochBoundView` invalidation
   and `pinRegion` growth blocking.
3. `HandleBorrowLedger` shared/exclusive borrows, canonical `PTree.empty`
   release, and same-handle `(&mut Self, &Self)` rejection.
-/

namespace Anneal.Framework.BoundaryKit.Canaries

open Trusted.Framework Anneal.PTree Anneal.InitLemmas
open Anneal.Framework.BoundaryKit

/-! ## 1. Outcome-Boundary Trampoline Canaries -/

@[expose] def demoGuestEval (q : Nat) : TerminalOutcome Nat Nat :=
  match q with
  | 0 => .returned 10 100 | 1 => .unwound 101 | _ + 2 => .aborted 102

@[expose] def demoGuestModel : ExecutionModel Unit Unit Unit Nat Nat Nat where
  profileId        := "demo_guest"
  oracleGrade      := .unbridged "demo_guest"
  programAdmitted  := fun _ => true
  bodyAdmitted     := fun _ _ => true
  isPartialScope   := fun _ => false
  bodyAt           := fun _ idx => match idx with | 0 => some () | _ + 1 => none
  uniqueIdentities := fun _ => true
  bodyIdentity     := fun _ => "guest_entry"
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
  produces         := fun _ q out => demoGuestEval q = out
  diverges         := fun _ _ => False
  faultsUB         := fun _ _ => False

/-- Abort-free guest fixture (`q = 0` returns, `q ≥ 1` returns) for positive
literal-termination (`{terminates := true, noAbort := true}`) envelope
canaries. -/
@[expose] def abortFreeGuestModel :
    ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { demoGuestModel with
    produces := fun _ q out => out = .returned (q + 10) 100 }

/-- Diverging guest fixture (`diverges` holds at `q = 0`) for negative
guest-divergence propagation canaries. -/
@[expose] def divergingGuestModel :
    ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { demoGuestModel with
    diverges := fun _ q => q = 0 }

@[expose] def abortToUnwindPol : BoundaryOutcomePolicy Nat Nat :=
  { boundaryId := "abt_unw"
    onReturn := fun r => r
    onUnwind := .passUnwind
    onAbort := .passUnwind }

theorem demoGuestModel_total : BoundaryModelTotal demoGuestModel :=
  fun _ _ _ q _ _ _ _ _ _ => Or.inl ⟨demoGuestEval q, rfl⟩

theorem canary_trampoline_totality_and_outcomes :
    BoundaryModelTotal (withTrapToOption "trap_opt" demoGuestModel) ∧
    BoundaryModelTotal (withUnwindToResult "unw_res" demoGuestModel) ∧
    BoundaryModelTotal (withUnwindToAbort "unw_abt" demoGuestModel) ∧
    (withTrapToOption "trap_opt" demoGuestModel).produces () 0
      (.returned (some 10) 100) ∧
    (withTrapToOption "trap_opt" demoGuestModel).produces () 2
      (.returned none 102) ∧
    ¬ (withTrapToOption "trap_opt" demoGuestModel).produces () 2
      (.aborted 102) ∧
    (withUnwindToResult "unw_res" demoGuestModel).produces () 1
      (.returned none 101) ∧
    ¬ (withUnwindToResult "unw_res" demoGuestModel).produces () 1
      (.unwound 101) ∧
    (withUnwindToAbort "unw_abt" demoGuestModel).produces () 1
      (.aborted 101) ∧
    ¬ (withUnwindToAbort "unw_abt" demoGuestModel).produces () 1
      (.unwound 101) :=
  ⟨modelTotal_withOutcomeBoundary _ demoGuestModel demoGuestModel_total,
   modelTotal_withOutcomeBoundary _ demoGuestModel demoGuestModel_total,
   modelTotal_withOutcomeBoundary _ demoGuestModel demoGuestModel_total,
   ⟨.returned 10 100, rfl, rfl⟩, ⟨.aborted 102, rfl, rfl⟩,
   withTrapToOption_never_aborts "trap_opt" demoGuestModel () 2 102,
   ⟨.unwound 101, rfl, rfl⟩,
   withUnwindToResult_never_unwinds "unw_res" demoGuestModel () 1 101,
   ⟨.unwound 101, rfl, rfl⟩,
   withUnwindToAbort_never_unwinds "unw_abt" demoGuestModel () 1 101⟩

/-- Two-sided model-level canary for `diverges`:
- Positive (non-divergence): abort-free and unwinding queries (`q = 0, 1`) do
  not diverge under `withTrapToOption`, and non-abort-remapping policies
  (`withUnwindToResult`, `withUnwindToAbort`) do not turn guest `.aborted` on
  `q = 2` into `diverges`.
- Negative (divergence): guest `.aborted` on `q = 2` triggers `diverges` under
  `withTrapToOption`, under `abortToUnwindPol`, and across the two-hop
  `abortToUnwindPol` → `withUnwindToResult` composition; direct guest
  `diverges` also propagates across `withUnwindToResult`. -/
theorem canary_field_diverges_positive_and_negative :
    ¬ (withTrapToOption "trap_opt" demoGuestModel).diverges () 0 ∧
    ¬ (withTrapToOption "trap_opt" demoGuestModel).diverges () 1 ∧
    ¬ (withUnwindToResult "unw_res" demoGuestModel).diverges () 2 ∧
    ¬ (withUnwindToAbort "unw_abt" demoGuestModel).diverges () 2 ∧
    (withTrapToOption "trap_opt" demoGuestModel).diverges () 2 ∧
    (withOutcomeBoundary abortToUnwindPol demoGuestModel).diverges () 2 ∧
    (withUnwindToResult "unw_res"
      (withOutcomeBoundary abortToUnwindPol demoGuestModel)).diverges () 2 ∧
    (withUnwindToResult "unw_res" divergingGuestModel).diverges () 0 := by
  refine ⟨?_, ?_, ?_, ?_,
    Or.inr ⟨rfl, 102, rfl⟩,
    Or.inr ⟨rfl, 102, rfl⟩,
    Or.inl (Or.inr ⟨rfl, 102, rfl⟩),
    Or.inl rfl⟩
  · intro hD
    cases hD with
    | inl hG => exact hG
    | inr hR => have ⟨_, hEq⟩ := hR.2; nomatch hEq
  · intro hD
    cases hD with
    | inl hG => exact hG
    | inr hR => have ⟨_, hEq⟩ := hR.2; nomatch hEq
  · intro hD
    cases hD with
    | inl hG => exact hG
    | inr hR => nomatch hR.1
  · intro hD
    cases hD with
    | inl hG => exact hG
    | inr hR => nomatch hR.1

theorem canary_trampoline_effect_discharge :
    let safetyEff : EffectMask :=
      { terminates := false, noUnwind := false, noAbort := false }
    let abortFreeEff : EffectMask :=
      { terminates := true, noUnwind := false, noAbort := true }
    let rawEff : EffectMask :=
      { terminates := true, noUnwind := false, noAbort := false }
    boundaryEffectMaskLe
      { terminates := false, noUnwind := false, noAbort := true }
      ((trapToOptionPolicy Nat "trap_opt").liftEffects safetyEff) ∧
    boundaryEffectMaskLe
      { terminates := true, noUnwind := false, noAbort := true }
      ((trapToOptionPolicy Nat "trap_opt").liftEffects abortFreeEff) ∧
    boundaryEffectMaskLe
      { terminates := true, noUnwind := true, noAbort := false }
      ((unwindToResultPolicy Nat "unw_res").liftEffects rawEff) ∧
    boundaryEffectMaskLe
      { terminates := true, noUnwind := true, noAbort := false }
      ((unwindToAbortPolicy Nat "unw_abt").liftEffects abortFreeEff) :=
  ⟨trapToOption_discharges_effectMaskLe Nat "trap_opt" _ _
     (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h),
   trapToOption_discharges_effectMaskLe Nat "trap_opt" _ _
     (fun _ => ⟨rfl, rfl⟩) (fun h => Bool.noConfusion h),
   unwindToResult_discharges_effectMaskLe Nat "unw_res" _,
   unwindToAbort_discharges_effectMaskLe Nat "unw_abt" _ _
     (fun h => h) (fun h => Bool.noConfusion h)⟩

/-- Pure `BodySatisfiesEntry` positive and negative canary (free of
`OracleGrade.licenses` so all four external NDJSON kernels verify it directly):
positive `liftVerifiedEntry` satisfaction for
`{terminates := true, noUnwind := true, noAbort := true}` on
`abortFreeGuestModel` and
`{terminates := false, noUnwind := false, noAbort := true}` on `demoGuestModel`,
paired with negative `BodySatisfiesEntry` rejection of `terminates = true` on
`withTrapToOption "trap_opt" demoGuestModel`, `noAbort = true` on
`withUnwindToResult` and `withUnwindToAbort`, and `noUnwind = true` on
`withTrapToOption`. -/
theorem canary_bodySatisfiesEntry_positive_and_negative :
    let totalGuest : VerifiedEntry Unit Nat Nat Nat :=
      { identity := "guest_entry", sig := ()
        contract :=
          { effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let rawGuest : VerifiedEntry Unit Nat Nat Nat :=
      { identity := "guest_entry", sig := ()
        contract :=
          { effects :=
              { terminates := true, noUnwind := false, noAbort := false } } }
    let WOk := withTrapToOption "trap_opt" abortFreeGuestModel
    let WTrap := withTrapToOption "trap_opt" demoGuestModel
    let WUnwRes := withUnwindToResult "unw_res" demoGuestModel
    let WUnwAbt := withUnwindToAbort "unw_abt" demoGuestModel
    BodySatisfiesEntry WOk () 0 [] ()
      ((trapToOptionPolicy Nat "trap_opt").liftVerifiedEntry totalGuest) ∧
    BodySatisfiesEntry WTrap () 0 [] ()
      ((trapToOptionPolicy Nat "trap_opt").liftVerifiedEntry rawGuest) ∧
    (∀ (e : VerifiedEntry Unit Nat (Option Nat) Nat)
       (gaps : List DisclosedGap),
      e.contract.effects.terminates = true →
      e.contract.effectiveBehaviorPre false 2 →
      ¬ BodySatisfiesEntry WTrap () 0 gaps () e) ∧
    (∀ (e : VerifiedEntry Unit Nat (Option Nat) Nat)
       (gaps : List DisclosedGap),
      e.contract.effects.noAbort = true →
      e.contract.effectiveBehaviorPre false 2 →
      ¬ BodySatisfiesEntry WUnwRes () 0 gaps () e) ∧
    (∀ (e : VerifiedEntry Unit Nat Nat Nat)
       (gaps : List DisclosedGap),
      e.contract.effects.noAbort = true →
      e.contract.effectiveBehaviorPre false 1 →
      ¬ BodySatisfiesEntry WUnwAbt () 0 gaps () e) ∧
    (∀ (e : VerifiedEntry Unit Nat (Option Nat) Nat)
       (gaps : List DisclosedGap),
      e.contract.effects.noUnwind = true →
      e.contract.effectiveBehaviorPre false 1 →
      ¬ BodySatisfiesEntry WTrap () 0 gaps () e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply liftVerifiedEntry_satisfies_withOutcomeBoundary
      (trapToOptionPolicy Nat "trap_opt") abortFreeGuestModel () 0 [] [] () _
      (fun _ h => h)
    dsimp only [BodySatisfiesEntry]
    refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
      (fun _ _ _ => True.intro), ?_,
      Or.inl ⟨rfl, Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
    intro q _ _
    exact ⟨fun _ hD => hD, fun _ _ _ => ⟨True.intro, True.intro⟩,
      (fun _ hU => by cases hU), (fun _ hA => by cases hA)⟩
  · apply liftVerifiedEntry_satisfies_withOutcomeBoundary
      (trapToOptionPolicy Nat "trap_opt") demoGuestModel () 0 [] [] () _
      (fun _ h => h)
    dsimp only [BodySatisfiesEntry]
    refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
      (fun _ _ _ => True.intro), ?_,
      Or.inl ⟨rfl, Or.inl ⟨0, True.intro, fun _ => True.intro, True.intro⟩⟩⟩
    intro q _ _
    exact ⟨fun _ hD => hD, fun _ _ _ => ⟨True.intro, True.intro⟩,
      fun _ _ => ⟨True.intro, rfl, True.intro⟩,
      fun _ _ => ⟨True.intro, rfl, True.intro⟩⟩
  · intro e gaps hTerm hBeh hSat
    have hNo := withOutcomeBoundary_no_literal_termination_of_guest_abort
      (trapToOptionPolicy Nat "trap_opt") demoGuestModel () 0 gaps () e 2 102
      hSat True.intro hBeh rfl
    have hTF := hNo.1 rfl; rw [hTerm] at hTF; nomatch hTF
  · intro e gaps hNA hBeh hSat
    have hNo := withOutcomeBoundary_no_literal_termination_of_guest_abort
      (unwindToResultPolicy Nat "unw_res") demoGuestModel () 0 gaps () e 2 102
      hSat True.intro hBeh rfl
    have hAF := hNo.2.1 rfl; rw [hNA] at hAF; nomatch hAF
  · intro e gaps hNA hBeh hSat
    have hProdAbt : (withUnwindToAbort "unw_abt" demoGuestModel).produces () 1
        (.aborted 101) := ⟨.unwound 101, rfl, rfl⟩
    have hAF := (hSat.2.2.2.2.2.1 1 True.intro hBeh).2.2.2 101 hProdAbt
    rw [hNA] at hAF; exact Bool.noConfusion hAF.2.1
  · intro e gaps hNU hBeh hSat
    have hProdUnw : (withTrapToOption "trap_opt" demoGuestModel).produces () 1
        (.unwound 101) := ⟨.unwound 101, rfl, rfl⟩
    have hUF := (hSat.2.2.2.2.2.1 1 True.intro hBeh).2.2.1 101 hProdUnw
    rw [hNU] at hUF; exact Bool.noConfusion hUF.2.1

/-- Two-sided model- and envelope-level canary for `terminates`:
- Positive: an abort-free guest (`abortFreeGuestModel`) satisfies
  `BodySatisfiesEntry` with
  `{terminates := true, noUnwind := true, noAbort := true}` and lifts via
  `liftVerifiedEntry` to a full `EnvelopeTheorem` over
  `withTrapToOption "trap_opt" abortFreeGuestModel` claiming
  `[.forallSafety, .termination]`.
- Negative: on `demoGuestModel` (`q = 2` aborts), ANY `VerifiedEntry` `e` over
  `withTrapToOption "trap_opt" demoGuestModel` (or over the two-hop
  `abortToUnwindPol` → `withUnwindToResult` wrapper) with
  `e.contract.effects.terminates = true` and `effectiveBehaviorPre` holding at
  `q = 2` — including hand-written entries bypassing `liftEffects` with
  `{terminates := true, noUnwind := false, noAbort := true}` — is rejected by
  both `BodySatisfiesEntry` and `EnvelopeTheorem`. -/
theorem canary_field_terminates_positive_and_negative :
    let guestEntry : VerifiedEntry Unit Nat Nat Nat :=
      { identity := "guest_entry"
        sig := ()
        contract :=
          { effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    let WOk := withTrapToOption "trap_opt" abortFreeGuestModel
    let lifted := (trapToOptionPolicy Nat "trap_opt").liftVerifiedEntry
      guestEntry
    let okGaps : List DisclosedGap :=
      [.unbridgedSemantics "trap_opt", .unverifiedDownstream "trap_opt",
       .unbridgedSemantics "demo_guest"]
    let WBad := withTrapToOption "trap_opt" demoGuestModel
    let WBad2 := withUnwindToResult "unw_res"
      (withOutcomeBoundary abortToUnwindPol demoGuestModel)
    let forgedLiteralTermEntry : VerifiedEntry Unit Nat (Option Nat) Nat :=
      { identity := "guest_entry"
        sig := ()
        contract :=
          { effects :=
              { terminates := true, noUnwind := false, noAbort := true } } }
    lifted.contract.effects =
      { terminates := true, noUnwind := true, noAbort := true } ∧
    EnvelopeTheorem
      (mkEnvelope WOk () [lifted] [] [] [.forallSafety, .termination]
        okGaps) ∧
    (∀ (e : VerifiedEntry Unit Nat (Option Nat) Nat)
       (gaps : List DisclosedGap),
      e.contract.effects.terminates = true →
      e.contract.effectiveBehaviorPre false 2 →
      ¬ BodySatisfiesEntry WBad () 0 gaps () e) ∧
    (∀ (cs : List ClaimShape) (gaps : List DisclosedGap),
      ¬ EnvelopeTheorem
        (mkEnvelope WBad () [forgedLiteralTermEntry] [] [] cs gaps)) ∧
    (∀ (cs : List ClaimShape) (gaps : List DisclosedGap),
      ¬ EnvelopeTheorem
        (mkEnvelope WBad2 () [forgedLiteralTermEntry] [] [] cs gaps)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, rfl, ?_, rfl, ?_, ⟨rfl, List.Mem.head _⟩, ?_, fun _ h => h⟩
      · exact fun h => nomatch (congrArg String.utf8ByteSize h)
      · intro idx _ hAt
        cases idx with
        | zero => rfl
        | succ _ => nomatch hAt
      · intro hPart; nomatch hPart
      · intro cs hMem
        cases hMem with
        | head => exact ⟨rfl, fun _ hG => nomatch hG⟩
        | tail _ hTail =>
          cases hTail with
          | head => exact ⟨rfl, fun _ hG => nomatch hG⟩
          | tail _ hNil => nomatch hNil
    · intro e hMem
      cases hMem with
      | head =>
        exact ⟨List.Mem.head _,
          fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ hNil => nomatch hNil
    · change "guest_entry" ≠ "" ∧
        (∀ t, t ∈ ([] : List String) → "guest_entry" ≠ t) ∧ True
      exact ⟨(fun h => nomatch (congrArg String.utf8ByteSize h)),
        (fun _ hNil => by cases hNil), True.intro⟩
    · intro e hMem
      cases hMem with
      | head =>
        refine ⟨0, (), rfl, ?_⟩
        apply liftVerifiedEntry_satisfies_withOutcomeBoundary
          (trapToOptionPolicy Nat "trap_opt") abortFreeGuestModel () 0 [] _ ()
          _ (fun _ h => by cases h)
        dsimp only [BodySatisfiesEntry]
        refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl, Or.inl ⟨0, True.intro,
            fun _ => True.intro, True.intro⟩⟩⟩
        intro q _ _
        exact ⟨fun _ hD => hD,
          fun _ _ _ => ⟨True.intro, True.intro⟩,
          (fun _ hU => by cases hU),
          (fun _ hA => by cases hA)⟩
      | tail _ hNil => nomatch hNil
    · intro _ hNil; nomatch hNil
    · intro _ hNil; nomatch hNil
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => nomatch hAt
  · intro e gaps hTerm hBeh hSat
    have hNo := withOutcomeBoundary_no_literal_termination_of_guest_abort
      (trapToOptionPolicy Nat "trap_opt") demoGuestModel () 0 gaps () e 2 102
      hSat True.intro hBeh rfl
    have hTF := hNo.1 rfl
    rw [hTerm] at hTF; nomatch hTF
  · intro cs gaps hEnv
    have ⟨defId, body, hAt, hSat⟩ :=
      hEnv.2.2.2.1 _ (List.Mem.head _)
    cases defId with
    | succ _ => nomatch hAt
    | zero =>
      injection hAt with hBody; rw [← hBody] at hSat
      have hNo := withOutcomeBoundary_no_literal_termination_of_guest_abort
        (trapToOptionPolicy Nat "trap_opt") demoGuestModel () 0 gaps () _ 2
        102 hSat True.intro ⟨fun _ => True.intro, True.intro⟩ rfl
      exact hNo.2.2 ⟨rfl, rfl⟩
  · intro cs gaps hEnv
    have ⟨defId, body, hAt, hSat⟩ :=
      hEnv.2.2.2.1 _ (List.Mem.head _)
    cases defId with
    | succ _ => nomatch hAt
    | zero =>
      injection hAt with hBody; rw [← hBody] at hSat
      have hDiv2 : (withUnwindToResult "unw_res"
          (withOutcomeBoundary abortToUnwindPol demoGuestModel)).diverges
          () 2 :=
        Or.inl (Or.inr ⟨rfl, 102, rfl⟩)
      exact (hSat.2.2.2.2.2.1 2 True.intro
        ⟨fun _ => True.intro, True.intro⟩).1 rfl hDiv2

/-- Two-sided model- and envelope-level canary for `noAbort` (and `noUnwind`):
- Positive: `withTrapToOption "trap_opt" demoGuestModel` discharges
  `noAbort = true` in a full `[.forallSafety]` `EnvelopeTheorem` (with
  `terminates = false` honestly reflecting remapped guest aborts), while
  `withUnwindToResult` and `withUnwindToAbort` discharge `noUnwind = true`.
- Negative: `withUnwindToResult "unw_res" demoGuestModel` rejects any
  `VerifiedEntry` claiming `noAbort = true` on `q = 2` (guest `.aborted`),
  `withUnwindToAbort "unw_abt" demoGuestModel` rejects `noAbort = true` on
  `q = 1` (guest `.unwound` remapped to `.aborted`), and `withTrapToOption`
  rejects `noUnwind = true` on `q = 1` (guest `.unwound` preserved). -/
theorem canary_field_noAbort_and_noUnwind_positive_and_negative :
    let rawGuestEntry : VerifiedEntry Unit Nat Nat Nat :=
      { identity := "guest_entry"
        sig := ()
        contract :=
          { effects :=
              { terminates := true, noUnwind := false, noAbort := false } } }
    let WTrap := withTrapToOption "trap_opt" demoGuestModel
    let WUnwRes := withUnwindToResult "unw_res" demoGuestModel
    let WUnwAbt := withUnwindToAbort "unw_abt" demoGuestModel
    let liftedTrap := (trapToOptionPolicy Nat "trap_opt").liftVerifiedEntry
      rawGuestEntry
    let trapGaps : List DisclosedGap :=
      [.unbridgedSemantics "trap_opt", .unverifiedDownstream "trap_opt",
       .unbridgedSemantics "demo_guest"]
    liftedTrap.contract.effects =
      { terminates := false, noUnwind := false, noAbort := true } ∧
    EnvelopeTheorem
      (mkEnvelope WTrap () [liftedTrap] [] [] [.forallSafety] trapGaps) ∧
    (∀ (e : VerifiedEntry Unit Nat (Option Nat) Nat)
       (gaps : List DisclosedGap),
      e.contract.effects.noAbort = true →
      e.contract.effectiveBehaviorPre false 2 →
      ¬ BodySatisfiesEntry WUnwRes () 0 gaps () e) ∧
    (∀ (e : VerifiedEntry Unit Nat Nat Nat)
       (gaps : List DisclosedGap),
      e.contract.effects.noAbort = true →
      e.contract.effectiveBehaviorPre false 1 →
      ¬ BodySatisfiesEntry WUnwAbt () 0 gaps () e) ∧
    (∀ (e : VerifiedEntry Unit Nat (Option Nat) Nat)
       (gaps : List DisclosedGap),
      e.contract.effects.noUnwind = true →
      e.contract.effectiveBehaviorPre false 1 →
      ¬ BodySatisfiesEntry WTrap () 0 gaps () e) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, rfl, ?_, rfl, ?_, ⟨rfl, List.Mem.head _⟩, ?_, fun _ h => h⟩
      · exact fun h => nomatch (congrArg String.utf8ByteSize h)
      · intro idx _ hAt
        cases idx with
        | zero => rfl
        | succ _ => nomatch hAt
      · intro hPart; nomatch hPart
      · intro cs hMem
        cases hMem with
        | head => exact ⟨rfl, fun _ hG => nomatch hG⟩
        | tail _ hNil => nomatch hNil
    · intro e hMem
      cases hMem with
      | head =>
        exact ⟨List.Mem.head _, fun hT => Bool.noConfusion hT⟩
      | tail _ hNil => nomatch hNil
    · change "guest_entry" ≠ "" ∧
        (∀ t, t ∈ ([] : List String) → "guest_entry" ≠ t) ∧ True
      exact ⟨(fun h => nomatch (congrArg String.utf8ByteSize h)),
        (fun _ hNil => by cases hNil), True.intro⟩
    · intro e hMem
      cases hMem with
      | head =>
        refine ⟨0, (), rfl, ?_⟩
        apply liftVerifiedEntry_satisfies_withOutcomeBoundary
          (trapToOptionPolicy Nat "trap_opt") demoGuestModel () 0 [] _ ()
          _ (fun _ h => by cases h)
        dsimp only [BodySatisfiesEntry]
        refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl, Or.inl ⟨0, True.intro,
            fun _ => True.intro, True.intro⟩⟩⟩
        intro q _ _
        exact ⟨fun _ hD => hD,
          fun _ _ _ => ⟨True.intro, True.intro⟩,
          fun _ _ => ⟨True.intro, rfl, True.intro⟩,
          fun _ _ => ⟨True.intro, rfl, True.intro⟩⟩
      | tail _ hNil => nomatch hNil
    · intro _ hNil; nomatch hNil
    · intro _ hNil; nomatch hNil
    · intro idx _ hAt
      cases idx with
      | zero => exact List.Mem.head _
      | succ _ => nomatch hAt
  · intro e gaps hNA hBeh hSat
    have hNo := withOutcomeBoundary_no_literal_termination_of_guest_abort
      (unwindToResultPolicy Nat "unw_res") demoGuestModel () 0 gaps () e 2 102
      hSat True.intro hBeh rfl
    have hAF := hNo.2.1 rfl
    rw [hNA] at hAF; nomatch hAF
  · intro e gaps hNA hBeh hSat
    have hProdAbt : (withUnwindToAbort "unw_abt" demoGuestModel).produces () 1
        (.aborted 101) := ⟨.unwound 101, rfl, rfl⟩
    have hAF := (hSat.2.2.2.2.2.1 1 True.intro hBeh).2.2.2 101 hProdAbt
    rw [hNA] at hAF; exact Bool.noConfusion hAF.2.1
  · intro e gaps hNU hBeh hSat
    have hProdUnw : (withTrapToOption "trap_opt" demoGuestModel).produces () 1
        (.unwound 101) := ⟨.unwound 101, rfl, rfl⟩
    have hUF := (hSat.2.2.2.2.2.1 1 True.intro hBeh).2.2.1 101 hProdUnw
    rw [hNU] at hUF; exact Bool.noConfusion hUF.2.1

/-- Effect-lifter regression canary: policies that remap guest `.aborted`
outcomes (`pol.remapsAbort = true`, including `trapToOptionPolicy` and two-hop
`abortToUnwindPol` → `unwindToResultPolicy` chains) clear `terminates` to
`false` whenever `eff.noAbort = false`. -/
theorem canary_abort_remap_does_not_preserve_terminates :
    let mayAbortEff : EffectMask :=
      { terminates := true, noUnwind := false, noAbort := false }
    ((trapToOptionPolicy Nat "trap_opt").liftEffects mayAbortEff).noAbort =
      true ∧
    ((trapToOptionPolicy Nat "trap_opt").liftEffects mayAbortEff).terminates =
      false ∧
    ¬ boundaryEffectMaskLe
        { terminates := true, noUnwind := false, noAbort := true }
        ((trapToOptionPolicy Nat "trap_opt").liftEffects mayAbortEff) ∧
    ¬ boundaryEffectMaskLe mayAbortEff
        ((trapToOptionPolicy Nat "trap_opt").liftEffects mayAbortEff) ∧
    (abortToUnwindPol.liftEffects mayAbortEff).terminates = false ∧
    ((unwindToResultPolicy Nat "unw_res").liftEffects
      (abortToUnwindPol.liftEffects mayAbortEff)).terminates = false ∧
    ¬ boundaryEffectMaskLe
        { terminates := true, noUnwind := true, noAbort := true }
        ((unwindToResultPolicy Nat "unw_res").liftEffects
          (abortToUnwindPol.liftEffects mayAbortEff)) ∧
    (∀ (pol : BoundaryOutcomePolicy Nat (Option Nat)),
      ¬ ((pol.liftEffects mayAbortEff).terminates = true ∧
         (pol.liftEffects mayAbortEff).noAbort = true)) :=
  ⟨rfl,
   trapToOption_terminates_false_when_may_abort Nat "trap_opt" _ rfl,
   fun hLe => Bool.noConfusion (hLe.1 rfl),
   fun hLe => Bool.noConfusion (hLe.1 rfl),
   rfl,
   rfl,
   fun hLe => Bool.noConfusion (hLe.1 rfl),
   fun pol ⟨hT, hA⟩ =>
     Bool.noConfusion
       (liftEffects_literal_termination_requires_guest pol _ hT hA).2⟩

/-- Bridged guest model (`oracleGrade := .biFaultEquiv "guest_oracle"`):
wrapping with `withTrapToOption` admits a concrete valid `[.forallSafety]`
envelope, downgrades `oracleGrade` to `.unbridged "trap_opt"`, rejects all
three bridged-only / stuttering-sensitive claim shapes (`existsWitness`,
`subsetHyper`, `generalHyper`) even though the guest originally licensed
`existsWitness` and `subsetHyper`, and forces `.unbridgedSemantics "trap_opt"`
and `.unverifiedDownstream "trap_opt"` into any valid envelope's `gaps`. -/
@[expose] def bridgedGuestModel : ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { demoGuestModel with oracleGrade := .biFaultEquiv "guest_oracle" }

theorem canary_bridged_guest_downgraded_and_disclosed :
    let W := withTrapToOption "trap_opt" bridgedGuestModel
    EnvelopeCommonValid W () [.forallSafety]
      [.unbridgedSemantics "trap_opt", .unverifiedDownstream "trap_opt"] ∧
    (∀ gaps,
      ¬ EnvelopeCommonValid W () [.existsWitness] gaps) ∧
    (∀ gaps,
      ¬ EnvelopeCommonValid W () [.subsetHyper] gaps) ∧
    (∀ gaps,
      ¬ EnvelopeCommonValid W () [.generalHyper] gaps) ∧
    (∀ gaps,
      ¬ EnvelopeCommonValid (withTrapToOption "" bridgedGuestModel) ()
          [.forallSafety] gaps) ∧
    (∀ gaps,
      EnvelopeCommonValid W () [.forallSafety] gaps →
      W.profileId = "trap_opt" ∧
      W.oracleGrade = .unbridged "trap_opt" ∧
      .unbridgedSemantics "trap_opt" ∈ gaps ∧
      .unverifiedDownstream "trap_opt" ∈ gaps) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ hV => hV.1 rfl, ?_⟩
  · refine ⟨?_, rfl, ?_, rfl, ?_, ?_, ?_, fun _ h => h⟩
    · exact fun h => nomatch (congrArg String.utf8ByteSize h)
    · intro idx _ hAt
      cases idx with
      | zero => rfl
      | succ _ => nomatch hAt
    · intro hPart; nomatch hPart
    · exact ⟨rfl, List.Mem.head _⟩
    · intro cs hMem
      cases hMem with
      | head => exact ⟨rfl, fun _ hG => nomatch hG⟩
      | tail _ hNil => nomatch hNil
  · intro gaps hVal
    exact (withOutcomeBoundary_rejects_unlicensed_claimShapes
      (trapToOptionPolicy Nat "trap_opt") bridgedGuestModel () _ gaps
      hVal).1 (List.Mem.head _)
  · intro gaps hVal
    exact (withOutcomeBoundary_rejects_unlicensed_claimShapes
      (trapToOptionPolicy Nat "trap_opt") bridgedGuestModel () _ gaps
      hVal).2.1 (List.Mem.head _)
  · intro gaps hVal
    exact (withOutcomeBoundary_rejects_unlicensed_claimShapes
      (trapToOptionPolicy Nat "trap_opt") bridgedGuestModel () _ gaps
      hVal).2.2 (List.Mem.head _)
  · intro gaps hValid
    have hD := withOutcomeBoundary_enforces_boundary_disclosures
      (trapToOptionPolicy Nat "trap_opt") bridgedGuestModel gaps
      hValid.2.2.2.2.2.2.2
    exact ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1⟩

/-- Unbridged guest model (`demoGuestModel`,
`oracleGrade := .unbridged "demo_guest"`): wrapping with
`withTrapToOption "trap_opt"` admits a concrete valid `[.forallSafety]`
envelope, satisfies `BoundaryIdDisjoint`, and forces
`.unbridgedSemantics "trap_opt"`, `.unverifiedDownstream "trap_opt"`, and the
guest's own `.unbridgedSemantics "demo_guest"` (as a distinct entry) into any
valid envelope's `gaps`. -/
theorem canary_unbridged_guest_retains_guest_and_boundary_disclosures :
    let W := withTrapToOption "trap_opt" demoGuestModel
    EnvelopeCommonValid W () [.forallSafety]
      [.unbridgedSemantics "trap_opt", .unverifiedDownstream "trap_opt",
       .unbridgedSemantics "demo_guest"] ∧
    (∀ gaps,
      EnvelopeCommonValid W () [.forallSafety] gaps →
      BoundaryIdDisjoint (trapToOptionPolicy Nat "trap_opt") demoGuestModel ∧
      .unbridgedSemantics "trap_opt" ∈ gaps ∧
      .unverifiedDownstream "trap_opt" ∈ gaps ∧
      .unbridgedSemantics "demo_guest" ∈ gaps ∧
      DisclosedGap.unbridgedSemantics "trap_opt" ≠
        DisclosedGap.unbridgedSemantics "demo_guest") := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, rfl, ?_, rfl, ?_, ?_, ?_, fun _ h => h⟩
    · exact fun h => nomatch (congrArg String.utf8ByteSize h)
    · intro idx _ hAt
      cases idx with
      | zero => rfl
      | succ _ => nomatch hAt
    · intro hPart; nomatch hPart
    · exact ⟨rfl, List.Mem.head _⟩
    · intro cs hMem
      cases hMem with
      | head => exact ⟨rfl, fun _ hG => nomatch hG⟩
      | tail _ hNil => nomatch hNil
  · intro gaps hValid
    have hNe : "trap_opt" ≠ "demo_guest" :=
      fun h => nomatch (congrArg String.utf8ByteSize h)
    have hDisj : BoundaryIdDisjoint (trapToOptionPolicy Nat "trap_opt")
        demoGuestModel :=
      ⟨hNe,
       fun pid hGr => by injection hGr with hEq; rw [← hEq]; exact hNe,
       fun _ hFwd => nomatch hFwd⟩
    have hD := withOutcomeBoundary_enforces_boundary_disclosures
      (trapToOptionPolicy Nat "trap_opt") demoGuestModel gaps
      hValid.2.2.2.2.2.2.2
    have hGuest := hD.2.2.2.2.2 "demo_guest" rfl
    exact ⟨hDisj, hD.2.2.1, hD.2.2.2.1, hGuest.1, hGuest.2 hDisj⟩

private theorem not_mem_cons {α : Type} {a b : α} {as : List α}
    (hNe : a ≠ b) (hNot : ¬ (a ∈ as)) : ¬ (a ∈ b :: as)
  | .head _ => hNe rfl
  | .tail _ h => hNot h

/-- Negative regression canary: omitting `.unbridgedSemantics "demo_guest"` on
`withTrapToOption "trap_opt" demoGuestModel` is rejected by
`EnvelopeCommonValid`, and colliding `boundaryId = "demo_guest"` is rejected by
`BoundaryIdDisjoint`. -/
theorem canary_unbridged_guest_omission_and_collision_rejected :
    ¬ EnvelopeCommonValid (withTrapToOption "trap_opt" demoGuestModel)
        () [.forallSafety]
        [.unbridgedSemantics "trap_opt", .unverifiedDownstream "trap_opt"] ∧
    ¬ BoundaryIdDisjoint (trapToOptionPolicy Nat "demo_guest")
        demoGuestModel := by
  refine ⟨?_, fun hDisj => hDisj.1 rfl⟩
  intro hValid
  have hMem := (canary_unbridged_guest_retains_guest_and_boundary_disclosures.2
    _ hValid).2.2.2.1
  have hNe1 : DisclosedGap.unbridgedSemantics "demo_guest" ≠
      DisclosedGap.unbridgedSemantics "trap_opt" := by
    intro h; injection h with hEq
    exact nomatch (congrArg String.utf8ByteSize hEq)
  have hNe2 : DisclosedGap.unbridgedSemantics "demo_guest" ≠
      DisclosedGap.unverifiedDownstream "trap_opt" := fun h => nomatch h
  exact not_mem_cons hNe1 (not_mem_cons hNe2 (fun h => by cases h)) hMem

/-- Forward-simulation guest model (`oracleGrade := .forwardSim "fwd_oracle"`):
two-sided `claimShapes` and `boundaryClaimShapeGaps` canary checking:
- Positive: `[.forallSafety]` is admitted with boundary disclosures alone, and
  `[.forallSafety, .termination]` is admitted when both
  `.unbridgedSemantics "demo_guest"` and
  `.configuredReferenceScope "fwd_oracle"` are disclosed.
- Negative: `.subsetHyper` and `.existsWitness` are rejected;
  `[.forallSafety, .termination]` is rejected if EITHER
  `.unbridgedSemantics "demo_guest"` OR
  `.configuredReferenceScope "fwd_oracle"` is omitted individually; and an
  entry with `terminates = true` is rejected by `EnvelopeTheorem` if
  `ClaimShape.termination` is omitted from `claimShapes`. -/
@[expose] def forwardSimGuestModel :
    ExecutionModel Unit Unit Unit Nat Nat Nat :=
  { abortFreeGuestModel with oracleGrade := .forwardSim "fwd_oracle" }

theorem canary_forwardSim_guest_gates_termination_and_rejects_subsetHyper :
    let W := withTrapToOption "trap_opt" forwardSimGuestModel
    let termEntry : VerifiedEntry Unit Nat (Option Nat) Nat :=
      { identity := "guest_entry"
        sig := ()
        contract :=
          { effects :=
              { terminates := true, noUnwind := true, noAbort := true } } }
    W.oracleGrade = .unbridged "trap_opt" ∧
    W.oracleGrade.licenses .subsetHyper = false ∧
    EnvelopeCommonValid W () [.forallSafety]
      [.unbridgedSemantics "trap_opt", .unverifiedDownstream "trap_opt"] ∧
    ¬ EnvelopeCommonValid W () [.forallSafety, .termination]
      [.unbridgedSemantics "trap_opt", .unverifiedDownstream "trap_opt",
       .configuredReferenceScope "fwd_oracle"] ∧
    ¬ EnvelopeCommonValid W () [.forallSafety, .termination]
      [.unbridgedSemantics "trap_opt", .unverifiedDownstream "trap_opt",
       .unbridgedSemantics "demo_guest"] ∧
    ¬ EnvelopeTheorem
      (mkEnvelope W () [termEntry] [] [] [.forallSafety]
        [.unbridgedSemantics "trap_opt", .unverifiedDownstream "trap_opt",
         .unbridgedSemantics "demo_guest",
         .configuredReferenceScope "fwd_oracle"]) ∧
    EnvelopeCommonValid W () [.forallSafety, .termination]
      [.unbridgedSemantics "trap_opt", .unverifiedDownstream "trap_opt",
       .unbridgedSemantics "demo_guest",
       .configuredReferenceScope "fwd_oracle"] ∧
    (∀ gaps,
      EnvelopeCommonValid W () [.forallSafety, .termination] gaps →
      .unbridgedSemantics "demo_guest" ∈ gaps ∧
      .configuredReferenceScope "fwd_oracle" ∈ gaps ∧
      DisclosedGap.unbridgedSemantics "trap_opt" ≠
        DisclosedGap.unbridgedSemantics "demo_guest") := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · exact fun h => nomatch (congrArg String.utf8ByteSize h)
    · intro idx _ hAt
      cases idx with
      | zero => rfl
      | succ _ => nomatch hAt
    · intro hPart; nomatch hPart
    · exact ⟨rfl, List.Mem.head _⟩
    · intro cs hMem
      cases hMem with
      | head => exact ⟨rfl, fun _ hG => nomatch hG⟩
      | tail _ hNil => nomatch hNil
    · intro g hMem
      cases hMem with
      | head => exact List.Mem.head _
      | tail _ hTail =>
        cases hTail with
        | head => exact List.Mem.tail _ (List.Mem.head _)
        | tail _ hNil => nomatch hNil
  · intro hVal
    have hTermGaps :=
      (hVal.2.2.2.2.2.2.1 .termination (List.Mem.tail _ (List.Mem.head _))).2
    have hGuestMem :=
      hTermGaps (.unbridgedSemantics "demo_guest") (List.Mem.head _)
    have hNe1 : DisclosedGap.unbridgedSemantics "demo_guest" ≠
        DisclosedGap.unbridgedSemantics "trap_opt" := by
      intro h; injection h with hEq
      exact nomatch (congrArg String.utf8ByteSize hEq)
    have hNe2 : DisclosedGap.unbridgedSemantics "demo_guest" ≠
        DisclosedGap.unverifiedDownstream "trap_opt" := fun h => nomatch h
    have hNe3 : DisclosedGap.unbridgedSemantics "demo_guest" ≠
        DisclosedGap.configuredReferenceScope "fwd_oracle" :=
      fun h => nomatch h
    exact not_mem_cons hNe1
      (not_mem_cons hNe2 (not_mem_cons hNe3 (fun h => by cases h))) hGuestMem
  · intro hVal
    have hTermGaps :=
      (hVal.2.2.2.2.2.2.1 .termination (List.Mem.tail _ (List.Mem.head _))).2
    have hOidMem :=
      hTermGaps (.configuredReferenceScope "fwd_oracle")
        (List.Mem.tail _ (List.Mem.head _))
    have hNe1 : DisclosedGap.configuredReferenceScope "fwd_oracle" ≠
        DisclosedGap.unbridgedSemantics "trap_opt" := fun h => nomatch h
    have hNe2 : DisclosedGap.configuredReferenceScope "fwd_oracle" ≠
        DisclosedGap.unverifiedDownstream "trap_opt" := fun h => nomatch h
    have hNe3 : DisclosedGap.configuredReferenceScope "fwd_oracle" ≠
        DisclosedGap.unbridgedSemantics "demo_guest" := fun h => nomatch h
    exact not_mem_cons hNe1
      (not_mem_cons hNe2 (not_mem_cons hNe3 (fun h => by cases h))) hOidMem
  · intro hEnv
    have hTermCs := (hEnv.2.1 _ (List.Mem.head _)).2 rfl
    cases hTermCs with
    | tail _ hNil => nomatch hNil
  · refine ⟨?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · exact fun h => nomatch (congrArg String.utf8ByteSize h)
    · intro idx _ hAt
      cases idx with
      | zero => rfl
      | succ _ => nomatch hAt
    · intro hPart; nomatch hPart
    · exact ⟨rfl, List.Mem.head _⟩
    · intro cs hMem
      cases hMem with
      | head => exact ⟨rfl, fun _ hG => nomatch hG⟩
      | tail _ hTail =>
        cases hTail with
        | head =>
          refine ⟨rfl, ?_⟩
          intro g hG
          cases hG with
          | head =>
            exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          | tail _ hG2 =>
            cases hG2 with
            | head =>
              exact List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
            | tail _ hNil => nomatch hNil
        | tail _ hNil => nomatch hNil
    · intro g hMem
      cases hMem with
      | head => exact List.Mem.head _
      | tail _ hTail =>
        cases hTail with
        | head => exact List.Mem.tail _ (List.Mem.head _)
        | tail _ hNil => nomatch hNil
  · intro gaps hVal
    have hCsSub :=
      (hVal.2.2.2.2.2.2.1 .termination (List.Mem.tail _ (List.Mem.head _))).2
    have hNeGuest : "trap_opt" ≠ "demo_guest" :=
      fun h => nomatch (congrArg String.utf8ByteSize h)
    have hNeOid : "trap_opt" ≠ "fwd_oracle" :=
      fun h => nomatch (congrArg String.utf8ByteSize h)
    have hDisj : BoundaryIdDisjoint (trapToOptionPolicy Nat "trap_opt")
        forwardSimGuestModel := by
      refine ⟨hNeGuest, ?_, ?_⟩
      · intro _ hUnb; nomatch hUnb
      · intro oid hFwd
        injection hFwd with hEq
        rw [← hEq]
        exact hNeOid
    have hReq :=
      withOutcomeBoundary_forwardSim_termination_requires_guest_disclosures
        (trapToOptionPolicy Nat "trap_opt") forwardSimGuestModel "fwd_oracle"
        gaps rfl hCsSub
    exact ⟨hReq.1, hReq.2.1, hReq.2.2.2 hDisj⟩

theorem canary_liftEffects_sound_and_exact_for_produces :
    let mayAbortEff : EffectMask :=
      { terminates := true, noUnwind := true, noAbort := false }
    let totalEff : EffectMask :=
      { terminates := true, noUnwind := true, noAbort := true }
    let pol := trapToOptionPolicy Nat "trap_opt"
    (pol.liftEffects mayAbortEff).terminates = false ∧
    (pol.liftEffects mayAbortEff).noUnwind = true ∧
    (pol.liftEffects mayAbortEff).noAbort = true ∧
    (pol.liftEffects totalEff).terminates = true ∧
    ¬ (∀ M : ExecutionModel Unit Unit Unit Unit Nat Unit,
        GuestExecSatisfiesMask M () () mayAbortEff →
        ¬ (withOutcomeBoundary pol M).diverges () ()) ∧
    (∀ M : ExecutionModel Unit Unit Unit Unit Nat Unit,
      GuestExecSatisfiesMask M () () totalEff →
      ¬ (withOutcomeBoundary pol M).diverges () ()) ∧
    ¬ (withTrapToOption "trap_opt" demoGuestModel).diverges () 0 ∧
    (∀ m, ¬ (withTrapToOption "trap_opt" demoGuestModel).produces () 0
      (.unwound m)) ∧
    (∀ m, ¬ (withTrapToOption "trap_opt" demoGuestModel).produces () 0
      (.aborted m)) ∧
    (∀ m, ¬ (withTrapToOption "trap_opt" demoGuestModel).produces () 2
      (.unwound m)) ∧
    (∀ m, ¬ (withTrapToOption "trap_opt" demoGuestModel).produces () 2
      (.aborted m)) := by
  have hIffMay := liftEffects_iff_withOutcomeBoundary
    (trapToOptionPolicy Nat "trap_opt")
    { terminates := true, noUnwind := true, noAbort := false }
  have hIffTot := liftEffects_iff_withOutcomeBoundary
    (trapToOptionPolicy Nat "trap_opt")
    { terminates := true, noUnwind := true, noAbort := true }
  have hS0 := liftEffects_sound_for_produces (trapToOptionPolicy Nat "trap_opt")
    demoGuestModel { terminates := true, noUnwind := true, noAbort := true }
    () 0 (fun _ h => h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hS2 := liftEffects_sound_for_produces (trapToOptionPolicy Nat "trap_opt")
    demoGuestModel { terminates := true, noUnwind := true, noAbort := false }
    () 2 (fun _ h => h) (fun _ _ h => by cases h) (fun h => by cases h)
  exact ⟨rfl, rfl, rfl, rfl,
    fun hUniv => Bool.noConfusion (hIffMay.1.mpr hUniv),
    hIffTot.1.mp rfl,
    hS0.1 rfl, hS0.2.1 rfl, hS0.2.2 rfl, hS2.2.1 rfl, hS2.2.2 rfl⟩

/-! ## 2. `zerocopy::SplitByteSlice::split_at` Survival & Pin-Lock Canaries -/

/-- Standalone offset-slice model of `zerocopy::SplitByteSlice::split_at`
(`zerocopy/src/byte_slice.rs`), exercising prefix/suffix bounds preservation. -/
@[expose] def zerocopySplitOffsetSlice (sl : GuestOffsetSlice) (mid : Nat) :
    Option (GuestOffsetSlice × GuestOffsetSlice) :=
  match Nat.ble mid sl.len with
  | false => none
  | true  =>
    some ({ off := sl.off, len := mid },
          { off := sl.off + mid, len := sl.len - mid })

/-- Both `zerocopy::SplitByteSlice::split_at` sub-slices (`hdr`, `payload`)
preserve total length, remain in-bounds across `growRegion`, and retain
identical bytes while an unpinned `EpochBoundView` is invalidated. -/
theorem canary_zerocopy_split_at_survives_grow
    {s s' : EpochRegionStore} {delta mid : Nat}
    {pkt hdr payload : GuestOffsetSlice} {vw : EpochBoundView}
    (hPkt : pkt.inBounds s = true)
    (hSplit : zerocopySplitOffsetSlice pkt mid = some (hdr, payload))
    (hVw : vw.liveIn s = true) (hGrow : growRegion s delta = some s') :
    hdr.len + payload.len = pkt.len ∧
    hdr.inBounds s' = true ∧ payload.inBounds s' = true ∧
    (∀ k, k < hdr.len →
      readRegionByte s' (hdr.off + k) = readRegionByte s (hdr.off + k)) ∧
    (∀ k, k < payload.len →
      readRegionByte s' (payload.off + k) =
        readRegionByte s (payload.off + k)) ∧
    vw.liveIn s' = false := by
  unfold zerocopySplitOffsetSlice at hSplit
  cases hMid : Nat.ble mid pkt.len with
  | false => rw [hMid] at hSplit; nomatch hSplit
  | true =>
    rw [hMid] at hSplit
    injection hSplit with hPair; injection hPair with hHdr hPay
    have hMidLe : mid ≤ pkt.len := (nat_ble_iff _ _).mp hMid
    have hPktLe : pkt.off + pkt.len ≤ s.byteLen := (nat_ble_iff _ _).mp hPkt
    have hLenSum : mid + (pkt.len - mid) = pkt.len := Nat.add_sub_of_le hMidLe
    have hHdrIn : hdr.inBounds s = true := by
      rw [← hHdr]
      exact (nat_ble_iff _ _).mpr
        (Nat.le_trans (Nat.add_le_add_left hMidLe pkt.off) hPktLe)
    have hPayIn : payload.inBounds s = true := by
      rw [← hPay]; unfold GuestOffsetSlice.inBounds; dsimp only
      rw [Nat.add_assoc pkt.off mid (pkt.len - mid), hLenSum]; exact hPkt
    have hSurvHdr := copyInSlice_survives_grow_while_unpinnedView_invalidates
      hdr vw hHdrIn hVw hGrow
    have hSurvPay := copyInSlice_survives_grow_while_unpinnedView_invalidates
      payload vw hPayIn hVw hGrow
    have hSumEq : hdr.len + payload.len = pkt.len := by
      rw [← hHdr, ← hPay]; exact hLenSum
    exact ⟨hSumEq, hSurvHdr.1, hSurvPay.1, hSurvHdr.2.1, hSurvPay.2.1,
      hSurvHdr.2.2⟩

theorem canary_concrete_packet_and_pin_guards :
    let s0 := EpochRegionStore.empty 16
    zerocopySplitOffsetSlice { off := 4, len := 8 } 9 = none ∧
    readRegionByte s0 16 = none ∧
    writeRegionByte s0 16 (UInt8.ofNat 1) = none ∧
    bindEpochView s0 12 8 = none ∧
    unpinRegion s0 = none ∧ growRegion (pinRegion s0) 64 = none ∧
    (match unpinRegion (pinRegion s0) with
     | none => false
     | some sUnp =>
       match writeRegionByte sUnp 4 (UInt8.ofNat 0xAB) with
       | none => false
       | some sW =>
         match bindEpochView sUnp 4 8 with
         | none => false
         | some vw =>
           match growRegion sW 64 with
           | none => false
           | some sG =>
             (match readRegionByte sG 4 with
              | some b => Nat.beq b.toNat 0xAB | none => false) &&
             !vw.liveIn sG) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. `HandleBorrowLedger` Positive and Negative Canaries -/

theorem canary_handle_borrow_ledger :
    let l0 : HandleBorrowLedger := PTree.empty
    tryAcquireExclusiveAndShared l0 5 5 = none ∧
    releaseShared l0 2 = none ∧ releaseExclusive l0 5 = none ∧
    (match tryAcquireShared l0 2 with
     | none => false
     | some l1 =>
       match tryAcquireShared l1 2 with
       | none => false
       | some l2 =>
         (releaseExclusive l2 2).isNone &&
         (tryAcquireExclusive l2 2).isNone &&
         (tryAcquireExclusiveAndShared l2 2 5).isNone &&
         (tryAcquireExclusiveAndShared l2 5 2).isSome &&
         match tryAcquireExclusive l2 5 with
         | none => false
         | some l3 =>
           (releaseShared l3 5).isNone &&
           (tryAcquireShared l3 5).isNone &&
           (tryAcquireExclusive l3 5).isNone &&
           match releaseShared l3 2 with
           | none => false
           | some l4 =>
             match releaseShared l4 2 with
             | none => false
             | some l5 =>
               match releaseExclusive l5 5 with
               | none => false
               | some lClean => lClean.raw.isLeaf) = true :=
  ⟨sameHandle_exclusiveAndShared_rejected PTree.empty 5, rfl, rfl, rfl⟩

end Anneal.Framework.BoundaryKit.Canaries

end
