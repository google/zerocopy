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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Anneal.InitLemmas
public import Anneal.Concurrency.AtomicFsmProtocol

public section

/-!
# Concrete Canaries for `Anneal.Concurrency.AtomicFsmProtocol`
(`Anneal.Concurrency.AtomicFsmProtocol.Canaries`)

Positive witnesses and negative (counterexample) regressions exercising
`Anneal.Concurrency.AtomicFsmProtocol` with zero TCB imports and constructive
axioms (`⊆ [propext]`):

1. **Positive 3-state `ChannelWaitFsm` canary:** models a lock-free channel
   waiter lifecycle (`idle -> queued | finalized`, `queued -> finalized` via
   `acqRel`/`acquire` CAS), proving trace monotonicity, terminal absorption,
   unique `finalized` winner (single-cleanup), release-acquire payload
   publication transfer, and relaxed fast-path flag safety.
2. **Negative cyclic-FSM counterexample (`canary_cyclic_fsm_double_winner`):**
   exhibits a non-monotone 2-state toggle FSM where two distinct threads both
   win an `active -> inactive` transition, proving double-cleanup hazard when
   monotonicity/terminal absorption is absent.
3. **Negative relaxed-load counterexample
   (`canary_relaxed_load_violates_publication`):** exhibits a weak-memory view
   model where a `.relaxed` read observes a `.release`-published state without
   establishing happens-before, refuting `ReleaseAcquireEdge`,
   `NonAtomicVisible`, and `SafePayloadAccess ... true`.
-/

namespace Anneal.Concurrency.AtomicFsmProtocol.Canaries

open Anneal.Concurrency.AtomicFsmProtocol

/-! ## 1. Positive Canary: 3-State `ChannelWaitFsm` -/

/-- Three-state wait/finalization FSM for lock-free channel teardown. -/
inductive ChannelWaitState : Type where
  | idle      : ChannelWaitState
  | queued    : ChannelWaitState
  | finalized : ChannelWaitState

/-- Exhaustive boolean equality on `ChannelWaitState` (`0` `_sparseCasesOn`).
-/
@[expose] def channelWaitBeq (a b : ChannelWaitState) : Bool :=
  match a, b with
  | .idle, .idle           => true
  | .idle, .queued         => false
  | .idle, .finalized      => false
  | .queued, .idle         => false
  | .queued, .queued       => true
  | .queued, .finalized    => false
  | .finalized, .idle      => false
  | .finalized, .queued    => false
  | .finalized, .finalized => true

/-- Exhaustive terminal classifier on `ChannelWaitState`. -/
@[expose] def channelWaitIsTerminal : ChannelWaitState → Bool
  | .idle      => false
  | .queued    => false
  | .finalized => true

/-- Ordinal rank embedding for `ChannelWaitState` (`idle=0`, `queued=1`,
`finalized=2`). -/
@[expose] def channelWaitRank : ChannelWaitState → Nat
  | .idle      => 0
  | .queued    => 1
  | .finalized => 2

/-- Allowed transitions of `ChannelWaitFsm`: `idle -> queued`,
`idle -> finalized`, and `queued -> finalized`. -/
inductive ChannelWaitStep : ChannelWaitState → ChannelWaitState → Prop where
  | enqueue          : ChannelWaitStep .idle .queued
  | finalizeFromIdle : ChannelWaitStep .idle .finalized
  | finalizeQueued   : ChannelWaitStep .queued .finalized

/-- Partial order on `ChannelWaitState` (`idle ≤ queued ≤ finalized`). -/
@[expose] def channelWaitLeB (a b : ChannelWaitState) : Bool :=
  match a, b with
  | .idle, .idle           => true
  | .idle, .queued         => true
  | .idle, .finalized      => true
  | .queued, .idle         => false
  | .queued, .queued       => true
  | .queued, .finalized    => true
  | .finalized, .idle      => false
  | .finalized, .queued    => false
  | .finalized, .finalized => true

@[expose] def ChannelWaitLe (a b : ChannelWaitState) : Prop :=
  channelWaitLeB a b = true

/-- Concrete `AtomicFsm` instance for `ChannelWaitState`. -/
@[expose] def channelWaitFsm : AtomicFsm ChannelWaitState where
  beq := channelWaitBeq
  beq_refl s := by cases s <;> rfl
  eq_of_beq {s1 s2} h := by
    cases s1 <;> cases s2 <;> first | rfl | exact Bool.noConfusion h
  isTerminal := channelWaitIsTerminal
  step := ChannelWaitStep
  le := ChannelWaitLe
  le_refl s := by cases s <;> rfl
  le_trans {s1 s2 s3} h12 h23 := by
    cases s1 <;> cases s2 <;> cases s3 <;>
      first | rfl | exact Bool.noConfusion h12 | exact Bool.noConfusion h23
  le_antisymm {s1 s2} h12 h21 := by
    cases s1 <;> cases s2 <;>
      first | rfl | exact Bool.noConfusion h12 | exact Bool.noConfusion h21
  step_mono {s1 s2} h := by
    cases h <;> rfl
  terminal_no_change {s1 s2} hTerm hStep := by
    cases hStep with
    | enqueue => exact Bool.noConfusion hTerm
    | finalizeFromIdle => exact Bool.noConfusion hTerm
    | finalizeQueued => exact Bool.noConfusion hTerm

/-- `channelWaitIsTerminal` is a `MonotoneFlag` over `channelWaitFsm`. -/
@[expose] def channelFinalizedFlag : MonotoneFlag channelWaitFsm where
  flag := channelWaitIsTerminal
  mono {s1 s2} hLe hTrue := by
    cases s1 <;> cases s2 <;>
      first | rfl | exact Bool.noConfusion hLe | exact Bool.noConfusion hTrue

/-- Concrete payload snapshot published before `finalized`. -/
structure ChannelPayload where
  msgCount : Nat
  checksum : Nat

/-- Payload invariant required when publishing `finalized`. -/
@[expose] def channelPayloadInv (s : ChannelWaitState) (p : ChannelPayload) :
    Prop :=
  match s with
  | .idle      => True
  | .queued    => p.msgCount = 1
  | .finalized => p.msgCount = 1 ∧ p.checksum = 42

/-- Four-point weak-memory view lattice modeling writer, stale relaxed reader,
and acquire-synchronized reader views. -/
inductive WeakView : Type where
  | initV   : WeakView
  | writerV : WeakView
  | staleV  : WeakView
  | syncedV : WeakView

@[expose] def weakViewHbB (v1 v2 : WeakView) : Bool :=
  match v1, v2 with
  | .initV, .initV     => true
  | .initV, .writerV   => true
  | .initV, .staleV    => true
  | .initV, .syncedV   => true
  | .writerV, .initV   => false
  | .writerV, .writerV => true
  | .writerV, .staleV  => false
  | .writerV, .syncedV => true
  | .staleV, .initV    => false
  | .staleV, .writerV  => false
  | .staleV, .staleV   => true
  | .staleV, .syncedV  => true
  | .syncedV, .initV   => false
  | .syncedV, .writerV => false
  | .syncedV, .staleV  => false
  | .syncedV, .syncedV => true

@[expose] def weakViewPreorder : ViewPreorder WeakView where
  hb v1 v2 := weakViewHbB v1 v2 = true
  hb_refl v := by cases v <;> rfl
  hb_trans {v1 v2 v3} h12 h23 := by
    cases v1 <;> cases v2 <;> cases v3 <;>
      first | rfl | exact Bool.noConfusion h12 | exact Bool.noConfusion h23

/-- Concrete weak-memory `PublicationSpec` where only `.release`+`.acquire`
edges advance the reader view to `.syncedV` (matching weak-memory semantics).
-/
@[expose] def channelPubSpec :
    PublicationSpec ChannelWaitState ChannelPayload WeakView where
  vp := weakViewPreorder
  pubInv := channelPayloadInv
  readsFrom w r :=
    r.observed = w.state ∧
    (w.order.isRelease = true → r.order.isAcquire = true →
      weakViewHbB w.writerView r.readerView = true)
  readsFrom_state h := h.1
  sync_hb h hRel hAcq := h.2 hRel hAcq

/-- Concrete 4-event concurrent trace on `ChannelWaitFsm`:
- Event 0 (tid 1): `idle -> queued` (`acqRel`, succeeds)
- Event 1 (tid 2): `idle -> finalized` (`acqRel`, fails in `queued`)
- Event 2 (tid 3): `queued -> finalized` (`acqRel`, succeeds: unique winner!)
- Event 3 (tid 4): `queued -> finalized` (`acquire`, fails because `finalized`)
-/
@[expose] def ev0Enqueue : CasEvent ChannelWaitState :=
  ⟨⟨1, .idle, .queued, .acqRel⟩, .idle, .queued, true⟩

@[expose] def ev1LostRace : CasEvent ChannelWaitState :=
  ⟨⟨2, .idle, .finalized, .acqRel⟩, .queued, .queued, false⟩

@[expose] def ev2WinFinalize : CasEvent ChannelWaitState :=
  ⟨⟨3, .queued, .finalized, .acqRel⟩, .queued, .finalized, true⟩

@[expose] def ev3PostFinalizeLost : CasEvent ChannelWaitState :=
  ⟨⟨4, .queued, .finalized, .acquire⟩, .finalized, .finalized, false⟩

@[expose] def channelTraceEvents : List (CasEvent ChannelWaitState) :=
  [ev0Enqueue, ev1LostRace, ev2WinFinalize, ev3PostFinalizeLost]

theorem channelTrace_valid :
    CasTrace channelWaitFsm .idle .finalized channelTraceEvents := by
  refine CasTrace.cons ⟨rfl, rfl, ChannelWaitStep.enqueue⟩ rfl ?_
  refine CasTrace.cons rfl rfl ?_
  refine CasTrace.cons ⟨rfl, rfl, ChannelWaitStep.finalizeQueued⟩ rfl ?_
  refine CasTrace.cons rfl rfl ?_
  exact CasTrace.nil ChannelWaitState.finalized

/-- Thread 3 holds a valid `OneShotClaim` at event index 2. -/
@[expose] def thread3Claim :
    OneShotClaim channelWaitFsm channelTraceEvents 3 where
  idx := 2
  ev := ev2WinFinalize
  atIdx := rfl
  owner := rfl
  won := ⟨rfl, rfl, rfl⟩

/-- Positive end-to-end canary on `ChannelWaitFsm`:
1. Monotonicity from `.idle` to `.finalized`.
2. Terminal absorption for any post-finalization suffix trace.
3. Thread 3 is the unique terminal winner (`tid' = 3`).
4. Release-acquire publication transfers `NonAtomicVisible` and
   `channelPayloadInv .finalized ⟨1, 42⟩`.
5. Relaxed fast-path check of `channelFinalizedFlag` avoids stale payload
   dereference and preserves terminal truth across all future traces. -/
theorem canary_channelWaitFsm_positive :
    channelWaitFsm.le .idle .finalized ∧
    (∀ {sn : ChannelWaitState} {suffix : List (CasEvent ChannelWaitState)},
      CasTrace channelWaitFsm .finalized sn suffix →
      sn = .finalized ∧ channelWaitFsm.isTerminal sn = true) ∧
    (∀ {tid' : Nat}, OneShotClaim channelWaitFsm channelTraceEvents tid' →
      tid' = 3) ∧
    NonAtomicVisible channelPubSpec.vp .writerV .syncedV ∧
    channelPayloadInv .finalized ⟨1, 42⟩ ∧
    SafePayloadAccess channelPubSpec
      ⟨.finalized, ⟨1, 42⟩, .release, .writerV⟩
      ⟨.finalized, .relaxed, .staleV⟩ false := by
  let hWrite : WriteOp ChannelWaitState ChannelPayload WeakView :=
    ⟨.finalized, ⟨1, 42⟩, .release, .writerV⟩
  let hReadAcq : ReadOp ChannelWaitState WeakView :=
    ⟨.finalized, .acquire, .syncedV⟩
  have hEdge : ReleaseAcquireEdge channelPubSpec hWrite hReadAcq :=
    ⟨⟨rfl, fun _ _ => rfl⟩, rfl, rfl⟩
  have hCleanup :=
    atomic_fsm_release_acquire_cleanup
      channelTrace_valid thread3Claim hEdge ⟨rfl, rfl⟩
  have hRelaxed :=
    relaxed_load_safe_of_monotonic_flag
      channelPubSpec channelFinalizedFlag
      hWrite ⟨.finalized, .relaxed, .staleV⟩ rfl
  refine ⟨trace_monotone channelTrace_valid, ?_, hCleanup.1, hCleanup.2.1,
    hCleanup.2.2, hRelaxed.1⟩
  intro sn suffix hSuffix
  exact terminal_absorbing hSuffix rfl

/-! ## 2. Negative Canaries (Pole-B Counterexamples) -/

/-- Non-monotone 2-state toggle FSM (`active <-> inactive`) used to show that
dropping monotonicity/terminal absorption breaks single-cleanup uniqueness. -/
inductive ToggleState : Type where
  | active   : ToggleState
  | inactive : ToggleState

/-- Unrestricted toggle step allowing `active -> inactive` and
`inactive -> active`. -/
inductive ToggleStep : ToggleState → ToggleState → Prop where
  | deactivate : ToggleStep .active .inactive
  | reactivate : ToggleStep .inactive .active

/-- Concrete event in a cyclic toggle trace. -/
structure ToggleEvent where
  tid : Nat
  before : ToggleState
  after : ToggleState
  valid : ToggleStep before after

/-- Witness that thread `tid` won an `active -> inactive` transition at index
`idx` of a cyclic trace. -/
@[expose] def IsDeactivateWin (evs : List ToggleEvent) (idx tid : Nat) :
    Prop :=
  ∃ ev : ToggleEvent,
    listGet? evs idx = some ev ∧
    ev.tid = tid ∧
    ev.before = .active ∧
    ev.after = .inactive

@[expose] def cyclicTrace : List ToggleEvent :=
  [ ⟨1, .active, .inactive, ToggleStep.deactivate⟩,
    ⟨9, .inactive, .active, ToggleStep.reactivate⟩,
    ⟨2, .active, .inactive, ToggleStep.deactivate⟩ ]

/-- **Negative Pole-B canary 1 (cyclic FSM violates unique winner):** without
terminal absorption, two distinct threads (`tid = 1` and `tid = 2`) both win an
`active -> inactive` cleanup transition in the same trace (`1 ≠ 2`). -/
theorem canary_cyclic_fsm_double_winner :
    IsDeactivateWin cyclicTrace 0 1 ∧
    IsDeactivateWin cyclicTrace 2 2 ∧
    (1 : Nat) ≠ 2 := by
  refine ⟨⟨⟨1, .active, .inactive, ToggleStep.deactivate⟩,
      rfl, rfl, rfl, rfl⟩,
    ⟨⟨2, .active, .inactive, ToggleStep.deactivate⟩,
      rfl, rfl, rfl, rfl⟩, ?_⟩
  intro h
  nomatch h

/-- **Negative Pole-B canary 2 (`.relaxed` load without `.acquire` violates
publication):** a `.relaxed` read can observe a `.release`-published state
(`readsFrom` holds) while sitting at `.staleV`, so `ReleaseAcquireEdge`,
`NonAtomicVisible`, and `SafePayloadAccess ... true` all fail. -/
theorem canary_relaxed_load_violates_publication :
    let w : WriteOp ChannelWaitState ChannelPayload WeakView :=
      ⟨.finalized, ⟨1, 42⟩, .release, .writerV⟩
    let r : ReadOp ChannelWaitState WeakView :=
      ⟨.finalized, .relaxed, .staleV⟩
    channelPubSpec.readsFrom w r ∧
    ¬ ReleaseAcquireEdge channelPubSpec w r ∧
    ¬ NonAtomicVisible channelPubSpec.vp w.writerView r.readerView ∧
    ¬ SafePayloadAccess channelPubSpec w r true := by
  refine ⟨⟨rfl, fun _ hAcq => nomatch hAcq⟩, ?_, ?_, ?_⟩
  · intro hEdge
    have hAcq := hEdge.reader_acq
    nomatch hAcq
  · intro hVis
    nomatch hVis
  · intro hSafe
    have hVis := (hSafe rfl).1
    nomatch hVis

end Anneal.Concurrency.AtomicFsmProtocol.Canaries
