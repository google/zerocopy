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
public import Anneal.WeakMem.MutexSpec

public section

/-!
# Concrete Canaries for `Anneal.WeakMem.MutexSpec`
(`Anneal.WeakMem.MutexSpec.Canaries`)

Positive witnesses and negative (Pole-B) regressions exercising
`Anneal.WeakMem.MutexSpec` with zero TCB imports and constructive axioms
(`⊆ [propext]`):

1. **Positive 2-lock ranked canary (`canary_two_lock_ranked_positive`):**
   acquires `lockA` (rank 1) then `lockB` (rank 2), proves `RankOrdered`,
   restores the empty `GuardState` via nested `scopedGuard` (`MustRelease`
   discipline), proves `MutexInv` preservation across unlock-to-lock handover,
   discharges a `TsaHintContract` obligation, and invokes a
   `LocksExcluded [lockA]` callback after releasing `lockA`.
2. **Negative callback-exclusion canary
   (`canary_callback_while_holding_lockA_refuted`):** proves calling a
   `LocksExcluded [lockA]` callback while still holding `lockA` refutes the
   precondition.
3. **Negative inverted-rank wait-cycle canary
   (`canary_inverted_rank_cycle_violates_rankOrdered`):** constructs a 2-thread
   AB-BA deadlock wait state (`T1` holds `lockA` waits `lockB`, `T2` holds
   `lockB` waits `lockA`), proves `WaitPath ws 1 1`, and refutes
   `WaitStateRankOrdered rank ws` for *every* rank assignment `rank` (as well
   as `demoRank` specifically).
4. **Negative linear-token & contradictory-hint canary
   (`canary_double_release_leak_and_bad_hint_refuted`):** witnesses
   `no_double_release`, `no_leaked_lock`, `¬ GuardedAccess` after unlock, and
   `tsa_contradictory_hint_unprovable`.
-/

namespace Anneal.WeakMem.MutexSpec.Canaries

open Anneal.InitLemmas
open Anneal.Concurrency.AtomicFsmProtocol
open Anneal.WeakMem.MutexSpec

/-! ## 1. Shared 2-Lock Fixture (`lockA` rank 1, `lockB` rank 2) -/

@[expose] def lockA : LockId := 1
@[expose] def lockB : LockId := 2

/-- Rank function assigning `lockA ↦ 1`, `lockB ↦ 2`, and other IDs `↦ 0`. -/
@[expose] def demoRank (lid : LockId) : LockRank :=
  match Nat.beq lid lockA with
  | true => 1
  | false =>
    match Nat.beq lid lockB with
    | true => 2
    | false => 0

/-- Natural-number timestamp preorder (`t1 ≤ t2`) for concrete release-acquire
handover canaries. -/
@[expose] def natClockPreorder : ViewPreorder Nat where
  hb t1 t2 := t1 ≤ t2
  hb_refl t := Nat.le_refl t
  hb_trans h12 h23 := Nat.le_trans h12 h23

/-- Concrete guarded pair preserving the conservation invariant `x + y = 100`.
-/
structure AccountPair where
  x : Nat
  y : Nat

@[expose] def accountInv : MutexInv lockA AccountPair :=
  fun s => s.x + s.y = 100

@[expose] def accountMutexSpec :
    AcquireReleaseSpec lockA AccountPair Nat where
  vp := natClockPreorder
  inv := accountInv
  handover pub acqView acqOrd :=
    pub.order.isRelease = true ∧
    acqOrd.isAcquire = true ∧
    pub.releaseView ≤ acqView
  handover_hb h _ _ := h.2.2

/-- Nested 2-lock critical section acquiring `lockA` then `lockB` and releasing
both in LIFO order. -/
@[expose] def nestedTwoLockSection (gs : GuardState) : Option GuardState :=
  scopedGuard demoRank lockA
    (fun gsA _ =>
      scopedGuard demoRank lockB (fun gsB _ => some gsB) gsA)
    gs

/-- Example untrusted thread-safety hint requiring `lockA` exclusively while
excluding `lockB`. -/
@[expose] def sampleTsaHint : TsaHintContract where
  guardedBy := [lockA]
  exclusiveLocksRequired := [lockA]
  sharedLocksRequired := []
  locksExcluded := [lockB]

/-! ## 2. Positive Canary: 2-Lock Ranked Acquisition, Handover & Callback -/

theorem canary_two_lock_ranked_positive :
    RankOrdered demoRank [lockB, lockA] ∧
    nestedTwoLockSection ⟨[]⟩ = some ⟨[]⟩ ∧
    AllLocksReleased ⟨[]⟩ ∧
    (accountInv ⟨60, 40⟩ ∧
      natClockPreorder.hb 10 20 ∧
      accountInv ⟨35, 65⟩ ∧
      natClockPreorder.hb 30 40 ∧
      natClockPreorder.hb 10 40) ∧
    TsaHintObligations sampleTsaHint [lockA] [] ∧
    (LocksExcluded [lockA] (releaseAll [lockA] [lockA]) ∧
      acquireToken demoRank lockA ⟨releaseAll [lockA] [lockA]⟩ =
        some (⟨[lockA]⟩, ⟨1⟩)) := by
  have hRankA : RankOrdered demoRank [lockA] := by
    refine rankOrdered_acquire RankOrdered.nil ?_
    intro h hIn
    cases hIn
  have hRankBA : RankOrdered demoRank [lockB, lockA] := by
    refine rankOrdered_acquire hRankA ?_
    exact (canAcquireRankedB_iff demoRank [lockA] lockB).mp rfl
  have hNested : nestedTwoLockSection ⟨[]⟩ = some ⟨[]⟩ := rfl
  have hHandover :=
    mutex_handover_preserves_inv accountMutexSpec
      (pub0 := ⟨⟨60, 40⟩, 10, .release⟩)
      (v1Acq := 20) (v1Rel := 30) (v2Acq := 40)
      (acqOrd1 := .acquire) (relOrd1 := .release) (acqOrd2 := .acquire)
      (s1 := ⟨35, 65⟩)
      rfl rfl rfl
      ⟨rfl, rfl, (nat_ble_iff 10 20).mp rfl⟩
      ((nat_ble_iff 20 30).mp rfl)
      rfl rfl rfl
      ⟨rfl, rfl, (nat_ble_iff 30 40).mp rfl⟩
  have hTsa : TsaHintObligations sampleTsaHint [lockA] [] :=
    (checkTsaHintB_iff_obligations sampleTsaHint [lockA] []).mp rfl
  have hDrop := callback_safe_after_drop [lockA] [lockA] hRankA
  have hCb :=
    callback_safe_of_locks_excluded (rank := demoRank) hDrop.1 (Holds.head [])
  exact ⟨hRankBA, hNested, rfl, hHandover, hTsa, ⟨hDrop.1, hCb.2.1⟩⟩

/-- Demonstrates `scoped_preserves_held` directly on the outer `lockA` guard
wrapping an inner `lockB` `scopedGuard`. -/
theorem canary_scoped_guard_restores_held :
    ∀ {gsOut : GuardState},
      nestedTwoLockSection ⟨[]⟩ = some gsOut → gsOut.held = [] := by
  intro gsOut hRun
  refine scoped_preserves_held (rank := demoRank) (lid := lockA)
    (gs := ⟨[]⟩) ?_ hRun
  intro gs1 _ gs2 hEq1 hInner
  have hInnerOut := scoped_preserves_held (rank := demoRank) (lid := lockB)
    (gs := gs1) (fun _ _ _ hEq hSome => by
      injection hSome with hGs
      rw [← hGs, hEq]) hInner
  rw [hInnerOut, hEq1]

/-! ## 3. Negative Canaries (Pole-B Counterexamples) -/

/-- **Negative Pole-B canary 1:** calling a `LocksExcluded [lockA]` callback
while holding `lockA` refutes the `LocksExcluded` precondition. -/
theorem canary_callback_while_holding_lockA_refuted :
    ¬ LocksExcluded [lockA] [lockA] := by
  intro hExcl
  exact hExcl lockA (Holds.head []) (Holds.head [])

/-- Concrete 2-thread AB-BA deadlock wait state:
- Thread 1 holds `[lockA]` and waits on `lockB`.
- Thread 2 holds `[lockB]` and waits on `lockA`. -/
@[expose] def invertedWaitState : WaitState where
  heldBy t :=
    match Nat.beq t 1 with
    | true => [lockA]
    | false =>
      match Nat.beq t 2 with
      | true => [lockB]
      | false => []
  waitingOn t :=
    match Nat.beq t 1 with
    | true => some lockB
    | false =>
      match Nat.beq t 2 with
      | true => some lockA
      | false => none

/-- Witness of the 2-thread wait cycle `1 -> 2 -> 1` in `invertedWaitState`.
-/
theorem invertedWaitState_has_cycle :
    WaitPath invertedWaitState 1 1 := by
  have hE12 : WaitEdge invertedWaitState 1 2 :=
    ⟨lockB, rfl, Holds.head []⟩
  have hE21 : WaitEdge invertedWaitState 2 1 :=
    ⟨lockA, rfl, Holds.head []⟩
  exact WaitPath.step hE12 (WaitPath.single hE21)

/-- **Negative Pole-B canary 2:** the 2-thread inverted-rank wait cycle
violates `WaitStateRankOrdered` for *every* lock-rank assignment `rank` (and in
particular for `demoRank`). -/
theorem canary_inverted_rank_cycle_violates_rankOrdered :
    (∀ rank : LockId → LockRank,
      ¬ WaitStateRankOrdered rank invertedWaitState) ∧
    ¬ WaitStateRankOrdered demoRank invertedWaitState := by
  have hAll : ∀ rank : LockId → LockRank,
      ¬ WaitStateRankOrdered rank invertedWaitState := by
    intro rank hOrd
    exact no_wait_cycle_of_rank_order hOrd 1 invertedWaitState_has_cycle
  exact ⟨hAll, hAll demoRank⟩

/-- **Negative Pole-B canary 3:** witnesses linear-token safety (no double-
release, no leaked lock, no guarded access after unlock) and refutes a
contradictory untrusted `TsaHintContract`. -/
theorem canary_double_release_leak_and_bad_hint_refuted :
    let tokA : LockToken lockA := ⟨1⟩
    (¬ AllLocksReleased ⟨[lockA]⟩) ∧
    (releaseToken tokA ⟨[lockA]⟩ = some ⟨[]⟩ ∧
      releaseToken tokA ⟨[]⟩ = none) ∧
    (GuardedAccess lockA ⟨[lockA]⟩ ∧ ¬ GuardedAccess lockA ⟨[]⟩) ∧
    (∀ excl shared : HeldSet,
      ¬ TsaHintObligations ⟨[lockA], [lockA], [], [lockA]⟩ excl shared) := by
  have hAcq : acquireToken demoRank lockA ⟨[]⟩ = some (⟨[lockA]⟩, ⟨1⟩) := rfl
  have hRel : releaseToken (⟨1⟩ : LockToken lockA) ⟨[lockA]⟩ = some ⟨[]⟩ := rfl
  have hLeak := no_leaked_lock hAcq
  have hGuard := guarded_access_requires_token NoDupHeld.nil hAcq hRel
  have hNoDouble :=
    no_double_release (NoDupHeld.cons (fun h => by cases h) NoDupHeld.nil) hRel
  refine ⟨hLeak.2.1, ⟨hRel, hNoDouble.2⟩, hGuard, ?_⟩
  intro excl shared
  exact tsa_contradictory_hint_unprovable (Holds.head []) (Holds.head [])
    excl shared

end Anneal.WeakMem.MutexSpec.Canaries
