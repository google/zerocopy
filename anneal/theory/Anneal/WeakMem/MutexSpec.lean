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
# Abstract Mutex Specification, Linear Guard Discipline & Lock-Rank
Deadlock-Freedom (`Anneal.WeakMem.MutexSpec`)

Zero-TCB, Pass-1-portable (`prelude` + locked `Init.*` + `Anneal.InitLemmas`
+ `Anneal.Concurrency.AtomicFsmProtocol`, `0` `._unsafe_rec`, `0` `sorry`,
`0` `_sparseCasesOn`, constructive axioms `⊆ [propext]`) mutex specification
and deadlock-freedom library:

1. **Lock Identity, Strict Rank Partial Order, & Held-Lock Context:**
   `LockId`, `LockRank`, parametric `RankOrder` (irreflexive + transitive) with
   canonical `Nat` rank embedding `natRankOrder`, `HeldSet`, computable
   `holdsB` with reflection to `Holds`, `NoDupHeld`, and `removeFirst` /
   `removeAll`.
2. **Linear `MustRelease` Token Discipline:** Explicit `LockToken lid` and
   `GuardState` (`acquireToken`, `releaseToken`, `scopedGuard`) proving exact
   `HeldSet` restoration (`scoped_preserves_held`), double-unlock prevention
   (`no_double_release`), and lock-leak detection (`no_leaked_lock`).
3. **Lock-Rank Acyclicity & Deadlock-Freedom:** `RankOrdered`, `LocksExcluded`,
   multi-thread wait-for graph cycle impossibility
   (`no_wait_cycle_of_rank_order`), and callback re-entrancy exclusion
   (`callback_safe_of_locks_excluded`).
4. **Guarded-Field Invariant, Acquire/Release Publication Bridge, & Untrusted
   Hint Obligations:** `MutexInv`, `AcquireReleaseSpec` proving
   `mutex_handover_preserves_inv` and `guarded_access_requires_token`, plus
   `TsaHintContract` compiling untrusted thread-safety annotations strictly
   into Lean proof obligations (`tsa_obligations_sound`,
   `tsa_contradictory_hint_unprovable`).
-/

namespace Anneal.WeakMem.MutexSpec

open Anneal.InitLemmas
open Anneal.Concurrency.AtomicFsmProtocol

/-! ## 1. Lock Identity, Rank Partial Order, & Held-Lock Context -/

/-- Canonical numeric identifier for a mutex instance. -/
abbrev LockId := Nat

/-- Numeric lock-rank level used for ascending lock-acquisition order. -/
abbrev LockRank := Nat

/-- Canonical numeric identifier for an executing thread. -/
abbrev ThreadId := Nat

/-- Thread-local list of currently held locks (head = most recently acquired).
-/
abbrev HeldSet := List LockId

/-- Parametric strict partial order over `LockId` (irreflexive and transitive).
-/
structure RankOrder where
  lt : LockId → LockId → Prop
  lt_irrefl : ∀ l : LockId, ¬ lt l l
  lt_trans : ∀ {a b c : LockId}, lt a b → lt b c → lt a c

/-- Canonical `RankOrder` induced by a rank assignment `rank : LockId → Nat`.
-/
@[expose] def natRankOrder (rank : LockId → LockRank) : RankOrder where
  lt a b := rank a < rank b
  lt_irrefl l := Nat.lt_irrefl (rank l)
  lt_trans h1 h2 := Nat.lt_trans h1 h2

/-- Propositional lock membership in a `HeldSet`. -/
inductive Holds (lid : LockId) : HeldSet → Prop where
  | head (rest : HeldSet) : Holds lid (lid :: rest)
  | tail {x : LockId} {rest : HeldSet} (h : Holds lid rest) :
      Holds lid (x :: rest)

/-- Computable boolean membership test for `HeldSet` (`List.foldr`, zero
`._unsafe_rec`). -/
@[expose] def holdsB (lid : LockId) (held : HeldSet) : Bool :=
  held.foldr (fun x acc => Nat.beq lid x || acc) false

theorem holdsB_iff_holds (lid : LockId) (held : HeldSet) :
    holdsB lid held = true ↔ Holds lid held := by
  induction held with
  | nil =>
    constructor
    · intro h
      nomatch h
    · intro h
      cases h
  | cons x rest ih =>
    constructor
    · intro h
      dsimp only [holdsB, List.foldr] at h
      cases hx : Nat.beq lid x with
      | true =>
        have heq := (nat_beq_iff lid x).mp hx
        subst heq
        exact Holds.head rest
      | false =>
        rw [hx] at h
        exact Holds.tail (ih.mp h)
    · intro h
      dsimp only [holdsB, List.foldr]
      cases h with
      | head _ =>
        rw [nat_beq_refl]
        rfl
      | tail hRest =>
        have hTail : rest.foldr (fun y acc => Nat.beq lid y || acc) false = true :=
          ih.mpr hRest
        rw [hTail]
        cases Nat.beq lid x <;> rfl

theorem holdsB_false_iff_not_holds (lid : LockId) (held : HeldSet) :
    holdsB lid held = false ↔ ¬ Holds lid held := by
  constructor
  · intro hFalse hIn
    have hTrue := (holdsB_iff_holds lid held).mpr hIn
    rw [hFalse] at hTrue
    nomatch hTrue
  · intro hNot
    cases h : holdsB lid held with
    | false => rfl
    | true => exact False.elim (hNot ((holdsB_iff_holds lid held).mp h))

/-- Duplicate-free `HeldSet` invariant for non-reentrant mutexes. -/
inductive NoDupHeld : HeldSet → Prop where
  | nil : NoDupHeld []
  | cons {x : LockId} {rest : HeldSet}
      (hNotIn : ¬ Holds x rest)
      (hRest : NoDupHeld rest) :
      NoDupHeld (x :: rest)

/-- Auxiliary fold computing `(held, removeFirst lid held)` via `List.foldr`
with zero `._unsafe_rec`. -/
@[expose] def removeFirstAux (lid : LockId) (held : HeldSet) :
    HeldSet × HeldSet :=
  held.foldr
    (fun x acc =>
      (x :: acc.1,
       match Nat.beq lid x with
       | true => acc.1
       | false => x :: acc.2))
    ([], [])

theorem removeFirstAux_fst (lid : LockId) (held : HeldSet) :
    (removeFirstAux lid held).1 = held := by
  induction held with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [removeFirstAux, List.foldr]
    exact congrArg (List.cons x) ih

/-- Removes the first occurrence of `lid` from `held` (`List.foldr`, zero
`._unsafe_rec`). -/
@[expose] def removeFirst (lid : LockId) (held : HeldSet) : HeldSet :=
  (removeFirstAux lid held).2

theorem removeFirst_nil (lid : LockId) : removeFirst lid [] = [] := rfl

theorem removeFirst_cons (lid x : LockId) (rest : HeldSet) :
    removeFirst lid (x :: rest) =
      match Nat.beq lid x with
      | true => rest
      | false => x :: removeFirst lid rest := by
  dsimp only [removeFirst, removeFirstAux, List.foldr]
  cases Nat.beq lid x with
  | true => exact removeFirstAux_fst lid rest
  | false => rfl

/-- Removes every occurrence of `lid` from `held` (`List.foldr`, zero
`._unsafe_rec`). -/
@[expose] def removeAllOf (lid : LockId) (held : HeldSet) : HeldSet :=
  held.foldr (fun x acc =>
    match Nat.beq lid x with
    | true => acc
    | false => x :: acc) []

/-- Removes every lock listed in `toDrop` from `held` (`List.foldl`, zero
`._unsafe_rec`). -/
@[expose] def releaseAll (toDrop : List LockId) (held : HeldSet) : HeldSet :=
  toDrop.foldl (fun acc d => removeAllOf d acc) held

theorem holds_of_holds_removeFirst {l lid : LockId} {held : HeldSet}
    (h : Holds l (removeFirst lid held)) : Holds l held := by
  induction held with
  | nil =>
    rw [removeFirst_nil] at h
    cases h
  | cons x rest ih =>
    rw [removeFirst_cons] at h
    cases hx : Nat.beq lid x with
    | true =>
      rw [hx] at h
      exact Holds.tail h
    | false =>
      rw [hx] at h
      cases h with
      | head _ => exact Holds.head rest
      | tail hRest => exact Holds.tail (ih hRest)

theorem not_holds_removeFirst_of_noDup {lid : LockId} {held : HeldSet}
    (hNd : NoDupHeld held) : ¬ Holds lid (removeFirst lid held) := by
  induction hNd with
  | nil =>
    intro h
    rw [removeFirst_nil] at h
    cases h
  | cons hNotIn _ ih =>
    rw [removeFirst_cons]
    cases hx : Nat.beq lid _ with
    | true =>
      have heq := (nat_beq_iff lid _).mp hx
      rw [heq]
      exact hNotIn
    | false =>
      intro hIn
      cases hIn with
      | head _ =>
        rw [nat_beq_refl] at hx
        nomatch hx
      | tail hRest =>
        exact ih hRest

theorem noDup_removeFirst {lid : LockId} {held : HeldSet}
    (hNd : NoDupHeld held) : NoDupHeld (removeFirst lid held) := by
  induction hNd with
  | nil => exact NoDupHeld.nil
  | cons hNotIn hRest ih =>
    rw [removeFirst_cons]
    cases hx : Nat.beq lid _ with
    | true => exact hRest
    | false =>
      refine NoDupHeld.cons ?_ ih
      intro hIn
      exact hNotIn (holds_of_holds_removeFirst hIn)

theorem holds_of_holds_removeAllOf {l lid : LockId} {held : HeldSet}
    (h : Holds l (removeAllOf lid held)) : Holds l held := by
  induction held with
  | nil =>
    dsimp only [removeAllOf, List.foldr] at h
    cases h
  | cons x rest ih =>
    dsimp only [removeAllOf, List.foldr] at h
    cases hx : Nat.beq lid x with
    | true =>
      rw [hx] at h
      exact Holds.tail (ih h)
    | false =>
      rw [hx] at h
      cases h with
      | head _ => exact Holds.head rest
      | tail hRest => exact Holds.tail (ih hRest)

theorem not_holds_removeAllOf (lid : LockId) (held : HeldSet) :
    ¬ Holds lid (removeAllOf lid held) := by
  induction held with
  | nil =>
    intro h
    cases h
  | cons x rest ih =>
    dsimp only [removeAllOf, List.foldr]
    cases hx : Nat.beq lid x with
    | true => exact ih
    | false =>
      intro hIn
      cases hIn with
      | head _ =>
        rw [nat_beq_refl] at hx
        nomatch hx
      | tail hRest => exact ih hRest

theorem holds_of_holds_releaseAll {l : LockId} {toDrop : List LockId}
    {held : HeldSet} (h : Holds l (releaseAll toDrop held)) :
    Holds l held := by
  induction toDrop generalizing held with
  | nil => exact h
  | cons d ds ih =>
    dsimp only [releaseAll, List.foldl] at h
    exact holds_of_holds_removeAllOf (ih h)

theorem not_holds_releaseAll_of_mem {l : LockId} {toDrop : List LockId}
    {held : HeldSet} (hMem : Holds l toDrop) :
    ¬ Holds l (releaseAll toDrop held) := by
  induction hMem generalizing held with
  | head ds =>
    intro hIn
    dsimp only [releaseAll, List.foldl] at hIn
    exact not_holds_removeAllOf l held (holds_of_holds_releaseAll hIn)
  | tail _ ih =>
    dsimp only [releaseAll, List.foldl]
    exact ih

/-! ## 2. Linear `MustRelease` Token Discipline -/

/-- Linear witness token representing an active RAII guard obligation for
mutex `lid` that must be discharged by `releaseToken`. -/
structure LockToken (lid : LockId) where
  acquiredRank : LockRank

/-- Thread-local guard state tracking currently held locks. -/
structure GuardState where
  held : HeldSet

/-- Clean-exit predicate asserting no lock guard obligations remain leaked. -/
@[expose] def AllLocksReleased (gs : GuardState) : Prop :=
  gs.held = []

/-- Acquire non-reentrant mutex `lid`, producing an updated `GuardState` and a
linear `LockToken lid`. Fails (`none`) if `lid` is already held. -/
@[expose] def acquireToken (rank : LockId → LockRank) (lid : LockId)
    (gs : GuardState) : Option (GuardState × LockToken lid) :=
  match holdsB lid gs.held with
  | true => none
  | false => some (⟨lid :: gs.held⟩, ⟨rank lid⟩)

/-- Discharge a linear `LockToken lid` by releasing `lid` from `gs`. Fails
(`none`) if `lid` is not currently held (rejecting double-unlocks). -/
@[expose] def releaseToken {lid : LockId} (_tok : LockToken lid)
    (gs : GuardState) : Option GuardState :=
  match holdsB lid gs.held with
  | false => none
  | true => some ⟨removeFirst lid gs.held⟩

/-- RAII-style scoped critical section that acquires `lid`, executes `body`,
and releases `lid` before returning. -/
@[expose] def scopedGuard (rank : LockId → LockRank) (lid : LockId)
    (body : GuardState → LockToken lid → Option GuardState)
    (gs : GuardState) : Option GuardState :=
  match acquireToken rank lid gs with
  | none => none
  | some (gs1, tok) =>
    match body gs1 tok with
    | none => none
    | some gs2 => releaseToken tok gs2

/-- Releasing immediately after acquiring restores the exact `GuardState`. -/
theorem release_after_acquire_restores {rank : LockId → LockRank}
    {lid : LockId} {gs gs1 : GuardState} {tok : LockToken lid}
    (hAcq : acquireToken rank lid gs = some (gs1, tok)) :
    releaseToken tok gs1 = some gs := by
  dsimp only [acquireToken] at hAcq
  cases hHeld : holdsB lid gs.held with
  | true =>
    rw [hHeld] at hAcq
    nomatch hAcq
  | false =>
    rw [hHeld] at hAcq
    injection hAcq with hPair
    have hGs1 : gs1 = ⟨lid :: gs.held⟩ := congrArg Prod.fst hPair.symm
    subst hGs1
    dsimp only [releaseToken, holdsB, List.foldr]
    rw [nat_beq_refl, removeFirst_cons, nat_beq_refl]
    rfl

/-- **Well-formed critical sections restore the exact pre-acquisition
`HeldSet`:** if `scopedGuard` acquires `lid`, runs a balanced `body` that
returns the outer `HeldSet` (`lid :: gs.held`), and releases `lid`, then the
resulting state has `gsOut.held = gs.held`. -/
theorem scoped_preserves_held {rank : LockId → LockRank} {lid : LockId}
    {body : GuardState → LockToken lid → Option GuardState}
    {gs gsOut : GuardState}
    (hBalanced : ∀ gs1 tok gs2,
      gs1.held = lid :: gs.held →
      body gs1 tok = some gs2 →
      gs2.held = lid :: gs.held)
    (hRun : scopedGuard rank lid body gs = some gsOut) :
    gsOut.held = gs.held := by
  dsimp only [scopedGuard, acquireToken] at hRun
  cases hHeld : holdsB lid gs.held with
  | true =>
    rw [hHeld] at hRun
    nomatch hRun
  | false =>
    rw [hHeld] at hRun
    dsimp only at hRun
    cases hBody : body ⟨lid :: gs.held⟩ ⟨rank lid⟩ with
    | none =>
      rw [hBody] at hRun
      nomatch hRun
    | some gs2 =>
      rw [hBody] at hRun
      have hEq2 : gs2.held = lid :: gs.held :=
        hBalanced ⟨lid :: gs.held⟩ ⟨rank lid⟩ gs2 rfl hBody
      dsimp only [releaseToken] at hRun
      rw [hEq2] at hRun
      dsimp only [holdsB, List.foldr] at hRun
      rw [nat_beq_refl, removeFirst_cons, nat_beq_refl] at hRun
      dsimp only at hRun
      injection hRun with hOut
      rw [← hOut]

/-- **No double-release:** once a `LockToken lid` is discharged from a
duplicate-free `GuardState`, `lid` is no longer held and any second
`releaseToken` call fails (`none`). -/
theorem no_double_release {lid : LockId} {tok : LockToken lid}
    {gs gs1 : GuardState}
    (hNd : NoDupHeld gs.held)
    (hRel : releaseToken tok gs = some gs1) :
    ¬ Holds lid gs1.held ∧ releaseToken tok gs1 = none := by
  dsimp only [releaseToken] at hRel
  cases hHeld : holdsB lid gs.held with
  | false =>
    rw [hHeld] at hRel
    nomatch hRel
  | true =>
    rw [hHeld] at hRel
    injection hRel with hEq
    rw [← hEq]
    have hNot : ¬ Holds lid (removeFirst lid gs.held) :=
      not_holds_removeFirst_of_noDup hNd
    have hBFalse : holdsB lid (removeFirst lid gs.held) = false :=
      (holdsB_false_iff_not_holds lid (removeFirst lid gs.held)).mpr hNot
    refine ⟨hNot, ?_⟩
    dsimp only [releaseToken]
    rw [hBFalse]

/-- **No leaked lock:** acquiring `lid` inserts `lid` into `gs1.held`, so an
undischarged acquisition can neither satisfy `AllLocksReleased gs1` nor equal
the pre-acquisition `HeldSet`. -/
theorem no_leaked_lock {rank : LockId → LockRank} {lid : LockId}
    {gs gs1 : GuardState} {tok : LockToken lid}
    (hAcq : acquireToken rank lid gs = some (gs1, tok)) :
    Holds lid gs1.held ∧ ¬ AllLocksReleased gs1 ∧ gs1.held ≠ gs.held := by
  dsimp only [acquireToken] at hAcq
  cases hHeld : holdsB lid gs.held with
  | true =>
    rw [hHeld] at hAcq
    nomatch hAcq
  | false =>
    rw [hHeld] at hAcq
    injection hAcq with hPair
    have hGs1 : gs1 = ⟨lid :: gs.held⟩ := congrArg Prod.fst hPair.symm
    subst hGs1
    refine ⟨Holds.head gs.held, ?_, ?_⟩
    · intro hAll
      dsimp only [AllLocksReleased] at hAll
      nomatch hAll
    · intro hEq
      have hIn : Holds lid gs.held := by
        rw [← hEq]
        exact Holds.head gs.held
      exact (holdsB_false_iff_not_holds lid gs.held).mp hHeld hIn

/-! ## 3. Lock-Rank Acyclicity & Deadlock-Freedom -/

/-- Every lock currently in `held` has strictly lower rank than `l`. -/
@[expose] def CanAcquireRanked (rank : LockId → LockRank) (held : HeldSet)
    (l : LockId) : Prop :=
  ∀ h : LockId, Holds h held → rank h < rank l

/-- Computable boolean checker for `CanAcquireRanked` (`List.foldr`, zero
`._unsafe_rec`). -/
@[expose] def canAcquireRankedB (rank : LockId → LockRank)
    (held : HeldSet) (l : LockId) : Bool :=
  held.foldr (fun h acc => Nat.blt (rank h) (rank l) && acc) true

theorem canAcquireRankedB_iff (rank : LockId → LockRank)
    (held : HeldSet) (l : LockId) :
    canAcquireRankedB rank held l = true ↔ CanAcquireRanked rank held l := by
  induction held with
  | nil =>
    constructor
    · intro _ _ hIn
      cases hIn
    · intro _
      rfl
  | cons x rest ih =>
    constructor
    · intro hB h hIn
      dsimp only [canAcquireRankedB, List.foldr] at hB
      have hAnd := (bool_and_iff _ _).mp hB
      cases hIn with
      | head _ => exact (nat_blt_iff (rank x) (rank l)).mp hAnd.1
      | tail hRest => exact ih.mp hAnd.2 h hRest
    · intro hAll
      dsimp only [canAcquireRankedB, List.foldr]
      refine (bool_and_iff _ _).mpr ⟨?_, ?_⟩
      · exact (nat_blt_iff (rank x) (rank l)).mpr (hAll x (Holds.head rest))
      · exact ih.mpr (fun h hIn => hAll h (Holds.tail hIn))

/-- Descending-stack (strictly ascending acquisition) invariant: in a newest-
first `HeldSet`, every lock strictly outranks all locks acquired before it. -/
inductive RankOrdered (rank : LockId → LockRank) : HeldSet → Prop where
  | nil : RankOrdered rank []
  | cons {l : LockId} {rest : HeldSet}
      (hHigher : CanAcquireRanked rank rest l)
      (hRest : RankOrdered rank rest) :
      RankOrdered rank (l :: rest)

theorem rankOrdered_implies_noDup {rank : LockId → LockRank} {held : HeldSet}
    (hOrd : RankOrdered rank held) : NoDupHeld held := by
  induction hOrd with
  | nil => exact NoDupHeld.nil
  | cons hHigher _ ih =>
    refine NoDupHeld.cons ?_ ih
    intro hIn
    exact Nat.lt_irrefl _ (hHigher _ hIn)

theorem rankOrdered_acquire {rank : LockId → LockRank} {held : HeldSet}
    {l : LockId}
    (hOrd : RankOrdered rank held)
    (hCan : CanAcquireRanked rank held l) :
    RankOrdered rank (l :: held) :=
  RankOrdered.cons hCan hOrd

theorem rankOrdered_removeFirst {rank : LockId → LockRank} {held : HeldSet}
    {lid : LockId} (hOrd : RankOrdered rank held) :
    RankOrdered rank (removeFirst lid held) := by
  induction hOrd with
  | nil => exact RankOrdered.nil
  | cons hHigher hRest ih =>
    rw [removeFirst_cons]
    cases Nat.beq lid _ with
    | true => exact hRest
    | false =>
      refine RankOrdered.cons ?_ ih
      intro h hIn
      exact hHigher h (holds_of_holds_removeFirst hIn)

theorem rankOrdered_removeAllOf {rank : LockId → LockRank} {held : HeldSet}
    {lid : LockId} (hOrd : RankOrdered rank held) :
    RankOrdered rank (removeAllOf lid held) := by
  induction hOrd with
  | nil => exact RankOrdered.nil
  | cons hHigher _ ih =>
    dsimp only [removeAllOf, List.foldr]
    cases Nat.beq lid _ with
    | true => exact ih
    | false =>
      refine RankOrdered.cons ?_ ih
      intro h hIn
      exact hHigher h (holds_of_holds_removeAllOf hIn)

theorem rankOrdered_releaseAll {rank : LockId → LockRank}
    {toDrop : List LockId} {held : HeldSet}
    (hOrd : RankOrdered rank held) :
    RankOrdered rank (releaseAll toDrop held) := by
  induction toDrop generalizing held with
  | nil => exact hOrd
  | cons d ds ih =>
    dsimp only [releaseAll, List.foldl]
    exact ih (rankOrdered_removeAllOf hOrd)

/-- Lock-exclusion contract: no lock in `excluded` is currently in `held`. -/
@[expose] def LocksExcluded (excluded : List LockId) (held : HeldSet) : Prop :=
  ∀ l : LockId, Holds l excluded → ¬ Holds l held

/-- Computable boolean checker for `LocksExcluded` (`List.foldr`, zero
`._unsafe_rec`). -/
@[expose] def locksExcludedB (excluded : List LockId) (held : HeldSet) : Bool :=
  excluded.foldr (fun l acc => (!holdsB l held) && acc) true

theorem locksExcludedB_iff (excluded : List LockId) (held : HeldSet) :
    locksExcludedB excluded held = true ↔ LocksExcluded excluded held := by
  induction excluded with
  | nil =>
    constructor
    · intro _ _ hIn
      cases hIn
    · intro _
      rfl
  | cons x ls ih =>
    constructor
    · intro hB l hIn
      dsimp only [locksExcludedB, List.foldr] at hB
      have hAnd := (bool_and_iff _ _).mp hB
      cases hIn with
      | head _ =>
        have hFalse := bool_not_true_eq_false hAnd.1
        exact (holdsB_false_iff_not_holds x held).mp hFalse
      | tail hTail =>
        exact ih.mp hAnd.2 l hTail
    · intro hExcl
      dsimp only [locksExcludedB, List.foldr]
      refine (bool_and_iff _ _).mpr ⟨?_, ?_⟩
      · have hNot := hExcl x (Holds.head ls)
        rw [(holdsB_false_iff_not_holds x held).mpr hNot]
        rfl
      · exact ih.mpr (fun l hTail => hExcl l (Holds.tail hTail))

/-- Multi-thread snapshot of held locks and current blocking wait edges. -/
structure WaitState where
  heldBy : ThreadId → HeldSet
  waitingOn : ThreadId → Option LockId

/-- Directed wait-for edge: thread `t1` is blocked waiting on some lock `l`
that thread `t2` currently holds. -/
@[expose] def WaitEdge (ws : WaitState) (t1 t2 : ThreadId) : Prop :=
  ∃ l : LockId, ws.waitingOn t1 = some l ∧ Holds l (ws.heldBy t2)

/-- Non-empty directed path in the multi-thread wait-for graph. -/
inductive WaitPath (ws : WaitState) : ThreadId → ThreadId → Prop where
  | single {t1 t2 : ThreadId} (h : WaitEdge ws t1 t2) :
      WaitPath ws t1 t2
  | step {t1 t2 t3 : ThreadId}
      (hEdge : WaitEdge ws t1 t2)
      (hRest : WaitPath ws t2 t3) :
      WaitPath ws t1 t3

/-- Parametric strict-order discipline on a `WaitState`: whenever any thread
`t` waits on lock `w`, every lock `h` currently held by `t` strictly precedes
`w` in `ro.lt`. -/
@[expose] def WaitStateOrderSafe (ro : RankOrder) (ws : WaitState) : Prop :=
  ∀ (t : ThreadId) (w h : LockId),
    ws.waitingOn t = some w → Holds h (ws.heldBy t) → ro.lt h w

/-- Specialization of `WaitStateOrderSafe` to `Nat` ranks (`rank h < rank w`).
-/
@[expose] def WaitStateRankOrdered (rank : LockId → LockRank)
    (ws : WaitState) : Prop :=
  WaitStateOrderSafe (natRankOrder rank) ws

private theorem waitPath_strictly_increases_wait_lock
    {ro : RankOrder} {ws : WaitState}
    (hSafe : WaitStateOrderSafe ro ws)
    {t0 tk : ThreadId} (hPath : WaitPath ws t0 tk) :
    ∀ {w0 wk : LockId},
      ws.waitingOn t0 = some w0 →
      ws.waitingOn tk = some wk →
      ro.lt w0 wk := by
  induction hPath with
  | single hEdge =>
    intro w0 wk hW0 hWk
    let ⟨l, hWl, hHolds⟩ := hEdge
    rw [hW0] at hWl
    injection hWl with hEq
    subst hEq
    exact hSafe _ wk w0 hWk hHolds
  | @step _ t2' _ hEdge hRest ih =>
    intro w0 wk hW0 hWk
    let ⟨l1, hWl1, hHolds2⟩ := hEdge
    rw [hW0] at hWl1
    injection hWl1 with hEq1
    subst hEq1
    -- Extract the lock that intermediate thread `t2'` is waiting on.
    have hWait2 : ∃ w2 : LockId, ws.waitingOn t2' = some w2 := by
      cases hRest with
      | single hE2 =>
        let ⟨l2, hW2, _⟩ := hE2
        exact ⟨l2, hW2⟩
      | step hE2 _ =>
        let ⟨l2, hW2, _⟩ := hE2
        exact ⟨l2, hW2⟩
    let ⟨w2, hW2⟩ := hWait2
    have hLt12 : ro.lt w0 w2 := hSafe t2' w2 w0 hW2 hHolds2
    have hLt2k : ro.lt w2 wk := ih hW2 hWk
    exact ro.lt_trans hLt12 hLt2k

/-- **General cycle-impossibility theorem:** under any strict partial order
`RankOrder`, no wait-for cycle (`WaitPath ws t0 t0`) of any length `k ≥ 1`
can exist. -/
theorem no_wait_cycle_of_strict_order {ro : RankOrder} {ws : WaitState}
    (hSafe : WaitStateOrderSafe ro ws) (t0 : ThreadId) :
    ¬ WaitPath ws t0 t0 := by
  intro hCycle
  have hWait0 : ∃ w0 : LockId, ws.waitingOn t0 = some w0 := by
    cases hCycle with
    | single hE =>
      let ⟨l, hW, _⟩ := hE
      exact ⟨l, hW⟩
    | step hE _ =>
      let ⟨l, hW, _⟩ := hE
      exact ⟨l, hW⟩
  let ⟨w0, hW0⟩ := hWait0
  have hSelfLt : ro.lt w0 w0 :=
    waitPath_strictly_increases_wait_lock hSafe hCycle hW0 hW0
  exact ro.lt_irrefl w0 hSelfLt

/-- **Lock-rank deadlock-freedom (`no_wait_cycle_of_rank_order`):** in any
multi-thread wait-for graph where every thread waits on lock `w` only while
holding locks `h` with `rank h < rank w`, no cycle of waiting threads can
exist. -/
theorem no_wait_cycle_of_rank_order {rank : LockId → LockRank}
    {ws : WaitState}
    (hOrd : WaitStateRankOrdered rank ws)
    (t0 : ThreadId) :
    ¬ WaitPath ws t0 t0 :=
  no_wait_cycle_of_strict_order hOrd t0

/-- **Callback re-entrancy exclusion (`callback_safe_of_locks_excluded`):**
if a callback contract requires `LocksExcluded req held`, then for any lock
`l` in `req`:
1. `l` is not currently held (no self-deadlock on re-entrant acquisition).
2. `acquireToken rank l ⟨held⟩` succeeds and returns `⟨l :: held⟩`.
3. If the caller's held set is `RankOrdered` and every remaining held lock has
   rank strictly below `rank l` (for example, when `held = []`), acquiring `l`
   inside the callback preserves `RankOrdered rank (l :: held)`. -/
theorem callback_safe_of_locks_excluded {rank : LockId → LockRank}
    {req : List LockId} {held : HeldSet}
    (hExcl : LocksExcluded req held)
    {l : LockId} (hMem : Holds l req) :
    ¬ Holds l held ∧
    acquireToken rank l ⟨held⟩ = some (⟨l :: held⟩, ⟨rank l⟩) ∧
    (RankOrdered rank held → CanAcquireRanked rank held l →
      RankOrdered rank (l :: held)) := by
  have hNotHeld : ¬ Holds l held := hExcl l hMem
  have hBFalse : holdsB l held = false :=
    (holdsB_false_iff_not_holds l held).mpr hNotHeld
  refine ⟨hNotHeld, ?_, ?_⟩
  · dsimp only [acquireToken]
    rw [hBFalse]
  · intro hOrd hCan
    exact rankOrdered_acquire hOrd hCan

/-- Dropping all locks in `req` prior to invoking a callback establishes
`LocksExcluded req (releaseAll req held)` and preserves `RankOrdered`. -/
theorem callback_safe_after_drop {rank : LockId → LockRank}
    (req : List LockId) (held : HeldSet)
    (hOrd : RankOrdered rank held) :
    LocksExcluded req (releaseAll req held) ∧
    RankOrdered rank (releaseAll req held) := by
  refine ⟨?_, rankOrdered_releaseAll hOrd⟩
  intro l hMem
  exact not_holds_releaseAll_of_mem hMem

/-! ## 4. Guarded-Field Invariant, Publication Bridge & Untrusted Hints -/

/-- State invariant protected by mutex `lid`. -/
abbrev MutexInv (_lid : LockId) (State : Type) := State → Prop

/-- Published unlocked mutex state carried from a `.release` unlock to the next
`.acquire` lock. -/
structure PublishedLockState (State View : Type) where
  data : State
  releaseView : View
  order : MemOrder

/-- Abstract acquire/release synchronization contract for mutex `lid` over a
weak-memory `ViewPreorder`. -/
structure AcquireReleaseSpec (lid : LockId) (State View : Type) where
  vp : ViewPreorder View
  inv : MutexInv lid State
  /-- Synchronization step between a `.release` unlock and the next `.acquire`
  lock of `lid`. -/
  handover : PublishedLockState State View → View → MemOrder → Prop
  /-- Every valid handover from a release unlock to an acquire lock establishes
  happens-before from the unlocker's view to the acquirer's view. -/
  handover_hb : ∀ {pub acqView acqOrd},
    handover pub acqView acqOrd →
    pub.order.isRelease = true →
    acqOrd.isAcquire = true →
    vp.hb pub.releaseView acqView

/-- **Mutex unlock->lock handover preserves invariant and happens-before:**
if an initial `.release` unlock publishes `s0` satisfying `spec.inv s0` at
`v0`, thread 1 acquires at `v1Acq` (receiving `hb v0 v1Acq` and `spec.inv s0`),
updates state to `s1` satisfying `spec.inv s1` at `v1Rel` (`hb v1Acq v1Rel`),
and releases with `.release`, then thread 2 acquiring at `v2Acq` with
`.acquire` receives both `spec.inv s1` and transitive happens-before
`hb v0 v2Acq` (as well as `hb v1Rel v2Acq`). -/
theorem mutex_handover_preserves_inv {lid : LockId} {State View : Type}
    (spec : AcquireReleaseSpec lid State View)
    {pub0 : PublishedLockState State View}
    {v1Acq v1Rel v2Acq : View}
    {acqOrd1 relOrd1 acqOrd2 : MemOrder}
    {s1 : State}
    (hPub0Rel : pub0.order.isRelease = true)
    (hInv0 : spec.inv pub0.data)
    (hAcq1Ord : acqOrd1.isAcquire = true)
    (hHand1 : spec.handover pub0 v1Acq acqOrd1)
    (hCritHb : spec.vp.hb v1Acq v1Rel)
    (hInv1 : spec.inv s1)
    (hRel1Ord : relOrd1.isRelease = true)
    (hAcq2Ord : acqOrd2.isAcquire = true)
    (hHand2 : spec.handover ⟨s1, v1Rel, relOrd1⟩ v2Acq acqOrd2) :
    spec.inv pub0.data ∧
    spec.vp.hb pub0.releaseView v1Acq ∧
    spec.inv s1 ∧
    spec.vp.hb v1Rel v2Acq ∧
    spec.vp.hb pub0.releaseView v2Acq := by
  have hHb01 := spec.handover_hb hHand1 hPub0Rel hAcq1Ord
  have hHb12 := spec.handover_hb hHand2 hRel1Ord hAcq2Ord
  have hHb02 := spec.vp.hb_trans (spec.vp.hb_trans hHb01 hCritHb) hHb12
  exact ⟨hInv0, hHb01, hInv1, hHb12, hHb02⟩

/-- Guarded-field access permission: accessing data protected by `lid` requires
holding `lid` in the active `GuardState`. -/
@[expose] def GuardedAccess (lid : LockId) (gs : GuardState) : Prop :=
  Holds lid gs.held

/-- **Guarded access requires a live token:**
1. Acquiring `lid` grants `GuardedAccess lid gs1`.
2. Releasing `lid` from a duplicate-free `GuardState` revokes
   `GuardedAccess lid gs2` (`¬ GuardedAccess lid gs2`). -/
theorem guarded_access_requires_token {rank : LockId → LockRank}
    {lid : LockId} {gs0 gs1 gs2 : GuardState} {tok : LockToken lid}
    (hNd0 : NoDupHeld gs0.held)
    (hAcq : acquireToken rank lid gs0 = some (gs1, tok))
    (hRel : releaseToken tok gs1 = some gs2) :
    GuardedAccess lid gs1 ∧ ¬ GuardedAccess lid gs2 := by
  have hLeak := no_leaked_lock hAcq
  have hNd1 : NoDupHeld gs1.held := by
    dsimp only [acquireToken] at hAcq
    cases hHeld : holdsB lid gs0.held with
    | true =>
      rw [hHeld] at hAcq
      nomatch hAcq
    | false =>
      rw [hHeld] at hAcq
      injection hAcq with hPair
      have hEq : gs1 = ⟨lid :: gs0.held⟩ := congrArg Prod.fst hPair.symm
      rw [hEq]
      exact NoDupHeld.cons
        ((holdsB_false_iff_not_holds lid gs0.held).mp hHeld) hNd0
  have hNoDouble := no_double_release hNd1 hRel
  exact ⟨hLeak.1, hNoDouble.1⟩

/-- Untrusted thread-safety hint skeleton record (e.g., extracted from source
annotations or external static-analysis sidecars). Hints are NEVER trusted as
axioms: `TsaHintObligations` compiles a hint into explicit Lean proof
obligations checked by the kernel. -/
structure TsaHintContract where
  guardedBy : List LockId
  exclusiveLocksRequired : List LockId
  sharedLocksRequired : List LockId
  locksExcluded : List LockId

/-- Propositional proof obligations compiled from an untrusted
`TsaHintContract` against a thread's exclusive and shared held-lock sets. -/
@[expose] def TsaHintObligations (hint : TsaHintContract)
    (exclusiveHeld sharedHeld : HeldSet) : Prop :=
  (∀ l : LockId, Holds l hint.guardedBy →
    Holds l exclusiveHeld ∨ Holds l sharedHeld) ∧
  (∀ l : LockId, Holds l hint.exclusiveLocksRequired →
    Holds l exclusiveHeld) ∧
  (∀ l : LockId, Holds l hint.sharedLocksRequired →
    Holds l exclusiveHeld ∨ Holds l sharedHeld) ∧
  LocksExcluded hint.locksExcluded exclusiveHeld ∧
  LocksExcluded hint.locksExcluded sharedHeld

/-- Helper checking that every lock in `reqs` is present in `held1` or
`held2` (`List.foldr`, zero `._unsafe_rec`). -/
@[expose] def allHeldEitherB (reqs : List LockId)
    (held1 held2 : HeldSet) : Bool :=
  reqs.foldr (fun l acc => (holdsB l held1 || holdsB l held2) && acc) true

/-- Helper checking that every lock in `reqs` is present in `held`
(`List.foldr`, zero `._unsafe_rec`). -/
@[expose] def allHeldB (reqs : List LockId) (held : HeldSet) : Bool :=
  reqs.foldr (fun l acc => holdsB l held && acc) true

theorem allHeldB_iff (reqs : List LockId) (held : HeldSet) :
    allHeldB reqs held = true ↔ (∀ l : LockId, Holds l reqs → Holds l held) := by
  induction reqs with
  | nil =>
    constructor
    · intro _ _ hIn
      cases hIn
    · intro _
      rfl
  | cons x ls ih =>
    constructor
    · intro hB l hIn
      dsimp only [allHeldB, List.foldr] at hB
      have hAnd := (bool_and_iff _ _).mp hB
      cases hIn with
      | head _ => exact (holdsB_iff_holds x held).mp hAnd.1
      | tail hTail => exact ih.mp hAnd.2 l hTail
    · intro hAll
      dsimp only [allHeldB, List.foldr]
      refine (bool_and_iff _ _).mpr ⟨?_, ?_⟩
      · exact (holdsB_iff_holds x held).mpr (hAll x (Holds.head ls))
      · exact ih.mpr (fun l hTail => hAll l (Holds.tail hTail))

theorem allHeldEitherB_iff (reqs : List LockId) (held1 held2 : HeldSet) :
    allHeldEitherB reqs held1 held2 = true ↔
      (∀ l : LockId, Holds l reqs → Holds l held1 ∨ Holds l held2) := by
  induction reqs with
  | nil =>
    constructor
    · intro _ _ hIn
      cases hIn
    · intro _
      rfl
  | cons x ls ih =>
    constructor
    · intro hB l hIn
      dsimp only [allHeldEitherB, List.foldr] at hB
      have hAnd := (bool_and_iff _ _).mp hB
      cases hIn with
      | head _ =>
        have hOr := (bool_or_eq_true_iff _ _).mp hAnd.1
        cases hOr with
        | inl h1 => exact Or.inl ((holdsB_iff_holds x held1).mp h1)
        | inr h2 => exact Or.inr ((holdsB_iff_holds x held2).mp h2)
      | tail hTail => exact ih.mp hAnd.2 l hTail
    · intro hAll
      dsimp only [allHeldEitherB, List.foldr]
      refine (bool_and_iff _ _).mpr ⟨?_, ?_⟩
      · refine (bool_or_eq_true_iff _ _).mpr ?_
        cases hAll x (Holds.head ls) with
        | inl h1 => exact Or.inl ((holdsB_iff_holds x held1).mpr h1)
        | inr h2 => exact Or.inr ((holdsB_iff_holds x held2).mpr h2)
      · exact ih.mpr (fun l hTail => hAll l (Holds.tail hTail))

/-- Computable checker for `TsaHintObligations`. -/
@[expose] def checkTsaHintB (hint : TsaHintContract)
    (exclusiveHeld sharedHeld : HeldSet) : Bool :=
  allHeldEitherB hint.guardedBy exclusiveHeld sharedHeld &&
  allHeldB hint.exclusiveLocksRequired exclusiveHeld &&
  allHeldEitherB hint.sharedLocksRequired exclusiveHeld sharedHeld &&
  locksExcludedB hint.locksExcluded exclusiveHeld &&
  locksExcludedB hint.locksExcluded sharedHeld

theorem checkTsaHintB_iff_obligations (hint : TsaHintContract)
    (exclusiveHeld sharedHeld : HeldSet) :
    checkTsaHintB hint exclusiveHeld sharedHeld = true ↔
      TsaHintObligations hint exclusiveHeld sharedHeld := by
  dsimp only [checkTsaHintB, TsaHintObligations]
  constructor
  · intro h
    have h4 := (bool_and_iff _ _).mp h
    have h3 := (bool_and_iff _ _).mp h4.1
    have h2 := (bool_and_iff _ _).mp h3.1
    have h1 := (bool_and_iff _ _).mp h2.1
    exact ⟨(allHeldEitherB_iff _ _ _).mp h1.1,
           (allHeldB_iff _ _).mp h1.2,
           (allHeldEitherB_iff _ _ _).mp h2.2,
           (locksExcludedB_iff _ _).mp h3.2,
           (locksExcludedB_iff _ _).mp h4.2⟩
  · intro h
    refine (bool_and_iff _ _).mpr ⟨?_, (locksExcludedB_iff _ _).mpr h.2.2.2.2⟩
    refine (bool_and_iff _ _).mpr ⟨?_, (locksExcludedB_iff _ _).mpr h.2.2.2.1⟩
    refine (bool_and_iff _ _).mpr
      ⟨?_, (allHeldEitherB_iff _ _ _).mpr h.2.2.1⟩
    refine (bool_and_iff _ _).mpr
      ⟨(allHeldEitherB_iff _ _ _).mpr h.1, (allHeldB_iff _ _).mpr h.2.1⟩

/-- Discharging `TsaHintObligations` guarantees guarded access for every
exclusive-required lock and lock-exclusion for every excluded lock. -/
theorem tsa_obligations_sound {hint : TsaHintContract}
    {exclusiveHeld sharedHeld : HeldSet}
    (hObl : TsaHintObligations hint exclusiveHeld sharedHeld) :
    (∀ l : LockId, Holds l hint.exclusiveLocksRequired →
      GuardedAccess l ⟨exclusiveHeld⟩) ∧
    LocksExcluded hint.locksExcluded exclusiveHeld :=
  ⟨hObl.2.1, hObl.2.2.2.1⟩

/-- **Untrusted hints cannot smuggle contradictions:** if an untrusted
`TsaHintContract` simultaneously requires lock `l` (exclusively) and excludes
`l`, its compiled proof obligations are uninhabited for every pair
`(exclusiveHeld, sharedHeld)`. -/
theorem tsa_contradictory_hint_unprovable {hint : TsaHintContract}
    {l : LockId}
    (hReq : Holds l hint.exclusiveLocksRequired)
    (hExcl : Holds l hint.locksExcluded)
    (exclusiveHeld sharedHeld : HeldSet) :
    ¬ TsaHintObligations hint exclusiveHeld sharedHeld := by
  intro hObl
  exact hObl.2.2.2.1 l hExcl (hObl.2.1 l hReq)

end Anneal.WeakMem.MutexSpec
