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

public section

/-!
# Abstract Atomic FSM Protocol & Publication Invariants
(`Anneal.Concurrency.AtomicFsmProtocol`)

Zero-TCB, Pass-1-portable (`prelude` + locked `Init.*` + `Anneal.InitLemmas`,
`0` `._unsafe_rec`, `0` `sorry`, `0` `_sparseCasesOn`, constructive axioms
`⊆ [propext]`) concurrency protocol library for monotone atomic state machines
and release-acquire payload publication:

1. **Memory-Ordering Lattice (`MemOrder`):** `relaxed`, `acquire`, `release`,
   `acqRel`, and `seqCst` with `isAcquire`, `isRelease`, `isSeqCst`, partial
   order `ordLe` (reflexive, transitive, antisymmetric), and least upper bound
   `join`.
2. **Release-Acquire Publication (`ViewPreorder`, `PublicationSpec`,
   `ReleaseAcquireEdge`):** Abstract happens-before preorder parameterized over
   arbitrary weak-memory views (ready to instantiate onto vector-clock or
   release-acquire view models) proving `release_acquire_publication_sound` and
   chained publication transfer.
3. **Monotone & One-Shot Terminal Atomic FSM (`AtomicFsm`, `CasTrace`,
   `OneShotClaim`):** Generic state-machine protocol proving trace monotonicity
   (`trace_monotone`), terminal state absorption (`terminal_absorbing`), and
   single-winner / single-cleanup uniqueness across arbitrary concurrent CAS
   traces (`unique_terminal_winner`).
4. **Relaxed Fast-Path Safety (`relaxed_load_safe_of_monotonic_flag`):**
   Formalizes when a `.relaxed` load of a monotone flag is sound for a
   conservative fast path that defers non-atomic payload dereferences until an
   `.acquire` synchronization edge is established.
-/

namespace Anneal.Concurrency.AtomicFsmProtocol

open Anneal.InitLemmas

/-! ## 1. Memory-Ordering Lattice (`MemOrder`) -/

/-- Atomic memory ordering modes matching the standard C11/C++11/Rust lattice.
-/
inductive MemOrder : Type where
  | relaxed : MemOrder
  | acquire : MemOrder
  | release : MemOrder
  | acqRel  : MemOrder
  | seqCst  : MemOrder

/-- `true` iff `o` carries acquire synchronization semantics. -/
@[expose] def MemOrder.isAcquire : MemOrder → Bool
  | .relaxed => false
  | .acquire => true
  | .release => false
  | .acqRel  => true
  | .seqCst  => true

/-- `true` iff `o` carries release synchronization semantics. -/
@[expose] def MemOrder.isRelease : MemOrder → Bool
  | .relaxed => false
  | .acquire => false
  | .release => true
  | .acqRel  => true
  | .seqCst  => true

/-- `true` iff `o` participates in the single total sequentially consistent
order. -/
@[expose] def MemOrder.isSeqCst : MemOrder → Bool
  | .relaxed => false
  | .acquire => false
  | .release => false
  | .acqRel  => false
  | .seqCst  => true

/-- Computable partial order on `MemOrder` (`o1 ≤ o2` iff every ordering
guarantee of `o1` is implied by `o2`). -/
@[expose] def MemOrder.ordLeB (o1 o2 : MemOrder) : Bool :=
  (!o1.isAcquire || o2.isAcquire) &&
  (!o1.isRelease || o2.isRelease) &&
  (!o1.isSeqCst || o2.isSeqCst)

/-- Propositional partial order on `MemOrder`. -/
@[expose] def MemOrder.ordLe (o1 o2 : MemOrder) : Prop :=
  o1.ordLeB o2 = true

/-- Least upper bound (join) in the `MemOrder` lattice. -/
@[expose] def MemOrder.join (o1 o2 : MemOrder) : MemOrder :=
  match o1, o2 with
  | .seqCst, _        => .seqCst
  | _, .seqCst        => .seqCst
  | .acqRel, .relaxed => .acqRel
  | .acqRel, .acquire => .acqRel
  | .acqRel, .release => .acqRel
  | .acqRel, .acqRel  => .acqRel
  | .relaxed, .acqRel => .acqRel
  | .acquire, .acqRel => .acqRel
  | .release, .acqRel => .acqRel
  | .acquire, .release => .acqRel
  | .release, .acquire => .acqRel
  | .acquire, .relaxed => .acquire
  | .acquire, .acquire => .acquire
  | .relaxed, .acquire => .acquire
  | .release, .relaxed => .release
  | .release, .release => .release
  | .relaxed, .release => .release
  | .relaxed, .relaxed => .relaxed

theorem MemOrder.ordLe_refl (o : MemOrder) : o.ordLe o := by
  cases o <;> rfl

theorem MemOrder.ordLe_trans {o1 o2 o3 : MemOrder}
    (h12 : o1.ordLe o2) (h23 : o2.ordLe o3) : o1.ordLe o3 := by
  cases o1 <;> cases o2 <;> cases o3 <;>
    first | rfl | exact Bool.noConfusion h12 | exact Bool.noConfusion h23

theorem MemOrder.ordLe_antisymm {o1 o2 : MemOrder}
    (h12 : o1.ordLe o2) (h21 : o2.ordLe o1) : o1 = o2 := by
  cases o1 <;> cases o2 <;>
    first | rfl | exact Bool.noConfusion h12 | exact Bool.noConfusion h21

theorem MemOrder.ordLe_isAcquire_mono {o1 o2 : MemOrder}
    (hle : o1.ordLe o2) (h : o1.isAcquire = true) : o2.isAcquire = true := by
  cases o1 <;> cases o2 <;>
    first | rfl | exact Bool.noConfusion hle | exact Bool.noConfusion h

theorem MemOrder.ordLe_isRelease_mono {o1 o2 : MemOrder}
    (hle : o1.ordLe o2) (h : o1.isRelease = true) : o2.isRelease = true := by
  cases o1 <;> cases o2 <;>
    first | rfl | exact Bool.noConfusion hle | exact Bool.noConfusion h

theorem MemOrder.ordLe_join_left (o1 o2 : MemOrder) :
    o1.ordLe (o1.join o2) := by
  cases o1 <;> cases o2 <;> rfl

theorem MemOrder.ordLe_join_right (o1 o2 : MemOrder) :
    o2.ordLe (o1.join o2) := by
  cases o1 <;> cases o2 <;> rfl

theorem MemOrder.ordLe_join_lub {o1 o2 u : MemOrder}
    (h1 : o1.ordLe u) (h2 : o2.ordLe u) : (o1.join o2).ordLe u := by
  cases o1 <;> cases o2 <;> cases u <;>
    first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

theorem MemOrder.relaxed_le (o : MemOrder) : MemOrder.relaxed.ordLe o := by
  cases o <;> rfl

theorem MemOrder.le_seqCst (o : MemOrder) : o.ordLe MemOrder.seqCst := by
  cases o <;> rfl

/-! ## 2. Happens-Before Preorder & Release-Acquire Publication -/

/-- Abstract happens-before preorder over weak-memory thread views or clocks.
-/
structure ViewPreorder (View : Type) where
  /-- Happens-before relation `hb v1 v2` ("`v1` happens before `v2`"). -/
  hb : View → View → Prop
  /-- Reflexivity of happens-before. -/
  hb_refl : ∀ v : View, hb v v
  /-- Transitivity of happens-before. -/
  hb_trans : ∀ {v1 v2 v3 : View}, hb v1 v2 → hb v2 v3 → hb v1 v3

/-- Atomic publishing write carrying a published state, associated non-atomic
payload snapshot, memory ordering, and writer view at publication time. -/
structure WriteOp (State Payload View : Type) where
  state : State
  payload : Payload
  order : MemOrder
  writerView : View

/-- Atomic observing read carrying the observed state, memory ordering, and
reader view immediately after the atomic load/CAS. -/
structure ReadOp (State View : Type) where
  observed : State
  order : MemOrder
  readerView : View

/-- Abstract release-acquire publication specification parameterized over an
arbitrary `ViewPreorder` and payload invariant `pubInv`. Concrete weak-memory
models instantiate `readsFrom` and discharge `sync_hb` from their operational
release-acquire semantics without adding any trusted kernel axioms. -/
structure PublicationSpec (State Payload View : Type) where
  vp : ViewPreorder View
  /-- Payload invariant established by the writer prior to publishing `s`. -/
  pubInv : State → Payload → Prop
  /-- Reads-from relation linking an observing read to the write it saw. -/
  readsFrom : WriteOp State Payload View → ReadOp State View → Prop
  /-- Any read linked by `readsFrom` observes the written state value. -/
  readsFrom_state : ∀ {w r}, readsFrom w r → r.observed = w.state
  /-- Release-acquire synchronization rule: a release write observed by an
  acquire read establishes happens-before from writer view to reader view. -/
  sync_hb : ∀ {w r}, readsFrom w r →
    w.order.isRelease = true → r.order.isAcquire = true →
    vp.hb w.writerView r.readerView

/-- Witness of a valid release-acquire synchronization edge from write `w` to
read `r` under `spec`. -/
structure ReleaseAcquireEdge {State Payload View : Type}
    (spec : PublicationSpec State Payload View)
    (w : WriteOp State Payload View)
    (r : ReadOp State View) : Prop where
  rf : spec.readsFrom w r
  writer_rel : w.order.isRelease = true
  reader_acq : r.order.isAcquire = true

/-- Non-atomic payload visibility predicate: the writer's pre-publication view
happens before the reader's post-observation view, ruling out stale non-atomic
reads. -/
@[expose] def NonAtomicVisible {View : Type} (vp : ViewPreorder View)
    (writerView readerView : View) : Prop :=
  vp.hb writerView readerView

/-- **Release-acquire publication soundness:** if a writer establishes
`spec.pubInv w.state w.payload` before a `.release`/`.acqRel`/`.seqCst` write
and a reader observes that write via an `.acquire`/`.acqRel`/`.seqCst` read,
then the reader inherits both `hb w.writerView r.readerView` (ruling out stale
non-atomic observations) and `spec.pubInv r.observed w.payload`. -/
theorem release_acquire_publication_sound {State Payload View : Type}
    {spec : PublicationSpec State Payload View}
    {w : WriteOp State Payload View} {r : ReadOp State View}
    (hEdge : ReleaseAcquireEdge spec w r)
    (hPub : spec.pubInv w.state w.payload) :
    NonAtomicVisible spec.vp w.writerView r.readerView ∧
      spec.pubInv r.observed w.payload := by
  have hHb : spec.vp.hb w.writerView r.readerView :=
    spec.sync_hb hEdge.rf hEdge.writer_rel hEdge.reader_acq
  have hState : r.observed = w.state := spec.readsFrom_state hEdge.rf
  rw [hState]
  exact ⟨hHb, hPub⟩

/-- Strengthening a write or read ordering along `MemOrder.ordLe` preserves
release-acquire synchronization eligibility. -/
theorem release_acquire_order_strengthen {State Payload View : Type}
    {spec : PublicationSpec State Payload View}
    {w1 w2 : WriteOp State Payload View}
    {r1 r2 : ReadOp State View}
    (hRf : spec.readsFrom w2 r2)
    (hwRel : w1.order.isRelease = true)
    (hrAcq : r1.order.isAcquire = true)
    (hwLe : w1.order.ordLe w2.order)
    (hrLe : r1.order.ordLe r2.order) :
    ReleaseAcquireEdge spec w2 r2 :=
  ⟨hRf,
   MemOrder.ordLe_isRelease_mono hwLe hwRel,
   MemOrder.ordLe_isAcquire_mono hrLe hrAcq⟩

/-- **Chained release-acquire publication:** if thread 1 publishes to thread 2
via `hEdge1`, thread 2's read happens before its own release write `w2`, and
thread 3 observes `w2` via `hEdge2`, then thread 1's pre-publication view
happens before thread 3's observation view. -/
theorem release_acquire_publication_chain {State Payload View : Type}
    {spec : PublicationSpec State Payload View}
    {w1 w2 : WriteOp State Payload View}
    {r1 r2 : ReadOp State View}
    (hEdge1 : ReleaseAcquireEdge spec w1 r1)
    (hMid : spec.vp.hb r1.readerView w2.writerView)
    (hEdge2 : ReleaseAcquireEdge spec w2 r2) :
    NonAtomicVisible spec.vp w1.writerView r2.readerView := by
  have h1 := spec.sync_hb hEdge1.rf hEdge1.writer_rel hEdge1.reader_acq
  have h2 := spec.sync_hb hEdge2.rf hEdge2.writer_rel hEdge2.reader_acq
  exact spec.vp.hb_trans (spec.vp.hb_trans h1 hMid) h2

/-! ## 3. Monotone & One-Shot Terminal Atomic FSM (`AtomicFsm`) -/

/-- Computable structural list indexing via `List.foldr`, avoiding
version-dependent `Init.Data.List` lemmas and ensuring zero `._unsafe_rec`. -/
@[expose] def listGet? {α : Type} (xs : List α) (n : Nat) : Option α :=
  (xs.foldr
    (fun x ih k =>
      match k with
      | 0 => some x
      | j + 1 => ih j)
    (fun _ => none)) n

/-- Generic monotone atomic state-machine protocol with terminal absorbing
states and decidable state equality (`beq` reflection). -/
structure AtomicFsm (State : Type) where
  /-- Decidable boolean equality on `State`. -/
  beq : State → State → Bool
  beq_refl : ∀ s : State, beq s s = true
  eq_of_beq : ∀ {s1 s2 : State}, beq s1 s2 = true → s1 = s2
  /-- Terminal-state classifier (`true` iff state is absorbing). -/
  isTerminal : State → Bool
  /-- Allowed single-step atomic state transition relation. -/
  step : State → State → Prop
  /-- Partial order over states capturing monotone forward progress. -/
  le : State → State → Prop
  le_refl : ∀ s : State, le s s
  le_trans : ∀ {s1 s2 s3 : State}, le s1 s2 → le s2 s3 → le s1 s3
  le_antisymm : ∀ {s1 s2 : State}, le s1 s2 → le s2 s1 → s1 = s2
  /-- Every allowed step advances monotonically in `le`. -/
  step_mono : ∀ {s1 s2 : State}, step s1 s2 → le s1 s2
  /-- Terminal states are absorbing: no allowed step alters a terminal state.
  -/
  terminal_no_change : ∀ {s1 s2 : State},
    isTerminal s1 = true → step s1 s2 → s2 = s1

/-- A thread's atomic compare-and-swap attempt on the FSM state. -/
structure CasAttempt (State : Type) where
  tid : Nat
  expected : State
  desired : State
  order : MemOrder

/-- Concrete event recorded for one CAS attempt in a linearized execution
trace. Failed attempts (including spurious `compare_exchange_weak` failures)
leave the state unchanged. -/
structure CasEvent (State : Type) where
  attempt : CasAttempt State
  before : State
  after : State
  succeeded : Bool

/-- Well-formedness of a single CAS event with respect to `fsm`. -/
@[expose] def ValidCasEvent {State : Type} (fsm : AtomicFsm State)
    (ev : CasEvent State) : Prop :=
  match ev.succeeded with
  | true =>
    ev.before = ev.attempt.expected ∧
    ev.after = ev.attempt.desired ∧
    fsm.step ev.before ev.after
  | false =>
    ev.after = ev.before

/-- Valid concurrent CAS trace transforming initial state `s0` into final state
`sn` through `events`. -/
inductive CasTrace {State : Type} (fsm : AtomicFsm State) :
    State → State → List (CasEvent State) → Prop where
  | nil (s : State) : CasTrace fsm s s []
  | cons {s0 sn : State} {ev : CasEvent State} {rest : List (CasEvent State)}
      (hValid : ValidCasEvent fsm ev)
      (hBefore : ev.before = s0)
      (hRest : CasTrace fsm ev.after sn rest) :
      CasTrace fsm s0 sn (ev :: rest)

/-- Predicate identifying a CAS event that wins a one-shot transition from a
non-terminal state into a terminal state. -/
@[expose] def IsTerminalWin {State : Type} (fsm : AtomicFsm State)
    (ev : CasEvent State) : Prop :=
  ev.succeeded = true ∧
  fsm.isTerminal ev.before = false ∧
  fsm.isTerminal ev.after = true

/-- Linear witness (`OneShotClaim`) certifying that thread `tid` won the
terminal transition at event index `idx` of `events`. -/
structure OneShotClaim {State : Type} (fsm : AtomicFsm State)
    (events : List (CasEvent State)) (tid : Nat) where
  idx : Nat
  ev : CasEvent State
  atIdx : listGet? events idx = some ev
  owner : ev.attempt.tid = tid
  won : IsTerminalWin fsm ev

private theorem validCasEvent_le {State : Type} {fsm : AtomicFsm State}
    {ev : CasEvent State} (hValid : ValidCasEvent fsm ev) :
    fsm.le ev.before ev.after := by
  cases hSucc : ev.succeeded with
  | true =>
    dsimp only [ValidCasEvent] at hValid
    rw [hSucc] at hValid
    exact fsm.step_mono hValid.2.2
  | false =>
    dsimp only [ValidCasEvent] at hValid
    rw [hSucc] at hValid
    rw [hValid]
    exact fsm.le_refl ev.before

private theorem validCasEvent_terminal_eq {State : Type}
    {fsm : AtomicFsm State} {ev : CasEvent State}
    (hValid : ValidCasEvent fsm ev) (hTerm : fsm.isTerminal ev.before = true) :
    ev.after = ev.before := by
  cases hSucc : ev.succeeded with
  | true =>
    dsimp only [ValidCasEvent] at hValid
    rw [hSucc] at hValid
    exact fsm.terminal_no_change hTerm hValid.2.2
  | false =>
    dsimp only [ValidCasEvent] at hValid
    rw [hSucc] at hValid
    exact hValid

/-- **Monotonicity along execution traces:** every reachable state `sn` along a
valid CAS trace satisfies `fsm.le s0 sn`. -/
theorem trace_monotone {State : Type} {fsm : AtomicFsm State}
    {s0 sn : State} {events : List (CasEvent State)}
    (hTrace : CasTrace fsm s0 sn events) :
    fsm.le s0 sn := by
  induction hTrace with
  | nil s => exact fsm.le_refl s
  | cons hValid hBefore _ ih =>
    have hStep : fsm.le _ _ := validCasEvent_le hValid
    rw [← hBefore]
    exact fsm.le_trans hStep ih

/-- **Terminal permanence (absorption):** once the FSM is in a terminal state,
no subsequent sequence of CAS events alters the state or leaves the terminal
set. -/
theorem terminal_absorbing {State : Type} {fsm : AtomicFsm State}
    {s0 sn : State} {events : List (CasEvent State)}
    (hTrace : CasTrace fsm s0 sn events)
    (hTerm : fsm.isTerminal s0 = true) :
    sn = s0 ∧ fsm.isTerminal sn = true := by
  induction hTrace with
  | nil s => exact ⟨rfl, hTerm⟩
  | @cons s0' sn' ev rest hValid hBefore _ ih =>
    have hTermBefore : fsm.isTerminal ev.before = true := by
      rw [hBefore]
      exact hTerm
    have hEqAfter : ev.after = ev.before :=
      validCasEvent_terminal_eq hValid hTermBefore
    have hTermAfter : fsm.isTerminal ev.after = true := by
      rw [hEqAfter]
      exact hTermBefore
    have hRes := ih hTermAfter
    have hSnEq : sn' = s0' := Eq.trans hRes.1 (Eq.trans hEqAfter hBefore)
    exact ⟨hSnEq, hRes.2⟩

/-- Once the FSM starts in a terminal state, no event in any subsequent trace
can satisfy `IsTerminalWin`. -/
theorem no_terminal_win_from_terminal {State : Type} {fsm : AtomicFsm State}
    {s0 sn : State} {events : List (CasEvent State)}
    (hTrace : CasTrace fsm s0 sn events)
    (hTerm : fsm.isTerminal s0 = true)
    {idx : Nat} {ev : CasEvent State}
    (hAt : listGet? events idx = some ev) :
    ¬ IsTerminalWin fsm ev := by
  induction hTrace generalizing idx with
  | nil _ =>
    dsimp only [listGet?, List.foldr] at hAt
    nomatch hAt
  | @cons s0' _ evHead _ hValid hBefore _ ih =>
    have hTermBefore : fsm.isTerminal evHead.before = true := by
      rw [hBefore]
      exact hTerm
    have hEqAfter : evHead.after = evHead.before :=
      validCasEvent_terminal_eq hValid hTermBefore
    have hTermAfter : fsm.isTerminal evHead.after = true := by
      rw [hEqAfter]
      exact hTermBefore
    cases idx with
    | zero =>
      dsimp only [listGet?, List.foldr] at hAt
      injection hAt with hEvEq
      intro hWin
      rw [← hEvEq] at hWin
      have hContra := Eq.trans hWin.2.1.symm hTermBefore
      nomatch hContra
    | succ j =>
      dsimp only [listGet?, List.foldr] at hAt
      exact ih hTermAfter hAt

private theorem unique_terminal_winner_aux {State : Type}
    {fsm : AtomicFsm State} {s0 sn : State} {events : List (CasEvent State)}
    (hTrace : CasTrace fsm s0 sn events) :
    ∀ {i1 i2 tid1 tid2 : Nat} {ev1 ev2 : CasEvent State},
      listGet? events i1 = some ev1 →
      ev1.attempt.tid = tid1 →
      IsTerminalWin fsm ev1 →
      listGet? events i2 = some ev2 →
      ev2.attempt.tid = tid2 →
      IsTerminalWin fsm ev2 →
      i1 = i2 ∧ tid1 = tid2 := by
  induction hTrace with
  | nil _ =>
    intro i1 _ _ _ _ _ hAt1
    dsimp only [listGet?, List.foldr] at hAt1
    nomatch hAt1
  | cons _ _ hRest ih =>
    intro i1 i2 tid1 tid2 ev1 ev2 hAt1 hOwn1 hWin1 hAt2 hOwn2 hWin2
    cases i1 with
    | zero =>
      dsimp only [listGet?, List.foldr] at hAt1
      injection hAt1 with hEv1Eq
      cases i2 with
      | zero =>
        dsimp only [listGet?, List.foldr] at hAt2
        injection hAt2 with hEv2Eq
        have hEqEv : ev1 = ev2 := Eq.trans hEv1Eq.symm hEv2Eq
        have hTid : tid1 = tid2 := by
          rw [← hOwn1, ← hOwn2, hEqEv]
        exact ⟨rfl, hTid⟩
      | succ j2 =>
        dsimp only [listGet?, List.foldr] at hAt2
        rw [← hEv1Eq] at hWin1
        exact False.elim
          (no_terminal_win_from_terminal hRest hWin1.2.2 hAt2 hWin2)
    | succ j1 =>
      dsimp only [listGet?, List.foldr] at hAt1
      cases i2 with
      | zero =>
        dsimp only [listGet?, List.foldr] at hAt2
        injection hAt2 with hEv2Eq
        rw [← hEv2Eq] at hWin2
        exact False.elim
          (no_terminal_win_from_terminal hRest hWin2.2.2 hAt1 hWin1)
      | succ j2 =>
        dsimp only [listGet?, List.foldr] at hAt2
        have hSub := ih hAt1 hOwn1 hWin1 hAt2 hOwn2 hWin2
        exact ⟨congrArg Nat.succ hSub.1, hSub.2⟩

/-- **Unique-winner / single-cleanup theorem:** across any concurrent CAS
trace, at most one event index and at most one thread ID can hold a
`OneShotClaim` transitioning into a terminal state. This rules out double-unref
and double-destroy hazards. -/
theorem unique_terminal_winner {State : Type} {fsm : AtomicFsm State}
    {s0 sn : State} {events : List (CasEvent State)}
    (hTrace : CasTrace fsm s0 sn events)
    {tid1 tid2 : Nat}
    (c1 : OneShotClaim fsm events tid1)
    (c2 : OneShotClaim fsm events tid2) :
    c1.idx = c2.idx ∧ tid1 = tid2 :=
  unique_terminal_winner_aux hTrace c1.atIdx c1.owner c1.won
    c2.atIdx c2.owner c2.won

/-! ## 4. Relaxed Fast-Path Safety & Cleanup Publication Bridge -/

/-- A boolean/epoch flag on `State` that is upward-closed (monotone) under the
FSM partial order `fsm.le`. -/
structure MonotoneFlag {State : Type} (fsm : AtomicFsm State) where
  flag : State → Bool
  mono : ∀ {s1 s2 : State}, fsm.le s1 s2 → flag s1 = true → flag s2 = true

/-- A read observation satisfies `SafePayloadAccess` whenever dereferencing
dependent non-atomic payload (`derefPayload = true`) is guarded by happens-
before visibility and the published payload invariant. -/
@[expose] def SafePayloadAccess {State Payload View : Type}
    (spec : PublicationSpec State Payload View)
    (w : WriteOp State Payload View)
    (r : ReadOp State View)
    (derefPayload : Bool) : Prop :=
  derefPayload = true →
    NonAtomicVisible spec.vp w.writerView r.readerView ∧
      spec.pubInv r.observed w.payload

/-- **Relaxed-flag race-freedom condition:** reading a monotone flag with
`.relaxed` solely for a conservative fast-path check (`derefPayload = false`,
without dereferencing dependent non-atomic payload prior to an `.acquire`
barrier) guarantees:
1. No stale non-atomic payload observation occurs
   (`SafePayloadAccess ... false`).
2. Whenever the `.relaxed` load observes `mf.flag r.observed = true`, every
   subsequent state `sFuture` reachable from `r.observed` along any valid
   `CasTrace` also satisfies `mf.flag sFuture = true` (permanent fast-path
   truth, zero false positives). -/
theorem relaxed_load_safe_of_monotonic_flag {State Payload View : Type}
    {fsm : AtomicFsm State}
    (spec : PublicationSpec State Payload View)
    (mf : MonotoneFlag fsm)
    (w : WriteOp State Payload View)
    (r : ReadOp State View)
    (_hRelaxed : r.order = .relaxed) :
    SafePayloadAccess spec w r false ∧
      (∀ {sFuture : State} {events : List (CasEvent State)},
        CasTrace fsm r.observed sFuture events →
        mf.flag r.observed = true →
        mf.flag sFuture = true) := by
  constructor
  · intro hDeref
    nomatch hDeref
  · intro sFuture events hTrace hFlag
    exact mf.mono (trace_monotone hTrace) hFlag

/-- Upgrading from a conservative `.relaxed` fast-path check to an `.acquire`
(or `.acqRel`/`.seqCst`) synchronization edge enables safe non-atomic payload
dereference (`derefPayload = true`). -/
theorem acquire_barrier_enables_payload_deref {State Payload View : Type}
    {spec : PublicationSpec State Payload View}
    {w : WriteOp State Payload View}
    {rAcq : ReadOp State View}
    (hEdge : ReleaseAcquireEdge spec w rAcq)
    (hPub : spec.pubInv w.state w.payload) :
    SafePayloadAccess spec w rAcq true := by
  intro _
  exact release_acquire_publication_sound hEdge hPub

/-- **Combined one-shot terminal cleanup + publication soundness:** when a
thread holds the unique `OneShotClaim` transitioning an `AtomicFsm` to a
terminal state and synchronizes via a `ReleaseAcquireEdge` with a prior
`.release` payload publication, it is guaranteed to be the sole cleanup winner
and to observe the published payload invariant without data races. -/
theorem atomic_fsm_release_acquire_cleanup {State Payload View : Type}
    {fsm : AtomicFsm State}
    {spec : PublicationSpec State Payload View}
    {s0 sn : State} {events : List (CasEvent State)}
    (hTrace : CasTrace fsm s0 sn events)
    {tid : Nat}
    (claim : OneShotClaim fsm events tid)
    {w : WriteOp State Payload View}
    {r : ReadOp State View}
    (hEdge : ReleaseAcquireEdge spec w r)
    (hPub : spec.pubInv w.state w.payload) :
    (∀ {tid' : Nat}, OneShotClaim fsm events tid' → tid' = tid) ∧
      NonAtomicVisible spec.vp w.writerView r.readerView ∧
      spec.pubInv r.observed w.payload := by
  have hPubSound := release_acquire_publication_sound hEdge hPub
  refine ⟨?_, hPubSound.1, hPubSound.2⟩
  intro tid' c'
  exact (unique_terminal_winner hTrace c' claim).2

end Anneal.Concurrency.AtomicFsmProtocol
