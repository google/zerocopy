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

public section

/-!
# Non-Rollback Structured Outcomes and Suspension-Havoc Combinators
(`Anneal.Framework.StructuredOutcome`)

Language-agnostic (`0`-TCB) operational and proof combinators over
`Trusted.Framework` and `Anneal.InitLemmas` for structured control flow,
non-rollback exception/panic cleanup, and cooperative suspension points across
Rust, WebAssembly, C/C++, Go, Python, and JVM semantics:

1. **Five-Way Non-Rollback `StmtOut` (`normal`, `brk`, `cont`, `ret`,
   `raised`):** Carries `Heap` in every arm so early exits and exceptions
   preserve pre-exit heap mutations rather than transactionally rolling back.
2. **Structured Sequencing, `try`/`catch`/`finally`, and LIFO `defer` +
   `recover` (`seqStmt`, `catchStmt`, `runTryFinally`, `drainLifoDefers`,
   `recoverRaised`):** Proves `finally` override semantics on abnormal `finally`
   exit, pending-outcome preservation on normal `finally` exit, universal
   post-`finally` cleanup invariants, and `List.foldr` LIFO defer recovery
   (`0` `._unsafe_rec`).
3. **Cooperative Suspension Frame Havoc & Terminal Bridge (`havocUnpinnedFrame`,
   `stmtOutToTerminal`):** Proves reflexivity, multi-suspension transitivity,
   pinned-cell invariant preservation, refutation of unpinned pre-suspension
   guards without post-resumption re-check, and heap-preserving lowering into
   `Trusted.Framework.TerminalOutcome`.
-/

namespace Anneal.Framework.StructuredOutcome

open Trusted.Framework Anneal.InitLemmas

/-! ## 1. Five-Way Non-Rollback Statement Outcomes (`StmtOut`) -/

/-- Structured statement evaluation outcome carrying the post-statement `Heap`
across normal fallthrough, labeled loop `brk`/`cont`, early `ret`, and
`raised` exception/panic paths. -/
inductive StmtOut (Val Exc Heap : Type) where
  | normal (heap : Heap)
  | brk    (depth : Nat) (heap : Heap)
  | cont   (depth : Nat) (heap : Heap)
  | ret    (val : Val) (heap : Heap)
  | raised (exc : Exc) (heap : Heap)

/-- Extract the post-statement heap preserved across any `StmtOut` branch. -/
@[expose] def StmtOut.heap {Val Exc Heap : Type} :
    StmtOut Val Exc Heap → Heap
  | .normal h   => h
  | .brk _ h    => h
  | .cont _ h   => h
  | .ret _ h    => h
  | .raised _ h => h

/-- Replace the carried heap in `out` while preserving its control-flow tag and
payload (`brk` depth, `cont` depth, `ret` value, or `raised` exception). -/
@[expose] def StmtOut.withHeap {Val Exc Heap : Type}
    (out : StmtOut Val Exc Heap) (h' : Heap) : StmtOut Val Exc Heap :=
  match out with
  | .normal _   => .normal h'
  | .brk d _    => .brk d h'
  | .cont d _   => .cont d h'
  | .ret v _    => .ret v h'
  | .raised e _ => .raised e h'

/-- Return `true` iff `out` is `.normal`. -/
@[expose] def StmtOut.isNormal {Val Exc Heap : Type} :
    StmtOut Val Exc Heap → Bool
  | .normal _   => true
  | .brk _ _    => false
  | .cont _ _   => false
  | .ret _ _    => false
  | .raised _ _ => false

/-- Return `true` iff `out` contains no unmatched loop `.brk` or `.cont`. -/
@[expose] def StmtOut.isLoopClosed {Val Exc Heap : Type} :
    StmtOut Val Exc Heap → Bool
  | .normal _   => true
  | .ret _ _    => true
  | .raised _ _ => true
  | .brk _ _    => false
  | .cont _ _   => false

theorem stmtOut_withHeap_heap {Val Exc Heap : Type}
    (out : StmtOut Val Exc Heap) (h' : Heap) :
    (out.withHeap h').heap = h' := by
  cases out <;> rfl

theorem stmtOut_withHeap_self {Val Exc Heap : Type}
    (out : StmtOut Val Exc Heap) :
    out.withHeap out.heap = out := by
  cases out <;> rfl

/-! ## 2. `seqStmt`, `catchStmt`, `runTryFinally`, and LIFO `defer`/`recover` -/

/-- Sequential composition threading `Heap` on `.normal` and short-circuiting
early exits (`brk`, `cont`, `ret`, `raised`) with their mutated heap intact. -/
@[expose] def seqStmt {Val Exc Heap : Type}
    (s1 s2 : Heap → StmtOut Val Exc Heap) (h : Heap) :
    StmtOut Val Exc Heap :=
  match s1 h with
  | .normal h1   => s2 h1
  | .brk d h1    => .brk d h1
  | .cont d h1   => .cont d h1
  | .ret v h1    => .ret v h1
  | .raised e h1 => .raised e h1

/-- Fold a statement block left-to-right via `List.foldr` (`0` `._unsafe_rec`).
-/
@[expose] def seqStmtList {Val Exc Heap : Type}
    (stmts : List (Heap → StmtOut Val Exc Heap)) (h : Heap) :
    StmtOut Val Exc Heap :=
  List.foldr seqStmt StmtOut.normal stmts h

/-- Non-rollback preservation: any early exit from `s1 h` bypasses `s2` while
preserving the exact mutated heap `(s1 h).heap` (never rolling back to `h`). -/
theorem seqStmt_nonNormal_preserves_heap {Val Exc Heap : Type}
    (s1 s2 : Heap → StmtOut Val Exc Heap) (h : Heap)
    (hEarly : (s1 h).isNormal = false) :
    seqStmt s1 s2 h = s1 h ∧ (seqStmt s1 s2 h).heap = (s1 h).heap := by
  unfold seqStmt
  cases hOut : s1 h with
  | normal _ =>
    rw [hOut] at hEarly
    nomatch hEarly
  | brk _ _    => exact ⟨rfl, rfl⟩
  | cont _ _   => exact ⟨rfl, rfl⟩
  | ret _ _    => exact ⟨rfl, rfl⟩
  | raised _ _ => exact ⟨rfl, rfl⟩

/-- Explicit pre-raise mutation law: mutating `h` via `write` before raising `e`
yields `.raised e (write h)` with post-write heap `write h`. -/
theorem preRaiseWrite_preserved {Val Exc Heap : Type}
    (write : Heap → Heap) (e : Exc) (later : Heap → StmtOut Val Exc Heap)
    (h : Heap) :
    seqStmt
      (seqStmt (fun h0 => .normal (write h0)) (fun h1 => .raised e h1))
      later h = .raised e (write h) :=
  rfl

/-- Associativity of `seqStmt`. -/
theorem seqStmt_assoc {Val Exc Heap : Type}
    (s1 s2 s3 : Heap → StmtOut Val Exc Heap) (h : Heap) :
    seqStmt (seqStmt s1 s2) s3 h = seqStmt s1 (seqStmt s2 s3) h := by
  unfold seqStmt
  cases s1 h <;> rfl

/-- Exception handler combinator feeding the post-mutation heap `h1` at the
point of `.raised e h1` into `handler e h1`. -/
@[expose] def catchStmt {Val Exc Heap : Type}
    (body : Heap → StmtOut Val Exc Heap)
    (handler : Exc → Heap → StmtOut Val Exc Heap) (h : Heap) :
    StmtOut Val Exc Heap :=
  match body h with
  | .normal h1   => .normal h1
  | .brk d h1    => .brk d h1
  | .cont d h1   => .cont d h1
  | .ret v h1    => .ret v h1
  | .raised e h1 => handler e h1

/-- Combine `bodyOut` with `finOut`: normal `finally` completion resumes
`bodyOut` carrying `finOut`'s updated heap, whereas abnormal `finally` exit
(`brk`, `cont`, `ret`, `raised`) overrides `bodyOut`. -/
@[expose] def applyFinallyOutcome {Val Exc Heap : Type}
    (bodyOut finOut : StmtOut Val Exc Heap) : StmtOut Val Exc Heap :=
  match finOut with
  | .normal hF   => bodyOut.withHeap hF
  | .brk d hF    => .brk d hF
  | .cont d hF   => .cont d hF
  | .ret v hF    => .ret v hF
  | .raised e hF => .raised e hF

/-- Execute `body h` followed unconditionally by `fin (body h).heap`. -/
@[expose] def runTryFinally {Val Exc Heap : Type}
    (body fin : Heap → StmtOut Val Exc Heap) (h : Heap) :
    StmtOut Val Exc Heap :=
  let bodyOut := body h
  applyFinallyOutcome bodyOut (fin bodyOut.heap)

/-- Override law: whenever `fin` exits abnormally (`ret`, `raised`, `brk`, or
`cont`), `runTryFinally` returns `fin`'s outcome directly, overriding `body`. -/
theorem runTryFinally_override_of_nonNormal {Val Exc Heap : Type}
    (body fin : Heap → StmtOut Val Exc Heap) (h : Heap)
    (hAbn : (fin (body h).heap).isNormal = false) :
    runTryFinally body fin h = fin (body h).heap := by
  unfold runTryFinally applyFinallyOutcome
  dsimp only
  cases hFin : fin (body h).heap with
  | normal _ =>
    rw [hFin] at hAbn
    nomatch hAbn
  | brk _ _    => rfl
  | cont _ _   => rfl
  | ret _ _    => rfl
  | raised _ _ => rfl

/-- Pending-outcome preservation law: whenever `fin (body h).heap = .normal hF`,
`runTryFinally` preserves `body h`'s control-flow tag and payload while updating
the carried heap to `hF`. -/
theorem runTryFinally_normal_preserves_pending {Val Exc Heap : Type}
    (body fin : Heap → StmtOut Val Exc Heap) (h hF : Heap)
    (hNorm : fin (body h).heap = .normal hF) :
    runTryFinally body fin h = (body h).withHeap hF := by
  unfold runTryFinally
  dsimp only
  rw [hNorm]
  rfl

/-- Exact post-`finally` heap identity across all 25 `(body, fin)` outcome
combinations. -/
theorem runTryFinally_heap_eq {Val Exc Heap : Type}
    (body fin : Heap → StmtOut Val Exc Heap) (h : Heap) :
    (runTryFinally body fin h).heap = (fin (body h).heap).heap := by
  unfold runTryFinally applyFinallyOutcome
  dsimp only
  cases fin (body h).heap with
  | normal hF   => exact stmtOut_withHeap_heap (body h) hF
  | brk _ _     => rfl
  | cont _ _    => rfl
  | ret _ _     => rfl
  | raised _ _  => rfl

/-- Universal `finally` cleanup invariant: if `fin` establishes `P` on every
normal exit and no abnormal override from `fin` bypasses `P`, then every exit
from `runTryFinally body fin h` satisfies `P` on its final heap. -/
theorem runTryFinally_cleanup_invariant {Val Exc Heap : Type}
    (P : Heap → Prop)
    (body fin : Heap → StmtOut Val Exc Heap)
    (hNorm : ∀ h0 hF, fin h0 = .normal hF → P hF)
    (hNoBypass : ∀ h0, (fin h0).isNormal = false → P (fin h0).heap)
    (h : Heap) :
    P (runTryFinally body fin h).heap := by
  rw [runTryFinally_heap_eq]
  cases hFin : fin (body h).heap with
  | normal hF => exact hNorm (body h).heap hF hFin
  | brk d hF =>
    have hAbn : (fin (body h).heap).isNormal = false := by rw [hFin]; rfl
    have hP := hNoBypass (body h).heap hAbn
    rw [hFin] at hP
    exact hP
  | cont d hF =>
    have hAbn : (fin (body h).heap).isNormal = false := by rw [hFin]; rfl
    have hP := hNoBypass (body h).heap hAbn
    rw [hFin] at hP
    exact hP
  | ret v hF =>
    have hAbn : (fin (body h).heap).isNormal = false := by rw [hFin]; rfl
    have hP := hNoBypass (body h).heap hAbn
    rw [hFin] at hP
    exact hP
  | raised e hF =>
    have hAbn : (fin (body h).heap).isNormal = false := by rw [hFin]; rfl
    have hP := hNoBypass (body h).heap hAbn
    rw [hFin] at hP
    exact hP

/-- Deferred action transformer over `(activePanic : Option Exc, Heap)`. -/
abbrev DeferAction (Exc Heap : Type) := Option Exc → Heap → Option Exc × Heap

/-- Drain `defers` in LIFO order (list head = most-recently pushed `defer` runs
first) via `List.foldr` state-transformer composition (`0` `._unsafe_rec`). -/
@[expose] def drainLifoDefers {Exc Heap : Type}
    (defers : List (DeferAction Exc Heap))
    (pending : Option Exc) (h : Heap) : Option Exc × Heap :=
  List.foldr
    (fun (d : DeferAction Exc Heap)
         (cont : Option Exc → Heap → Option Exc × Heap)
         (curExc : Option Exc) (curH : Heap) =>
      let next := d curExc curH
      cont next.1 next.2)
    (fun curExc curH => (curExc, curH))
    defers pending h

/-- Ordinary non-recovering deferred cleanup step preserving `pending`. -/
@[expose] def plainDefer {Exc Heap : Type} (cleanup : Heap → Heap) :
    DeferAction Exc Heap :=
  fun pending h => (pending, cleanup h)

/-- Go-style `recover` deferred step: catches an active `some e` panic into
`none` while running `onRecover e h`, and acts as a no-op when `pending = none`.
-/
@[expose] def recoverRaised {Exc Heap : Type}
    (onRecover : Exc → Heap → Heap) : DeferAction Exc Heap :=
  fun pending h =>
    match pending with
    | none   => (none, h)
    | some e => (none, onRecover e h)

/-- Finalize a function body outcome by draining `defers` in LIFO order,
converting a recovered `.raised` panic into `.ret recoverRet`. -/
@[expose] def finalizeWithDefers {Val Exc Heap : Type}
    (bodyOut : StmtOut Val Exc Heap)
    (defers : List (DeferAction Exc Heap))
    (recoverRet : Val) : StmtOut Val Exc Heap :=
  match bodyOut with
  | .raised e h =>
    let res := drainLifoDefers defers (some e) h
    match res.1 with
    | none    => .ret recoverRet res.2
    | some e' => .raised e' res.2
  | .normal h =>
    let res := drainLifoDefers defers none h
    match res.1 with
    | none    => .normal res.2
    | some e' => .raised e' res.2
  | .brk d h =>
    let res := drainLifoDefers defers none h
    match res.1 with
    | none    => .brk d res.2
    | some e' => .raised e' res.2
  | .cont d h =>
    let res := drainLifoDefers defers none h
    match res.1 with
    | none    => .cont d res.2
    | some e' => .raised e' res.2
  | .ret v h =>
    let res := drainLifoDefers defers none h
    match res.1 with
    | none    => .ret v res.2
    | some e' => .raised e' res.2

theorem drainLifoDefers_cons {Exc Heap : Type}
    (d : DeferAction Exc Heap) (rest : List (DeferAction Exc Heap))
    (pending : Option Exc) (h : Heap) :
    drainLifoDefers (d :: rest) pending h =
      drainLifoDefers rest (d pending h).1 (d pending h).2 :=
  rfl

theorem recoverRaised_catches_some {Exc Heap : Type}
    (onRecover : Exc → Heap → Heap) (e : Exc) (h : Heap) :
    recoverRaised onRecover (some e) h = (none, onRecover e h) :=
  rfl

/-! ## 3. Cooperative Suspension Havoc & `TerminalOutcome` Bridge -/

/-- Frame-havoc relation across a cooperative suspension or re-entrant callback
boundary: pinned cells (`pinned c = true`) retain their exact values, while
unpinned cells (`pinned c = false`) may change arbitrarily. -/
@[expose] def havocUnpinnedFrame {Val Heap : Type}
    (pinned : Nat → Bool) (readCell : Heap → Nat → Val)
    (h h' : Heap) : Prop :=
  ∀ c : Nat, pinned c = true → readCell h' c = readCell h c

/-- Multi-suspension chain `h ↦ h₁ ↦ ... ↦ hₙ` (`List.foldr`,
`0` `._unsafe_rec`). -/
@[expose] def havocSuspensionChain {Val Heap : Type}
    (pinned : Nat → Bool) (readCell : Heap → Nat → Val)
    (hStart : Heap) (hops : List Heap) : Prop :=
  (List.foldr
    (fun (hNext : Heap) (cont : Heap → Prop) (hPrev : Heap) =>
      havocUnpinnedFrame pinned readCell hPrev hNext ∧ cont hNext)
    (fun _ => True)
    hops) hStart

theorem havocUnpinnedFrame_refl {Val Heap : Type}
    (pinned : Nat → Bool) (readCell : Heap → Nat → Val) (h : Heap) :
    havocUnpinnedFrame pinned readCell h h :=
  fun _ _ => rfl

theorem havocUnpinnedFrame_trans {Val Heap : Type}
    {pinned : Nat → Bool} {readCell : Heap → Nat → Val} {h1 h2 h3 : Heap}
    (h12 : havocUnpinnedFrame pinned readCell h1 h2)
    (h23 : havocUnpinnedFrame pinned readCell h2 h3) :
    havocUnpinnedFrame pinned readCell h1 h3 :=
  fun c hPin => (h23 c hPin).trans (h12 c hPin)

/-- Pinned-cell invariants survive any finite chain of suspension points. -/
theorem havocChain_preserves_pinned {Val Heap : Type}
    (pinned : Nat → Bool) (readCell : Heap → Nat → Val) :
    ∀ (hops : List Heap) (hStart hEnd : Heap),
      havocSuspensionChain pinned readCell hStart (hops ++ [hEnd]) →
      havocUnpinnedFrame pinned readCell hStart hEnd
  | [], _, _, hChain => hChain.1
  | hMid :: rest, _, hEnd, hChain =>
    havocUnpinnedFrame_trans hChain.1
      (havocChain_preserves_pinned pinned readCell rest hMid hEnd hChain.2)

/-- Any predicate `Inv` established on a pinned cell before suspension still
holds after suspension without re-checking. -/
theorem havocUnpinnedFrame_preserves_pinned_inv {Val Heap : Type}
    {pinned : Nat → Bool} {readCell : Heap → Nat → Val} {h h' : Heap}
    {c : Nat} (Inv : Val → Prop)
    (hHavoc : havocUnpinnedFrame pinned readCell h h')
    (hPin : pinned c = true) (hPre : Inv (readCell h c)) :
    Inv (readCell h' c) := by
  rw [hHavoc c hPin]
  exact hPre

/-- Concrete refutation: a guard `readCell h 0 = 1` checked on an unpinned cell
(`pinned 0 = false`) before suspension does NOT persist across a valid
`havocUnpinnedFrame` transition unless re-checked after resumption. -/
theorem unpinned_guard_refuted_across_suspension :
    let pinned := fun c : Nat => !Nat.beq c 0
    let readCell := fun (h : List Nat) (c : Nat) => (listNth h c).getD 0
    let hPre : List Nat := [1, 42]
    let hPost : List Nat := [0, 42]
    pinned 0 = false ∧
    readCell hPre 0 = 1 ∧
    havocUnpinnedFrame pinned readCell hPre hPost ∧
    readCell hPost 0 ≠ 1 := by
  refine ⟨rfl, rfl, ?_, fun h => Nat.noConfusion h⟩
  intro c hPin
  cases c with
  | zero => nomatch hPin
  | succ _ => rfl

/-- Extract the terminal memory state from `Trusted.Framework.TerminalOutcome`.
-/
@[expose] def terminalOutcomeMem {Ret Mem : Type} :
    TerminalOutcome Ret Mem → Mem
  | .returned _ m => m
  | .unwound m    => m
  | .aborted m    => m

/-- Bridge top-level `StmtOut` to `Trusted.Framework.TerminalOutcome`
(`.normal` returns `defaultRet`, `.ret` returns its value, `.raised` unwinds,
and unmatched `.brk`/`.cont` loop escapes abort). -/
@[expose] def stmtOutToTerminal {Val Exc Heap : Type}
    (defaultRet : Val) (out : StmtOut Val Exc Heap) :
    TerminalOutcome Val Heap :=
  match out with
  | .normal h   => .returned defaultRet h
  | .ret v h    => .returned v h
  | .raised _ h => .unwound h
  | .brk _ h    => .aborted h
  | .cont _ h   => .aborted h

/-- `stmtOutToTerminal` preserves `out.heap` across all five `StmtOut` arms. -/
theorem stmtOutToTerminal_mem_eq {Val Exc Heap : Type}
    (defaultRet : Val) (out : StmtOut Val Exc Heap) :
    terminalOutcomeMem (stmtOutToTerminal defaultRet out) = out.heap := by
  cases out <;> rfl

/-- Loop-closed statements (`isLoopClosed = true`) never map to `.aborted`. -/
theorem stmtOutToTerminal_noAbort_of_loopClosed {Val Exc Heap : Type}
    (defaultRet : Val) (out : StmtOut Val Exc Heap) (h : Heap)
    (hClosed : out.isLoopClosed = true) :
    stmtOutToTerminal defaultRet out ≠ .aborted h := by
  cases out with
  | normal _   => intro hEq; nomatch hEq
  | ret _ _    => intro hEq; nomatch hEq
  | raised _ _ => intro hEq; nomatch hEq
  | brk _ _    => nomatch hClosed
  | cont _ _   => nomatch hClosed

end Anneal.Framework.StructuredOutcome

end
