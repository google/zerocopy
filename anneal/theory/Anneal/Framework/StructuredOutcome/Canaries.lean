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
public import Anneal.Framework.StructuredOutcome

public section

/-!
# Positive and Negative Canaries (`Anneal.Framework.StructuredOutcome.Canaries`)

Exercises every operational law and negative soundness counterexample in
`Anneal.Framework.StructuredOutcome`:

1. **Non-Rollback Early Exit & `catchStmt` Canaries:** Verifies pre-raise heap
   mutations survive `.raised` into `catchStmt` and `TerminalOutcome.unwound`
   rather than rolling back to the pre-block heap.
2. **`runTryFinally` Override, Pending-Preservation, and Universal Cleanup
   Invariant Canaries:** Exercises `try`-return + `finally` heap mutation,
   `try`-raise + `finally` normal cleanup, `finally` return/raise override of
   a pending exception, and universal lock-release invariant `lockHeld = false`.
3. **Go-Style LIFO `drainLifoDefers` + `recoverRaised` Canaries:** Verifies LIFO
   execution order (distinguishing LIFO from FIFO) and deferred panic recovery
   followed by earlier-pushed cleanup defers.
4. **Multi-Suspension `havocUnpinnedFrame` & Post-Resumption Guard Canaries:**
   Verifies 3-hop suspension transitivity on pinned slots, unpinned TOCTOU
   refutation, and restored safety when re-checking after resumption.
-/

namespace Anneal.Framework.StructuredOutcome.Canaries

open Trusted.Framework Anneal.InitLemmas
open Anneal.Framework.StructuredOutcome

/-! ## 1. Non-Rollback `seqStmt`, `catchStmt`, and `runTryFinally` Canaries -/

/-- Demo state pairing an integer accumulator `acc` with a boolean `lockHeld`
cleanup flag. -/
structure DemoHeap where
  acc      : Nat
  lockHeld : Bool

/-- Positive & negative `try`/`catch`/`finally` scenarios:
- `try { acc += 5; raise 1 } finally { acc += 10 }` unwinds as `.raised 1` with
  `acc = 15` (preserving pre-raise `+ 5` AND running `finally` `+ 10`);
- `try { acc += 5; return acc } finally { acc += 10 }` returns value `5`
  evaluated before `finally` while carrying updated heap `acc = 15`;
- `try { raise 1 } finally { return 99 }` overrides the pending exception with
  `.ret 99`;
- `try { return 7 } finally { raise 2 }` overrides the pending return with
  `.raised 2`. -/
theorem canary_try_finally_matrix :
    let h0 : DemoHeap := { acc := 0, lockHeld := true }
    let bodyRaise : DemoHeap → StmtOut Nat Nat DemoHeap :=
      seqStmt (fun h => .normal { h with acc := h.acc + 5 })
              (fun h => .raised 1 h)
    let bodyRet : DemoHeap → StmtOut Nat Nat DemoHeap :=
      seqStmt (fun h => .normal { h with acc := h.acc + 5 })
              (fun h => .ret h.acc h)
    let finAdd10 : DemoHeap → StmtOut Nat Nat DemoHeap :=
      fun h => .normal { h with acc := h.acc + 10, lockHeld := false }
    let finOverrideRet : DemoHeap → StmtOut Nat Nat DemoHeap :=
      fun h => .ret 99 { h with lockHeld := false }
    let finOverrideRaise : DemoHeap → StmtOut Nat Nat DemoHeap :=
      fun h => .raised 2 { h with lockHeld := false }
    runTryFinally bodyRaise finAdd10 h0 =
      .raised 1 { acc := 15, lockHeld := false } ∧
    runTryFinally bodyRet finAdd10 h0 =
      .ret 5 { acc := 15, lockHeld := false } ∧
    runTryFinally bodyRaise finOverrideRet h0 =
      .ret 99 { acc := 5, lockHeld := false } ∧
    runTryFinally bodyRet finOverrideRaise h0 =
      .raised 2 { acc := 5, lockHeld := false } ∧
    catchStmt (runTryFinally bodyRaise finAdd10)
      (fun tag h => .ret (tag + h.acc) h) h0 =
      .ret 16 { acc := 15, lockHeld := false } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Universal cleanup invariant canary: for ANY `body` (whether normal, `brk`,
`cont`, `ret`, or `raised`), wrapping `body` in `finReleaseLock` guarantees
`lockHeld = false` in the resulting `TerminalOutcome` memory! -/
theorem canary_universal_lock_release_in_terminal
    (body : DemoHeap → StmtOut Nat Nat DemoHeap) (h : DemoHeap) :
    (terminalOutcomeMem
      (stmtOutToTerminal 0
        (runTryFinally body
          (fun h0 => .normal { h0 with lockHeld := false }) h))).lockHeld =
      false := by
  rw [stmtOutToTerminal_mem_eq]
  exact runTryFinally_cleanup_invariant
    (fun hFinal => hFinal.lockHeld = false)
    body
    (fun h0 => .normal { h0 with lockHeld := false })
    (fun _ _ hEq => by injection hEq with hF; rw [← hF])
    (fun _ hAbn => Bool.noConfusion hAbn)
    h

/-- Negative canary: an abnormal `finally` override that skips releasing
`lockHeld` violates `lockHeld = false`, confirming the necessity of
`hNoBypass` in `runTryFinally_cleanup_invariant`. -/
theorem canary_bypassing_finally_override_leaks_lock :
    let h0 : DemoHeap := { acc := 0, lockHeld := true }
    let body : DemoHeap → StmtOut Nat Nat DemoHeap := fun h => .normal h
    let buggyFin : DemoHeap → StmtOut Nat Nat DemoHeap := fun h => .ret 0 h
    (runTryFinally body buggyFin h0).heap.lockHeld = true :=
  rfl

/-! ## 2. Go-Style LIFO `drainLifoDefers` + `recoverRaised` Canaries -/

/-- Canary verifying LIFO execution order (`d2` pushed after `d1` runs before
`d1`: `(1 + 1) + 3 = 5`, whereas FIFO would compute `(1 + 3) + (1 + 3) = 8`) and
deferred panic recovery preserving both pre-panic writes and earlier-pushed
cleanup defers. -/
theorem canary_lifo_defers_and_recover :
    let dFirst : DeferAction Nat Nat := plainDefer (fun x => x + 3)
    let dSecond : DeferAction Nat Nat := plainDefer (fun x => x + x)
    let dRec : DeferAction Nat Nat := recoverRaised (fun tag x => x + tag)
    -- Stack `[dSecond, dFirst]` runs `dSecond` (`x + x`) then `dFirst` (`+ 3`):
    drainLifoDefers [dSecond, dFirst] none 1 = (none, 5) ∧
    -- Panic `10` with pre-panic heap `4`, LIFO stack `[dRec, dFirst]`:
    -- `dRec` catches `10` (`4 + 10 = 14`), then `dFirst` adds `3` (`17`),
    -- converting `.raised 10 4` into `.ret 99 17`!
    finalizeWithDefers (.raised 10 4 : StmtOut Nat Nat Nat)
      [dRec, dFirst] 99 = .ret 99 17 ∧
    -- Without `recoverRaised`, `.raised 10 4` still runs LIFO defers
    -- (`4 + 4 + 3 = 11`) and remains `.raised 10 11`!
    finalizeWithDefers (.raised 10 4 : StmtOut Nat Nat Nat)
      [dSecond, dFirst] 99 = .raised 10 11 :=
  ⟨rfl, rfl, rfl⟩

/-! ## 3. Multi-Suspension `havocUnpinnedFrame` & Re-Check Canaries -/

/-- Canary: a pinned capability slot (`c = 1`) preserves `val = 42` across a
two-suspension `havocSuspensionChain`, while re-checking an unpinned permission
slot (`c = 0`) after resumption guarantees post-suspension authorization. -/
theorem canary_multi_suspension_pinned_and_recheck
    (h0 h1 h2 : List Nat)
    (hChain :
      havocSuspensionChain (fun c => Nat.beq c 1)
        (fun h c => (listNth h c).getD 0) h0 [h1, h2])
    (hPinInit : (listNth h0 1).getD 0 = 42)
    (hRecheckAfter : Nat.beq ((listNth h2 0).getD 0) 1 = true) :
    (listNth h2 1).getD 0 = 42 ∧
    (listNth h2 0).getD 0 = 1 := by
  have hHavoc02 :
      havocUnpinnedFrame (fun c => Nat.beq c 1)
        (fun h c => (listNth h c).getD 0) h0 h2 :=
    havocChain_preserves_pinned
      (fun c => Nat.beq c 1) (fun h c => (listNth h c).getD 0)
      [h1] h0 h2 hChain
  exact ⟨havocUnpinnedFrame_preserves_pinned_inv (c := 1)
          (fun v => v = 42) hHavoc02 rfl hPinInit,
         nat_eq_of_beq hRecheckAfter⟩

/-- Canary: loop-closed `StmtOut` outcomes lower to `TerminalOutcome` without
ever producing `.aborted`. -/
theorem canary_loopClosed_terminal_bridge :
    let out1 : StmtOut Nat Nat Nat := .normal 7
    let out2 : StmtOut Nat Nat Nat := .raised 3 9
    stmtOutToTerminal 0 out1 = .returned 0 7 ∧
    stmtOutToTerminal 0 out2 = .unwound 9 ∧
    stmtOutToTerminal 0 out2 ≠ .aborted 9 :=
  ⟨rfl, rfl, stmtOutToTerminal_noAbort_of_loopClosed 0 (.raised 3 9) 9 rfl⟩

end Anneal.Framework.StructuredOutcome.Canaries

end
