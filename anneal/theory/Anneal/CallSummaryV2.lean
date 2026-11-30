-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.LoopInvV2

public section

namespace Anneal.CallSummaryV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2

/-!
# Profile v2 Call Summaries (`Anneal.CallSummaryV2`)

A Profile v2 intra-crate call runs in three phases: the caller's `.call`
terminator pushes a callee frame (`evalCallV2`), the callee runs above the
caller's frames, and the callee's `return` pops its frame, deallocates its
locals, and writes the result to the caller's destination
(`evalReturnToCallerV2`). This module lets a proof about the caller treat the
middle phase as a summary of the callee instead of re-executing the callee.

1. **Call and return steps:** `evalStepV2_call_ok` and
   `evalStepV2_returnToCaller_ok` reduce the first and the last phase to the
   facts their trusted definitions check, with the callee's entry frame
   written `calleeFrameV2`.
2. **Callee summaries:** `CalleeReturnsV2` names the checkpoint just before
   the callee's `return`: the callee frame, above the caller's frames, is at a
   `return` terminator holding the result, and deallocating its locals leaves
   memory satisfying a relation `R`. `CallSummaryV2` says that every callee
   execution from its entry frame reaches that checkpoint.
3. **Composition:** `wpUntilV2_call` composes the three phases, so the caller
   steps from its `.call` terminator to its continuation block with the
   destination written and the memory that the callee summary describes.
   `wpUntilV2_call_framed` specializes the result to an immediate destination
   and a callee summary that changes only allocations in a writable set `W`
   (`FramedV2`), such as the allocations behind `&mut` arguments
   (`mutArgAllocV2`): the caller's memory is then unchanged outside `W`, and
   its locals change only in the destination.
4. **Partial correctness:** `CallSummaryWlpV2` is the summary for `WlpV2`
   proofs, which leaves faulting and diverging callee executions
   unconstrained, and `WlpV2.call`/`WlpV2.call_of_summary` compose it with
   the call and return steps.
-/

/-! ## Part I: Call and Return Steps -/

/-- The entry frame of callee `callee` with locals `locals`, returning into
`dst` and continuing at `t`. `evalCallV2` builds it with the locals
`initLocalsLoop calleeBody args 0 calleeBody.locals`. -/
abbrev calleeFrameV2 (callee : DefId) (locals : List LocalSlot) (dst : Place)
    (t : BasicBlockId) : FrameState :=
  { defId := callee, blockIdx := 0, stmtIdx := 0, locals := locals,
    retDst? := some dst, retTarget? := some t }

/-- The parameter types of `calleeBody`. -/
abbrev paramTysV2 (calleeBody : Body) : List MirTy :=
  (calleeBody.locals.drop 1).take calleeBody.argumentCount

/-- A `.call` terminator pushes the callee's entry frame. The hypotheses are
the checks of `evalCallV2`. -/
theorem evalStepV2_call_ok {p : Program} {caller : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {mem mem1 : MemoryState}
    {body calleeBody : Body} {bb : BasicBlock} {callee : DefId}
    {args : List Operand} {dst : Place} {t : BasicBlockId}
    {unwind : UnwindAction} {dstTy retTy : MirTy}
    {typedArgs : List (MirTy × Val)} {locals1 : List LocalSlot}
    {dslot : LocalSlot}
    (hBody : activeFrameBody p caller = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks caller.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements caller.stmtIdx =
      none)
    (hEnd : Nat.beq caller.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .call callee args dst (some t) unwind)
    (hUnwind : ∀ c, unwind ≠ .cleanup c)
    (hDisj : moveDefinitelyDisjoint args dst = true)
    (hNoInPlace : callInPlaceArgsV2 caller.locals args = false)
    (hDstImm : localIsIndirectV2 caller.locals dst.localId = false)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRetTy : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hRetEq : MirTy.beq retTy dstTy = true)
    (hArgs : evalArgOperandsV2 body.locals caller.locals mem args =
      .ok (typedArgs, locals1, mem1))
    (hDstSlot : Trusted.MirSemantics.getElem? locals1 dst.localId =
      some dslot)
    (hDstLive : dslot ≠ .dead)
    (hTyped : typedArgsMatchV2 typedArgs (paramTysV2 calleeBody) = true)
    (hChk : checkArgsMatchV2 (argValues typedArgs) (paramTysV2 calleeBody) =
      true)
    (hRefs : refsValidInMemList mem1 (paramTysV2 calleeBody)
      (argValues typedArgs) = true)
    (hSpans : spansPairwiseDisjoint (valueAccessSpansList mem1
      (paramTysV2 calleeBody) (argValues typedArgs)) = true) :
    evalStepV2 p (mkStateV2 (caller :: rest) cm mem) =
      .step (mkStateV2 (calleeFrameV2 callee
          (initLocalsLoop calleeBody (argValues typedArgs) 0 calleeBody.locals)
          dst t :: { caller with locals := locals1 } :: rest) cm mem1) := by
  unfold evalStepV2
  dsimp only
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  dsimp only
  rw [hEnd, hTerm]
  unfold evalCallV2
  revert hUnwind
  cases unwind with
  | cleanup c => intro hUnwind; exact absurd rfl (hUnwind c)
  | _ =>
    intro _
    dsimp only
    rw [ite_bool_false (b := !moveDefinitelyDisjoint args dst)
      (by rw [hDisj]; rfl),
      ite_bool_false (b := callInPlaceArgsV2 caller.locals args) hNoInPlace,
      ite_bool_false (b := localIsIndirectV2 caller.locals dst.localId)
        hDstImm,
      hDstTy, hCallee]
    dsimp only
    rw [ite_bool_false (b := !bodyCallAdmittedV2 calleeBody)
      (by rw [hAdm]; rfl), hRetTy]
    dsimp only
    rw [ite_bool_false (b := !MirTy.beq retTy dstTy) (by rw [hRetEq]; rfl),
      hArgs]
    dsimp only
    rw [hDstSlot]
    revert hDstLive
    cases dslot with
    | dead => intro hDstLive; exact absurd rfl hDstLive
    | _ =>
      intro _
      dsimp only
      rw [ite_bool_false (b := (!typedArgsMatchV2 typedArgs
          (paramTysV2 calleeBody) ||
          !checkArgsMatchV2 (argValues typedArgs) (paramTysV2 calleeBody)))
          (by rw [hTyped, hChk]; rfl),
        ite_bool_false (b := (!refsValidInMemList mem1 (paramTysV2 calleeBody)
          (argValues typedArgs) ||
          !spansPairwiseDisjoint (valueAccessSpansList mem1
            (paramTysV2 calleeBody) (argValues typedArgs))))
          (by rw [hRefs, hSpans]; rfl)]
      rfl

/-- A callee frame `frame` at a `return` terminator returns `r` to the caller
frame `caller`, which is at the `.call` terminator that pushed it, with the
write of `r` to the destination left as a `match`: the step faults if the
write faults. `evalStepV2_returnToCaller_ok` is the successful case. The
hypotheses are the other checks of `evalReturnToCallerV2`. -/
theorem evalStepV2_returnToCaller {p : Program}
    {frame caller : FrameState} {rest : List FrameState} {cm : CallerMemory}
    {mem mem1 : MemoryState} {body callerBody : Body}
    {bb callerBb : BasicBlock} {retTy dstTy : MirTy} {r : Val} {dst : Place}
    {t : BasicBlockId} {callee : DefId}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some r)))
    (hDealloc : deallocateFrameLocalsV2 mem frame.locals = .ok mem1)
    (hRefs : refsValidInMem mem1 retTy r = true)
    (hSpans : spansPairwiseDisjoint (valueAccessSpans mem1 retTy r) = true)
    (hRetDst : frame.retDst? = some dst)
    (hRetTarget : frame.retTarget? = some t)
    (hCallerBody : activeFrameBody p caller = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true) :
    evalStepV2 p (mkStateV2 (frame :: caller :: rest) cm mem) =
      match writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy r with
      | .error k => .fault k
      | .ok (locals2, mem2) =>
        .step (mkStateV2 (frameAtHeadV2 caller t locals2 :: rest) cm mem2) := by
  unfold evalStepV2
  dsimp only
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  dsimp only
  rw [hEnd, hTerm]
  dsimp only
  unfold evalReturnToCallerV2
  rw [ite_bool_false hCleanup, hRetTy]
  dsimp only
  rw [hRetSlot]
  dsimp only
  rw [hDealloc]
  dsimp only
  rw [ite_bool_false (b := (!refsValidInMem mem1 retTy r ||
      !spansPairwiseDisjoint (valueAccessSpans mem1 retTy r)))
      (by rw [hRefs, hSpans]; rfl), hRetDst, hRetTarget]
  dsimp only
  rw [hCallerBody]
  dsimp only
  rw [hCallerBB]
  dsimp only
  rw [hCallerTerm]
  dsimp only
  rw [hDstTy]
  dsimp only
  rw [ite_bool_false (b := (!Nat.beq caller.stmtIdx
      callerBb.statements.length || !dst.projection.isEmpty))
      (by rw [hCallerEnd, hProj]; rfl)]
  rfl

/-- A callee frame `frame` at a `return` terminator returns `r` to the caller
frame `caller`, which is at the `.call` terminator that pushed it: the callee's
locals are deallocated, `r` is written to the destination, and the caller
continues at the first statement of the continuation block. The hypotheses
are the checks of `evalReturnToCallerV2`. -/
theorem evalStepV2_returnToCaller_ok {p : Program}
    {frame caller : FrameState} {rest : List FrameState} {cm : CallerMemory}
    {mem mem1 mem2 : MemoryState} {body callerBody : Body}
    {bb callerBb : BasicBlock} {retTy dstTy : MirTy} {r : Val} {dst : Place}
    {t : BasicBlockId} {locals2 : List LocalSlot} {callee : DefId}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some r)))
    (hDealloc : deallocateFrameLocalsV2 mem frame.locals = .ok mem1)
    (hRefs : refsValidInMem mem1 retTy r = true)
    (hSpans : spansPairwiseDisjoint (valueAccessSpans mem1 retTy r) = true)
    (hRetDst : frame.retDst? = some dst)
    (hRetTarget : frame.retTarget? = some t)
    (hCallerBody : activeFrameBody p caller = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true)
    (hWrite : writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy r =
      .ok (locals2, mem2)) :
    evalStepV2 p (mkStateV2 (frame :: caller :: rest) cm mem) =
      .step (mkStateV2 (frameAtHeadV2 caller t locals2 :: rest) cm mem2) := by
  unfold evalStepV2
  dsimp only
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  dsimp only
  rw [hEnd, hTerm]
  dsimp only
  unfold evalReturnToCallerV2
  rw [ite_bool_false hCleanup, hRetTy]
  dsimp only
  rw [hRetSlot]
  dsimp only
  rw [hDealloc]
  dsimp only
  rw [ite_bool_false (b := (!refsValidInMem mem1 retTy r ||
      !spansPairwiseDisjoint (valueAccessSpans mem1 retTy r)))
      (by rw [hRefs, hSpans]; rfl), hRetDst, hRetTarget]
  dsimp only
  rw [hCallerBody]
  dsimp only
  rw [hCallerBB]
  dsimp only
  rw [hCallerTerm]
  dsimp only
  rw [hDstTy]
  dsimp only
  rw [ite_bool_false (b := (!Nat.beq caller.stmtIdx
      callerBb.statements.length || !dst.projection.isEmpty))
      (by rw [hCallerEnd, hProj]; rfl), hWrite]
  rfl

/-! ## Part II: Callee Summaries -/

/-- Checkpoint just before callee `callee` returns into `dst` and continues at
`t`, above the caller frames `stack`: the callee frame is at a `return`
terminator of its body, holds the result `r` in `_0`, and deallocating its
locals succeeds with memory `memD` in which `r` passes the return checks, and
`R r memD` holds. -/
@[expose] def CalleeReturnsV2 (p : Program) (callee : DefId) (dst : Place)
    (t : BasicBlockId) (stack : List FrameState) (cm : CallerMemory)
    (R : Val → MemoryState → Prop) (s : State) : Prop :=
  ∃ (frame : FrameState) (body : Body) (bb : BasicBlock) (retTy : MirTy)
    (r : Val) (memD : MemoryState),
    s.frames = frame :: stack ∧ s.callerMem = cm ∧
    frame.retDst? = some dst ∧ frame.retTarget? = some t ∧
    activeFrameBody p frame = some body ∧
    Trusted.MirSemantics.getElem? p.bodies callee = some body ∧
    Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb ∧
    Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none ∧
    Nat.beq frame.stmtIdx bb.statements.length = true ∧
    bb.terminator = .return_ ∧ bb.cleanup = false ∧
    Trusted.MirSemantics.getElem? body.locals 0 = some retTy ∧
    Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some r)) ∧
    deallocateFrameLocalsV2 s.mem frame.locals = .ok memD ∧
    refsValidInMem memD retTy r = true ∧
    spansPairwiseDisjoint (valueAccessSpans memD retTy r) = true ∧
    R r memD

/-- Summary of callee `callee` under precondition `P` and result relation
`Q`: for every argument list `args` and memory `m` with `P args m`, every
execution from the callee's entry frame, above any caller frames `stack`,
reaches the checkpoint `CalleeReturnsV2` with `Q args m`, unless it first
terminates with an outcome satisfying `onDone` (for example an abort) or
faults with a kind satisfying `onFault`. -/
@[expose] def CallSummaryV2 (p : Program) (callee : DefId)
    (P : List Val → MemoryState → Prop)
    (Q : List Val → MemoryState → Val → MemoryState → Prop)
    (onDone : TerminalOut → Prop) (onFault : FaultKind → Prop) : Prop :=
  ∀ (calleeBody : Body) (args : List Val) (m : MemoryState) (dst : Place)
    (t : BasicBlockId) (stack : List FrameState) (cm : CallerMemory),
    Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody →
    P args m →
    ∃ f, wpUntilV2 p (CalleeReturnsV2 p callee dst t stack cm (Q args m))
      onDone onFault f
      (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t :: stack)
        cm m)

/-! ## Part III: Composition -/

/-- Call composition. If the caller's `.call` step pushes the callee's entry
frame (`evalStepV2_call_ok`), the callee reaches its return checkpoint with
result relation `R`, and from every result the destination write succeeds and
the caller's continuation reaches `stop`, then the caller reaches `stop`. -/
theorem wpUntilV2_call {p : Program} {caller caller1 : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {mem mem1 : MemoryState}
    {callee : DefId} {calleeBody callerBody : Body} {callerBb : BasicBlock}
    {args : List Val} {dst : Place} {t : BasicBlockId} {dstTy : MirTy}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction} {R : Val → MemoryState → Prop}
    {stop : State → Prop} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (hCall : evalStepV2 p (mkStateV2 (caller :: rest) cm mem) =
      .step (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t ::
        caller1 :: rest) cm mem1))
    (hCallerBody : activeFrameBody p caller1 = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller1.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller1.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true)
    (hSum : ∃ f, wpUntilV2 p (CalleeReturnsV2 p callee dst t (caller1 :: rest)
        cm R) onDone onFault f
      (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t ::
        caller1 :: rest) cm mem1))
    (hCont : ∀ r memD, R r memD → ∃ locals2 mem2,
      writePlaceV2 callerBody.locals caller1.locals memD dst dstTy r =
        .ok (locals2, mem2) ∧
      ∃ f, wpUntilV2 p stop onDone onFault f
        (mkStateV2 (frameAtHeadV2 caller1 t locals2 :: rest) cm mem2)) :
    ∃ F, wpUntilV2 p stop onDone onFault F
      (mkStateV2 (caller :: rest) cm mem) := by
  let ⟨F, hF⟩ := wpUntilV2_bind_exists (stop := stop) hSum (fun s hs => by
    let ⟨frame, body, bb, retTy, r, memD, hFr, hCm, hDst, hTgt, hBody, _,
      hBB, hStmt, hEnd, hTerm, hCleanup, hRetTy, hRetSlot, hDealloc, hRefs,
      hSpans, hR⟩ := hs
    let ⟨locals2, mem2, hWrite, f, hf⟩ := hCont r memD hR
    have hs' : s = mkStateV2 (frame :: caller1 :: rest) cm s.mem := by
      cases s with
      | mk frames cm' m' =>
        dsimp only at hFr hCm
        subst hFr hCm
        rfl
    rw [hs']
    exact ⟨f + 1, wpUntilV2_step_eq
      (evalStepV2_returnToCaller_ok hBody hBB hStmt hEnd hTerm hCleanup hRetTy
        hRetSlot hDealloc hRefs hSpans hDst hTgt hCallerBody hCallerBB
        hCallerTerm hDstTy hCallerEnd hProj hWrite) hf⟩)
  exact ⟨F + 1, wpUntilV2_step_eq hCall hF⟩

/-- Call composition from a callee summary (`CallSummaryV2`): the callee
summary supplies the callee's run for the arguments that the `.call` step
passes. -/
theorem wpUntilV2_call_of_summary {p : Program} {caller caller1 : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {mem mem1 : MemoryState}
    {callee : DefId} {calleeBody callerBody : Body} {callerBb : BasicBlock}
    {args : List Val} {dst : Place} {t : BasicBlockId} {dstTy : MirTy}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction} {P : List Val → MemoryState → Prop}
    {Q : List Val → MemoryState → Val → MemoryState → Prop}
    {stop : State → Prop} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (hSummary : CallSummaryV2 p callee P Q onDone onFault)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hPre : P args mem1)
    (hCall : evalStepV2 p (mkStateV2 (caller :: rest) cm mem) =
      .step (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t ::
        caller1 :: rest) cm mem1))
    (hCallerBody : activeFrameBody p caller1 = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller1.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller1.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true)
    (hCont : ∀ r memD, Q args mem1 r memD → ∃ locals2 mem2,
      writePlaceV2 callerBody.locals caller1.locals memD dst dstTy r =
        .ok (locals2, mem2) ∧
      ∃ f, wpUntilV2 p stop onDone onFault f
        (mkStateV2 (frameAtHeadV2 caller1 t locals2 :: rest) cm mem2)) :
    ∃ F, wpUntilV2 p stop onDone onFault F
      (mkStateV2 (caller :: rest) cm mem) :=
  wpUntilV2_call hCall hCallerBody hCallerBB hCallerTerm hDstTy hCallerEnd
    hProj (hSummary calleeBody args mem1 dst t (caller1 :: rest) cm hCallee
      hPre) hCont

/-! ## Part IV: Framing -/

/-- `m'` agrees with `m` on every allocation of `m` outside the writable set
`W`. Allocations that `m'` adds (fresh ids) are unconstrained. -/
@[expose] def FramedV2 (W : AllocId → Prop) (m m' : MemoryState) : Prop :=
  ∀ aid a, findAllocation aid m.allocations = some a → ¬ W aid →
    findAllocation aid m'.allocations = some a

/-- The allocations that a call may write through its `&mut` arguments: the
allocation of every mutable reference span of the arguments `args` at
parameter types `paramTys`. A callee that owns or reallocates heap buffers
reachable from its arguments (for example through `&mut Vec<T>`) may also
write those buffers, which a summary adds to its writable set. -/
@[expose] def mutArgAllocV2 (paramTys : List MirTy) (args : List Val)
    (aid : AllocId) : Prop :=
  ∃ off len, (true, aid, off, len) ∈ refAccessSpansList paramTys args

/-- `FramedV2` is reflexive. -/
theorem FramedV2.refl (W : AllocId → Prop) (m : MemoryState) :
    FramedV2 W m m :=
  fun _ _ h _ => h

/-- `FramedV2` composes. -/
theorem FramedV2.trans {W : AllocId → Prop} {m₁ m₂ m₃ : MemoryState}
    (h₁₂ : FramedV2 W m₁ m₂) (h₂₃ : FramedV2 W m₂ m₃) : FramedV2 W m₁ m₃ :=
  fun aid a h hW => h₂₃ aid a (h₁₂ aid a h hW) hW

/-! ### Allocation Lookup After Replacement -/

theorem findAllocation_cons_ne {id : AllocId} {x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId id = false) :
    findAllocation id (x :: xs) = findAllocation id xs := by
  change (if Nat.beq x.allocId id = true then some x
    else findAllocation id xs) = findAllocation id xs
  rw [h]
  rfl

theorem findAllocation_cons_eq {id : AllocId} {x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId id = true) :
    findAllocation id (x :: xs) = some x := by
  change (if Nat.beq x.allocId id = true then some x
    else findAllocation id xs) = some x
  rw [h]
  rfl

theorem replaceAllocation_cons_ne {a' x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId a'.allocId = false) :
    replaceAllocation a' (x :: xs) = x :: replaceAllocation a' xs := by
  change (if Nat.beq x.allocId a'.allocId = true then a' :: xs
    else x :: replaceAllocation a' xs) = x :: replaceAllocation a' xs
  rw [h]
  rfl

theorem replaceAllocation_cons_eq {a' x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId a'.allocId = true) :
    replaceAllocation a' (x :: xs) = a' :: xs := by
  change (if Nat.beq x.allocId a'.allocId = true then a' :: xs
    else x :: replaceAllocation a' xs) = a' :: xs
  rw [h]
  rfl

/-- `findAllocation id` returns an allocation with id `id`. -/
theorem findAllocation_allocId {id : AllocId} :
    ∀ {L : List Allocation} {a : Allocation},
      findAllocation id L = some a → a.allocId = id
  | [], _, h => by cases h
  | x :: xs, a, h => by
    cases hEq : Nat.beq x.allocId id with
    | true =>
      rw [findAllocation_cons_eq hEq] at h
      injection h with h
      rw [← h]
      exact Nat.eq_of_beq_eq_true hEq
    | false =>
      rw [findAllocation_cons_ne hEq] at h
      exact findAllocation_allocId h

/-- Replacing allocation `x` leaves the lookup of every other id unchanged. -/
theorem findAllocation_replace_ne {id : AllocId} {x : Allocation}
    (hNe : Nat.beq x.allocId id = false) :
    ∀ L : List Allocation,
      findAllocation id (replaceAllocation x L) = findAllocation id L
  | [] => rfl
  | y :: ys => by
    cases hY : Nat.beq y.allocId x.allocId with
    | true =>
      rw [replaceAllocation_cons_eq hY]
      have hYid : Nat.beq y.allocId id = false := by
        rw [Nat.eq_of_beq_eq_true hY]
        exact hNe
      rw [findAllocation_cons_ne hNe, findAllocation_cons_ne hYid]
    | false =>
      rw [replaceAllocation_cons_ne hY]
      cases hYi : Nat.beq y.allocId id with
      | true =>
        rw [findAllocation_cons_eq hYi, findAllocation_cons_eq hYi]
      | false =>
        rw [findAllocation_cons_ne hYi, findAllocation_cons_ne hYi]
        exact findAllocation_replace_ne hNe ys

/-- Replacing an allocation that exists makes its id find the replacement. -/
theorem findAllocation_replace_eq {x : Allocation} :
    ∀ {L : List Allocation} {a : Allocation},
      findAllocation x.allocId L = some a →
      findAllocation x.allocId (replaceAllocation x L) = some x
  | [], _, h => by cases h
  | y :: ys, a, h => by
    cases hY : Nat.beq y.allocId x.allocId with
    | true =>
      rw [replaceAllocation_cons_eq hY]
      exact findAllocation_cons_eq (Nat.beq_refl _)
    | false =>
      rw [replaceAllocation_cons_ne hY, findAllocation_cons_ne hY]
      rw [findAllocation_cons_ne hY] at h
      exact findAllocation_replace_eq h

/-- Replacing allocation `x` changes only allocation `x.allocId`. -/
theorem FramedV2.replace (m : MemoryState) (x : Allocation) :
    FramedV2 (fun aid => aid = x.allocId) m
      { m with allocations := replaceAllocation x m.allocations } := by
  intro aid a h hW
  have hNe : Nat.beq x.allocId aid = false := by
    cases hB : Nat.beq x.allocId aid with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hB).symm hW
  exact (findAllocation_replace_ne hNe m.allocations).trans h

/-- An in-bounds index can be updated. -/
theorem setElem?_ne_none_of_getElem? {α : Type} {x y : α} :
    ∀ {l : List α} {i : Nat},
      Trusted.MirSemantics.getElem? l i = some x →
      Trusted.MirSemantics.setElem? l i y ≠ none
  | [], _, h => by cases h
  | _ :: _, 0, _ => by intro h; cases h
  | _ :: xs, i + 1, h => by
    intro hSet
    have ih := setElem?_ne_none_of_getElem? (l := xs) (i := i) (y := y) h
    unfold Trusted.MirSemantics.setElem? at hSet
    cases hRest : Trusted.MirSemantics.setElem? xs i y with
    | none => exact ih hRest
    | some _ => rw [hRest] at hSet; cases hSet

/-- Framed call composition into an immediate destination. If the callee
summary changes only allocations in `W` (relative to the memory `mem1` at
the call) and the destination `dst` is an unprojected immediate local of the
caller, then the caller's continuation starts with locals that differ from
`caller1.locals` only in `dst`, which holds the result, and with memory that
`FramedV2 W` relates to `mem1`. -/
theorem wpUntilV2_call_framed {p : Program} {caller caller1 : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {mem mem1 : MemoryState}
    {callee : DefId} {calleeBody callerBody : Body} {callerBb : BasicBlock}
    {args : List Val} {dst : Place} {t : BasicBlockId} {dstTy : MirTy}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction} {oldOpt : Option Val}
    {W : AllocId → Prop} {R : Val → MemoryState → Prop}
    {stop : State → Prop} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (hCall : evalStepV2 p (mkStateV2 (caller :: rest) cm mem) =
      .step (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t ::
        caller1 :: rest) cm mem1))
    (hCallerBody : activeFrameBody p caller1 = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller1.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller1.stmtIdx callerBb.statements.length = true)
    (hDst : dst = ⟨dst.localId, []⟩)
    (hDstSlot : Trusted.MirSemantics.getElem? caller1.locals dst.localId =
      some (.immediate oldOpt))
    (hSum : ∃ f, wpUntilV2 p (CalleeReturnsV2 p callee dst t (caller1 :: rest)
        cm R) onDone onFault f
      (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t ::
        caller1 :: rest) cm mem1))
    (hR : ∀ r memD, R r memD →
      checkValV2 r dstTy = true ∧ FramedV2 W mem1 memD)
    (hCont : ∀ r memD locals2, R r memD → FramedV2 W mem1 memD →
      Trusted.MirSemantics.setElem? caller1.locals dst.localId
        (.immediate (some r)) = some locals2 →
      ∃ f, wpUntilV2 p stop onDone onFault f
        (mkStateV2 (frameAtHeadV2 caller1 t locals2 :: rest) cm memD)) :
    ∃ F, wpUntilV2 p stop onDone onFault F
      (mkStateV2 (caller :: rest) cm mem) := by
  have hProj : dst.projection.isEmpty = true := by
    rw [hDst]
    rfl
  refine wpUntilV2_call hCall hCallerBody hCallerBB hCallerTerm hDstTy
    hCallerEnd hProj hSum (fun r memD hRm => ?_)
  let ⟨hChk, hFr⟩ := hR r memD hRm
  cases hSet : Trusted.MirSemantics.setElem? caller1.locals dst.localId
      (.immediate (some r)) with
  | none =>
    exact absurd hSet (setElem?_ne_none_of_getElem? hDstSlot)
  | some locals2 =>
    refine ⟨locals2, memD, ?_, hCont r memD locals2 hRm hFr hSet⟩
    rw [hDst]
    exact writePlaceV2_immediate_ok hChk hDstSlot hSet

/-! ## Part V: Partial-Correctness Call Summaries -/

/-- Partial-correctness summary of callee `callee` under precondition `P` and
result relation `Q`: for every argument list `args` and memory `m` with
`P args m`, every execution from the callee's entry frame, above any caller
frames `stack`, that reaches the callee's `return` reaches it at the
checkpoint `CalleeReturnsV2` with `Q args m`, and every execution that
terminates first does so with an outcome satisfying `post`. Executions that
fault or diverge are unconstrained. -/
@[expose] def CallSummaryWlpV2 (p : Program) (callee : DefId)
    (P : List Val → MemoryState → Prop)
    (Q : List Val → MemoryState → Val → MemoryState → Prop)
    (post : TerminalOut → Prop) : Prop :=
  ∀ (calleeBody : Body) (args : List Val) (m : MemoryState) (dst : Place)
    (t : BasicBlockId) (stack : List FrameState) (cm : CallerMemory),
    Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody →
    P args m →
    WlpV2 p (CalleeReturnsV2 p callee dst t stack cm (Q args m)) post
      (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t :: stack)
        cm m)

/-- Partial-correctness call composition. If the caller's `.call` step pushes
the callee's entry frame and every callee execution that returns reaches the
checkpoint `CalleeReturnsV2` with result relation `R`, and the caller's
continuation satisfies `WlpV2` after every successful destination write,
then the caller satisfies `WlpV2`. A destination write that faults needs no
proof. -/
theorem WlpV2.call {p : Program} {caller caller1 : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {mem mem1 : MemoryState}
    {callee : DefId} {calleeBody callerBody : Body} {callerBb : BasicBlock}
    {args : List Val} {dst : Place} {t : BasicBlockId} {dstTy : MirTy}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction} {R : Val → MemoryState → Prop}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hCall : evalStepV2 p (mkStateV2 (caller :: rest) cm mem) =
      .step (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t ::
        caller1 :: rest) cm mem1))
    (hCallerBody : activeFrameBody p caller1 = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller1.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller1.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true)
    (hSum : WlpV2 p (CalleeReturnsV2 p callee dst t (caller1 :: rest) cm R)
      post (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t ::
        caller1 :: rest) cm mem1))
    (hCont : ∀ r memD locals2 mem2, R r memD →
      writePlaceV2 callerBody.locals caller1.locals memD dst dstTy r =
        .ok (locals2, mem2) →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 caller1 t locals2 :: rest) cm mem2)) :
    WlpV2 p stop post (mkStateV2 (caller :: rest) cm mem) := by
  refine WlpV2.step_eq hCall (WlpV2.bind hSum (fun s hs => ?_))
  let ⟨frame, body, bb, retTy, r, memD, hFr, hCm, hDst, hTgt, hBody, _,
    hBB, hStmt, hEnd, hTerm, hCleanup, hRetTy, hRetSlot, hDealloc, hRefs,
    hSpans, hR⟩ := hs
  have hs' : s = mkStateV2 (frame :: caller1 :: rest) cm s.mem := by
    cases s with
    | mk frames cm' m' =>
      dsimp only at hFr hCm
      subst hFr hCm
      rfl
  rw [hs']
  have hRet := evalStepV2_returnToCaller (rest := rest) (cm := cm) hBody hBB
    hStmt hEnd hTerm hCleanup hRetTy hRetSlot hDealloc hRefs hSpans hDst hTgt
    hCallerBody hCallerBB hCallerTerm hDstTy hCallerEnd hProj
  cases hW : writePlaceV2 callerBody.locals caller1.locals memD dst dstTy r with
  | error k =>
    rw [hW] at hRet
    exact WlpV2.fault_eq hRet
  | ok res =>
    rw [hW] at hRet
    exact WlpV2.step_eq hRet (hCont r memD res.1 res.2 hR hW)

/-- Partial-correctness call composition from a callee summary
(`CallSummaryWlpV2`). -/
theorem WlpV2.call_of_summary {p : Program} {caller caller1 : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {mem mem1 : MemoryState}
    {callee : DefId} {calleeBody callerBody : Body} {callerBb : BasicBlock}
    {args : List Val} {dst : Place} {t : BasicBlockId} {dstTy : MirTy}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction} {P : List Val → MemoryState → Prop}
    {Q : List Val → MemoryState → Val → MemoryState → Prop}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hSummary : CallSummaryWlpV2 p callee P Q post)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hPre : P args mem1)
    (hCall : evalStepV2 p (mkStateV2 (caller :: rest) cm mem) =
      .step (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t ::
        caller1 :: rest) cm mem1))
    (hCallerBody : activeFrameBody p caller1 = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller1.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller1.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true)
    (hCont : ∀ r memD locals2 mem2, Q args mem1 r memD →
      writePlaceV2 callerBody.locals caller1.locals memD dst dstTy r =
        .ok (locals2, mem2) →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 caller1 t locals2 :: rest) cm mem2)) :
    WlpV2 p stop post (mkStateV2 (caller :: rest) cm mem) :=
  WlpV2.call hCall hCallerBody hCallerBB hCallerTerm hDstTy hCallerEnd hProj
    (hSummary calleeBody args mem1 dst t (caller1 :: rest) cm hCallee hPre)
    hCont

end Anneal.CallSummaryV2

end
