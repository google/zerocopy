-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.CallSummaryV2

public section

namespace Anneal.WlpStepV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-!
# Partial-Correctness Step Rules for Profile v2 (`Anneal.WlpStepV2`)

A partial-correctness proof (`WlpV2`) never has to show that a step succeeds:
a step that faults satisfies `WlpV2` outright. The rules below therefore
state each kind of Profile v2 step in "inversion" form: the continuation is
required only for the intermediate results that a successful step actually
produces. A proof can then step through code whose values it does not track,
such as reads from caller memory, by naming the results instead of computing
them.

Every rule applies to the active frame `frame` above any caller frames
`callers`, and takes the body, block, and position lookups of `frame`.

The return half of a call has a partial-correctness checkpoint of its own:
`CalleeAtReturnV2` is the callee at its `return` with the result relation
holding for every memory that a successful deallocation produces, without
requiring that deallocation to succeed. `CallSummaryAtV2` is the summary
built on it, and `WlpV2.returnToAt` the matching return rule.
-/

/-! ## Generic Step and Frame Helpers -/

/-- `WlpV2` from one step: the continuation of every successor, the
postcondition of every outcome, and nothing for a fault. -/
theorem WlpV2.of_step {p : Program} {stop : State → Prop}
    {post : TerminalOut → Prop} {s : State}
    (h : match evalStepV2 p s with
      | .step s' => WlpV2 p stop post s'
      | .done out => post out
      | .fault _ => True) :
    WlpV2 p stop post s := by
  revert h
  cases hEv : evalStepV2 p s with
  | step s' => exact WlpV2.step_eq hEv
  | done out => exact WlpV2.done_eq hEv
  | fault k => exact fun _ => WlpV2.fault_eq hEv

theorem attachCallers_fault (callers : List FrameState) (k : FaultKind) :
    attachCallers callers (.fault k) = .fault k := by
  cases callers with
  | nil => rfl
  | cons _ _ => rfl

theorem attachCallers_done (callers : List FrameState) (out : TerminalOut) :
    attachCallers callers (.done out) = .done out := by
  cases callers with
  | nil => rfl
  | cons _ _ => rfl

/-- A terminator that neither calls nor returns runs on the active frame
alone, above any caller frames. -/
theorem evalStepV2_term_frame {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hLocal : isFrameLocalTerminatorV2 bb.terminator = true) :
    evalStepV2 p (mkStateV2 (frame :: callers) cm m) =
      attachCallers callers (evalTerminatorV2 body bb frame m cm
        p.panicStrategy p.hasLocalPanicHandler p.overflowChecks) := by
  unfold evalStepV2
  dsimp only
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  dsimp only
  rw [hEnd]
  revert hLocal
  cases bb.terminator with
  | goto _ | switchInt _ _ | unreachable | unwindResume
  | assert _ _ _ _ _ | coreCall _ _ _ _ _ | sysrootCall _ _ _ _ _
  | drop _ _ _ | unsupported => intro _; rfl
  | _ => intro hLocal; cases hLocal

/-- `jumpToBlock` of a frame above caller frames. -/
theorem attachCallers_jump (callers : List FrameState) (frame : FrameState)
    (m : MemoryState) (cm : CallerMemory) (t : BasicBlockId) :
    attachCallers callers (jumpToBlock frame m cm t) =
      .step (mkStateV2 (frameAtHeadV2 frame t frame.locals :: callers) cm m) :=
  attachCallers_step callers _

/-! ## Statements -/

/-- `assign`: for every successful rvalue evaluation and destination write,
the continuation at the next statement. -/
theorem WlpV2.assign {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {dst : Place} {rv : Rvalue} {ty : MirTy}
    {dest : PlaceDestV2} {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign dst rv))
    (hTy : placeStaticTyV2 body.locals dst = some ty)
    (hDest : resolvePlaceDestV2 body.locals frame.locals m dst ty = .ok dest)
    (hK : ∀ v l1 m1 l2 m2,
      evalRvalueV2 body.locals frame.locals m ty rv = .ok (v, l1, m1) →
      writePlaceDestV2 l1 m1 dest ty v = .ok (l2, m2) →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l2 :: callers) cm m2)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_stmt_frame hBody hBB hStmt]
  unfold evalStatementV2
  dsimp only
  rw [hTy]
  dsimp only
  rw [hDest]
  dsimp only
  cases hR : evalRvalueV2 body.locals frame.locals m ty rv with
  | error k =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | ok res =>
    dsimp only
    cases hW : writePlaceDestV2 res.2.1 res.2.2 dest ty res.1 with
    | error k =>
      dsimp only
      rw [attachCallers_fault]
      exact True.intro
    | ok res2 =>
      dsimp only
      cases checkAssignCopyHazardV2 body.locals frame.locals m dest ty rv with
      | error k =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | ok _ =>
        dsimp only
        rw [attachCallers_step]
        exact hK res.1 res.2.1 res.2.2 res2.1 res2.2 hR hW

/-- An unprojected `assign`: the destination is `.local lid`. -/
theorem WlpV2.assign_local {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {lid : LocalId} {rv : Rvalue} {ty : MirTy}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨lid, []⟩ rv))
    (hTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty)
    (hK : ∀ v l1 m1 l2 m2,
      evalRvalueV2 body.locals frame.locals m ty rv = .ok (v, l1, m1) →
      writePlaceDestV2 l1 m1 (.local lid) ty v = .ok (l2, m2) →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l2 :: callers) cm m2)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) :=
  WlpV2.assign hBody hBB hStmt hTy rfl hK

/-! ## Terminators -/

/-- A core panic trap aborts or faults. -/
theorem evalCorePanicAbort_cases (ps : PanicStrategy) (u : UnwindAction)
    (c : CallerMemory) (h : Bool) :
    evalCorePanicAbort ps u c h = .done (.aborted c) ∨
      ∃ k, evalCorePanicAbort ps u c h = .fault k := by
  unfold evalCorePanicAbort
  cases h <;> first
    | exact Or.inr ⟨_, rfl⟩
    | (cases ps <;> cases u <;> first
        | exact Or.inl rfl
        | exact Or.inr ⟨_, rfl⟩)

private theorem wlp_coreCall_nonSplit {p : Program} {body : Body}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {op : CoreCallOp} {args : List Operand}
    {dst : Place} {t : BasicBlockId} {dstTy : MirTy}
    {stop : State → Prop} {post : TerminalOut → Prop}
    {r1 : List (MirTy × Val) × List LocalSlot × MemoryState}
    (hA : evalArgOperandsV2 body.locals frame.locals m args = .ok r1)
    (hK : ∀ typedArgs l1 m1 res m2 l2 m3,
      evalArgOperandsV2 body.locals frame.locals m args =
        .ok (typedArgs, l1, m1) →
      execCoreCallOpWithMem m1 op typedArgs dstTy = .ok (res, m2) →
      writePlaceV2 body.locals l1 m2 dst dstTy res = .ok (l2, m3) →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 frame t l2 :: callers) cm m3)) :
    (match attachCallers callers
        (match execCoreCallOpWithMem r1.2.2 op r1.1 dstTy with
        | .error k => .fault k
        | .ok (resVal, mem2) =>
          match writePlaceV2 body.locals r1.2.1 mem2 dst dstTy resVal with
          | .error k => .fault k
          | .ok (locals2, mem3) =>
            jumpToBlock { frame with locals := locals2 } mem3 cm t) with
    | .step s' => WlpV2 p stop post s'
    | .done out => post out
    | .fault _ => True) := by
  cases hC : execCoreCallOpWithMem r1.2.2 op r1.1 dstTy with
  | error k =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | ok r2 =>
    dsimp only
    cases hW : writePlaceV2 body.locals r1.2.1 r2.2 dst dstTy r2.1 with
    | error k =>
      dsimp only
      rw [attachCallers_fault]
      exact True.intro
    | ok r3 =>
      dsimp only
      rw [attachCallers_jump]
      exact hK r1.1 r1.2.1 r1.2.2 r2.1 r2.2 r3.1 r3.2 hA hC hW

/-- `coreCall` with a continuation: for every successful argument
evaluation, call evaluation, and destination write, the continuation at the
target block. A contract panic that aborts must satisfy `post`. -/
theorem WlpV2.coreCall {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {op : CoreCallOp} {args : List Operand} {dst : Place}
    {t : BasicBlockId} {unwind : UnwindAction} {dstTy : MirTy}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args dst (some t) unwind)
    (hProj : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some dstTy)
    (hAbort : ∀ c, post (.aborted c))
    (hK : ∀ typedArgs l1 m1 res m2 l2 m3,
      evalArgOperandsV2 body.locals frame.locals m args =
        .ok (typedArgs, l1, m1) →
      execCoreCallOpWithMem m1 op typedArgs dstTy = .ok (res, m2) →
      writePlaceV2 body.locals l1 m2 dst dstTy res = .ok (l2, m3) →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 frame t l2 :: callers) cm m3)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_term_frame hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [ite_bool_false (b := !dst.projection.isEmpty) (by rw [hProj]; rfl),
    hDstTy]
  dsimp only
  cases hA : evalArgOperandsV2 body.locals frame.locals m args with
  | error k =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | ok r1 =>
    dsimp only
    cases hDst : Trusted.MirSemantics.getElem? r1.2.1 dst.localId with
    | none =>
      dsimp only
      rw [attachCallers_fault]
      exact True.intro
    | some slot =>
      cases hDead :
          (match slot with
          | .dead => true
          | .immediate _ | .indirect _ | .partialTuple _ => false) with
      | true =>
        cases slot with
        | dead =>
          dsimp only
          rw [attachCallers_fault]
          exact True.intro
        | immediate _ | indirect _ | partialTuple _ => cases hDead
      | false =>
        refine Eq.mpr (congrArg (fun x =>
            match attachCallers callers x with
            | .step s' => WlpV2 p stop post s'
            | .done out => post out
            | .fault _ => True)
          (by
            cases slot with
            | dead => cases hDead
            | immediate _ | indirect _ | partialTuple _ => rfl)) ?_
        revert hK
        cases op with
        | sliceSplitAt reqMut elem =>
          intro hK
          dsimp only
          cases hS : execSliceSplitAtCall r1.2.2 reqMut elem r1.1 dstTy with
          | ok res m2 =>
            dsimp only
            cases hW : writePlaceV2 body.locals r1.2.1 m2 dst dstTy res with
            | error k =>
              dsimp only
              rw [attachCallers_fault]
              exact True.intro
            | ok r3 =>
              dsimp only
              rw [attachCallers_jump]
              have hCall : execCoreCallOpWithMem r1.2.2
                  (.sliceSplitAt reqMut elem) r1.1 dstTy = .ok (res, m2) := by
                unfold execCoreCallOpWithMem execAllocCoreCall
                  execCoreCallWithMem execCoreContractOp
                dsimp only
                rw [hS]
              exact hK r1.1 r1.2.1 r1.2.2 res m2 r3.1 r3.2 hA hCall hW
          | panicked =>
            dsimp only
            cases evalCorePanicAbort_cases p.panicStrategy unwind
                (extractCallerMemory cm r1.2.2) p.hasLocalPanicHandler with
            | inl hP =>
              rw [hP, attachCallers_done]
              exact hAbort _
            | inr hF =>
              let ⟨k, hF⟩ := hF
              rw [hF, attachCallers_fault]
              exact True.intro
          | fault k =>
            dsimp only
            rw [attachCallers_fault]
            exact True.intro
        | sliceLen | sliceGetUncheckedRangeTo | sliceGetUncheckedRangeFrom
        | sliceGetUncheckedRange | sliceGetUncheckedIndex
        | sliceIndexRange _ _ | sliceIndexRangeFrom _ _ | sliceIsEmpty _
        | numIsMultipleOf _ _ | numNextMultipleOf _ _ | numDivCeil _ _
        | numCheckedAdd _ _ | numCheckedMul _ _ | numCheckedSub _ _
        | numCheckedShl _ _ | numSaturatingAdd _ _ | numWrappingShl _ _
        | numWrappingShr _ _ | numLeadingZeros _ _ | numCountOnes _ _
        | numTrailingZeros _ _ | numNextPowerOfTwo _ _ | numOverflowingAdd _ _
        | numOverflowingSub _ _ | numOverflowingMul _ _ | cmpMin _ _
        | cmpMax _ _ | memReplace _ | memSizeOf _ | optionIsSome _
        | optionIsNone _ | optionTake _ | optionUnwrap _ | defaultVal _
        | refIntPartialEq _ _ _ | unitPartialEq _ | ptrAdd _ _
        | usizeUncheckedSub | intToLeBytes _ _ | intFromLeBytes _ _
        | intToBeBytes _ _ | intFromBeBytes _ _
        | intToNeBytes _ _ | intFromNeBytes _ _
        | arrayEq _ _ | panicAbort | vecNew _ | vecWithCapacity _ | vecLen
        | vecPush | vecResize | vecExtendFromSlice | vecIndex | vecIndexMut
        | vecDeref | vecDerefMut | vecReserve | boxFromVec | boxDeref
        | boxDerefMut | boxClone | boxNew _ | partialEqNe _ =>
          intro hK
          dsimp only
          exact wlp_coreCall_nonSplit hA hK

/-- `t` is the branch target that `evalTerminatorV2` selects for a
`switchInt` on the value `v`. -/
@[expose] def SwitchTargetV2 (v : Val) (targets : SwitchTargets)
    (t : BasicBlockId) : Prop :=
  match v with
  | .scalar sv =>
    evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches =
      .ok t
  | .bool b => evalBoolSwitchBranches b targets.otherwise targets.branches =
      .ok t
  | .char c => evalCharSwitchBranches c targets.otherwise targets.branches =
      .ok t
  | _ => targets.branches = [] ∧ t = targets.otherwise

/-- `switchInt`: for every successful discriminant evaluation and branch
selection, the continuation at the selected block. -/
theorem WlpV2.switchInt {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {discr : Operand} {targets : SwitchTargets}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hK : ∀ v l1 m1 t,
      evalPrimitiveOperandV2 body.locals frame.locals m discr =
        .ok (v, l1, m1) →
      SwitchTargetV2 v targets t →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 frame t l1 :: callers) cm m1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_term_frame hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  cases hD : evalPrimitiveOperandV2 body.locals frame.locals m discr with
  | error k =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | ok r =>
    cases r with
    | mk v r2 =>
      cases r2 with
      | mk l1 m1 =>
        have hK' := hK v l1 m1
        revert hK'
        cases v with
        | scalar sv =>
          intro hK'
          dsimp only
          cases hS : evalSwitchBranches sv.width sv.bits targets.otherwise
              targets.branches with
          | error k =>
            dsimp only
            rw [attachCallers_fault]
            exact True.intro
          | ok t =>
            dsimp only
            rw [attachCallers_jump]
            exact hK' t hD hS
        | bool b =>
          intro hK'
          dsimp only
          cases hS : evalBoolSwitchBranches b targets.otherwise
              targets.branches with
          | error k =>
            dsimp only
            rw [attachCallers_fault]
            exact True.intro
          | ok t =>
            dsimp only
            rw [attachCallers_jump]
            exact hK' t hD hS
        | char c =>
          intro hK'
          dsimp only
          cases hS : evalCharSwitchBranches c targets.otherwise
              targets.branches with
          | error k =>
            dsimp only
            rw [attachCallers_fault]
            exact True.intro
          | ok t =>
            dsimp only
            rw [attachCallers_jump]
            exact hK' t hD hS
        | _ =>
          intro hK'
          dsimp only
          cases hB : targets.branches with
          | nil =>
            dsimp only
            rw [attachCallers_jump]
            exact hK' targets.otherwise hD ⟨hB, rfl⟩
          | cons _ _ =>
            dsimp only
            rw [attachCallers_fault]
            exact True.intro

/-- A failing assertion aborts or faults. -/
theorem evalAssertFailure_cases (msg : AssertKind) (ps : PanicStrategy)
    (u : UnwindAction) (c : CallerMemory) (h oc : Bool) :
    evalAssertFailure msg ps u c h oc = .done (.aborted c) ∨
      ∃ k, evalAssertFailure msg ps u c h oc = .fault k := by
  unfold evalAssertFailure
  cases msg with
  | misalignedPtrDeref => exact Or.inr ⟨_, rfl⟩
  | nullPtrDeref => exact Or.inr ⟨_, rfl⟩
  | overflow op =>
    cases op <;> first
      | exact Or.inr ⟨_, rfl⟩
      | (cases oc <;> cases h <;> first
          | exact Or.inr ⟨_, rfl⟩
          | (cases ps <;> cases u <;> first
              | exact Or.inl rfl
              | exact Or.inr ⟨_, rfl⟩))
  | overflowNeg =>
    cases oc <;> cases h <;> first
      | exact Or.inr ⟨_, rfl⟩
      | (cases ps <;> cases u <;> first
          | exact Or.inl rfl
          | exact Or.inr ⟨_, rfl⟩)
  | unsupported => exact Or.inr ⟨_, rfl⟩
  | _ =>
    cases h <;> first
      | exact Or.inr ⟨_, rfl⟩
      | (cases ps <;> cases u <;> first
          | exact Or.inl rfl
          | exact Or.inr ⟨_, rfl⟩)

/-- `assert` whose failure aborts or faults: for every successful condition
evaluation that matches `expected`, the continuation at the target block. A
failing assertion terminates with an abort, which `post` must accept. -/
theorem WlpV2.assert {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {cond : Operand} {expected : Bool} {msg : AssertKind}
    {t : BasicBlockId} {unwind : UnwindAction} {stop : State → Prop}
    {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .assert cond expected msg t unwind)
    (hAbort : ∀ c, post (.aborted c))
    (hK : ∀ l1 m1,
      evalPrimitiveOperandV2 body.locals frame.locals m cond =
        .ok (.bool expected, l1, m1) →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 frame t l1 :: callers) cm m1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_term_frame hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  cases hC : evalPrimitiveOperandV2 body.locals frame.locals m cond with
  | error k =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | ok r =>
    cases r with
    | mk v r2 =>
      cases r2 with
      | mk l1 m1 =>
        have hK' := hK l1 m1
        revert hK'
        cases v with
        | bool b =>
          intro hK'
          dsimp only
          cases hB : (b == expected) with
          | true =>
            have hb : b = expected := eq_of_beq hB
            subst hb
            rw [ite_bool_true rfl, attachCallers_jump]
            exact hK' hC
          | false =>
            rw [ite_bool_false rfl]
            cases evalAssertFailure_cases msg p.panicStrategy unwind
                (extractCallerMemory cm m1) p.hasLocalPanicHandler
                p.overflowChecks with
            | inl hA =>
              rw [hA, attachCallers_done]
              exact hAbort _
            | inr hF =>
              let ⟨k, hF⟩ := hF
              rw [hF, attachCallers_fault]
              exact True.intro
        | _ =>
          intro _
          dsimp only
          rw [attachCallers_fault]
          exact True.intro

/-- `goto`. -/
theorem WlpV2.goto {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {t : BasicBlockId} {stop : State → Prop}
    {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .goto t)
    (hK : WlpV2 p stop post
      (mkStateV2 (frameAtHeadV2 frame t frame.locals :: callers) cm m)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_term_frame hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [attachCallers_jump]
  exact hK

/-- `return` of the outermost frame: the outcome returns the value in `_0`
whenever the return checks pass. `hPost` must hold for every returned caller
memory, so the rule fits postconditions that constrain only the returned
value. -/
theorem WlpV2.return_top {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {cm : CallerMemory} {m : MemoryState} {v : Val}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hRet : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some v)))
    (hPost : ∀ rm, post (.returned ⟨v, rm⟩)) :
    WlpV2 p stop post (mkStateV2 [frame] cm m) := by
  have hStep : evalStepV2 p (mkStateV2 [frame] cm m) =
      evalTerminatorV2 body bb frame m cm p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
    unfold evalStepV2
    dsimp only
    rw [hBody]
    dsimp only
    rw [hBB]
    dsimp only
    rw [hStmt]
    dsimp only
    rw [hEnd, hTerm]
    rfl
  refine WlpV2.of_step ?_
  rw [hStep]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  cases bb.cleanup with
  | true => exact True.intro
  | false =>
    cases Trusted.MirSemantics.getElem? body.locals 0 with
    | none => exact True.intro
    | some retTy =>
      dsimp only
      rw [hRet]
      dsimp only
      cases hasEscapingRodataPtr cm m retTy v with
      | true => exact True.intro
      | false =>
        cases (!refsStayInCallerMem cm retTy v || !refsValidInMem m retTy v ||
          !spansPairwiseDisjoint (valueAccessSpans m retTy v)) with
        | true => exact True.intro
        | false => exact hPost _

/-! ## Calls -/

/-- A `.call` terminator of the active frame, above any caller frames, is
`evalCallV2`. -/
theorem evalStepV2_callTerm {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {callee : DefId} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {unwind : UnwindAction}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .call callee args dst target unwind) :
    evalStepV2 p (mkStateV2 (frame :: callers) cm m) =
      evalCallV2 p body frame callers m cm callee args dst target unwind := by
  unfold evalStepV2
  dsimp only
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  dsimp only
  rw [hEnd, hTerm]
  rfl

/-- `.call` with a continuation: for every callee body and every successful
argument evaluation, the continuation at the callee's entry frame. The call
checks of `evalCallV2` need no proof: a failing check faults. -/
theorem WlpV2.callTerm {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {callee : DefId} {args : List Operand} {dst : Place}
    {t : BasicBlockId} {unwind : UnwindAction} {stop : State → Prop}
    {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .call callee args dst (some t) unwind)
    (hK : ∀ calleeBody typedArgs locals1 mem1,
      Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody →
      evalArgOperandsV2 body.locals frame.locals m args =
        .ok (typedArgs, locals1, mem1) →
      WlpV2 p stop post (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody (argValues typedArgs) 0 calleeBody.locals)
        dst t :: { frame with locals := locals1 } :: callers) cm mem1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_callTerm hBody hBB hStmt hEnd hTerm]
  unfold evalCallV2
  cases unwind with
  | cleanup c => exact True.intro
  | _ =>
    dsimp only
    cases moveDefinitelyDisjoint args dst with
    | false => exact True.intro
    | true =>
      cases callInPlaceArgsV2 frame.locals args with
      | true => exact True.intro
      | false =>
        cases localIsIndirectV2 frame.locals dst.localId with
        | true => exact True.intro
        | false =>
          cases Trusted.MirSemantics.getElem? body.locals dst.localId with
          | none => exact True.intro
          | some dstTy =>
            cases hC : Trusted.MirSemantics.getElem? p.bodies callee with
            | none => exact True.intro
            | some calleeBody =>
              dsimp only
              cases bodyCallAdmittedV2 calleeBody with
              | false => exact True.intro
              | true =>
                cases Trusted.MirSemantics.getElem? calleeBody.locals 0 with
                | none => exact True.intro
                | some retTy =>
                  dsimp only
                  cases MirTy.beq retTy dstTy with
                  | false => exact True.intro
                  | true =>
                    cases hA : evalArgOperandsV2 body.locals frame.locals m
                        args with
                    | error k => exact True.intro
                    | ok r =>
                      have hK' := hK calleeBody r.1 r.2.1 r.2.2 hC hA
                      dsimp only
                      cases Trusted.MirSemantics.getElem? r.2.1
                          dst.localId with
                      | none => exact True.intro
                      | some slot =>
                        cases slot with
                        | dead => exact True.intro
                        | _ =>
                          dsimp only
                          cases (!typedArgsMatchV2 r.1
                              (paramTysV2 calleeBody) ||
                            !checkArgsMatchV2 (argValues r.1)
                              (paramTysV2 calleeBody)) with
                          | true => exact True.intro
                          | false =>
                            cases (!refsValidInMemList r.2.2
                                (paramTysV2 calleeBody) (argValues r.1) ||
                              !spansPairwiseDisjoint (valueAccessSpansList
                                r.2.2 (paramTysV2 calleeBody)
                                (argValues r.1))) with
                            | true => exact True.intro
                            | false => exact hK'

/-- The return half of a call: from the callee's entry frame, if every callee
execution that returns reaches `CalleeReturnsV2` with result relation `R`,
and the caller's continuation satisfies `WlpV2` after every successful
destination write, then the callee's entry state satisfies `WlpV2`. -/
theorem WlpV2.returnTo {p : Program} {caller1 : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {callee : DefId}
    {callerBody : Body} {callerBb : BasicBlock} {dst : Place}
    {t : BasicBlockId} {dstTy : MirTy} {cargs : List Operand} {cdst : Place}
    {ctarget : Option BasicBlockId} {cunwind : UnwindAction}
    {R : Val → MemoryState → Prop} {stop : State → Prop}
    {post : TerminalOut → Prop} {s : State}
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
      post s)
    (hCont : ∀ r memD locals2 mem2, R r memD →
      writePlaceV2 callerBody.locals caller1.locals memD dst dstTy r =
        .ok (locals2, mem2) →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 caller1 t locals2 :: rest) cm mem2)) :
    WlpV2 p stop post s := by
  refine WlpV2.bind hSum (fun s' hs => ?_)
  let ⟨frame, body, bb, retTy, r, memD, hFr, hCm, hDst, hTgt, hBody, _,
    hBB, hStmt, hEnd, hTerm, hCleanup, hRetTy, hRetSlot, hDealloc, hRefs,
    hSpans, hR⟩ := hs
  have hs' : s' = mkStateV2 (frame :: caller1 :: rest) cm s'.mem := by
    cases s' with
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

/-! ## Callee Returns Under Partial Correctness -/

/-- Checkpoint just before callee `callee` returns into `dst` and continues
at `t`, above the caller frames `stack`, for partial correctness: the callee
frame is at a `return` terminator of its body and holds the result `r` in
`_0`, and `R r memD` holds for every memory `memD` that a successful
deallocation of its locals with passing return checks produces. Unlike
`CalleeReturnsV2`, this does not assert that deallocation succeeds; if it
fails, the return step faults. -/
@[expose] def CalleeAtReturnV2 (p : Program) (callee : DefId) (dst : Place)
    (t : BasicBlockId) (stack : List FrameState) (cm : CallerMemory)
    (R : Val → MemoryState → Prop) (s : State) : Prop :=
  ∃ (frame : FrameState) (body : Body) (bb : BasicBlock) (retTy : MirTy)
    (r : Val),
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
    ∀ memD, deallocateFrameLocalsV2 s.mem frame.locals = .ok memD →
      refsValidInMem memD retTy r = true →
      spansPairwiseDisjoint (valueAccessSpans memD retTy r) = true →
      R r memD

/-- Partial-correctness callee summary with the checkpoint
`CalleeAtReturnV2`: from the callee's entry frame, above any caller frames,
every execution that reaches the checkpoint does so with `Q args m`, and
every execution that terminates first does so with an outcome satisfying
`post`. Executions that fault or diverge are unconstrained. -/
@[expose] def CallSummaryAtV2 (p : Program) (callee : DefId)
    (P : List Val → MemoryState → Prop)
    (Q : List Val → MemoryState → Val → MemoryState → Prop)
    (post : TerminalOut → Prop) : Prop :=
  ∀ (calleeBody : Body) (args : List Val) (m : MemoryState) (dst : Place)
    (t : BasicBlockId) (stack : List FrameState) (cm : CallerMemory),
    Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody →
    P args m →
    WlpV2 p (CalleeAtReturnV2 p callee dst t stack cm (Q args m)) post
      (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody args 0 calleeBody.locals) dst t :: stack)
        cm m)

/-- `CallSummaryAtV2` weakens in its outcome postcondition. -/
theorem CallSummaryAtV2.mono {p : Program} {callee : DefId}
    {P : List Val → MemoryState → Prop}
    {Q : List Val → MemoryState → Val → MemoryState → Prop}
    {post post' : TerminalOut → Prop}
    (h : CallSummaryAtV2 p callee P Q post)
    (hPost : ∀ out, post out → post' out) :
    CallSummaryAtV2 p callee P Q post' :=
  fun cb args m dst t stack cm hC hP =>
    WlpV2.mono (fun _ hs => hs) hPost (h cb args m dst t stack cm hC hP)

/-- The return step faults when deallocating the callee's locals fails. -/
theorem evalStepV2_returnToCaller_deallocErr {p : Program}
    {frame caller : FrameState} {rest : List FrameState} {cm : CallerMemory}
    {mem : MemoryState} {body : Body} {bb : BasicBlock} {retTy : MirTy}
    {r : Val} {k : FaultKind}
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
    (hDealloc : deallocateFrameLocalsV2 mem frame.locals = .error k) :
    evalStepV2 p (mkStateV2 (frame :: caller :: rest) cm mem) = .fault k := by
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
  rfl

/-- The return step faults when the result fails the return checks. -/
theorem evalStepV2_returnToCaller_checkErr {p : Program}
    {frame caller : FrameState} {rest : List FrameState} {cm : CallerMemory}
    {mem mem1 : MemoryState} {body : Body} {bb : BasicBlock} {retTy : MirTy}
    {r : Val}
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
    (hBad : (!refsValidInMem mem1 retTy r ||
      !spansPairwiseDisjoint (valueAccessSpans mem1 retTy r)) = true) :
    evalStepV2 p (mkStateV2 (frame :: caller :: rest) cm mem) =
      .fault .undefined := by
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
  rw [ite_bool_true hBad]
  rfl

theorem bool_or_not_eq_false {a b : Bool} (h : (!a || !b) = false) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

/-- The return half of a call under partial correctness: from the callee's
entry frame, if every callee execution that returns reaches
`CalleeAtReturnV2` with result relation `R`, and the caller's continuation
satisfies `WlpV2` after every successful destination write, then the
callee's entry state satisfies `WlpV2`. -/
theorem WlpV2.returnToAt {p : Program} {caller1 : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {callee : DefId}
    {callerBody : Body} {callerBb : BasicBlock} {dst : Place}
    {t : BasicBlockId} {dstTy : MirTy} {cargs : List Operand} {cdst : Place}
    {ctarget : Option BasicBlockId} {cunwind : UnwindAction}
    {R : Val → MemoryState → Prop} {stop : State → Prop}
    {post : TerminalOut → Prop} {s : State}
    (hCallerBody : activeFrameBody p caller1 = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller1.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller1.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true)
    (hSum : WlpV2 p (CalleeAtReturnV2 p callee dst t (caller1 :: rest) cm R)
      post s)
    (hCont : ∀ r memD locals2 mem2, R r memD →
      writePlaceV2 callerBody.locals caller1.locals memD dst dstTy r =
        .ok (locals2, mem2) →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 caller1 t locals2 :: rest) cm mem2)) :
    WlpV2 p stop post s := by
  refine WlpV2.bind hSum (fun s' hs => ?_)
  let ⟨frame, body, bb, retTy, r, hFr, hCm, hDst, hTgt, hBody, _,
    hBB, hStmt, hEnd, hTerm, hCleanup, hRetTy, hRetSlot, hR⟩ := hs
  have hs' : s' = mkStateV2 (frame :: caller1 :: rest) cm s'.mem := by
    cases s' with
    | mk frames cm' m' =>
      dsimp only at hFr hCm
      subst hFr hCm
      rfl
  rw [hs']
  cases hD : deallocateFrameLocalsV2 s'.mem frame.locals with
  | error k =>
    exact WlpV2.fault_eq (evalStepV2_returnToCaller_deallocErr
      (caller := caller1) (rest := rest) (cm := cm) hBody hBB hStmt hEnd
      hTerm hCleanup hRetTy hRetSlot hD)
  | ok memD =>
    cases hC : (!refsValidInMem memD retTy r ||
        !spansPairwiseDisjoint (valueAccessSpans memD retTy r)) with
    | true =>
      exact WlpV2.fault_eq (evalStepV2_returnToCaller_checkErr
        (caller := caller1) (rest := rest) (cm := cm) hBody hBB hStmt hEnd
        hTerm hCleanup hRetTy hRetSlot hD hC)
    | false =>
      let ⟨hRefs, hSpans⟩ := bool_or_not_eq_false hC
      have hRet := evalStepV2_returnToCaller (rest := rest) (cm := cm) hBody
        hBB hStmt hEnd hTerm hCleanup hRetTy hRetSlot hD hRefs hSpans hDst
        hTgt hCallerBody hCallerBB hCallerTerm hDstTy hCallerEnd hProj
      cases hW : writePlaceV2 callerBody.locals caller1.locals memD dst dstTy
          r with
      | error k =>
        rw [hW] at hRet
        exact WlpV2.fault_eq hRet
      | ok res =>
        rw [hW] at hRet
        exact WlpV2.step_eq hRet
          (hCont r memD res.1 res.2 (hR memD hD hRefs hSpans) hW)

end Anneal.WlpStepV2

end
