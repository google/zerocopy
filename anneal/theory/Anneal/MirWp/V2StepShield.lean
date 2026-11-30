-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.V2Memory

public section

/-!
# Arity-stable Profile v2 stepping API

Proofs about Profile v2 bodies (`zerocopy/proofs/`, `tests/` fixtures, and
downstream crates) step a single-frame `State` one `evalStepV2` transition at a
time. Written directly against `Trusted.MirSemantics`, such a proof depends on
two things that change whenever the semantics grow:

* the exact field list of `FrameState` and `State`, through anonymous
  constructors such as `⟨[⟨d, b, i, locals, none, none, none⟩], cm, m⟩`; and
* the internal structure of `evalStepV2` and `evalStatementV2`, through
  `dsimp only [evalStepV2, evalStatementV2, resolvePlaceDestV2, ...]`.

This module states the common steps once, in terms that do not mention either:

* `frameV2` and `stateV2` build frames and single-frame states with structure
  instance syntax, so a new `FrameState` or `State` field with a default value
  leaves every use unchanged;
* `evalStepV2_stmt` and `evalStepV2_term` reduce one step to the statement or
  terminator being executed, given the body, block, and statement lookups;
  `evalStepV2_assign_local`, `evalStepV2_storageLive`,
  `evalStepV2_storageDead`, `evalStepV2_nop`, `evalStepV2_goto`, and
  `evalStepV2_return_ok` go on to compute the resulting state, and
  `evalRvalueV2_ref_deref_ok` evaluates a reborrow without unfolding
  `evalRvalueV2`; and
* `RunsV2` hides the execution fuel, so that elaboration never unfolds
  `execOutcomeStateV2` on a concrete fuel literal.

When `evalStepV2` changes, only the proofs in this file need to follow; proofs
that use these lemmas keep their text. `BodyCtx.initStateV2_ok_frameV2` and
`evalStepV2_return_ok` take only facts about the body and the values involved,
and `evalStepV2_assign_local` factors through `evalRvalueV2` and
`writePlaceDestV2` without naming `evalStatementV2`; `evalStepV2_stmt` and
`evalStepV2_term` name `evalStatementV2` and `evalTerminatorV2` in their
conclusions and so change whenever those functions gain parameters.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-! ## Frames and states -/

/-- The frame executing statement `stmtIdx` of block `blockIdx` of body
`defId` with locals `locals`. Every other `FrameState` field takes its default
value. -/
abbrev frameV2 (defId : DefId) (blockIdx : BasicBlockId)
    (stmtIdx : Nat) (locals : List LocalSlot) : FrameState :=
  { defId := defId, blockIdx := blockIdx, stmtIdx := stmtIdx, locals := locals }

/-- The state whose frame stack is `frames`. -/
abbrev stackStateV2 (frames : List FrameState) (callerMem : CallerMemory)
    (mem : MemoryState) : State :=
  { frames := frames, callerMem := callerMem, mem := mem }

/-- The state whose only frame is `frame`. -/
abbrev stateV2 (frame : FrameState) (callerMem : CallerMemory)
    (mem : MemoryState) : State :=
  { frames := [frame], callerMem := callerMem, mem := mem }

/-- `BodyCtx.initStateV2_ok_of`, with the entry state written with `stateV2`
and `frameV2` for any body (including raw-pointer parameters). -/
theorem BodyCtx.initStateV2_ok_frameV2_forArgs (ctx : BodyCtx)
    (h_body : ctx.HasBody) {q : Query}
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    (hValid : ValidEntryArgsV2 ctx.body q) :
    initStateV2 ctx.entryProg q = .ok (stateV2
      (frameV2 ctx.defId 0 0 (initLocalsLoop ctx.body q.args 0 ctx.body.locals))
      q.callerMem
      (entryMemoryForArgsV2 q.callerMem
        ((ctx.body.locals.drop 1).take ctx.body.argumentCount) q.args)) :=
  ctx.initStateV2_ok_of h_body hAdm hValid

/-- `BodyCtx.initStateV2_ok_of`, with the entry state written with `stateV2`
and `frameV2` for bodies whose parameters contain no raw pointers. -/
theorem BodyCtx.initStateV2_ok_frameV2 (ctx : BodyCtx) (h_body : ctx.HasBody)
    {q : Query}
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    (hValid : ValidEntryArgsV2 ctx.body q)
    (hNoRaw : tyListHasRawPtrV2
      ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = false :=
        by rfl) :
    initStateV2 ctx.entryProg q = .ok (stateV2
      (frameV2 ctx.defId 0 0 (initLocalsLoop ctx.body q.args 0 ctx.body.locals))
      q.callerMem (entryMemoryWithCaller q.callerMem)) := by
  have h := ctx.initStateV2_ok_of h_body hAdm hValid
  unfold entryMemoryForArgsV2 at h
  rw [hNoRaw] at h
  exact h

/-! ## One step -/

/-- A single-frame state positioned at a statement steps by that statement. -/
theorem evalStepV2_stmt {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {locals : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {stmt : StatementKind}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = some stmt) :
    evalStepV2 p (stateV2 (frameV2 defId b i locals) cm m) =
      evalStatementV2 body (frameV2 defId b i locals) m cm stmt := by
  unfold evalStepV2
  dsimp only [activeFrameBody]
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  rfl

/-- Whether `t` is an intra-crate call (`.call` or `.callNe`), which
`evalStepV2` executes by pushing a callee frame (`evalCallV2`) rather than
through `evalTerminatorV2`. -/
@[expose] def isCallTerminatorV2 : TerminatorKind → Bool
  | .call _ _ _ _ _ | .callNe _ _ _ _ _ => true
  | _ => false

/-- A single-frame state positioned just past the last statement of a block
whose terminator is not a call steps by the block's terminator. -/
theorem evalStepV2_term {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {locals : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hNotCall : isCallTerminatorV2 bb.terminator = false := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i locals) cm m) =
      evalTerminatorV2 body bb (frameV2 defId b i locals) m cm p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
  unfold evalStepV2
  dsimp only [activeFrameBody]
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  dsimp only
  rw [hEnd]
  revert hNotCall
  cases bb.terminator with
  | call _ _ _ _ _ => intro hNotCall; cases hNotCall
  | callNe _ _ _ _ _ => intro hNotCall; cases hNotCall
  | _ => intro _; rfl

/-- An `assign` to an unprojected local, split into the evaluation of its
rvalue, the store of the result, and the copy-overlap hazard check. -/
theorem evalStatementV2_assign_local {body : Body} {defId : DefId} {b i : Nat}
    {l l1 l2 : List LocalSlot} {cm : CallerMemory} {m m1 m2 : MemoryState}
    {lid : LocalId} {rv : Rvalue} {ty : MirTy} {v : Val}
    (hTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty)
    (hRv : evalRvalueV2 body.locals l m ty rv = .ok (v, l1, m1))
    (hW : writePlaceDestV2 l1 m1 (.local lid) ty v = .ok (l2, m2))
    (hHaz : checkAssignCopyHazardV2 body.locals l m (.local lid) ty rv =
      .ok () := by rfl) :
    evalStatementV2 body (frameV2 defId b i l) m cm (.assign ⟨lid, []⟩ rv) =
      .step (stateV2 (frameV2 defId b (i + 1) l2) cm m2) := by
  unfold evalStatementV2
  dsimp only
  rw [hTy]
  dsimp only
  rw [show resolvePlaceDestV2 body.locals l m ⟨lid, []⟩ ty = .ok (.local lid)
    from rfl]
  dsimp only
  rw [hRv]
  dsimp only
  rw [hW]
  dsimp only
  rw [hHaz]

/-- A reborrow `&(*_lid)` (or `&mut (*_lid)`) of a valid reference held in an
immediate local evaluates to that reference. -/
theorem evalRvalueV2_ref_deref_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {srcMut reqMut : Mutability} {pt : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.ref srcMut pt))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hMut : (Mutability.beq srcMut .shared &&
      Mutability.beq reqMut .mut) = false)
    (hRef : refValidInMem mem reqMut pt v = .ok ()) :
    evalRvalueV2 bodyLocals locals mem (.ref reqMut pt)
      (.ref reqMut ⟨lid, [.deref]⟩) = .ok (v, locals, mem) :=
  evalRefRvalueV2_deref_ok hTy hSlot hMut hRef

/-- One `assign` step to an unprojected local. -/
theorem evalStepV2_assign_local {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 l2 : List LocalSlot}
    {cm : CallerMemory} {m m1 m2 : MemoryState} {lid : LocalId} {rv : Rvalue}
    {ty : MirTy} {v : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign ⟨lid, []⟩ rv))
    (hTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty)
    (hRv : evalRvalueV2 body.locals l m ty rv = .ok (v, l1, m1))
    (hW : writePlaceDestV2 l1 m1 (.local lid) ty v = .ok (l2, m2))
    (hHaz : checkAssignCopyHazardV2 body.locals l m (.local lid) ty rv =
      .ok () := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l2) cm m2) :=
  (evalStepV2_stmt hBody hBB hStmt).trans
    (evalStatementV2_assign_local hTy hRv hW hHaz)

/-- `StorageLive` of a local whose old slot deallocates successfully. -/
theorem evalStatementV2_storageLive {body : Body} {defId : DefId} {b i : Nat}
    {l l1 : List LocalSlot} {cm : CallerMemory} {m m1 : MemoryState}
    {lid : LocalId} {ty : MirTy} {old : LocalSlot}
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hOld : Trusted.MirSemantics.getElem? l lid = some old)
    (hSet : setElem? l lid (liveUninitSlot ty) = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStatementV2 body (frameV2 defId b i l) m cm (.storageLive lid) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) := by
  unfold evalStatementV2
  dsimp only
  rw [hTy, hOld]
  dsimp only
  rw [hSet]
  dsimp only
  rw [hFree]

/-- `StorageDead` of a non-return local whose old slot deallocates
successfully. -/
theorem evalStatementV2_storageDead {body : Body} {defId : DefId} {b i : Nat}
    {l l1 : List LocalSlot} {cm : CallerMemory} {m m1 : MemoryState}
    {lid : LocalId} {old : LocalSlot}
    (hNotRet : Nat.beq lid 0 = false)
    (hOld : Trusted.MirSemantics.getElem? l lid = some old)
    (hSet : setElem? l lid .dead = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStatementV2 body (frameV2 defId b i l) m cm (.storageDead lid) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) := by
  unfold evalStatementV2
  dsimp only
  rw [ite_bool_false hNotRet, hOld]
  dsimp only
  rw [hSet]
  dsimp only
  rw [hFree]

/-- `Nop` advances to the next statement. -/
theorem evalStatementV2_nop {body : Body} {defId : DefId} {b i : Nat}
    {l : List LocalSlot} {cm : CallerMemory} {m : MemoryState} :
    evalStatementV2 body (frameV2 defId b i l) m cm .nop =
      .step (stateV2 (frameV2 defId b (i + 1) l) cm m) := rfl

/-- `Goto` jumps to the first statement of its target block. -/
theorem evalTerminatorV2_goto {body : Body} {bb : BasicBlock} {defId : DefId}
    {b i : Nat} {l : List LocalSlot} {cm : CallerMemory} {m : MemoryState}
    {ps : PanicStrategy} {hLocal oc : Bool} {target : BasicBlockId}
    (hTerm : bb.terminator = .goto target) :
    evalTerminatorV2 body bb (frameV2 defId b i l) m cm ps hLocal oc =
      .step (stateV2 (frameV2 defId target 0 l) cm m) := by
  unfold evalTerminatorV2
  rw [hTerm]
  rfl

/-- One `StorageLive` step. -/
theorem evalStepV2_storageLive {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {lid : LocalId} {ty : MirTy}
    {old : LocalSlot}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.storageLive lid))
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hOld : Trusted.MirSemantics.getElem? l lid = some old)
    (hSet : setElem? l lid (liveUninitSlot ty) = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) :=
  (evalStepV2_stmt hBody hBB hStmt).trans
    (evalStatementV2_storageLive hTy hOld hSet hFree)

/-- One `StorageDead` step. -/
theorem evalStepV2_storageDead {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {lid : LocalId}
    {old : LocalSlot}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.storageDead lid))
    (hNotRet : Nat.beq lid 0 = false)
    (hOld : Trusted.MirSemantics.getElem? l lid = some old)
    (hSet : setElem? l lid .dead = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) :=
  (evalStepV2_stmt hBody hBB hStmt).trans
    (evalStatementV2_storageDead hNotRet hOld hSet hFree)

/-- One `Nop` step. -/
theorem evalStepV2_nop {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = some .nop) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l) cm m) :=
  (evalStepV2_stmt hBody hBB hStmt).trans evalStatementV2_nop

/-- One `Goto` step. -/
theorem evalStepV2_goto {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {target : BasicBlockId}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .goto target) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l) cm m) :=
  (evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)).trans
    (evalTerminatorV2_goto hTerm)

/-! ## Return memory -/

private theorem natNotElem_false_of_mem {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : natNotElem x xs = false := by
  induction h with
  | head _ =>
    unfold natNotElem
    rw [Nat.beq_refl]
    rfl
  | tail _ _ ih =>
    unfold natNotElem
    rw [ih, Bool.and_false]

private theorem mem_allocIdsOf {a : Allocation} {l : List Allocation}
    (h : a ∈ l) : a.allocId ∈ allocIdsOf l := by
  induction h with
  | head _ => unfold allocIdsOf; exact .head _
  | tail _ _ ih => unfold allocIdsOf; exact .tail _ ih

private theorem calleeLive_nil_of_sub {ids f : List AllocId} :
    ∀ {l : List Allocation}, (∀ a, a ∈ l → a.allocId ∈ ids) →
      calleeLiveAllocations ids f l = []
  | [], _ => rfl
  | a :: _, h => by
    unfold calleeLiveAllocations
    rw [natNotElem_false_of_mem (h a (.head _)), Bool.and_false,
      Bool.false_and]
    exact calleeLive_nil_of_sub (fun b hb => h b (.tail _ hb))

private theorem extractReturnMemoryV2_of_sub {cm : CallerMemory}
    {mem : MemoryState} (locals : List LocalSlot)
    (h : ∀ a, a ∈ mem.allocations → a.allocId ∈ allocIdsOf cm.allocations) :
    extractReturnMemoryV2 cm mem locals = extractCallerMemory cm mem := by
  unfold extractReturnMemoryV2
  rw [calleeLive_nil_of_sub h, List.append_nil]

/-- A Profile v2 return from a state whose memory is still the entry memory
(so the call created no heap buffer) exposes exactly the caller's memory. -/
theorem extractReturnMemoryV2_entryMemory (cm : CallerMemory)
    (locals : List LocalSlot) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals =
      extractCallerMemory cm (entryMemoryWithCaller cm) :=
  extractReturnMemoryV2_of_sub locals (fun _ ha => mem_allocIdsOf ha)

/-- A `return` step that returns a value whose references stay in caller
memory, in a body whose return type has no raw pointers. The caller sees its
own memory followed by the heap buffers the call created and did not free
(`extractReturnMemoryV2`); `extractReturnMemoryV2_entryMemory` reduces this to
`extractCallerMemory` when the memory is still the entry memory. -/
theorem evalStepV2_return_ok {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {retTy : MirTy} {retVal : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hValid : refsValidInMem m retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m retTy retVal) = true)
    (hNoRaw : tyHasRawPtrV2 retTy = false := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .done (.returned ⟨retVal, extractReturnMemoryV2 cm m l⟩) :=
  (evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)).trans
    (evalTerminatorV2_return_ok hTerm hCleanup hRetTy hRetSlot hStay hValid
      hDisj hNoRaw)

/-- A single-frame `return` from `entryMemoryWithCaller cm` returns `cm`
unchanged for any valid caller memory. -/
theorem evalStepV2_return_entry_ok {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {retTy : MirTy} {retVal : Val}
    (hCM : validCallerMemory cm = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hValid : refsValidInMem (entryMemoryWithCaller cm) retTy retVal = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) retTy retVal) = true)
    (hNoRaw : tyHasRawPtrV2 retTy = false := by rfl) :
    evalStepV2 p
        (stateV2 (frameV2 defId b i l) cm (entryMemoryWithCaller cm)) =
      .done (.returned ⟨retVal, cm⟩) := by
  rw [evalStepV2_return_ok hBody hBB hStmt hEnd hTerm hCleanup hRetTy hRetSlot
    hStay hValid hDisj hNoRaw,
    extractReturnMemoryV2_entryMemory, extractCallerMemory_entry cm hCM]

/-- Evaluate `TerminatorKind.return_` with an explicit return-memory equality
`hRet : extractReturnMemoryV2 callerMem mem frame.locals = cm'`. -/
theorem evalTerminatorV2_return_ok_of_retMem {body : Body} {bb : BasicBlock}
    {frame : FrameState} {mem : MemoryState} {callerMem cm' : CallerMemory}
    {retTy : MirTy} {retVal : Val} {ps : PanicStrategy} {hLocal oc : Bool}
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hNoRodata : hasEscapingRodataPtr callerMem mem retTy retVal = false)
    (hStay : refsStayInCallerMem callerMem retTy retVal = true)
    (hValid : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hRet : extractReturnMemoryV2 callerMem mem frame.locals = cm') :
    evalTerminatorV2 body bb frame mem callerMem ps hLocal oc =
      .done (.returned ⟨retVal, cm'⟩) := by
  rw [evalTerminatorV2_return_ok_of_noRodata hTerm hCleanup hRetTy hRetSlot
    hNoRodata hStay hValid hDisj, hRet]

/-- Evaluate `TerminatorKind.return_` when every allocation id in `mem` already
belongs to `callerMem.allocations`. -/
theorem evalTerminatorV2_return_ok_of_sub {body : Body} {bb : BasicBlock}
    {frame : FrameState} {mem : MemoryState} {callerMem : CallerMemory}
    {retTy : MirTy} {retVal : Val} {ps : PanicStrategy} {hLocal oc : Bool}
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hNoRodata : hasEscapingRodataPtr callerMem mem retTy retVal = false)
    (hStay : refsStayInCallerMem callerMem retTy retVal = true)
    (hValid : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hIds : ∀ a, a ∈ mem.allocations →
      a.allocId ∈ allocIdsOf callerMem.allocations) :
    evalTerminatorV2 body bb frame mem callerMem ps hLocal oc =
      .done (.returned ⟨retVal, extractCallerMemory callerMem mem⟩) :=
  evalTerminatorV2_return_ok_of_retMem hTerm hCleanup hRetTy hRetSlot hNoRodata
    hStay hValid hDisj (extractReturnMemoryV2_of_sub _ hIds)

/-- `getElem? xs xs.length = none` for any list `xs`. -/
theorem getElem?_length_none {α : Type} :
    ∀ xs : List α, Trusted.MirSemantics.getElem? xs xs.length = none
  | [] => rfl
  | _ :: rest => getElem?_length_none rest

/-- Single-frame statement step parameterized by an explicit `State`. -/
theorem evalStepV2_stmt_single {p : Program} {s : State} {frame : FrameState}
    {body : Body} {bb : BasicBlock} {stmt : StatementKind}
    (hF : s.frames = [frame])
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt :
      Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = some stmt) :
    evalStepV2 p s = evalStatementV2 body frame s.mem s.callerMem stmt := by
  unfold evalStepV2; rw [hF]; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hSt]; rfl

/-- Single-frame non-call terminator step parameterized by an explicit
`State`. -/
theorem evalStepV2_term_single {p : Program} {s : State} {frame : FrameState}
    {body : Body} {bb : BasicBlock}
    (hF : s.frames = [frame])
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hNotCall : isCallTerminatorV2 bb.terminator = false := by rfl) :
    evalStepV2 p s =
      evalTerminatorV2 body bb frame s.mem s.callerMem p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
  unfold evalStepV2; rw [hF]; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hEnd, getElem?_length_none, Nat.beq_refl]
  revert hNotCall
  cases bb.terminator with
  | call _ _ _ _ _ => intro h; cases h
  | callNe _ _ _ _ _ => intro h; cases h
  | _ => intro _; rfl

/-! ## Multi-Frame Steps, Calls, and Returns -/

/-- A statement in the active frame steps above arbitrary caller frames. -/
theorem evalStepV2_stmt_callers {p : Program} {f f' : FrameState}
    {callers : List FrameState} {cm cm' : CallerMemory} {m m' : MemoryState}
    {body : Body} {bb : BasicBlock} {stmt : StatementKind}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = some stmt)
    (hEval : evalStatementV2 body f m cm stmt = .step (stateV2 f' cm' m')) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 (f' :: callers) cm' m') := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [hEval]
  cases callers with
  | nil => rfl
  | cons _ _ => rfl

/-- A `.goto` or `.switchInt` terminator in the active frame steps above
arbitrary caller frames. -/
theorem evalStepV2_term_callers {p : Program} {f f' : FrameState}
    {callers : List FrameState} {cm cm' : CallerMemory} {m m' : MemoryState}
    {body : Body} {bb : BasicBlock}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : (∃ t, bb.terminator = .goto t) ∨
      (∃ o ts, bb.terminator = .switchInt o ts))
    (hEval : evalTerminatorV2 body bb f m cm p.panicStrategy
      p.hasLocalPanicHandler p.overflowChecks = .step (stateV2 f' cm' m')) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 (f' :: callers) cm' m') := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen]
  cases hT with
  | inl hG =>
    let ⟨_, hEq⟩ := hG
    rw [hEq]; dsimp only; rw [hEval]
    cases callers with
    | nil => rfl
    | cons _ _ => rfl
  | inr hS =>
    let ⟨_, _, hEq⟩ := hS
    rw [hEq]; dsimp only; rw [hEval]
    cases callers with
    | nil => rfl
    | cons _ _ => rfl

/-- A `.return_` terminator in the outermost frame delegates to
`evalTerminatorV2`. -/
theorem evalStepV2_return_top {p : Program} {f : FrameState}
    {cm : CallerMemory} {m : MemoryState} {body : Body} {bb : BasicBlock}
    {out : TerminalOut}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .return_)
    (hEval : evalTerminatorV2 body bb f m cm p.panicStrategy
      p.hasLocalPanicHandler p.overflowChecks = .done out) :
    evalStepV2 p (stateV2 f cm m) = .done out := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hT]
  exact hEval

/-- A `.return_` terminator with a caller frame delegates to
`evalReturnToCallerV2`. -/
theorem evalStepV2_return_caller {p : Program} {f c : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {body : Body} {bb : BasicBlock} {res : StepResult State TerminalOut}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .return_)
    (hEval : evalReturnToCallerV2 p body bb f c rest m cm = res) :
    evalStepV2 p (stackStateV2 (f :: c :: rest) cm m) = res := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hT]
  exact hEval

/-- A `.call` or `.callNe` terminator in the active frame delegates to
`evalCallV2`. -/
theorem evalStepV2_call_callers {p : Program} {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {body : Body} {bb : BasicBlock} {callee : DefId} {args : List Operand}
    {dst : Place} {t : Option BasicBlockId} {u : UnwindAction}
    {res : StepResult State TerminalOut}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .call callee args dst t u ∨
      bb.terminator = .callNe callee args dst t u)
    (hEval : evalCallV2 p body f callers m cm callee args dst t u = res) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) = res := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen]
  cases hT with
  | inl hC => rw [hC]; exact hEval
  | inr hCn => rw [hCn]; exact hEval

/-- Successful `evalCallV2` into an immediate destination local, pushing the
callee entry frame above the updated caller frame. -/
theorem evalCallV2_ok_imm {p : Program} {body calleeBody : Body}
    {frame : FrameState} {callers : List FrameState} {mem mem1 : MemoryState}
    {cm : CallerMemory} {callee : DefId} {args : List Operand} {dst : Place}
    {t : BasicBlockId} {dstTy retTy : MirTy}
    {typedArgs : List (MirTy × Val)} {vals : List Val}
    {locals1 calleeLocals : List LocalSlot}
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hBeq : MirTy.beq retTy dstTy = true)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (typedArgs, locals1, mem1))
    (hVals : argValues typedArgs = vals)
    (hTyped : typedArgsMatchV2 typedArgs
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 vals
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs : refsValidInMemList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) vals = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) vals) = true)
    (hLocs : initLocalsLoop calleeBody vals 0 calleeBody.locals = calleeLocals)
    {u : UnwindAction} {v : Option Val}
    (hU : (match u with
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false)
    (hDstMem : localIsIndirectV2 frame.locals dst.localId = false)
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId =
      some (.immediate v)) :
    evalCallV2 p body frame callers mem cm callee args dst (some t) u =
      .step {
        frames := { defId := callee, blockIdx := 0, stmtIdx := 0,
                    locals := calleeLocals,
                    retDst? := some dst, retTarget? := some t } ::
          { frame with locals := locals1 } :: callers
        callerMem := cm
        mem := mem1 } := by
  unfold evalCallV2
  cases u with
  | cleanup _ => cases hU
  | continue_ | unreachable | terminate =>
    dsimp only
    rw [ite_bool_false (by rw [hMv]; rfl), ite_bool_false hInPlace,
      ite_bool_false hDstMem]
    rw [hDst, hCallee]
    dsimp only
    rw [ite_bool_false (by rw [hAdm]; rfl), hRet]
    dsimp only
    rw [ite_bool_false (by rw [hBeq]; rfl), hEval]
    dsimp only
    rw [hLive]
    dsimp only
    rw [hVals, ite_bool_false (by rw [hTyped, hChk]; rfl),
      ite_bool_false (by rw [hRefs, hDisj]; rfl), hLocs]

/-! ## Runs -/

/-- `post` holds on the outcome reached from `s` after finitely many steps,
none of which faults. -/
abbrev RunsV2 (p : Program) (post : TerminalOut → Prop)
    (s : State) : Prop :=
  ∃ fuel, execOutcomeStateV2 p post (fun _ => False) fuel s

theorem runsV2_step {p : Program} {s s' : State} {post : TerminalOut → Prop}
    (hStep : evalStepV2 p s = .step s') (hRest : RunsV2 p post s') :
    RunsV2 p post s :=
  let ⟨fuel, h⟩ := hRest
  ⟨fuel + 1, execOutcomeStateV2_step hStep h⟩

theorem runsV2_done {p : Program} {s : State} {out : TerminalOut}
    {post : TerminalOut → Prop}
    (hDone : evalStepV2 p s = .done out) (hPost : post out) :
    RunsV2 p post s :=
  ⟨1, execOutcomeStateV2_done hDone hPost⟩

/-- Package a run from the entry state as an `execProgV2` statement. -/
theorem execProgV2_of_runsV2 {p : Program} {q : Query} {s₀ : State}
    {post : TerminalOut → Prop} (hInit : initStateV2 p q = .ok s₀)
    (hRuns : RunsV2 p post s₀) : ∃ fuel, execProgV2 p fuel q post :=
  let ⟨fuel, h⟩ := hRuns
  ⟨fuel, by unfold execProgV2; rw [hInit]; exact h⟩

/-- Zero or more deterministic `evalStepV2` transitions from `s` to `s'`. -/
inductive RunsToV2 (p : Program) : State → State → Prop where
  | refl (s : State) : RunsToV2 p s s
  | step {s s' s'' : State}
      (hStep : evalStepV2 p s = .step s')
      (hRest : RunsToV2 p s' s'') : RunsToV2 p s s''

theorem runsToV2_trans {p : Program} {s1 s2 s3 : State}
    (h1 : RunsToV2 p s1 s2) (h2 : RunsToV2 p s2 s3) :
    RunsToV2 p s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem runsToV2_runsV2 {p : Program} {s1 s2 : State}
    {post : TerminalOut → Prop} (h1 : RunsToV2 p s1 s2)
    (h2 : RunsV2 p post s2) : RunsV2 p post s1 := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact runsV2_step h (ih h2)

/-- Derive `WellFormedV2` from an entry state and any `RunsV2` derivation. -/
theorem wellFormedV2_of_runsV2 {p : Program} {q : Query} {s₀ : State}
    {post : TerminalOut → Prop} (hInit : initStateV2 p q = .ok s₀)
    (hRuns : RunsV2 p post s₀) : WellFormedV2 p q := by
  let ⟨_, hExec⟩ := hRuns
  refine ⟨⟨s₀, hInit, fun _ _ => ⟨0, rfl⟩⟩, fun k hFault => ?_⟩
  unfold ReachesResultV2 at hFault
  rw [hInit] at hFault
  let ⟨s, hReach, _, _, hEval⟩ := hFault
  let ⟨fuel', hE⟩ := execOutcomeStateV2_of_reaches hExec hReach
  cases fuel' with
  | zero => exact False.elim hE
  | succ f' =>
    have hEval' : evalStepV2 p s = .fault k := hEval
    change (match evalStepV2 p s with
      | .step st' => execOutcomeStateV2 p post (fun _ => False) f' st'
      | .done out => post out
      | .fault _ => False) at hE
    rw [hEval'] at hE
    exact hE

/-- Derive both `WellFormedV2` and exact `BehaviorV2` directly from an entry
state and a `RunsV2` derivation. -/
theorem wellFormed_and_behaviorV2_of_runsV2 {p : Program} {q : Query}
    {s₀ : State} {out : TerminalOut} (hInit : initStateV2 p q = .ok s₀)
    (hRuns : RunsV2 p (fun o => o = out) s₀) :
    WellFormedV2 p q ∧ BehaviorV2 p q out := by
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, _⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hBeh⟩

/-- A program whose entry state runs deterministically to `out` has no other
terminal behavior. -/
theorem behaviorV2_eq_of_runsV2 {p : Program} {q : Query} {s₀ : State}
    {out o : TerminalOut} (hInit : initStateV2 p q = .ok s₀)
    (hRuns : RunsV2 p (fun o' => o' = out) s₀)
    (hBeh : BehaviorV2 p q o) : o = out := by
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨_, _, _, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact (hPost (fun o' => o' = out) rfl).2 o hBeh

end Anneal.MirWp

end
