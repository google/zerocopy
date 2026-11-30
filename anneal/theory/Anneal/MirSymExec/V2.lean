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
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirWp.V2ReturnMem
public import Anneal.MirWp.V2StepShield

public section

/-!
# Modular Profile v2 Cutpoint Symbolic Executor (`Anneal.MirSymExec.V2`)

Pass-1 (`0` `._unsafe_rec`, `["propext"]`-only axioms) symbolic path-tree
executor for Profile v2 MIR (`Trusted.MirSemantics.evalStepV2`), built atop
`Anneal.MirWp.V2Memory`, `Anneal.MirWp.V2ReturnMem`, and
`Anneal.MirWp.V2StepShield`:

1. **Universal Profile v2 Return-Safety Lemmas:**
   `refsStayInCallerMem_of_entry_refsValid` proves for *every* `MirTy` and
   `Val` that entry reference validity in `entryMemoryWithCaller cm` implies
   `refsStayInCallerMem cm ty v = true`, and `hasEscapingRodataPtr_entry_false`
   proves that no value in `entryMemoryWithCaller cm` escapes callee `.rodata`,
   retiring per-type `noIds_*` / `refStay` boilerplate.
2. **Stage A — Syntax-Directed `SymTreeV2` Construction (`symExecTreeV2`):**
   Symbolically executes Profile v2 single-frame statements (`.assign` with
   `.use`, `.useRetag`, `.ref` deref-reborrow, `.unaryOp .not`,
   `.aggregateTuple`, `.aggregateArray`; `.storageLive`; `.storageDead`;
   `.nop`) and terminators (`.goto`, `.return_`, boolean `.switchInt`,
   `.assert`), stopping cleanly at declared modular cutpoints
   (`SymCutConfigV2.cutBlocks`, `SymCutConfigV2.cutCalls`).
3. **Stage B — Compositional Adequacy (`symExecTreeV2_sound`,
   `symExecV2_exact_of_tree`, `symExecV2_identity_verified`):**
   Lifts a verified `SymTreeV2` plus caller-supplied cutpoint continuations
   directly to `RunsV2`, `WellFormedV2`, `BehaviorV2`, `SatisfiesPostV2`, and
   `BodyVerifiedV2`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## 1. Universal Profile v2 Entry & Return-Safety Lemmas -/

private theorem bool_and_eq_true_left {a b : Bool} (h : (a && b) = true) :
    a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem bool_and_eq_true_right {a b : Bool} (h : (a && b) = true) :
    b = true := by
  cases a with
  | true => exact h
  | false => cases h

private theorem list_all_append {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), (xs ++ ys).all p = (xs.all p && ys.all p)
  | [], _ => rfl
  | x :: xs, ys => by
    change (p x && (xs ++ ys).all p) = ((p x && xs.all p) && ys.all p)
    rw [list_all_append p xs ys, Bool.and_assoc]

private theorem refsStay_of_refValid_inner (cm : CallerMemory)
    (reqMut : Mutability) (pt : MirTy) (v : Val)
    (h : refsValidInMem (entryMemoryWithCaller cm) (.ref reqMut pt) v = true) :
    refsStayInCallerMem cm (.ref reqMut pt) v = true := by
  have hOk : refValidInMem (entryMemoryWithCaller cm) reqMut pt v = .ok () := by
    unfold refsValidInMem at h
    cases hR : refValidInMem (entryMemoryWithCaller cm) reqMut pt v with
    | ok u => cases u; rfl
    | error _ => rw [hR] at h; cases h
  exact refsStayInCallerMem_of_refValid hOk

/-- For every `MirTy` and `Val`, reference validity in
`entryMemoryWithCaller cm` implies `refsStayInCallerMem cm ty v = true`. -/
theorem refsStayInCallerMem_of_entry_refsValid (cm : CallerMemory) :
    ∀ (ty : MirTy) (v : Val),
      refsValidInMem (entryMemoryWithCaller cm) ty v = true →
      refsStayInCallerMem cm ty v = true := by
  intro ty
  refine @MirTy.rec
    (motive_1 := fun ty =>
      ∀ (v : Val),
        refsValidInMem (entryMemoryWithCaller cm) ty v = true →
        refsStayInCallerMem cm ty v = true)
    (motive_2 := fun ts =>
      ∀ (vs : List Val),
        refsValidInMemList (entryMemoryWithCaller cm) ts vs = true →
        (refAllocIdsList ts vs).all
          (fun aid => (findAllocation aid cm.allocations).isSome) = true)
    (bool := fun v _ => by cases v <;> rfl)
    (int := fun _ _ v _ => by cases v <;> rfl)
    (unit := fun v _ => by cases v <;> rfl)
    (never := fun v _ => by cases v <;> rfl)
    (char := fun v _ => by cases v <;> rfl)
    (ordering := fun v _ => by cases v <;> rfl)
    (enum := fun _ v _ => by cases v <;> rfl)
    (tuple := fun ts ihTs v hV => by
      cases v with
      | tuple vs => exact ihTs vs hV
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _ | range _ _
      | optionVal _ | boxPtr _ _ | vec _ _ _ | bytes _ => rfl)
    (ref := fun reqMut pt _ v hV => refsStay_of_refValid_inner cm reqMut pt v hV)
    (rawPtr := fun _ _ _ v _ => by cases v <;> rfl)
    (slice := fun _ _ v _ => by cases v <;> rfl)
    (str := fun v _ => by cases v <;> rfl)
    (array := fun elem n ihElem v hV => by
      cases v with
      | array vs =>
        have hArr : ∀ xs : List Val,
            refsValidInMemArray (entryMemoryWithCaller cm) elem xs = true →
            (refAllocIdsArray elem xs).all
              (fun aid => (findAllocation aid cm.allocations).isSome) = true := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ihX =>
            intro hX
            change (refsValidInMem (entryMemoryWithCaller cm) elem x &&
              refsValidInMemArray (entryMemoryWithCaller cm) elem rest) = true at hX
            change (refAllocIds elem x ++ refAllocIdsArray elem rest).all
              (fun aid => (findAllocation aid cm.allocations).isSome) = true
            have h1 : (refAllocIds elem x).all
                (fun aid => (findAllocation aid cm.allocations).isSome) = true :=
              ihElem x (bool_and_eq_true_left hX)
            rw [list_all_append, h1, ihX (bool_and_eq_true_right hX)]
            rfl
        exact hArr vs hV
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | tuple _ | rangeTo _ | rangeFrom _ | range _ _
      | optionVal _ | boxPtr _ _ | vec _ _ _ | bytes _ => rfl)
    (vec := fun _ _ v _ => by cases v <;> rfl)
    (box := fun _ _ v _ => by cases v <;> rfl)
    (rangeTo := fun _ _ v _ => by cases v <;> rfl)
    (rangeFrom := fun _ _ v _ => by cases v <;> rfl)
    (range := fun _ _ v _ => by cases v <;> rfl)
    (option := fun inner ihInner v hV => by
      cases v with
      | optionVal o =>
        cases o with
        | none => rfl
        | some w => exact ihInner w hV
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | tuple _ | array _ | rangeTo _ | rangeFrom _
      | range _ _ | boxPtr _ _ | vec _ _ _ | bytes _ => rfl)
    (struct_ := fun _ ts ihTs v hV => by
      cases v with
      | tuple vs => exact ihTs vs hV
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _ | range _ _
      | optionVal _ | boxPtr _ _ | vec _ _ _ | bytes _ => rfl)
    (recAdt := fun _ _ _ v _ => by cases v <;> rfl)
    (recSelf := fun _ v _ => by cases v <;> rfl)
    (unsupported := fun v _ => by cases v <;> rfl)
    (nil := fun vs _ => by cases vs <;> rfl)
    (cons := fun t ts ihT ihTs vs hV => by
      cases vs with
      | nil => cases hV
      | cons v rest =>
        change (refsValidInMem (entryMemoryWithCaller cm) t v &&
          refsValidInMemList (entryMemoryWithCaller cm) ts rest) = true at hV
        change (refAllocIds t v ++ refAllocIdsList ts rest).all
          (fun aid => (findAllocation aid cm.allocations).isSome) = true
        have h1 : (refAllocIds t v).all
            (fun aid => (findAllocation aid cm.allocations).isSome) = true :=
          ihT v (bool_and_eq_true_left hV)
        rw [list_all_append, h1, ihTs rest (bool_and_eq_true_right hV)]
        rfl)
    ty

private theorem isRodataAllocId_entry_false (cm : CallerMemory)
    (aid : AllocId) :
    isRodataAllocId cm (entryMemoryWithCaller cm) aid = false := by
  change (match findAllocation aid cm.allocations with
    | some _ => false
    | none =>
      match findAllocation aid cm.allocations with
      | some a => Mutability.beq a.mutability .shared
      | none => false) = false
  cases findAllocation aid cm.allocations with
  | some _ => rfl
  | none => rfl

private theorem anyRodataAllocId_entry_false (cm : CallerMemory) :
    ∀ ids : List AllocId,
      anyRodataAllocId cm (entryMemoryWithCaller cm) ids = false
  | [] => rfl
  | aid :: rest => by
    unfold anyRodataAllocId
    rw [isRodataAllocId_entry_false, anyRodataAllocId_entry_false cm rest]
    rfl

/-- No value can point to a callee-allocated `.rodata` block when memory is
still `entryMemoryWithCaller cm`. -/
theorem hasEscapingRodataPtr_entry_false (cm : CallerMemory)
    (ty : MirTy) (v : Val) :
    hasEscapingRodataPtr cm (entryMemoryWithCaller cm) ty v = false :=
  anyRodataAllocId_entry_false cm (ptrOrRefAllocIds ty v)

/-- `evalRvalueV2` on `.use (.move ⟨lid, []⟩)` for an immediate local. -/
theorem evalRvalueV2_use_move_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState}
    {lid : LocalId} {ty dstTy : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy ty = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (liveUninitSlot ty) = some locals')
    (hEq : MirTy.beq ty dstTy = true) :
    evalRvalueV2 bodyLocals locals mem dstTy (.use (.move ⟨lid, []⟩)) =
      .ok (v, locals', mem) := by
  dsimp only [evalRvalueV2, evalOperandToSlotV2]
  rw [readPlaceV2_move_local hTy hSlot hSup hSet]
  dsimp only
  rw [ite_bool_false (by rw [hEq]; rfl)]

/-- `evalRvalueV2` on `.useRetag (.move ⟨lid, []⟩)` for a valid immediate
local. -/
theorem evalRvalueV2_useRetag_move_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState}
    {lid : LocalId} {ty dstTy : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy ty = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (liveUninitSlot ty) = some locals')
    (hEq : MirTy.beq ty dstTy = true)
    (hRef : refsValidInMem mem ty v = true) :
    evalRvalueV2 bodyLocals locals mem dstTy (.useRetag (.move ⟨lid, []⟩)) =
      .ok (v, locals', mem) := by
  dsimp only [evalRvalueV2, evalOperandToSlotV2]
  rw [readPlaceV2_move_local hTy hSlot hSup hSet]
  dsimp only
  rw [ite_bool_false (by rw [hEq]; rfl)]
  rw [ite_bool_false (by rw [hRef]; rfl)]

/-- `evalRvalueV2` on `.use (.copy ⟨lid, []⟩)` for an immediate local with
explicit `MirTy.beq`. -/
theorem evalRvalueV2_use_copy_eq_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {lid : LocalId} {ty dstTy : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy ty = true)
    (hEq : MirTy.beq ty dstTy = true) :
    evalRvalueV2 bodyLocals locals mem dstTy (.use (.copy ⟨lid, []⟩)) =
      .ok (v, locals, mem) := by
  dsimp only [evalRvalueV2, evalOperandToSlotV2]
  rw [readPlaceV2_copy_local hTy hSlot hSup]
  dsimp only
  rw [ite_bool_false (by rw [hEq]; rfl)]

/-- `evalRvalueV2` on `.useRetag (.copy ⟨lid, []⟩)` for a valid immediate
local. -/
theorem evalRvalueV2_useRetag_copy_eq_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {lid : LocalId} {ty dstTy : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy ty = true)
    (hEq : MirTy.beq ty dstTy = true)
    (hRef : refsValidInMem mem ty v = true) :
    evalRvalueV2 bodyLocals locals mem dstTy (.useRetag (.copy ⟨lid, []⟩)) =
      .ok (v, locals, mem) := by
  dsimp only [evalRvalueV2, evalOperandToSlotV2]
  rw [readPlaceV2_copy_local hTy hSlot hSup]
  dsimp only
  rw [ite_bool_false (by rw [hEq]; rfl)]
  rw [ite_bool_false (by rw [hRef]; rfl)]

/-- `evalRvalueV2` on `.use (.constant ⟨ty, .scalar bits⟩)`. -/
theorem evalRvalueV2_use_const_scalar_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {ty dstTy : MirTy} {bits : BitVec 128} {v : Val}
    (hLit : evalConstLit ty (.scalar bits) = .ok v)
    (hEq : MirTy.beq ty dstTy = true) :
    evalRvalueV2 bodyLocals locals mem dstTy
        (.use (.constant ⟨ty, .scalar bits⟩)) =
      .ok (v, locals, mem) := by
  dsimp only [evalRvalueV2, evalOperandToSlotV2]
  rw [hLit]
  dsimp only
  rw [ite_bool_false (by rw [hEq]; rfl)]

/-- One boolean `.switchInt` step for a single-frame state. -/
theorem evalStepV2_switchInt_bool {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {discr : Operand}
    {targets : SwitchTargets} {bv : Bool} {target : BasicBlockId}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hOp : evalPrimitiveOperandV2 body.locals l m discr = .ok (.bool bv, l1, m))
    (hTgt : evalBoolSwitchBranches bv targets.otherwise targets.branches =
      .ok target) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l1) cm m) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hOp]
  dsimp only
  rw [hTgt]
  rfl

/-- One passing `.assert` step for a single-frame state. -/
theorem evalStepV2_assert_bool_ok {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {cond : Operand} {expected : Bool}
    {msg : AssertKind} {target : BasicBlockId} {unwind : UnwindAction}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .assert cond expected msg target unwind)
    (hOp : evalPrimitiveOperandV2 body.locals l m cond =
      .ok (.bool expected, l1, m)) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l1) cm m) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hOp]
  dsimp only
  rw [beq_self_eq_true]
  rfl

/-! ## 2. Profile v2 Symbolic Values, Frames, Cutpoints, and Path Trees -/

/-- Symbolic values tracked by `Anneal.MirSymExec.V2`. `.arg idx` denotes the
`idx`-th entry argument of `Query.args` (supporting references, aggregates,
options, slices, ranges, and scalars uniformly). -/
inductive SymValV2 where
  | arg (idx : Nat)
  | conc (v : Val)
  | boolNot (inner : SymValV2)
  | tuple (elems : List SymValV2)
  | array (elems : List SymValV2)

/-- Total boolean negation on `Val` with explicit arms (`0` `_sparseCasesOn`).
-/
@[expose] def valBoolNot? : Val → Option Val
  | .bool b => some (.bool (!b))
  | .scalar _ => none
  | .ptr _ => none
  | .slicePtr _ _ => none
  | .vec _ _ _ => none
  | .boxPtr _ _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ _ => none
  | .optionVal _ => none
  | .char _ => none
  | .ordering _ => none
  | .unit => none
  | .enumVal _ _ => none
  | .tuple _ => none
  | .array _ => none
  | .bytes _ => none

/-- Evaluate a `SymValV2` under an entry argument list (`0` `._unsafe_rec`,
`0` `_sparseCasesOn`). -/
@[expose] noncomputable def SymValV2.eval (args : List Val) :
    SymValV2 → Option Val :=
  @SymValV2.rec (fun _ => Option Val) (fun _ => Option (List Val))
    (fun idx => Trusted.MirSemantics.getElem? args idx)
    (fun v => some v)
    (fun _ ih =>
      match ih with
      | some v => valBoolNot? v
      | none => none)
    (fun _ ih =>
      match ih with
      | some vs => some (Val.tuple vs)
      | none => none)
    (fun _ ih =>
      match ih with
      | some vs => some (Val.array vs)
      | none => none)
    (some [])
    (fun _ _ ihH ihT =>
      match ihH with
      | none => none
      | some v =>
        match ihT with
        | none => none
        | some vs => some (v :: vs))

/-- Evaluate a list of `SymValV2` under `args` (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] noncomputable def evalSymValsV2 (args : List Val)
    (svs : List SymValV2) : Option (List Val) :=
  svs.foldr
    (fun sv acc =>
      match sv.eval args with
      | none => none
      | some v =>
        match acc with
        | none => none
        | some vs => some (v :: vs))
    (some [])

/-- Symbolic local slot inside a `SymFrameV2`. -/
inductive SymSlotV2 where
  | dead
  | uninit (ty : MirTy)
  | val (sv : SymValV2)

/-- Concretize a symbolic local slot under `args`. -/
@[expose] noncomputable def SymSlotV2.concretize (args : List Val) :
    SymSlotV2 → Option LocalSlot
  | .dead => some .dead
  | .uninit ty => some (liveUninitSlot ty)
  | .val sv =>
    match sv.eval args with
    | some v => some (.immediate (some v))
    | none => none

/-- Concretize a list of symbolic local slots (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] noncomputable def concretizeLocalsV2 (args : List Val)
    (slots : List SymSlotV2) : Option (List LocalSlot) :=
  slots.foldr
    (fun sl acc =>
      match sl.concretize args with
      | none => none
      | some c =>
        match acc with
        | none => none
        | some rest => some (c :: rest))
    (some [])

/-- Symbolic single-frame state for Profile v2 execution. -/
structure SymFrameV2 where
  defId : DefId
  blockIdx : BasicBlockId
  stmtIdx : Nat
  locals : List SymSlotV2

/-- Concretize a `SymFrameV2` into a `FrameState`. -/
@[expose] noncomputable def SymFrameV2.concretize (args : List Val)
    (f : SymFrameV2) : Option FrameState :=
  match concretizeLocalsV2 args f.locals with
  | some ls => some (frameV2 f.defId f.blockIdx f.stmtIdx ls)
  | none => none

/-- Build the symbolic entry locals of `body` mirroring `initLocalsLoop`. -/
@[expose] noncomputable def initSymLocalsLoopV2 (body : Body) :
    Nat → List MirTy → List SymSlotV2
  | _, [] => []
  | idx, ty :: rest =>
    let slot : SymSlotV2 :=
      if Nat.beq idx 0 then
        .uninit ty
      else if Nat.ble idx body.argumentCount then
        .val (.arg (idx - 1))
      else if hasStorageAnnotation body idx then
        .dead
      else
        .uninit ty
    slot :: initSymLocalsLoopV2 body (idx + 1) rest

/-- Entry symbolic frame for `body` at block `0`, statement `0`. -/
@[expose] noncomputable def initSymFrameV2 (defId : DefId) (body : Body) :
    SymFrameV2 :=
  ⟨defId, 0, 0, initSymLocalsLoopV2 body 0 body.locals⟩

/-- Side condition accumulated along a symbolic path in `SymTreeV2`. -/
inductive SymObligationV2 where
  | checkVal (sv : SymValV2) (ty : MirTy)
  | refsValid (sv : SymValV2) (ty : MirTy)
  | reborrowValid (reqMut : Mutability) (pt : MirTy) (sv : SymValV2)

/-- Check whether all obligations in `obs` hold in `(args, mem)`. -/
@[expose] noncomputable def symObligationsHoldV2 (args : List Val) (mem : MemoryState) :
    List SymObligationV2 → Prop
  | [] => True
  | .checkVal sv ty :: rest =>
    (∃ v, sv.eval args = some v ∧ checkValV2 v ty = true) ∧
      symObligationsHoldV2 args mem rest
  | .refsValid sv ty :: rest =>
    (∃ v, sv.eval args = some v ∧ refsValidInMem mem ty v = true) ∧
      symObligationsHoldV2 args mem rest
  | .reborrowValid reqMut pt sv :: rest =>
    (∃ v, sv.eval args = some v ∧ refValidInMem mem reqMut pt v = .ok ()) ∧
      symObligationsHoldV2 args mem rest

/-- Modular cutpoint configuration: blocks or callees where `symExecTreeV2`
pauses and emits a composable `.cutBlock` or `.cutCall` leaf. -/
structure SymCutConfigV2 where
  cutBlocks : List BasicBlockId := []
  cutCalls : List DefId := []

/-- Empty cutpoint configuration (avoids ambiguous `{}` notation in preflight).
-/
@[expose] def SymCutConfigV2.empty : SymCutConfigV2 := ⟨[], []⟩

/-- Error reported fail-closed by `symExecTreeV2`. -/
inductive SymErrV2 where
  | outOfFuel
  | missingBlock (bb : BasicBlockId)
  | unsupportedStmt (stmt : StatementKind)
  | unsupportedTerm (term : TerminatorKind)
  | invalidLocal (lid : LocalId)
  | typeMismatch
  | cleanupReturn

/-- Symbolic execution tree emitted by `symExecTreeV2`. -/
inductive SymTreeV2 where
  | ret (retTy : MirTy) (val : SymValV2) (obs : List SymObligationV2)
  | splitBool (cond : SymValV2) (obs : List SymObligationV2)
      (onFalse onTrue : SymTreeV2)
  | assertGuard (cond : SymValV2) (expected : Bool)
      (obs : List SymObligationV2) (next : SymTreeV2)
  | cutBlock (bb : BasicBlockId) (frame : SymFrameV2)
      (obs : List SymObligationV2)
  | cutCall (callee : DefId) (args : List SymValV2) (dst : LocalId)
      (target : BasicBlockId) (frame : SymFrameV2)
      (obs : List SymObligationV2)

/-! ## 3. Stage A — Kernel-Reducible Profile v2 Symbolic Executor -/

@[expose] def natElem (x : Nat) (xs : List Nat) : Bool :=
  xs.foldr (fun y acc => Nat.beq x y || acc) false

/-- Total list element lookup matching `Trusted.MirSemantics.getElem?`. -/
@[expose] noncomputable def symGetElem? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => symGetElem? xs n

/-- Total list element update matching `Trusted.MirSemantics.setElem?`. -/
@[expose] noncomputable def symSetElem? {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
    match symSetElem? xs n v with
    | some xs' => some (x :: xs')
    | none => none

/-- `MirTy` structural equality (`Trusted.MirAst.MirTy.beq`). -/
@[expose] noncomputable def symMirTyEq (a b : MirTy) : Bool :=
  MirTy.beq a b

private theorem symMirTyEq_mirTyBeq {a b : MirTy}
    (h : symMirTyEq a b = true) : MirTy.beq a b = true :=
  h

private theorem symMirTyEq_sound {a b : MirTy} (h : symMirTyEq a b = true) :
    a = b :=
  mirTy_beq_sound a b h

@[expose] def constLitScalar? : ConstLit → Option (BitVec 128)
  | .scalar bits => some bits
  | .zeroSized => none
  | .rodataBytes _ => none
  | .rodataRef _ _ _ _ => none

@[expose] def isDerefProj : ProjectionElem → Bool
  | .deref => true
  | .field _ _ => false
  | .constantIndex _ _ _ => false
  | .downcast _ => false
  | .index _ => false
  | .unsupported => false

@[expose] def isSingleDerefProj : List ProjectionElem → Bool
  | [] => false
  | p :: rest =>
    match rest with
    | [] => isDerefProj p
    | _ :: _ => false

@[expose] def isUnOpNot : UnOp → Bool
  | .not => true
  | .neg => false
  | .ptrMetadata => false

@[expose] def asRefTy? : MirTy → Option (Mutability × MirTy)
  | .ref m pt => some (m, pt)
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .rawPtr _ _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .unsupported => none

@[expose] def isBoolTy : MirTy → Bool
  | .bool => true
  | .int _ _ => false
  | .unit => false
  | .never => false
  | .char => false
  | .ordering => false
  | .enum _ => false
  | .tuple _ => false
  | .ref _ _ => false
  | .rawPtr _ _ => false
  | .slice _ => false
  | .str => false
  | .array _ _ => false
  | .vec _ => false
  | .box _ => false
  | .rangeTo _ => false
  | .rangeFrom _ => false
  | .range _ => false
  | .option _ => false
  | .struct_ _ _ => false
  | .recAdt _ _ => false
  | .recSelf _ => false
  | .unsupported => false

@[expose] def asTupleOrUnitTy? : MirTy → Option (Option (List MirTy))
  | .unit => some none
  | .tuple fs => some (some fs)
  | .bool => none
  | .int _ _ => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .ref _ _ => none
  | .rawPtr _ _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .unsupported => none

@[expose] def asArrayTy? : MirTy → Option (MirTy × Nat)
  | .array e n => some (e, n)
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .ref _ _ => none
  | .rawPtr _ _ => none
  | .slice _ => none
  | .str => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .unsupported => none

/-- Evaluate a single operand symbolically on immediate locals. -/
@[expose] noncomputable def symEvalOperandV2 (bodyLocals : List MirTy)
    (locals : List SymSlotV2) :
    Operand → Option (MirTy × SymValV2 × List SymSlotV2)
  | .constant c =>
    match constLitScalar? c.lit with
    | none => none
    | some bits =>
      match evalConstLit c.ty (.scalar bits) with
      | .ok v => some (c.ty, .conc v, locals)
      | .error _ => none
  | .copy p =>
    match p.projection with
    | _ :: _ => none
    | [] =>
      match symGetElem? bodyLocals p.localId with
      | none => none
      | some ty =>
        match symGetElem? locals p.localId with
        | none => none
        | some sl =>
          match sl with
          | .dead => none
          | .uninit _ => none
          | .val sv =>
            if isSupportedV2LocalTy ty then some (ty, sv, locals) else none
  | .move p =>
    match p.projection with
    | _ :: _ => none
    | [] =>
      match symGetElem? bodyLocals p.localId with
      | none => none
      | some ty =>
        match symGetElem? locals p.localId with
        | none => none
        | some sl =>
          match sl with
          | .dead => none
          | .uninit _ => none
          | .val sv =>
            if isSupportedV2LocalTy ty then
              match symSetElem? locals p.localId (.uninit ty) with
              | some locals1 => some (ty, sv, locals1)
              | none => none
            else
              none

/-- Evaluate a list of operands left-to-right symbolically. -/
@[expose] noncomputable def symEvalOperandsV2 (bodyLocals : List MirTy) :
    List SymSlotV2 → List Operand →
      Option (List (MirTy × SymValV2) × List SymSlotV2)
  | locals, [] => some ([], locals)
  | locals, op :: rest =>
    match symEvalOperandV2 bodyLocals locals op with
    | none => none
    | some (ty, sv, locals1) =>
      match symEvalOperandsV2 bodyLocals locals1 rest with
      | none => none
      | some (more, locals2) => some ((ty, sv) :: more, locals2)

@[expose] def isImmediateSlot : SymSlotV2 → Bool
  | .uninit _ | .val _ => true
  | .dead => false

@[expose] noncomputable def symMirTyListEq : List MirTy → List MirTy → Bool
  | [] => fun ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | t1 :: r1 => fun ys =>
    match ys with
    | [] => false
    | t2 :: r2 => symMirTyEq t1 t2 && symMirTyListEq r1 r2

/-- Evaluate a supported Profile v2 `Rvalue` symbolically, returning the
resulting `SymValV2`, updated symbolic locals, and any extra side obligations.
-/
@[expose] noncomputable def symEvalRvalueV2 (bodyLocals : List MirTy)
    (locals : List SymSlotV2) (dstTy : MirTy) :
    Rvalue → Option (SymValV2 × List SymSlotV2 × List SymObligationV2)
  | .use opnd =>
    match symEvalOperandV2 bodyLocals locals opnd with
    | some (srcTy, sv, locals1) =>
      if symMirTyEq srcTy dstTy then some (sv, locals1, []) else none
    | none => none
  | .useRetag opnd =>
    match symEvalOperandV2 bodyLocals locals opnd with
    | some (srcTy, sv, locals1) =>
      if symMirTyEq srcTy dstTy then
        some (sv, locals1, [.refsValid sv srcTy])
      else none
    | none => none
  | .ref reqMut p =>
    if isSingleDerefProj p.projection then
      match asRefTy? dstTy with
      | none => none
      | some (dstMut, dstPt) =>
        match symGetElem? bodyLocals p.localId with
        | none => none
        | some sty =>
          match asRefTy? sty with
          | none => none
          | some (srcMut, srcPt) =>
            match symGetElem? locals p.localId with
            | none => none
            | some sl =>
              match sl with
              | .dead => none
              | .uninit _ => none
              | .val sv =>
                if Mutability.beq reqMut dstMut && symMirTyEq srcPt dstPt &&
                    !(Mutability.beq srcMut .shared &&
                      Mutability.beq reqMut .mut) then
                  some (sv, locals, [.reborrowValid reqMut dstPt sv])
                else none
    else none
  | .unaryOp uop opnd =>
    if isUnOpNot uop && isBoolTy dstTy then
      match symEvalOperandV2 bodyLocals locals opnd with
      | none => none
      | some (srcTy, sv, locals1) =>
        if isBoolTy srcTy then
          some (.boolNot sv, locals1, [.checkVal sv .bool])
        else none
    else none
  | .aggregateTuple fields =>
    match asTupleOrUnitTy? dstTy with
    | none => none
    | some none =>
      if fields.isEmpty then some (.conc .unit, locals, []) else none
    | some (some fieldTys) =>
      match symEvalOperandsV2 bodyLocals locals fields with
      | some (typedSvs, locals1) =>
        let tys := typedSvs.map Prod.fst
        let svs := typedSvs.map Prod.snd
        if symMirTyListEq tys fieldTys then
          let obs := typedSvs.map
            (fun (p : MirTy × SymValV2) => SymObligationV2.checkVal p.2 p.1)
          some (.tuple svs, locals1, obs)
        else none
      | none => none
  | .aggregateArray elemTy elems =>
    match asArrayTy? dstTy with
    | none => none
    | some (dstElem, dstLen) =>
      if symMirTyEq elemTy dstElem && Nat.beq elems.length dstLen then
        match symEvalOperandsV2 bodyLocals locals elems with
        | some (typedSvs, locals1) =>
          if typedSvs.all (fun p => symMirTyEq p.1 dstElem) then
            let svs := typedSvs.map Prod.snd
            let obs := typedSvs.map
              (fun (p : MirTy × SymValV2) =>
                SymObligationV2.checkVal p.2 dstElem)
            some (.array svs, locals1, obs)
          else none
        | none => none
      else none
  | .binaryOp _ _ _ => none
  | .cast _ _ _ => none
  | .discriminant _ => none
  | .addressOf _ _ => none
  | .fakeAddressOf _ => none
  | .repeat_ _ _ _ => none
  | .aggregateRangeTo _ _ => none
  | .aggregateRangeFrom _ _ => none
  | .aggregateRange _ _ _ => none
  | .aggregateOption _ _ _ => none
  | .aggregateStruct _ _ => none
  | .aggregateOrdering _ => none
  | .unsupported => none

/-- Check whether an operand is either a constant or an unprojected local
distinct from `dstLid`, whose slot in `bodyLocals` and `locals` is live
immediate. -/
@[expose] noncomputable def symOperandDisjointFrom (bodyLocals : List MirTy)
    (locals : List SymSlotV2) (dstLid : LocalId) : Operand → Bool
  | .constant _ => true
  | .copy p =>
    match p.projection with
    | _ :: _ => false
    | [] =>
      !Nat.beq dstLid p.localId &&
        match symGetElem? bodyLocals p.localId with
        | none => false
        | some _ =>
          match symGetElem? locals p.localId with
          | none => false
          | some sl => isImmediateSlot sl
  | .move p =>
    match p.projection with
    | _ :: _ => false
    | [] =>
      !Nat.beq dstLid p.localId &&
        match symGetElem? bodyLocals p.localId with
        | none => false
        | some _ =>
          match symGetElem? locals p.localId with
          | none => false
          | some sl => isImmediateSlot sl

/-- Check that `checkAssignCopyHazardV2` on `.local dstLid` is guaranteed to
succeed (`.ok ()`) on the concretized immediate-only frame. -/
@[expose] noncomputable def symAssignHazardSafe (bodyLocals : List MirTy)
    (locals : List SymSlotV2) (dstLid : LocalId) : Rvalue → Bool
  | .use op => symOperandDisjointFrom bodyLocals locals dstLid op
  | .useRetag op => symOperandDisjointFrom bodyLocals locals dstLid op
  | .ref _ p => isSingleDerefProj p.projection
  | .unaryOp uop _ => isUnOpNot uop
  | .aggregateTuple fields =>
    fields.all (symOperandDisjointFrom bodyLocals locals dstLid)
  | .aggregateArray _ fields =>
    fields.all (symOperandDisjointFrom bodyLocals locals dstLid)
  | .binaryOp _ _ _ => false
  | .cast _ _ _ => false
  | .discriminant _ => false
  | .addressOf _ _ => false
  | .fakeAddressOf _ => false
  | .repeat_ _ _ _ => false
  | .aggregateRangeTo _ _ => false
  | .aggregateRangeFrom _ _ => false
  | .aggregateRange _ _ _ => false
  | .aggregateOption _ _ _ => false
  | .aggregateStruct _ _ => false
  | .aggregateOrdering _ => false
  | .unsupported => false

/-- Step a single Profile v2 statement symbolically (`0` `._unsafe_rec`). -/
@[expose] noncomputable def symStepStmtV2 (body : Body) (f : SymFrameV2)
    (stmt : StatementKind) :
    Except SymErrV2 (SymFrameV2 × List SymObligationV2) :=
  match stmt with
  | .nop => .ok ({ f with stmtIdx := f.stmtIdx + 1 }, [])
  | .storageLive lid =>
    match symGetElem? body.locals lid with
    | none => .error (.invalidLocal lid)
    | some ty =>
      match symGetElem? f.locals lid with
      | none => .error (.invalidLocal lid)
      | some _ =>
        match symSetElem? f.locals lid (.uninit ty) with
        | some locals1 =>
          .ok ({ f with stmtIdx := f.stmtIdx + 1, locals := locals1 }, [])
        | none => .error (.invalidLocal lid)
  | .storageDead lid =>
    if Nat.beq lid 0 then
      .error (.invalidLocal lid)
    else
      match symGetElem? f.locals lid with
      | some _ =>
        match symSetElem? f.locals lid .dead with
        | some locals1 =>
          .ok ({ f with stmtIdx := f.stmtIdx + 1, locals := locals1 }, [])
        | none => .error (.invalidLocal lid)
      | none => .error (.invalidLocal lid)
  | .assign dst rv =>
    match dst.projection with
    | _ :: _ => .error (.unsupportedStmt stmt)
    | [] =>
      let lid := dst.localId
      match symGetElem? f.locals lid with
      | some dstSlot =>
        if !isImmediateSlot dstSlot ||
            !symAssignHazardSafe body.locals f.locals lid rv then
          .error (.unsupportedStmt stmt)
        else
          match symGetElem? body.locals lid with
          | none => .error (.invalidLocal lid)
          | some dstTy =>
            match symEvalRvalueV2 body.locals f.locals dstTy rv with
            | none => .error (.unsupportedStmt stmt)
            | some (sv, locals1, rvObs) =>
              match symGetElem? locals1 lid with
              | some slot =>
                if isImmediateSlot slot then
                  match symSetElem? locals1 lid (.val sv) with
                  | some locals2 =>
                    .ok ({ f with stmtIdx := f.stmtIdx + 1, locals := locals2 },
                      rvObs ++ [SymObligationV2.checkVal sv dstTy])
                  | none => .error (.invalidLocal lid)
                else .error (.invalidLocal lid)
              | none => .error (.invalidLocal lid)
      | none => .error (.invalidLocal lid)
  | .unsupported => .error (.unsupportedStmt stmt)

/-- Execute a Profile v2 body symbolically from frame `f` up to `fuel` steps,
building a first-order `SymTreeV2` with modular cutpoints (`0` `._unsafe_rec`).
-/
@[expose] noncomputable def symExecTreeV2 (body : Body) (cuts : SymCutConfigV2) :
    Nat → SymFrameV2 → List SymObligationV2 → Except SymErrV2 SymTreeV2
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, f, accObs =>
    if Nat.beq f.stmtIdx 0 && natElem f.blockIdx cuts.cutBlocks then
      .ok (.cutBlock f.blockIdx f accObs)
    else
      match symGetElem? body.basicBlocks f.blockIdx with
      | none => .error (.missingBlock f.blockIdx)
      | some bb =>
        match symGetElem? bb.statements f.stmtIdx with
        | some stmt =>
          match symStepStmtV2 body f stmt with
          | .error e => .error e
          | .ok (f', stepObs) =>
            symExecTreeV2 body cuts fuel f' (accObs ++ stepObs)
        | none =>
          if !Nat.beq f.stmtIdx bb.statements.length then
            .error (.missingBlock f.blockIdx)
          else
            match bb.terminator with
            | .goto target =>
              symExecTreeV2 body cuts fuel
                { f with blockIdx := target, stmtIdx := 0 } accObs
            | .return_ =>
              if bb.cleanup then
                .error .cleanupReturn
              else
                match symGetElem? body.locals 0 with
                | none => .error (.invalidLocal 0)
                | some retTy =>
                  match symGetElem? f.locals 0 with
                  | none => .error (.invalidLocal 0)
                  | some sl =>
                    match sl with
                    | .dead => .error (.invalidLocal 0)
                    | .uninit _ => .error (.invalidLocal 0)
                    | .val retSv => .ok (.ret retTy retSv accObs)
            | .switchInt discr targets =>
              match symEvalOperandV2 body.locals f.locals discr with
              | none => .error (.unsupportedTerm bb.terminator)
              | some (dTy, condSv, locals1) =>
                if isBoolTy dTy then
                  match evalBoolSwitchBranches false targets.otherwise
                      targets.branches with
                  | .error _ => .error (.unsupportedTerm bb.terminator)
                  | .ok tgtF =>
                    match evalBoolSwitchBranches true targets.otherwise
                        targets.branches with
                    | .error _ => .error (.unsupportedTerm bb.terminator)
                    | .ok tgtT =>
                      let fF : SymFrameV2 := ⟨f.defId, tgtF, 0, locals1⟩
                      let fT : SymFrameV2 := ⟨f.defId, tgtT, 0, locals1⟩
                      match symExecTreeV2 body cuts fuel fF [] with
                      | .error e => .error e
                      | .ok tF =>
                        match symExecTreeV2 body cuts fuel fT [] with
                        | .error e => .error e
                        | .ok tT => .ok (.splitBool condSv accObs tF tT)
                else .error (.unsupportedTerm bb.terminator)
            | .assert cond expected _ target _ =>
              match symEvalOperandV2 body.locals f.locals cond with
              | none => .error (.unsupportedTerm bb.terminator)
              | some (cTy, condSv, locals1) =>
                if isBoolTy cTy then
                  let fNext : SymFrameV2 := ⟨f.defId, target, 0, locals1⟩
                  match symExecTreeV2 body cuts fuel fNext [] with
                  | .ok tNext => .ok (.assertGuard condSv expected accObs tNext)
                  | .error e => .error e
                else .error (.unsupportedTerm bb.terminator)
            | .call callee args dst optTgt _ =>
              match dst.projection with
              | _ :: _ => .error (.unsupportedTerm bb.terminator)
              | [] =>
                match optTgt with
                | none => .error (.unsupportedTerm bb.terminator)
                | some target =>
                  if natElem callee cuts.cutCalls then
                    match symEvalOperandsV2 body.locals f.locals args with
                    | some (typedArgs, _) =>
                      .ok (.cutCall callee (typedArgs.map Prod.snd)
                        dst.localId target f accObs)
                    | none => .error (.unsupportedTerm bb.terminator)
                  else .error (.unsupportedTerm bb.terminator)
            | .unreachable => .error (.unsupportedTerm .unreachable)
            | .unwindResume => .error (.unsupportedTerm .unwindResume)
            | .coreCall op args dst tgt uw =>
              .error (.unsupportedTerm (.coreCall op args dst tgt uw))
            | .sysrootCall op args dst tgt uw =>
              .error (.unsupportedTerm (.sysrootCall op args dst tgt uw))
            | .callNe eqC args dst tgt uw =>
              .error (.unsupportedTerm (.callNe eqC args dst tgt uw))
            | .drop p tgt uw => .error (.unsupportedTerm (.drop p tgt uw))
            | .unsupported => .error (.unsupportedTerm .unsupported)

/-! ## 4. Stage B — Soundness & Compositional Adequacy Proofs -/

private theorem symGetElem?_eq {α : Type} :
    ∀ (xs : List α) (n : Nat), symGetElem? xs n = Trusted.MirSemantics.getElem? xs n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => symGetElem?_eq xs n

private theorem concretizeLocalsV2_getElem? (args : List Val) :
    ∀ {slots : List SymSlotV2} {ls : List LocalSlot} {i : Nat} {sl : SymSlotV2},
      concretizeLocalsV2 args slots = some ls →
      symGetElem? slots i = some sl →
      ∃ c, SymSlotV2.concretize args sl = some c ∧
        Trusted.MirSemantics.getElem? ls i = some c
  | [], _, _, _, _, hGet => by cases hGet
  | x :: xs, ls, 0, sl, hConc, hGet => by
    cases hGet
    change (match SymSlotV2.concretize args x with
      | none => none
      | some c =>
        match concretizeLocalsV2 args xs with
        | none => none
        | some rest => some (c :: rest)) = some ls at hConc
    cases hC : SymSlotV2.concretize args x with
    | none => rw [hC] at hConc; cases hConc
    | some c =>
      rw [hC] at hConc
      cases hR : concretizeLocalsV2 args xs with
      | none => rw [hR] at hConc; cases hConc
      | some rest =>
        rw [hR] at hConc
        cases hConc
        exact ⟨c, rfl, rfl⟩
  | x :: xs, ls, i + 1, sl, hConc, hGet => by
    change (match SymSlotV2.concretize args x with
      | none => none
      | some c =>
        match concretizeLocalsV2 args xs with
        | none => none
        | some rest => some (c :: rest)) = some ls at hConc
    cases hC : SymSlotV2.concretize args x with
    | none => rw [hC] at hConc; cases hConc
    | some c =>
      rw [hC] at hConc
      cases hR : concretizeLocalsV2 args xs with
      | none => rw [hR] at hConc; cases hConc
      | some rest =>
        rw [hR] at hConc
        cases hConc
        exact @concretizeLocalsV2_getElem? args xs rest i sl hR hGet

private theorem concretizeLocalsV2_setElem? (args : List Val) :
    ∀ {slots slots' : List SymSlotV2} {ls : List LocalSlot} {i : Nat}
      {sl : SymSlotV2} {c : LocalSlot},
      concretizeLocalsV2 args slots = some ls →
      symSetElem? slots i sl = some slots' →
      SymSlotV2.concretize args sl = some c →
      ∃ ls', Trusted.MirSemantics.setElem? ls i c = some ls' ∧
        concretizeLocalsV2 args slots' = some ls'
  | [], _, _, _, _, _, _, hSet, _ => by cases hSet
  | x :: xs, slots', ls, 0, sl, c, hConc, hSet, hSl => by
    cases hSet
    change (match SymSlotV2.concretize args x with
      | none => none
      | some cx =>
        match concretizeLocalsV2 args xs with
        | none => none
        | some rest => some (cx :: rest)) = some ls at hConc
    cases hX : SymSlotV2.concretize args x with
    | none => rw [hX] at hConc; cases hConc
    | some cx =>
      rw [hX] at hConc
      cases hR : concretizeLocalsV2 args xs with
      | none => rw [hR] at hConc; cases hConc
      | some rest =>
        rw [hR] at hConc
        cases hConc
        refine ⟨c :: rest, rfl, ?_⟩
        change (match SymSlotV2.concretize args sl with
          | none => none
          | some c0 =>
            match concretizeLocalsV2 args xs with
            | none => none
            | some r0 => some (c0 :: r0)) = some (c :: rest)
        rw [hSl, hR]
  | x :: xs, slots', ls, i + 1, sl, c, hConc, hSet, hSl => by
    change (match SymSlotV2.concretize args x with
      | none => none
      | some cx =>
        match concretizeLocalsV2 args xs with
        | none => none
        | some rest => some (cx :: rest)) = some ls at hConc
    cases hX : SymSlotV2.concretize args x with
    | none => rw [hX] at hConc; cases hConc
    | some cx =>
      rw [hX] at hConc
      cases hR : concretizeLocalsV2 args xs with
      | none => rw [hR] at hConc; cases hConc
      | some rest =>
        rw [hR] at hConc
        cases hConc
        unfold symSetElem? at hSet
        cases hS : symSetElem? xs i sl with
        | none => rw [hS] at hSet; cases hSet
        | some xs' =>
          rw [hS] at hSet
          cases hSet
          let ⟨rest', hSetRest, hConcRest⟩ :=
            concretizeLocalsV2_setElem? args hR hS hSl
          refine ⟨cx :: rest', ?_, ?_⟩
          · dsimp only [Trusted.MirSemantics.setElem?]
            rw [hSetRest]
          · change (match SymSlotV2.concretize args x with
              | none => none
              | some c0 =>
                match concretizeLocalsV2 args xs' with
                | none => none
                | some r0 => some (c0 :: r0)) = some (cx :: rest')
            rw [hX, hConcRest]

private theorem immediate_of_concretize {args : List Val} {sl : SymSlotV2}
    {c : LocalSlot} (hImm : isImmediateSlot sl = true)
    (hC : SymSlotV2.concretize args sl = some c) :
    ∃ optV, c = .immediate optV := by
  cases sl with
  | dead => cases hImm
  | uninit ty =>
    cases hC
    cases ty with
    | enum ety =>
      dsimp only [liveUninitSlot]
      cases isZstEnumTy ety with
      | true => exact ⟨some (.enumVal ety 0), rfl⟩
      | false => exact ⟨none, rfl⟩
    | unit => exact ⟨some .unit, rfl⟩
    | bool | int _ _ | char | ordering | never | tuple _ | ref _ _
    | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
    | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported =>
      exact ⟨none, rfl⟩
  | val sv =>
    dsimp only [SymSlotV2.concretize] at hC
    cases hE : sv.eval args with
    | none => rw [hE] at hC; cases hC
    | some v => rw [hE] at hC; cases hC; exact ⟨some v, rfl⟩

private theorem deallocateLocal_of_concretize {args : List Val}
    {m : MemoryState} {sl : SymSlotV2} {c : LocalSlot}
    (h : SymSlotV2.concretize args sl = some c) :
    deallocateLocal m c = .ok m := by
  cases sl with
  | dead => cases h; rfl
  | uninit ty =>
    cases h
    cases ty with
    | enum ety =>
      dsimp only [liveUninitSlot]
      cases isZstEnumTy ety with
      | true => rfl
      | false => rfl
    | bool | int _ _ | char | ordering | unit | never | tuple _ | ref _ _
    | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
    | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => rfl
  | val sv =>
    dsimp only [SymSlotV2.concretize] at h
    cases hE : sv.eval args with
    | none => rw [hE] at h; cases h
    | some v => rw [hE] at h; cases h; rfl

private theorem symObligationsHoldV2_append {args : List Val} {m : MemoryState} :
    ∀ {xs ys : List SymObligationV2},
      symObligationsHoldV2 args m (xs ++ ys) ↔
        (symObligationsHoldV2 args m xs ∧ symObligationsHoldV2 args m ys)
  | [], _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | ob :: rest, ys => by
    have ih := symObligationsHoldV2_append (args := args) (m := m) (xs := rest) (ys := ys)
    cases ob with
    | checkVal _ _ | refsValid _ _ | reborrowValid _ _ _ =>
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (ih.mp h2).1⟩, (ih.mp h2).2⟩,
             fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ih.mpr ⟨h2, h3⟩⟩⟩

private theorem symEvalOperandV2_sound {bodyLocals : List MirTy}
    {args : List Val} {m : MemoryState} {slots slots1 : List SymSlotV2}
    {ls : List LocalSlot} {op : Operand} {ty : MirTy} {sv : SymValV2}
    (hConc : concretizeLocalsV2 args slots = some ls)
    (hOp : symEvalOperandV2 bodyLocals slots op = some (ty, sv, slots1)) :
    ∃ v ls1, sv.eval args = some v ∧
      concretizeLocalsV2 args slots1 = some ls1 ∧
      evalOperandToSlotV2 bodyLocals ls m op = .ok (ty, some v, ls1, m) := by
  cases op with
  | constant c =>
    cases c with
    | mk cty clit =>
      cases clit with
      | scalar bits =>
        dsimp only [symEvalOperandV2, constLitScalar?] at hOp
        cases hLit : evalConstLit cty (.scalar bits) with
        | error _ => rw [hLit] at hOp; cases hOp
        | ok v =>
          rw [hLit] at hOp; cases hOp
          refine ⟨v, ls, rfl, hConc, ?_⟩
          dsimp only [evalOperandToSlotV2]; rw [hLit]
      | zeroSized | rodataBytes _ | rodataRef _ _ _ _ => cases hOp
  | copy p =>
    cases p with
    | mk lid proj =>
      cases proj with
      | cons _ _ => cases hOp
      | nil =>
        dsimp only [symEvalOperandV2] at hOp
        cases hTy : symGetElem? bodyLocals lid with
        | none => rw [hTy] at hOp; cases hOp
        | some sty =>
          rw [hTy] at hOp
          cases hSl : symGetElem? slots lid with
          | none => rw [hSl] at hOp; cases hOp
          | some sl =>
            rw [hSl] at hOp
            cases sl with
            | dead | uninit _ => cases hOp
            | val sv0 =>
              dsimp only at hOp
              cases hSup : isSupportedV2LocalTy sty with
              | false => rw [hSup] at hOp; cases hOp
              | true =>
                rw [hSup] at hOp
                cases hOp
                let ⟨c, hSlC, hLsGet⟩ := concretizeLocalsV2_getElem? args hConc hSl
                dsimp only [SymSlotV2.concretize] at hSlC
                cases hEv : sv.eval args with
                | none => rw [hEv] at hSlC; cases hSlC
                | some v =>
                  rw [hEv] at hSlC; cases hSlC
                  rw [symGetElem?_eq] at hTy
                  exact ⟨v, ls, rfl, hConc,
                    readPlaceV2_copy_local hTy hLsGet hSup⟩
  | move p =>
    cases p with
    | mk lid proj =>
      cases proj with
      | cons _ _ => cases hOp
      | nil =>
        dsimp only [symEvalOperandV2] at hOp
        cases hTy : symGetElem? bodyLocals lid with
        | none => rw [hTy] at hOp; cases hOp
        | some sty =>
          rw [hTy] at hOp
          cases hSl : symGetElem? slots lid with
          | none => rw [hSl] at hOp; cases hOp
          | some sl =>
            rw [hSl] at hOp
            cases sl with
            | dead | uninit _ => cases hOp
            | val sv0 =>
              dsimp only at hOp
              cases hSup : isSupportedV2LocalTy sty with
              | false => rw [hSup] at hOp; cases hOp
              | true =>
                rw [hSup] at hOp
                cases hSet : symSetElem? slots lid (.uninit sty) with
                | none => rw [hSet] at hOp; cases hOp
                | some s1 =>
                  rw [hSet] at hOp; cases hOp
                  let ⟨c, hSlC, hLsGet⟩ := concretizeLocalsV2_getElem? args hConc hSl
                  dsimp only [SymSlotV2.concretize] at hSlC
                  cases hEv : sv.eval args with
                  | none => rw [hEv] at hSlC; cases hSlC
                  | some v =>
                    rw [hEv] at hSlC; cases hSlC
                    let ⟨ls1, hSetLs, hConc1⟩ :=
                      concretizeLocalsV2_setElem? args hConc hSet (c := liveUninitSlot ty) rfl
                    rw [symGetElem?_eq] at hTy
                    exact ⟨v, ls1, rfl, hConc1,
                      readPlaceV2_move_local hTy hLsGet hSup hSetLs⟩

private theorem evalPrimitiveOperandV2_of_slot {bodyLocals : List MirTy}
    {ls ls1 : List LocalSlot} {m : MemoryState} {op : Operand}
    {v : Val}
    (hSlot : evalOperandToSlotV2 bodyLocals ls m op = .ok (.bool, some v, ls1, m)) :
    evalPrimitiveOperandV2 bodyLocals ls m op = .ok (v, ls1, m) := by
  dsimp only [evalPrimitiveOperandV2]
  rw [hSlot]
  rfl

private theorem copySpansOverlapV2_immPath_ne {a b : LocalId}
    {sa sb : List ImmProjStepV2} (hNe : Nat.beq a b = false) :
    copySpansOverlapV2 (.immPath a sa) (.immPath b sb) = false := by
  dsimp only [copySpansOverlapV2]
  rw [hNe]
  rfl

private theorem list_any_immPath_ne {dstLid srcLid : LocalId}
    (hNe : Nat.beq dstLid srcLid = false) :
    ∀ {ws : List CopyPlaceSpanV2},
      (∀ w, w ∈ ws → ∃ steps, w = .immPath dstLid steps) →
      ws.any (fun w => copySpansOverlapV2 w (.immPath srcLid [])) = false
  | [], _ => rfl
  | w :: rest, hW => by
    let ⟨steps, hEq⟩ := hW w (.head _)
    change (copySpansOverlapV2 w (.immPath srcLid []) ||
      rest.any (fun w0 => copySpansOverlapV2 w0 (.immPath srcLid []))) = false
    rw [hEq, copySpansOverlapV2_immPath_ne hNe]
    exact list_any_immPath_ne hNe (fun x hx => hW x (.tail _ hx))

private theorem operandDisjoint_span {bodyLocals : List MirTy} {args : List Val}
    {slots : List SymSlotV2} {ls : List LocalSlot} {m : MemoryState}
    {dstLid : LocalId} {op : Operand}
    (hConc : concretizeLocalsV2 args slots = some ls)
    (hDisj : symOperandDisjointFrom bodyLocals slots dstLid op = true) :
    operandDerefBaseSpanV2 bodyLocals ls m op = none ∧
    ((∃ c, op = .constant c ∧ operandCopySpanV2 bodyLocals ls m op = none) ∨
     (∃ src, Nat.beq dstLid src = false ∧
       operandCopySpanV2 bodyLocals ls m op = some (.immPath src []))) := by
  cases op with
  | constant c => exact ⟨rfl, .inl ⟨c, rfl, rfl⟩⟩
  | copy p | move p =>
    cases p with
    | mk src proj =>
      cases proj with
      | cons _ _ => cases hDisj
      | nil =>
        unfold symOperandDisjointFrom at hDisj
        have hNe : Nat.beq dstLid src = false := by
          have h1 := bool_and_eq_true_left hDisj
          cases hB : Nat.beq dstLid src with
          | false => rfl
          | true => rw [hB] at h1; cases h1
        have h2 := bool_and_eq_true_right hDisj
        cases hTy : symGetElem? bodyLocals src with
        | none => rw [hTy] at h2; cases h2
        | some sty =>
          rw [hTy] at h2
          cases hSl : symGetElem? slots src with
          | none => rw [hSl] at h2; cases h2
          | some sl =>
            rw [hSl] at h2
            have hImm : isImmediateSlot sl = true := by
              cases sl with
              | dead => cases h2
              | uninit _ | val _ => rfl
            let ⟨c, hSlC, hLsGet⟩ := concretizeLocalsV2_getElem? args hConc hSl
            let ⟨optV, hCEq⟩ := immediate_of_concretize hImm hSlC
            rw [hCEq] at hLsGet
            rw [symGetElem?_eq] at hTy
            refine ⟨rfl, .inr ⟨src, hNe, ?_⟩⟩
            dsimp only [operandCopySpanV2, srcPlaceCopySpanV2]
            rw [hTy, hLsGet]

private theorem checkAggregateCopyHazardLoopV2_disjoint {bodyLocals : List MirTy}
    {args : List Val} {slots : List SymSlotV2} {ls : List LocalSlot}
    {m : MemoryState} {dstLid : LocalId} {aggTy : MirTy} {isArray : Bool}
    (hConc : concretizeLocalsV2 args slots = some ls) :
    ∀ (idx : Nat) (ws : List CopyPlaceSpanV2) (fieldTys : List MirTy)
      (ops : List Operand),
      fieldTys.length = ops.length →
      (∀ w, w ∈ ws → ∃ steps, w = .immPath dstLid steps) →
      ops.all (symOperandDisjointFrom bodyLocals slots dstLid) = true →
      checkAggregateCopyHazardLoopV2 bodyLocals ls m (.immPath dstLid []) aggTy
        isArray idx ws fieldTys ops = .ok ()
  | _, _, [], [], _, _, _ => rfl
  | _, _, _ :: _, [], hLen, _, _ => by cases hLen
  | _, _, [], _ :: _, hLen, _, _ => by cases hLen
  | idx, ws, fty :: restTys, op :: restOps, hLen, hWs, hAll => by
    have hHead : symOperandDisjointFrom bodyLocals slots dstLid op = true :=
      bool_and_eq_true_left hAll
    have hTail : restOps.all (symOperandDisjointFrom bodyLocals slots dstLid) = true :=
      bool_and_eq_true_right hAll
    let ⟨hNoDeref, hSpan⟩ := operandDisjoint_span (m := m) hConc hHead
    have hLen' : restTys.length = restOps.length := Nat.succ.inj hLen
    have hWsNext : ∀ (s : List ImmProjStepV2) (w : CopyPlaceSpanV2),
        w ∈ CopyPlaceSpanV2.immPath dstLid s :: ws →
        ∃ steps, w = .immPath dstLid steps := by
      intro s w hw
      cases hw with
      | head _ => exact ⟨s, rfl⟩
      | tail _ ht => exact hWs w ht
    cases hSpan with
    | inl hConst =>
      let ⟨c, hOpEq, hSpanEq⟩ := hConst
      subst hOpEq
      change (
        let opSpanOpt := operandCopySpanV2 bodyLocals ls m (.constant c)
        let clobberedByEarlier :=
          match opSpanOpt with
          | none => false
          | some opSpan => ws.any (fun w => copySpansOverlapV2 w opSpan)
        let ptrClobberedByEarlier :=
          match operandDerefBaseSpanV2 bodyLocals ls m (.constant c) with
          | none => false
          | some none => !ws.isEmpty
          | some (some ptrSpan) =>
            ws.any (fun w => copySpansOverlapV2 w ptrSpan)
        if clobberedByEarlier then Except.error FaultKind.unsupported
        else if false && (!ws.isEmpty || isMemoryCopyReprTyV2 fty) then
          Except.error FaultKind.unsupported
        else if ptrClobberedByEarlier then Except.error FaultKind.unsupported
        else
          match destAggregateSubSpanV2 (.immPath dstLid []) aggTy fty
              isArray idx with
          | none =>
            let wholeOverlap :=
              match opSpanOpt with
              | none => false
              | some opSpan => copySpansOverlapV2 (.immPath dstLid []) opSpan
            if wholeOverlap then Except.error FaultKind.unsupported
            else
              checkAggregateCopyHazardLoopV2 bodyLocals ls m
                (.immPath dstLid []) aggTy isArray (idx + 1)
                (.immPath dstLid [] :: ws) restTys restOps
          | some subSpan =>
            let selfOverlap :=
              match opSpanOpt with
              | none => false
              | some opSpan => copySpansOverlapV2 subSpan opSpan
            if selfOverlap && isMemoryCopyReprTyV2 fty then
              Except.error FaultKind.undefined
            else
              checkAggregateCopyHazardLoopV2 bodyLocals ls m
                (.immPath dstLid []) aggTy isArray (idx + 1)
                (subSpan :: ws) restTys restOps) = Except.ok ()
      dsimp only
      rw [hNoDeref, hSpanEq]
      dsimp only [destAggregateSubSpanV2]
      exact checkAggregateCopyHazardLoopV2_disjoint hConc (idx + 1) _ restTys
        restOps hLen' (hWsNext _) hTail
    | inr hLoc =>
      let ⟨src, hNe, hSpanEq⟩ := hLoc
      have hClob :
          ws.any (fun w => copySpansOverlapV2 w (.immPath src [])) = false :=
        list_any_immPath_ne hNe hWs
      have hSelf : (copySpansOverlapV2
          (.immPath dstLid
            ([] ++ [if isArray = true then ImmProjStepV2.index idx
                    else .field idx]))
          (.immPath src []) && isMemoryCopyReprTyV2 fty) = false := by
        rw [copySpansOverlapV2_immPath_ne hNe]; rfl
      cases op with
      | constant c =>
        dsimp only [operandCopySpanV2] at hSpanEq; cases hSpanEq
      | copy p =>
        dsimp only [checkAggregateCopyHazardLoopV2]
        rw [hNoDeref, hSpanEq]
        dsimp only [destAggregateSubSpanV2]
        rw [ite_bool_false hClob, ite_bool_false rfl, ite_bool_false hSelf]
        exact checkAggregateCopyHazardLoopV2_disjoint hConc (idx + 1) _ restTys
          restOps hLen' (hWsNext _) hTail
      | move p =>
        dsimp only [checkAggregateCopyHazardLoopV2]
        rw [hNoDeref, hSpanEq]
        dsimp only [destAggregateSubSpanV2]
        rw [ite_bool_false hClob, ite_bool_false rfl, ite_bool_false hSelf]
        exact checkAggregateCopyHazardLoopV2_disjoint hConc (idx + 1) _ restTys
          restOps hLen' (hWsNext _) hTail

private theorem list_length_map {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (list_length_map f rest)

private theorem symMirTyListEq_length :
    ∀ {xs ys : List MirTy}, symMirTyListEq xs ys = true → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: r1, _ :: r2, h =>
    congrArg Nat.succ (symMirTyListEq_length (bool_and_eq_true_right h))

private theorem symEvalOperandsV2_length {bodyLocals : List MirTy} :
    ∀ {slots slots1 : List SymSlotV2} {ops : List Operand}
      {typedSvs : List (MirTy × SymValV2)},
      symEvalOperandsV2 bodyLocals slots ops = some (typedSvs, slots1) →
      typedSvs.length = ops.length
  | _, _, [], _, h => by cases h; rfl
  | slots, slots1, op :: rest, typedSvs, h => by
    dsimp only [symEvalOperandsV2] at h
    cases h1 : symEvalOperandV2 bodyLocals slots op with
    | none => rw [h1] at h; cases h
    | some r1 =>
      let (_, _, sMid) := r1
      rw [h1] at h
      dsimp only at h
      cases h2 : symEvalOperandsV2 bodyLocals sMid rest with
      | none => rw [h2] at h; cases h
      | some r2 =>
        rw [h2] at h; cases h
        exact congrArg Nat.succ (symEvalOperandsV2_length h2)

private theorem checkAssignCopyHazardV2_of_safe {bodyLocals : List MirTy}
    {args : List Val} {slots slots1 : List SymSlotV2} {ls : List LocalSlot}
    {m : MemoryState} {lid : LocalId} {dstTy : MirTy} {rv : Rvalue}
    {sv : SymValV2} {obs : List SymObligationV2} {dstSlot : SymSlotV2}
    (hConc : concretizeLocalsV2 args slots = some ls)
    (hDstSlot : symGetElem? slots lid = some dstSlot)
    (hDstImm : isImmediateSlot dstSlot = true)
    (hSafe : symAssignHazardSafe bodyLocals slots lid rv = true)
    (hRv : symEvalRvalueV2 bodyLocals slots dstTy rv = some (sv, slots1, obs)) :
    checkAssignCopyHazardV2 bodyLocals ls m (.local lid) dstTy rv = .ok () := by
  let ⟨dstC, hDstC, hDstLs⟩ := concretizeLocalsV2_getElem? args hConc hDstSlot
  let ⟨dstOpt, hDstEq⟩ := immediate_of_concretize hDstImm hDstC
  rw [hDstEq] at hDstLs
  have hDestSpan : destCopySpanV2 ls (.local lid) dstTy = some (.immPath lid []) := by
    dsimp only [destCopySpanV2]; rw [hDstLs]
  cases rv with
  | use op | useRetag op =>
    cases op with
    | constant _ => rfl
    | copy p | move p =>
      dsimp only [checkAssignCopyHazardV2]
      cases hMemCopy : isMemoryCopyReprTyV2 dstTy with
      | false => rw [Bool.not_false]; rfl
      | true =>
        rw [Bool.not_true]
        dsimp only [symAssignHazardSafe] at hSafe
        let ⟨_, hSpan⟩ := operandDisjoint_span (m := m) hConc hSafe
        cases hSpan with
        | inl hC => let ⟨_, hEq, _⟩ := hC; cases hEq
        | inr hL =>
          let ⟨src, hNe, hSrcSpan⟩ := hL
          rw [hDestSpan]
          have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls m p = some (.immPath src []) := hSrcSpan
          rw [hSrcEq]
          dsimp only
          rw [copySpansOverlapV2_immPath_ne hNe]
          rfl
  | ref _ _ => rfl
  | unaryOp _ _ => rfl
  | aggregateTuple fields =>
    dsimp only [checkAssignCopyHazardV2]
    cases hRepr : copyReprOfTyV2 dstTy with
    | zst _ => rfl
    | scalar _ | scalarPair _ | memoryCopy =>
      cases dstTy with
      | unit =>
        dsimp only [symEvalRvalueV2, asTupleOrUnitTy?] at hRv
        cases hEmp : fields.isEmpty with
        | false => rw [hEmp] at hRv; cases hRv
        | true => cases hRepr
      | tuple fieldTys =>
        dsimp only [symEvalRvalueV2, asTupleOrUnitTy?] at hRv
        cases hOps : symEvalOperandsV2 bodyLocals slots fields with
        | none => rw [hOps] at hRv; cases hRv
        | some r =>
          rw [hOps] at hRv
          dsimp only at hRv
          cases hEq : symMirTyListEq (r.1.map Prod.fst) fieldTys with
          | false => rw [hEq] at hRv; cases hRv
          | true =>
            have hLen : fieldTys.length = fields.length := by
              have h1 := symMirTyListEq_length hEq
              have h2 := symEvalOperandsV2_length hOps
              rw [list_length_map, h2] at h1
              exact h1.symm
            rw [hDestSpan]
            exact checkAggregateCopyHazardLoopV2_disjoint hConc 0 [] fieldTys fields
              hLen (fun _ h => by cases h) hSafe
      | bool | int _ _ | char | ordering | never | enum _ | ref _ _
      | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
      | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hRv
  | aggregateArray elemTy elems =>
    dsimp only [checkAssignCopyHazardV2]
    cases hRepr : copyReprOfTyV2 dstTy with
    | zst _ => rfl
    | scalar _ | scalarPair _ | memoryCopy =>
      rw [hDestSpan]
      exact checkAggregateCopyHazardLoopV2_disjoint hConc 0 []
        (List.replicate elems.length elemTy) elems
        (by
          have hRep : ∀ (n : Nat) (x : MirTy), (List.replicate n x).length = n := by
            intro n x; induction n with | zero => rfl | succ k ih => exact congrArg Nat.succ ih
          exact hRep elems.length elemTy)
        (fun _ h => by cases h) hSafe
  | binaryOp _ _ _ | cast _ _ _ | discriminant _ | addressOf _ _
  | fakeAddressOf _ | repeat_ _ _ _ | aggregateStruct _ _
  | aggregateRangeTo _ | aggregateRangeFrom _ | aggregateRange _ _
  | aggregateOption _ _ | aggregateOrdering _ | unsupported => cases hSafe

private theorem symEvalOperandsV2_sound {bodyLocals : List MirTy}
    {args : List Val} {m : MemoryState} :
    ∀ {slots slots1 : List SymSlotV2} {ls : List LocalSlot}
      {ops : List Operand} {typedSvs : List (MirTy × SymValV2)},
      concretizeLocalsV2 args slots = some ls →
      symEvalOperandsV2 bodyLocals slots ops = some (typedSvs, slots1) →
      ∃ typedVals ls1,
        evalSymValsV2 args (typedSvs.map Prod.snd) = some (argValues typedVals) ∧
        typedVals.map Prod.fst = typedSvs.map Prod.fst ∧
        concretizeLocalsV2 args slots1 = some ls1 ∧
        evalArgOperandsV2 bodyLocals ls m ops = .ok (typedVals, ls1, m)
  | slots, slots1, ls, [], typedSvs, hConc, hOps => by
    cases hOps
    exact ⟨[], ls, rfl, rfl, hConc, rfl⟩
  | slots, slots1, ls, op :: rest, typedSvs, hConc, hOps => by
    unfold symEvalOperandsV2 at hOps
    cases h1 : symEvalOperandV2 bodyLocals slots op with
    | none => rw [h1] at hOps; cases hOps
    | some r1 =>
      let (ty, sv, sMid) := r1
      rw [h1] at hOps
      dsimp only at hOps
      cases h2 : symEvalOperandsV2 bodyLocals sMid rest with
      | none => rw [h2] at hOps; cases hOps
      | some r2 =>
        let (more, sEnd) := r2
        rw [h2] at hOps
        cases hOps
        let ⟨v, lsMid, hEv, hConcMid, hSlot1⟩ :=
          symEvalOperandV2_sound (m := m) hConc h1
        let ⟨moreVals, lsEnd, hEvMore, hTysMore, hConcEnd, hRestEval⟩ :=
          symEvalOperandsV2_sound (m := m) hConcMid h2
        refine ⟨(ty, v) :: moreVals, lsEnd, ?_, ?_, hConcEnd, ?_⟩
        · change (match sv.eval args with
            | none => none
            | some vh =>
              match evalSymValsV2 args (more.map Prod.snd) with
              | none => none
              | some vt => some (vh :: vt)) = some (v :: argValues moreVals)
          rw [hEv, hEvMore]
        · exact congrArg (ty :: ·) hTysMore
        · unfold evalArgOperandsV2
          rw [hSlot1]
          dsimp only
          rw [hRestEval]

private theorem checkValV2List_of_obs {args : List Val} {m : MemoryState} :
    ∀ {typedSvs : List (MirTy × SymValV2)} {vs : List Val} {fieldTys : List MirTy},
      evalSymValsV2 args (typedSvs.map Prod.snd) = some vs →
      symMirTyListEq (typedSvs.map Prod.fst) fieldTys = true →
      symObligationsHoldV2 args m (typedSvs.map (fun p => SymObligationV2.checkVal p.2 p.1)) →
      checkValV2List vs fieldTys = true
  | [], vs, [], hEv, _, _ => by cases hEv; rfl
  | [], _, _ :: _, _, hEq, _ => by cases hEq
  | _ :: _, _, [], _, hEq, _ => by cases hEq
  | (ty, sv) :: rest, vs, fty :: frest, hEv, hEq, hObs => by
    change (match sv.eval args with
      | none => none
      | some vh =>
        match evalSymValsV2 args (rest.map Prod.snd) with
        | none => none
        | some vt => some (vh :: vt)) = some vs at hEv
    cases hS : sv.eval args with
    | none => rw [hS] at hEv; cases hEv
    | some vh =>
      rw [hS] at hEv
      cases hT : evalSymValsV2 args (rest.map Prod.snd) with
      | none => rw [hT] at hEv; cases hEv
      | some vt =>
        rw [hT] at hEv; cases hEv
        change (symMirTyEq ty fty &&
          symMirTyListEq (rest.map Prod.fst) frest) = true at hEq
        have hTyEq : ty = fty := symMirTyEq_sound (bool_and_eq_true_left hEq)
        let ⟨⟨v0, hEv0, hChk0⟩, hObsRest⟩ := hObs
        rw [hS] at hEv0; cases hEv0
        change (checkValV2 vh fty && checkValV2List vt frest) = true
        rw [← hTyEq, hChk0]
        exact checkValV2List_of_obs hT (bool_and_eq_true_right hEq) hObsRest

private theorem checkValUniformV2_of_obs {args : List Val} {m : MemoryState}
    {dstElem : MirTy} :
    ∀ {typedSvs : List (MirTy × SymValV2)} {vs : List Val},
      evalSymValsV2 args (typedSvs.map Prod.snd) = some vs →
      symObligationsHoldV2 args m (typedSvs.map (fun p => SymObligationV2.checkVal p.2 dstElem)) →
      checkValUniformV2 (fun v => checkValV2 v dstElem) vs = true
  | [], vs, hEv, _ => by cases hEv; rfl
  | (_, sv) :: rest, vs, hEv, hObs => by
    change (match sv.eval args with
      | none => none
      | some vh =>
        match evalSymValsV2 args (rest.map Prod.snd) with
        | none => none
        | some vt => some (vh :: vt)) = some vs at hEv
    cases hS : sv.eval args with
    | none => rw [hS] at hEv; cases hEv
    | some vh =>
      rw [hS] at hEv
      cases hT : evalSymValsV2 args (rest.map Prod.snd) with
      | none => rw [hT] at hEv; cases hEv
      | some vt =>
        rw [hT] at hEv; cases hEv
        let ⟨⟨v0, hEv0, hChk0⟩, hObsRest⟩ := hObs
        rw [hS] at hEv0; cases hEv0
        change (checkValV2 vh dstElem &&
          checkValUniformV2 (fun v => checkValV2 v dstElem) vt) = true
        rw [hChk0]
        exact checkValUniformV2_of_obs hT hObsRest

private theorem symVal_eval_list_eq (args : List Val) :
    ∀ xs : List SymValV2,
      @SymValV2.rec_1 (fun _ => Option Val) (fun _ => Option (List Val))
        (fun idx => Trusted.MirSemantics.getElem? args idx)
        (fun v => some v)
        (fun _ ih => match ih with | some v => valBoolNot? v | none => none)
        (fun _ ih => match ih with | some vs => some (Val.tuple vs) | none => none)
        (fun _ ih => match ih with | some vs => some (Val.array vs) | none => none)
        (some [])
        (fun _ _ ihH ihT =>
          match ihH with
          | none => none
          | some v =>
            match ihT with
            | none => none
            | some vs => some (v :: vs))
        xs = evalSymValsV2 args xs
  | [] => rfl
  | x :: rest =>
    congrArg
      (fun acc =>
        match x.eval args with
        | none => none
        | some v =>
          match acc with
          | none => none
          | some vs => some (v :: vs))
      (symVal_eval_list_eq args rest)

private theorem symVal_eval_tuple_eq (args : List Val) (svs : List SymValV2) :
    (SymValV2.tuple svs).eval args =
      match evalSymValsV2 args svs with
      | some vs => some (Val.tuple vs)
      | none => none :=
  congrArg (fun o => match o with | some vs => some (Val.tuple vs) | none => none)
    (symVal_eval_list_eq args svs)

private theorem symVal_eval_array_eq (args : List Val) (svs : List SymValV2) :
    (SymValV2.array svs).eval args =
      match evalSymValsV2 args svs with
      | some vs => some (Val.array vs)
      | none => none :=
  congrArg (fun o => match o with | some vs => some (Val.array vs) | none => none)
    (symVal_eval_list_eq args svs)

private theorem symEvalRvalueV2_sound {bodyLocals : List MirTy}
    {args : List Val} {m : MemoryState} {slots slots1 : List SymSlotV2}
    {ls : List LocalSlot} {dstTy : MirTy} {rv : Rvalue} {sv : SymValV2}
    {obs : List SymObligationV2}
    (hConc : concretizeLocalsV2 args slots = some ls)
    (hRv : symEvalRvalueV2 bodyLocals slots dstTy rv = some (sv, slots1, obs))
    (hObs : symObligationsHoldV2 args m obs) :
    ∃ v ls1, sv.eval args = some v ∧
      concretizeLocalsV2 args slots1 = some ls1 ∧
      evalRvalueV2 bodyLocals ls m dstTy rv = .ok (v, ls1, m) := by
  cases rv with
  | use opnd =>
    dsimp only [symEvalRvalueV2] at hRv
    cases hOp : symEvalOperandV2 bodyLocals slots opnd with
    | none => rw [hOp] at hRv; cases hRv
    | some r =>
      let (srcTy, sv0, s1) := r
      rw [hOp] at hRv
      dsimp only at hRv
      cases hEq : symMirTyEq srcTy dstTy with
      | false => rw [hEq] at hRv; cases hRv
      | true =>
        rw [hEq] at hRv; cases hRv
        let ⟨v, ls1, hEv, hConc1, hSlot⟩ := symEvalOperandV2_sound (m := m) hConc hOp
        refine ⟨v, ls1, hEv, hConc1, ?_⟩
        dsimp only [evalRvalueV2]
        rw [hSlot]
        dsimp only
        rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hEq]; rfl)]
  | useRetag opnd =>
    dsimp only [symEvalRvalueV2] at hRv
    cases hOp : symEvalOperandV2 bodyLocals slots opnd with
    | none => rw [hOp] at hRv; cases hRv
    | some r =>
      let (srcTy, sv0, s1) := r
      rw [hOp] at hRv
      dsimp only at hRv
      cases hEq : symMirTyEq srcTy dstTy with
      | false => rw [hEq] at hRv; cases hRv
      | true =>
        rw [hEq] at hRv; cases hRv
        let ⟨v, ls1, hEv, hConc1, hSlot⟩ := symEvalOperandV2_sound (m := m) hConc hOp
        let ⟨⟨v0, hEv0, hRef0⟩, _⟩ := hObs
        rw [hEv] at hEv0; cases hEv0
        refine ⟨v, ls1, hEv, hConc1, ?_⟩
        dsimp only [evalRvalueV2]
        rw [hSlot]
        dsimp only
        rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hEq]; rfl)]
        rw [ite_bool_false (by rw [hRef0]; rfl)]
  | ref reqMut p =>
    cases p with
    | mk lid proj =>
      cases proj with
      | nil => cases hRv
      | cons e rest =>
        cases e with
        | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported =>
          cases rest <;> cases hRv
        | deref =>
          cases rest with
          | cons _ _ => cases hRv
          | nil =>
            dsimp only [symEvalRvalueV2, isSingleDerefProj, isDerefProj] at hRv
            cases dstTy with
            | ref dstMut dstPt =>
              dsimp only [asRefTy?] at hRv
              cases hTy : symGetElem? bodyLocals lid with
              | none => rw [hTy] at hRv; cases hRv
              | some sty =>
                rw [hTy] at hRv
                cases sty with
                | ref srcMut srcPt =>
                  dsimp only [asRefTy?] at hRv
                  cases hSl : symGetElem? slots lid with
                  | none => rw [hSl] at hRv; cases hRv
                  | some sl =>
                    rw [hSl] at hRv
                    cases sl with
                    | dead | uninit _ => cases hRv
                    | val sv0 =>
                      dsimp only at hRv
                      cases hCond : (Mutability.beq reqMut dstMut &&
                          symMirTyEq srcPt dstPt &&
                          !(Mutability.beq srcMut .shared && Mutability.beq reqMut .mut)) with
                      | false => rw [hCond] at hRv; cases hRv
                      | true =>
                        rw [hCond] at hRv; cases hRv
                        have hMutEq : reqMut = dstMut := by
                          have h1 := bool_and_eq_true_left (bool_and_eq_true_left hCond)
                          cases reqMut <;> cases dstMut <;> first | rfl | cases h1
                        have hPtEq : srcPt = dstPt :=
                          symMirTyEq_sound
                            (bool_and_eq_true_right (bool_and_eq_true_left hCond))
                        have hMutOk : (Mutability.beq srcMut .shared &&
                            Mutability.beq reqMut .mut) = false := by
                          have h2 := bool_and_eq_true_right hCond
                          cases hB : (Mutability.beq srcMut .shared &&
                            Mutability.beq reqMut .mut) with
                          | false => rfl
                          | true => rw [hB] at h2; cases h2
                        subst hMutEq; subst hPtEq
                        let ⟨c, hSlC, hLsGet⟩ := concretizeLocalsV2_getElem? args hConc hSl
                        dsimp only [SymSlotV2.concretize] at hSlC
                        cases hEv : sv.eval args with
                        | none => rw [hEv] at hSlC; cases hSlC
                        | some v =>
                          rw [hEv] at hSlC; cases hSlC
                          let ⟨⟨v0, hEv0, hRefOk⟩, _⟩ := hObs
                          rw [hEv] at hEv0; cases hEv0
                          rw [symGetElem?_eq] at hTy
                          exact ⟨v, ls, rfl, hConc,
                            evalRvalueV2_ref_deref_ok hTy hLsGet hMutOk hRefOk⟩
                | bool | int _ _ | char | ordering | unit | never | tuple _ | enum _
                | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
                | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hRv
            | bool | int _ _ | char | ordering | unit | never | tuple _ | enum _
            | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
            | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hRv
  | unaryOp uop opnd =>
    cases uop with
    | neg | ptrMetadata => cases hRv
    | not =>
      dsimp only [symEvalRvalueV2] at hRv
      cases dstTy with
      | bool =>
        cases hOp : symEvalOperandV2 bodyLocals slots opnd with
        | none => rw [hOp] at hRv; cases hRv
        | some r =>
          let (srcTy, sv0, s1) := r
          rw [hOp] at hRv
          cases srcTy with
          | bool =>
            cases hRv
            let ⟨v, ls1, hEv, hConc1, hSlot⟩ :=
              symEvalOperandV2_sound (m := m) hConc hOp
            let ⟨⟨v0, hEv0, hChkB⟩, _⟩ := hObs
            rw [hEv] at hEv0; cases hEv0
            cases hV : v with
            | bool b =>
              refine ⟨.bool (!b), ls1, ?_, hConc1, ?_⟩
              · change (match sv0.eval args with
                  | some v0 => valBoolNot? v0
                  | none => none) = some (Val.bool (!b))
                rw [hEv, hV]; rfl
              · dsimp only [evalRvalueV2]
                rw [evalPrimitiveOperandV2_of_slot (hV ▸ hSlot)]
                rfl
            | optionVal o => rw [hV] at hChkB; cases o <;> cases hChkB
            | boxPtr _ o => rw [hV] at hChkB; cases o <;> cases hChkB
            | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
            | slicePtr _ _ | tuple _ | array _ | rangeTo _ | rangeFrom _
            | range _ _ | vec _ _ _ | bytes _ => rw [hV] at hChkB; cases hChkB
          | int _ _ | char | ordering | unit | never | tuple _ | enum _ | ref _ _
          | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
          | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hRv
      | int _ _ | char | ordering | unit | never | tuple _ | enum _ | ref _ _
      | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
      | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hRv
  | aggregateTuple fields =>
    dsimp only [symEvalRvalueV2] at hRv
    cases dstTy with
    | unit =>
      dsimp only [asTupleOrUnitTy?] at hRv
      cases hEmp : fields.isEmpty with
      | false => rw [hEmp] at hRv; cases hRv
      | true =>
        rw [hEmp] at hRv; cases hRv
        refine ⟨.unit, ls, rfl, hConc, ?_⟩
        dsimp only [evalRvalueV2]
        rw [hEmp]
        rfl
    | tuple fieldTys =>
      dsimp only [asTupleOrUnitTy?] at hRv
      cases hOps : symEvalOperandsV2 bodyLocals slots fields with
      | none => rw [hOps] at hRv; cases hRv
      | some r =>
        let (typedSvs, s1) := r
        rw [hOps] at hRv
        dsimp only at hRv
        cases hEq : symMirTyListEq (typedSvs.map Prod.fst) fieldTys with
        | false => rw [hEq] at hRv; cases hRv
        | true =>
          rw [hEq] at hRv; cases hRv
          let ⟨typedVals, ls1, hEvList, _, hConc1, hArgEval⟩ :=
            symEvalOperandsV2_sound (m := m) hConc hOps
          have hChkList : checkValV2List (argValues typedVals) fieldTys = true :=
            checkValV2List_of_obs hEvList hEq hObs
          refine ⟨.tuple (argValues typedVals), ls1, ?_, hConc1, ?_⟩
          · rw [symVal_eval_tuple_eq, hEvList]
          · dsimp only [evalRvalueV2]
            rw [hArgEval]
            dsimp only
            rw [ite_bool_false (by rw [hChkList]; rfl)]
    | bool | int _ _ | char | ordering | never | enum _ | ref _ _
    | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
    | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hRv
  | aggregateArray elemTy elems =>
    dsimp only [symEvalRvalueV2] at hRv
    cases dstTy with
    | array dstElem dstLen =>
      dsimp only [asArrayTy?] at hRv
      cases hCond : (symMirTyEq elemTy dstElem && Nat.beq elems.length dstLen) with
      | false => rw [hCond] at hRv; cases hRv
      | true =>
        rw [hCond] at hRv
        cases hOps : symEvalOperandsV2 bodyLocals slots elems with
        | none => rw [hOps] at hRv; cases hRv
        | some r =>
          let (typedSvs, s1) := r
          rw [hOps] at hRv
          dsimp only at hRv
          cases hAll : typedSvs.all (fun p => symMirTyEq p.1 dstElem) with
          | false => rw [hAll] at hRv; cases hRv
          | true =>
            rw [hAll] at hRv; cases hRv
            let ⟨typedVals, ls1, hEvList, _, hConc1, hArgEval⟩ :=
              symEvalOperandsV2_sound (m := m) hConc hOps
            have hChkUnif : checkValUniformV2 (fun v => checkValV2 v dstElem)
                (argValues typedVals) = true :=
              checkValUniformV2_of_obs hEvList hObs
            have hNotCond : (!MirTy.beq elemTy dstElem || !Nat.beq elems.length dstLen) = false := by
              rw [symMirTyEq_mirTyBeq (bool_and_eq_true_left hCond),
                bool_and_eq_true_right hCond]; rfl
            refine ⟨.array (argValues typedVals), ls1, ?_, hConc1, ?_⟩
            · rw [symVal_eval_array_eq, hEvList]
            · dsimp only [evalRvalueV2]
              rw [ite_bool_false hNotCond, hArgEval]
              dsimp only
              rw [ite_bool_false (by rw [hChkUnif]; rfl)]
    | bool | int _ _ | char | ordering | unit | never | tuple _ | enum _
    | ref _ _ | rawPtr _ _ | slice _ | str | rangeTo _ | rangeFrom _
    | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hRv
  | binaryOp _ _ _ | cast _ _ _ | discriminant _ | addressOf _ _
  | fakeAddressOf _ | repeat_ _ _ _ | aggregateStruct _ _
  | aggregateRangeTo _ | aggregateRangeFrom _ | aggregateRange _ _
  | aggregateOption _ _ | aggregateOrdering _ | unsupported => cases hRv

private theorem symStepStmtV2_sound {p : Program} {body : Body}
    {bb : BasicBlock} {args : List Val} {cm : CallerMemory} {m : MemoryState}
    {f f' : SymFrameV2} {ls : List LocalSlot} {stmt : StatementKind}
    {obs : List SymObligationV2}
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = some stmt)
    (hConc : concretizeLocalsV2 args f.locals = some ls)
    (hStep : symStepStmtV2 body f stmt = .ok (f', obs))
    (hObs : symObligationsHoldV2 args m obs) :
    ∃ ls', concretizeLocalsV2 args f'.locals = some ls' ∧
      f'.defId = f.defId ∧ f'.blockIdx = f.blockIdx ∧
      f'.stmtIdx = f.stmtIdx + 1 ∧
      evalStepV2 p (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) cm m) =
        .step (stateV2 (frameV2 f'.defId f'.blockIdx f'.stmtIdx ls') cm m) := by
  cases stmt with
  | nop =>
    cases hStep
    exact ⟨ls, hConc, rfl, rfl, rfl, evalStepV2_nop hBody hBB hStmt⟩
  | storageLive lid =>
    dsimp only [symStepStmtV2] at hStep
    cases hTy : symGetElem? body.locals lid with
    | none => rw [hTy] at hStep; cases hStep
    | some ty =>
      rw [hTy] at hStep
      cases hOld : symGetElem? f.locals lid with
      | none => rw [hOld] at hStep; cases hStep
      | some oldSl =>
        rw [hOld] at hStep
        dsimp only at hStep
        cases hSet : symSetElem? f.locals lid (.uninit ty) with
        | none => rw [hSet] at hStep; cases hStep
        | some l1 =>
          rw [hSet] at hStep; cases hStep
          let ⟨oldC, hOldC, hLsGet⟩ := concretizeLocalsV2_getElem? args hConc hOld
          let ⟨ls1, hSetLs, hConc1⟩ :=
            concretizeLocalsV2_setElem? args hConc hSet (c := liveUninitSlot ty) rfl
          rw [symGetElem?_eq] at hTy
          exact ⟨ls1, hConc1, rfl, rfl, rfl,
            evalStepV2_storageLive hBody hBB hStmt hTy hLsGet hSetLs
              (deallocateLocal_of_concretize hOldC)⟩
  | storageDead lid =>
    dsimp only [symStepStmtV2] at hStep
    cases hZ : Nat.beq lid 0 with
    | true => rw [hZ] at hStep; cases hStep
    | false =>
      rw [hZ] at hStep
      cases hOld : symGetElem? f.locals lid with
      | none => rw [hOld] at hStep; cases hStep
      | some oldSl =>
        rw [hOld] at hStep
        dsimp only at hStep
        cases hSet : symSetElem? f.locals lid .dead with
        | none => rw [hSet] at hStep; cases hStep
        | some l1 =>
          rw [hSet] at hStep; cases hStep
          let ⟨oldC, hOldC, hLsGet⟩ := concretizeLocalsV2_getElem? args hConc hOld
          let ⟨ls1, hSetLs, hConc1⟩ :=
            concretizeLocalsV2_setElem? args hConc hSet (c := .dead) rfl
          exact ⟨ls1, hConc1, rfl, rfl, rfl,
            evalStepV2_storageDead hBody hBB hStmt hZ hLsGet hSetLs
              (deallocateLocal_of_concretize hOldC)⟩
  | assign dst rv =>
    cases dst with
    | mk lid proj =>
      cases proj with
      | cons _ _ => cases hStep
      | nil =>
        dsimp only [symStepStmtV2] at hStep
        cases hDst0 : symGetElem? f.locals lid with
        | none => rw [hDst0] at hStep; cases hStep
        | some dstSl0 =>
          rw [hDst0] at hStep
          dsimp only at hStep
          cases hGuard : (!isImmediateSlot dstSl0 ||
              !symAssignHazardSafe body.locals f.locals lid rv) with
          | true => rw [hGuard] at hStep; cases hStep
          | false =>
            rw [hGuard] at hStep
            have hDstImm0 : isImmediateSlot dstSl0 = true := by
              cases hI : isImmediateSlot dstSl0 with
              | true => rfl
              | false => rw [hI] at hGuard; cases hGuard
            have hHazSafe : symAssignHazardSafe body.locals f.locals lid rv = true := by
              cases hS : symAssignHazardSafe body.locals f.locals lid rv with
              | true => rfl
              | false => rw [hDstImm0, hS] at hGuard; cases hGuard
            cases hTy : symGetElem? body.locals lid with
            | none => rw [hTy] at hStep; cases hStep
            | some dstTy =>
              rw [hTy] at hStep
              dsimp only at hStep
              cases hRv : symEvalRvalueV2 body.locals f.locals dstTy rv with
              | none => rw [hRv] at hStep; cases hStep
              | some r =>
                let (sv, s1, rvObs) := r
                rw [hRv] at hStep
                dsimp only at hStep
                cases hSlot : symGetElem? s1 lid with
                | none => rw [hSlot] at hStep; cases hStep
                | some sl1 =>
                  rw [hSlot] at hStep
                  dsimp only at hStep
                  cases hImm : isImmediateSlot sl1 with
                  | false => rw [hImm] at hStep; cases hStep
                  | true =>
                    rw [hImm] at hStep
                    cases hSet : symSetElem? s1 lid (.val sv) with
                    | none => rw [hSet] at hStep; cases hStep
                    | some s2 =>
                      rw [hSet] at hStep; cases hStep
                      let ⟨hRvObs, hChkObs⟩ := (symObligationsHoldV2_append.mp hObs)
                      let ⟨v, ls1, hEv, hConc1, hEvalRv⟩ :=
                        symEvalRvalueV2_sound hConc hRv hRvObs
                      let ⟨⟨v0, hEv0, hChk0⟩, _⟩ := hChkObs
                      rw [hEv] at hEv0; cases hEv0
                      let ⟨oldC, hOldC, hLs1Get⟩ :=
                        concretizeLocalsV2_getElem? args hConc1 hSlot
                      let ⟨oldOpt, hOldEq⟩ := immediate_of_concretize hImm hOldC
                      rw [hOldEq] at hLs1Get
                      have hNewSl : (SymSlotV2.val sv).concretize args =
                          some (.immediate (some v)) := by
                        dsimp only [SymSlotV2.concretize]; rw [hEv]
                      let ⟨ls2, hSetLs2, hConc2⟩ :=
                        concretizeLocalsV2_setElem? args hConc1 hSet hNewSl
                      rw [symGetElem?_eq] at hTy
                      have hPlaceTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some dstTy := by
                        unfold placeStaticTyV2; rw [hTy]
                      have hHazOk := checkAssignCopyHazardV2_of_safe (m := m)
                        hConc hDst0 hDstImm0 hHazSafe hRv
                      exact ⟨ls2, hConc2, rfl, rfl, rfl,
                        evalStepV2_assign_local hBody hBB hStmt hPlaceTy hEvalRv
                          (writePlaceDestV2_immediate_ok hChk0 hLs1Get hSetLs2)
                          hHazOk⟩
  | unsupported => cases hStep

/-- Predicate expressing that every leaf, branch, guard, and modular cutpoint of
`tree` satisfies `post` from `(args, cm, entryMemoryWithCaller cm)`. -/
@[expose] noncomputable def SymTreeHoldsV2 (p : Program) (q : Query) (post : TerminalOut → Prop)
    (onCutBlock : BasicBlockId → FrameState → Prop)
    (onCutCall : DefId → List Val → LocalId → BasicBlockId → FrameState → Prop) :
    SymTreeV2 → Prop
  | .ret retTy retSv obs =>
    symObligationsHoldV2 q.args (entryMemoryWithCaller q.callerMem) obs ∧
    ∃ retVal, retSv.eval q.args = some retVal ∧
      refsValidInMem (entryMemoryWithCaller q.callerMem) retTy retVal = true ∧
      spansPairwiseDisjoint
        (valueAccessSpans (entryMemoryWithCaller q.callerMem) retTy retVal) = true ∧
      post (.returned ⟨retVal, q.callerMem⟩)
  | .splitBool condSv obs onFalse onTrue =>
    symObligationsHoldV2 q.args (entryMemoryWithCaller q.callerMem) obs ∧
    ∃ b : Bool, condSv.eval q.args = some (.bool b) ∧
      (b = false → SymTreeHoldsV2 p q post onCutBlock onCutCall onFalse) ∧
      (b = true → SymTreeHoldsV2 p q post onCutBlock onCutCall onTrue)
  | .assertGuard condSv expected obs next =>
    symObligationsHoldV2 q.args (entryMemoryWithCaller q.callerMem) obs ∧
    condSv.eval q.args = some (.bool expected) ∧
    SymTreeHoldsV2 p q post onCutBlock onCutCall next
  | .cutBlock bb f obs =>
    symObligationsHoldV2 q.args (entryMemoryWithCaller q.callerMem) obs ∧
    ∃ fr, f.concretize q.args = some fr ∧ onCutBlock bb fr
  | .cutCall callee argSvs dst target f obs =>
    symObligationsHoldV2 q.args (entryMemoryWithCaller q.callerMem) obs ∧
    ∃ argVals fr, evalSymValsV2 q.args argSvs = some argVals ∧
      f.concretize q.args = some fr ∧
      onCutCall callee argVals dst target fr

/-- Single-step Profile v2 `.return_` from an entry-memory frame, discharging
`refsStayInCallerMem` and `hasEscapingRodataPtr` universally for any `MirTy`. -/
theorem evalStepV2_return_entry_any {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {retTy : MirTy} {retVal : Val}
    (hCM : validCallerMemory cm = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 = some (.immediate (some retVal)))
    (hValid : refsValidInMem (entryMemoryWithCaller cm) retTy retVal = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) retTy retVal) = true) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm (entryMemoryWithCaller cm)) =
      .done (.returned ⟨retVal, cm⟩) := by
  have hStay := refsStayInCallerMem_of_entry_refsValid cm retTy retVal hValid
  have hNoRo := hasEscapingRodataPtr_entry_false cm retTy retVal
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  exact evalTerminatorV2_return_ok_of_retMem hTerm hCleanup hRetTy hRetSlot
    hNoRo hStay hValid hDisj (extractReturnMemoryV2_entry_eq l hCM)

private theorem symExecTreeV2_extractObs {p : Program} {body : Body}
    {q : Query} {cuts : SymCutConfigV2} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → Prop}
    {onCutCall : DefId → List Val → LocalId → BasicBlockId → FrameState → Prop} :
    ∀ {fl : Nat} {fx : SymFrameV2} {ox : List SymObligationV2} {tx : SymTreeV2},
      symExecTreeV2 body cuts fl fx ox = .ok tx →
      SymTreeHoldsV2 p q post onCutBlock onCutCall tx →
      symObligationsHoldV2 q.args (entryMemoryWithCaller q.callerMem) ox
  | 0, _, _, _, h, _ => by cases h
  | fl' + 1, fx, ox, tx, hEx, hHo => by
    dsimp only [symExecTreeV2] at hEx
    cases hC : (Nat.beq fx.stmtIdx 0 && natElem fx.blockIdx cuts.cutBlocks) with
    | true => rw [hC] at hEx; cases hEx; exact hHo.1
    | false =>
      rw [hC, ite_bool_false rfl] at hEx
      cases hB0 : symGetElem? body.basicBlocks fx.blockIdx with
      | none => rw [hB0] at hEx; cases hEx
      | some bb0 =>
        rw [hB0] at hEx
        dsimp only at hEx
        cases hS0 : symGetElem? bb0.statements fx.stmtIdx with
        | some st0 =>
          rw [hS0] at hEx
          dsimp only at hEx
          cases hSt0 : symStepStmtV2 body fx st0 with
          | error _ => rw [hSt0] at hEx; cases hEx
          | ok r0 =>
            rw [hSt0] at hEx
            dsimp only at hEx
            exact (symObligationsHoldV2_append.mp
              (symExecTreeV2_extractObs hEx hHo)).1
        | none =>
          rw [hS0] at hEx
          dsimp only at hEx
          cases hLen0 : Nat.beq fx.stmtIdx bb0.statements.length with
          | false => rw [hLen0] at hEx; cases hEx
          | true =>
            rw [hLen0, Bool.not_true, ite_bool_false rfl] at hEx
            cases hT0 : bb0.terminator with
            | goto tgt0 =>
              rw [hT0] at hEx; exact symExecTreeV2_extractObs hEx hHo
            | return_ =>
              rw [hT0] at hEx
              dsimp only at hEx
              cases hCl0 : bb0.cleanup with
              | true => rw [hCl0] at hEx; cases hEx
              | false =>
                rw [hCl0, ite_bool_false rfl] at hEx
                cases hR0 : symGetElem? body.locals 0 with
                | none => rw [hR0] at hEx; cases hEx
                | some _ =>
                  rw [hR0] at hEx
                  cases hL0 : symGetElem? fx.locals 0 with
                  | none => rw [hL0] at hEx; cases hEx
                  | some sl0 =>
                    rw [hL0] at hEx
                    cases sl0 with
                    | val _ => cases hEx; exact hHo.1
                    | dead | uninit _ => cases hEx
            | switchInt discr0 tgts0 =>
              rw [hT0] at hEx
              dsimp only at hEx
              cases hOp0 : symEvalOperandV2 body.locals fx.locals discr0 with
              | none => rw [hOp0] at hEx; cases hEx
              | some ro =>
                rw [hOp0] at hEx
                cases ro with
                | mk ty0 rest0 =>
                  cases ty0 with
                  | bool =>
                    cases hBF : evalBoolSwitchBranches false tgts0.otherwise tgts0.branches with
                    | error _ => rw [hBF] at hEx; cases hEx
                    | ok tF0 =>
                      rw [hBF] at hEx
                      cases hBT : evalBoolSwitchBranches true tgts0.otherwise tgts0.branches with
                      | error _ => rw [hBT] at hEx; cases hEx
                      | ok tT0 =>
                        rw [hBT] at hEx
                        dsimp only at hEx
                        cases hEF : symExecTreeV2 body cuts fl' _ [] with
                        | error _ => rw [hEF] at hEx; cases hEx
                        | ok trF =>
                          rw [hEF] at hEx
                          cases hET : symExecTreeV2 body cuts fl' _ [] with
                          | error _ => rw [hET] at hEx; cases hEx
                          | ok trT => rw [hET] at hEx; cases hEx; exact hHo.1
                  | int _ _ | char | ordering | unit | never | tuple _ | enum _
                  | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _
                  | rangeFrom _ | option _ | range _ | box _ | vec _
                  | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hEx
            | assert cond0 exp0 _ tgt0 _ =>
              rw [hT0] at hEx
              dsimp only at hEx
              cases hOp0 : symEvalOperandV2 body.locals fx.locals cond0 with
              | none => rw [hOp0] at hEx; cases hEx
              | some ro =>
                rw [hOp0] at hEx
                cases ro with
                | mk ty0 rest0 =>
                  cases ty0 with
                  | bool =>
                    cases rest0 with
                    | mk condSv0 s10 =>
                      dsimp only at hEx
                      cases hEN : symExecTreeV2 body cuts fl'
                          { fx with blockIdx := tgt0, stmtIdx := 0, locals := s10 } [] with
                      | error _ => rw [hEN] at hEx; cases hEx
                      | ok trN => rw [hEN] at hEx; cases hEx; exact hHo.1
                  | int _ _ | char | ordering | unit | never | tuple _ | enum _
                  | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _
                  | rangeFrom _ | option _ | range _ | box _ | vec _
                  | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hEx
            | call cal0 args0 dst0 optT0 _ =>
              rw [hT0] at hEx
              cases dst0 with
              | mk dl0 dp0 =>
                cases dp0 with
                | cons _ _ => cases hEx
                | nil =>
                  cases optT0 with
                  | none => cases hEx
                  | some _ =>
                    dsimp only at hEx
                    cases hCC : natElem cal0 cuts.cutCalls with
                    | false => rw [hCC] at hEx; cases hEx
                    | true =>
                      rw [hCC, ite_bool_true rfl] at hEx
                      cases hAs : symEvalOperandsV2 body.locals fx.locals args0 with
                      | none => rw [hAs] at hEx; cases hEx
                      | some _ => rw [hAs] at hEx; cases hEx; exact hHo.1
            | unreachable | unwindResume | callNe _ _ _ _ _ | sysrootCall _ _ _ _ _
            | coreCall _ _ _ _ _ | drop _ _ _ | unsupported =>
              rw [hT0] at hEx; cases hEx

/-- Soundness of `symExecTreeV2`: a verified `SymTreeV2` with sound cutpoint
handlers discharges `RunsV2` from any concretized symbolic frame. -/
theorem symExecTreeV2_sound {p : Program} {body : Body} {q : Query}
    {cuts : SymCutConfigV2} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → Prop}
    {onCutCall : DefId → List Val → LocalId → BasicBlockId → FrameState → Prop}
    (hCM : validCallerMemory q.callerMem = true)
    (hCutBlock : ∀ bb fr, onCutBlock bb fr →
      RunsV2 p post (stateV2 fr q.callerMem (entryMemoryWithCaller q.callerMem)))
    (hCutCall : ∀ callee argVals dst tgt fr,
      onCutCall callee argVals dst tgt fr →
      RunsV2 p post (stateV2 fr q.callerMem (entryMemoryWithCaller q.callerMem))) :
    ∀ {fuel : Nat} {f : SymFrameV2} {accObs : List SymObligationV2}
      {ls : List LocalSlot} {tree : SymTreeV2},
      Trusted.MirSemantics.getElem? p.bodies f.defId = some body →
      concretizeLocalsV2 q.args f.locals = some ls →
      symExecTreeV2 body cuts fuel f accObs = .ok tree →
      SymTreeHoldsV2 p q post onCutBlock onCutCall tree →
      RunsV2 p post (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls)
        q.callerMem (entryMemoryWithCaller q.callerMem))
  | 0, _, _, _, _, _, _, hExec, _ => by cases hExec
  | fuel + 1, f, accObs, ls, tree, hBody, hConc, hExec, hHolds => by
    dsimp only [symExecTreeV2] at hExec
    cases hCut : (Nat.beq f.stmtIdx 0 && natElem f.blockIdx cuts.cutBlocks) with
    | true =>
      rw [hCut] at hExec; cases hExec
      let ⟨_, fr, hFrConc, hCB⟩ := hHolds
      dsimp only [SymFrameV2.concretize] at hFrConc
      rw [hConc] at hFrConc; cases hFrConc
      exact hCutBlock f.blockIdx _ hCB
    | false =>
      rw [hCut, ite_bool_false rfl] at hExec
      cases hBB : symGetElem? body.basicBlocks f.blockIdx with
      | none => rw [hBB] at hExec; cases hExec
      | some bb =>
        rw [hBB] at hExec
        dsimp only at hExec
        have hBB' : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb := by
          rw [← symGetElem?_eq]; exact hBB
        cases hStmt : symGetElem? bb.statements f.stmtIdx with
        | some stmt =>
          rw [hStmt] at hExec
          dsimp only at hExec
          have hStmt' : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = some stmt := by
            rw [← symGetElem?_eq]; exact hStmt
          cases hSt : symStepStmtV2 body f stmt with
          | error _ => rw [hSt] at hExec; cases hExec
          | ok r =>
            let (f', stepObs) := r
            rw [hSt] at hExec
            dsimp only at hExec
            have hStepObs :=
              (symObligationsHoldV2_append.mp (symExecTreeV2_extractObs hExec hHolds)).2
            let ⟨ls', hConc', hDefEq, _, _, hEvalStep⟩ :=
              symStepStmtV2_sound (cm := q.callerMem) hBody hBB' hStmt' hConc hSt hStepObs
            rw [← hDefEq] at hBody
            exact runsV2_step hEvalStep
              (symExecTreeV2_sound hCM hCutBlock hCutCall hBody hConc' hExec hHolds)
        | none =>
          rw [hStmt] at hExec
          dsimp only at hExec
          have hStmt' : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none := by
            rw [← symGetElem?_eq]; exact hStmt
          cases hEnd : Nat.beq f.stmtIdx bb.statements.length with
          | false => rw [hEnd] at hExec; cases hExec
          | true =>
            rw [hEnd, Bool.not_true, ite_bool_false rfl] at hExec
            cases hTerm : bb.terminator with
            | goto target =>
              rw [hTerm] at hExec
              dsimp only at hExec
              exact runsV2_step (evalStepV2_goto hBody hBB' hStmt' hEnd hTerm)
                (symExecTreeV2_sound (f := { f with blockIdx := target, stmtIdx := 0 })
                  hCM hCutBlock hCutCall hBody hConc hExec hHolds)
            | return_ =>
              rw [hTerm] at hExec
              dsimp only at hExec
              cases hCl : bb.cleanup with
              | true => rw [hCl] at hExec; cases hExec
              | false =>
                rw [hCl, ite_bool_false rfl] at hExec
                cases hRetTy : symGetElem? body.locals 0 with
                | none => rw [hRetTy] at hExec; cases hExec
                | some retTy =>
                  rw [hRetTy] at hExec
                  cases hRetSl : symGetElem? f.locals 0 with
                  | none => rw [hRetSl] at hExec; cases hExec
                  | some retSl =>
                    rw [hRetSl] at hExec
                    cases retSl with
                    | dead | uninit _ => cases hExec
                    | val retSv =>
                      cases hExec
                      let ⟨_, retVal, hEvRet, hRefV, hDisjV, hPostV⟩ := hHolds
                      let ⟨c0, hC0, hLs0⟩ := concretizeLocalsV2_getElem? q.args hConc hRetSl
                      dsimp only [SymSlotV2.concretize] at hC0
                      rw [hEvRet] at hC0; cases hC0
                      rw [symGetElem?_eq] at hRetTy
                      exact runsV2_done
                        (evalStepV2_return_entry_any hCM hBody hBB' hStmt' hEnd
                          hTerm hCl hRetTy hLs0 hRefV hDisjV)
                        hPostV
            | switchInt discr targets =>
              rw [hTerm] at hExec
              dsimp only at hExec
              cases hOp : symEvalOperandV2 body.locals f.locals discr with
              | none => rw [hOp] at hExec; cases hExec
              | some r =>
                let (dTy, condSv, s1) := r
                rw [hOp] at hExec
                cases dTy with
                | bool =>
                  cases hBF : evalBoolSwitchBranches false targets.otherwise targets.branches with
                  | error _ => rw [hBF] at hExec; cases hExec
                  | ok tgtF =>
                    rw [hBF] at hExec
                    cases hBT : evalBoolSwitchBranches true targets.otherwise targets.branches with
                    | error _ => rw [hBT] at hExec; cases hExec
                    | ok tgtT =>
                      rw [hBT] at hExec
                      dsimp only at hExec
                      cases hEF : symExecTreeV2 body cuts fuel
                          { f with blockIdx := tgtF, stmtIdx := 0, locals := s1 } [] with
                      | error _ => rw [hEF] at hExec; cases hExec
                      | ok trF =>
                        rw [hEF] at hExec
                        cases hET : symExecTreeV2 body cuts fuel
                            { f with blockIdx := tgtT, stmtIdx := 0, locals := s1 } [] with
                        | error _ => rw [hET] at hExec; cases hExec
                        | ok trT =>
                          rw [hET] at hExec; cases hExec
                          let ⟨_, b, hEvB, hOnF, hOnT⟩ := hHolds
                          let ⟨v, ls1, hEvOp, hConc1, hSlot⟩ :=
                            symEvalOperandV2_sound (m := entryMemoryWithCaller q.callerMem) hConc hOp
                          rw [hEvB] at hEvOp; cases hEvOp
                          have hPrim := evalPrimitiveOperandV2_of_slot hSlot
                          cases b with
                          | false =>
                            exact runsV2_step
                              (evalStepV2_switchInt_bool hBody hBB' hStmt' hEnd hTerm hPrim hBF)
                              (symExecTreeV2_sound
                                (f := { f with blockIdx := tgtF, stmtIdx := 0, locals := s1 })
                                hCM hCutBlock hCutCall hBody hConc1 hEF (hOnF rfl))
                          | true =>
                            exact runsV2_step
                              (evalStepV2_switchInt_bool hBody hBB' hStmt' hEnd hTerm hPrim hBT)
                              (symExecTreeV2_sound
                                (f := { f with blockIdx := tgtT, stmtIdx := 0, locals := s1 })
                                hCM hCutBlock hCutCall hBody hConc1 hET (hOnT rfl))
                | int _ _ | char | ordering | unit | never | tuple _ | enum _
                | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _
                | rangeFrom _ | option _ | range _ | box _ | vec _
                | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hExec
            | assert cond expected msg target unwind =>
              rw [hTerm] at hExec
              dsimp only at hExec
              cases hOp : symEvalOperandV2 body.locals f.locals cond with
              | none => rw [hOp] at hExec; cases hExec
              | some r =>
                let (cTy, condSv, s1) := r
                rw [hOp] at hExec
                cases cTy with
                | bool =>
                  dsimp only at hExec
                  cases hEN : symExecTreeV2 body cuts fuel
                      { f with blockIdx := target, stmtIdx := 0, locals := s1 } [] with
                  | error _ => rw [hEN] at hExec; cases hExec
                  | ok trN =>
                    rw [hEN] at hExec; cases hExec
                    let ⟨_, hEvExp, hNextH⟩ := hHolds
                    let ⟨v, ls1, hEvOp, hConc1, hSlot⟩ :=
                      symEvalOperandV2_sound (m := entryMemoryWithCaller q.callerMem) hConc hOp
                    rw [hEvExp] at hEvOp; cases hEvOp
                    have hPrim := evalPrimitiveOperandV2_of_slot hSlot
                    exact runsV2_step
                      (evalStepV2_assert_bool_ok hBody hBB' hStmt' hEnd hTerm hPrim)
                      (symExecTreeV2_sound
                        (f := { f with blockIdx := target, stmtIdx := 0, locals := s1 })
                        hCM hCutBlock hCutCall hBody hConc1 hEN hNextH)
                | int _ _ | char | ordering | unit | never | tuple _ | enum _
                | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _
                | rangeFrom _ | option _ | range _ | box _ | vec _
                | struct_ _ _ | recAdt _ _ | recSelf _ | unsupported => cases hExec
            | call callee args dst optTgt _ =>
              rw [hTerm] at hExec
              cases dst with
              | mk dstLid dstProj =>
                cases dstProj with
                | cons _ _ => cases hExec
                | nil =>
                  cases optTgt with
                  | none => cases hExec
                  | some target =>
                    dsimp only at hExec
                    cases hCC : natElem callee cuts.cutCalls with
                    | false => rw [hCC] at hExec; cases hExec
                    | true =>
                      rw [hCC, ite_bool_true rfl] at hExec
                      cases hAs : symEvalOperandsV2 body.locals f.locals args with
                      | none => rw [hAs] at hExec; cases hExec
                      | some r =>
                        let (typedArgs, _) := r
                        rw [hAs] at hExec; cases hExec
                        let ⟨_, argVals, fr, _, hFrC, hCallH⟩ := hHolds
                        dsimp only [SymFrameV2.concretize] at hFrC
                        rw [hConc] at hFrC; cases hFrC
                        exact hCutCall callee argVals dstLid target _ hCallH
            | unreachable | unwindResume | callNe _ _ _ _ _ | sysrootCall _ _ _ _ _
            | coreCall _ _ _ _ _ | drop _ _ _ | unsupported =>
              rw [hTerm] at hExec; cases hExec

/-! ## 5. Entry Frame Concretization & High-Level Adequacy Theorems -/

private theorem concretizeLocalsV2_cons (args : List Val)
    (sl : SymSlotV2) (rest : List SymSlotV2) :
    concretizeLocalsV2 args (sl :: rest) =
      match sl.concretize args with
      | none => none
      | some c =>
        match concretizeLocalsV2 args rest with
        | none => none
        | some r => some (c :: r) := rfl

private theorem initSymLocalsLoopV2_concretize (body : Body) (args : List Val) :
    ∀ (tys : List MirTy) (idx : Nat),
      (∀ k, idx ≤ k → k ≤ body.argumentCount → 0 < k →
        ∃ v, Trusted.MirSemantics.getElem? args (k - 1) = some v) →
      concretizeLocalsV2 args (initSymLocalsLoopV2 body idx tys) =
        some (initLocalsLoop body args idx tys)
  | [], _, _ => rfl
  | ty :: rest, idx, hArgs => by
    have ih := initSymLocalsLoopV2_concretize body args rest (idx + 1)
      (fun k hLo hHi hPos => hArgs k (Nat.le_of_succ_le hLo) hHi hPos)
    dsimp only [initSymLocalsLoopV2, initLocalsLoop]
    cases hZ : Nat.beq idx 0 with
    | true =>
      rw [ite_bool_true rfl, ite_bool_true rfl, concretizeLocalsV2_cons, ih]
      rfl
    | false =>
      rw [ite_bool_false rfl, ite_bool_false rfl]
      cases hLe : Nat.ble idx body.argumentCount with
      | true =>
        rw [ite_bool_true rfl, ite_bool_true rfl, concretizeLocalsV2_cons, ih]
        have hPos : 0 < idx := by
          cases idx with
          | zero => cases hZ
          | succ _ => exact Nat.zero_lt_succ _
        let ⟨v, hGet⟩ := hArgs idx (Nat.le_refl _) (Nat.le_of_ble_eq_true hLe) hPos
        have hSl : SymSlotV2.concretize args (.val (.arg (idx - 1))) =
            some (.immediate (some v)) := by
          dsimp only [SymSlotV2.concretize, SymValV2.eval]; rw [hGet]
        rw [hSl, hGet]
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        cases hSto : hasStorageAnnotation body idx with
        | true =>
          rw [ite_bool_true rfl, ite_bool_true rfl, concretizeLocalsV2_cons, ih]
          rfl
        | false =>
          rw [ite_bool_false rfl, ite_bool_false rfl, concretizeLocalsV2_cons, ih]
          rfl

/-- `concretizeLocalsV2` on `initSymLocalsLoopV2` equals `initLocalsLoop`
whenever `args` has at least `body.argumentCount` elements. -/
theorem initSymFrameV2_concretize {defId : DefId} {body : Body}
    {args : List Val}
    (hLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v) :
    concretizeLocalsV2 args (initSymFrameV2 defId body).locals =
      some (initLocalsLoop body args 0 body.locals) :=
  initSymLocalsLoopV2_concretize body args body.locals 0 (fun k _ hHi hPos => by
    cases k with
    | zero => cases hPos
    | succ k' => exact hLen k' (Nat.lt_of_succ_le hHi))

/-- Top-level adequacy for `symExecTreeV2`: derives `WellFormedV2`, exact
`BehaviorV2`, and `SatisfiesPostV2` from a verified `SymTreeV2`. -/
theorem symExecV2_exact_of_tree {p : Program} {defId : DefId} {body : Body}
    {q : Query} {cuts : SymCutConfigV2} {fuel : Nat} {tree : SymTreeV2}
    {out : TerminalOut}
    {onCutBlock : BasicBlockId → FrameState → Prop}
    {onCutCall : DefId → List Val → LocalId → BasicBlockId → FrameState → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExec : symExecTreeV2 body cuts fuel (initSymFrameV2 defId body) [] = .ok tree)
    (hCutBlock : ∀ bb fr, onCutBlock bb fr →
      RunsV2 (entryProgForBody p defId) (fun o => o = out)
        (stateV2 fr q.callerMem (entryMemoryWithCaller q.callerMem)))
    (hCutCall : ∀ callee argVals dst tgt fr,
      onCutCall callee argVals dst tgt fr →
      RunsV2 (entryProgForBody p defId) (fun o => o = out)
        (stateV2 fr q.callerMem (entryMemoryWithCaller q.callerMem)))
    (hHolds : SymTreeHoldsV2 (entryProgForBody p defId) q (fun o => o = out)
      onCutBlock onCutCall tree) :
    WellFormedV2 (entryProgForBody p defId) q ∧
      BehaviorV2 (entryProgForBody p defId) q out ∧
      SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out) := by
  let ctx : BodyCtx := ⟨p, defId, body⟩
  have hInit := ctx.initStateV2_ok_frameV2 hBody hAdm hValid hNoRaw
  have hConc := initSymFrameV2_concretize (defId := defId) hArgLen
  have hBody' : Trusted.MirSemantics.getElem? (entryProgForBody p defId).bodies defId = some body := hBody
  have hRuns := symExecTreeV2_sound hValid.1 hCutBlock hCutCall hBody' hConc hExec hHolds
  let ⟨_, hExecProg⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, _, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExecProg
  exact ⟨hWf, hBeh, hPost (fun o => o = out) rfl⟩

/-- One-call verification theorem for any 1-argument Profile v2 identity body
(`fn f<T>(x: T) -> T { x }`, whether `.use` or `.useRetag`) discharged purely
by `symExecTreeV2` + `refsStayInCallerMem_of_entry_refsValid`. -/
theorem symExecV2_identity_verified {p : Program} {defId : DefId} {body : Body}
    {t : MirTy} {fuel : Nat} {obs : List SymObligationV2}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hArgCnt : body.argumentCount = 1)
    (hNoRaw : tyListHasRawPtrV2 [t] = false)
    (hExec : symExecTreeV2 body SymCutConfigV2.empty fuel
      (initSymFrameV2 defId body) [] = .ok (.ret t (.arg 0) obs))
    (hObsForm : obs = [.checkVal (.arg 0) t] ∨
      obs = [.refsValid (.arg 0) t, .checkVal (.arg 0) t]) :
    BodyVerifiedV2 p defId body (fun _ => True) ∧
    (∀ q : Query, ValidEntryArgsV2 body q →
      ∃ v : Val, q.args = [v] ∧
        BehaviorV2 (entryProgForBody p defId) q (.returned ⟨v, q.callerMem⟩) ∧
        SatisfiesPostV2 (entryProgForBody p defId) q
          (fun o => o = .returned ⟨v, q.callerMem⟩)) := by
  have hCore : ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ v : Val, q.args = [v] ∧
        WellFormedV2 (entryProgForBody p defId) q ∧
        BehaviorV2 (entryProgForBody p defId) q (.returned ⟨v, q.callerMem⟩) ∧
        SatisfiesPostV2 (entryProgForBody p defId) q
          (fun o => o = .returned ⟨v, q.callerMem⟩) := by
    intro q hValid
    have hMatch : checkArgsMatchV2 q.args [t] = true := by
      have h := hValid.2.1; rw [hParams] at h; exact h
    let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hMatch
    have hRV : refsValidInMem (entryMemoryWithCaller q.callerMem) t v = true := by
      have h := hValid.2.2.1
      rw [hParams, hArgs] at h
      change (refsValidInMem (entryMemoryWithCaller q.callerMem) t v && true) = true at h
      exact bool_and_eq_true_left h
    have hDisj :
        spansPairwiseDisjoint
          (valueAccessSpans (entryMemoryWithCaller q.callerMem) t v) = true := by
      have h := hValid.2.2.2
      rw [hParams, hArgs] at h
      change spansPairwiseDisjoint
        (if !(tyHasNestedHeapHandleV2 t || false) then
          refAccessSpans t v ++ []
        else
          (nestedOwnedAccessSpans (entryMemoryWithCaller q.callerMem) t v ++ []) ++
            (refAccessSpans t v ++ [])) = true at h
      change spansPairwiseDisjoint
        (if !tyHasNestedHeapHandleV2 t then
          refAccessSpans t v
        else
          nestedOwnedAccessSpans (entryMemoryWithCaller q.callerMem) t v ++
            refAccessSpans t v) = true
      rw [List.append_nil, List.append_nil] at h
      cases hB : tyHasNestedHeapHandleV2 t with
      | false => rw [hB] at h; exact h
      | true => rw [hB] at h; exact h
    have hNoRaw' : tyListHasRawPtrV2
        ((body.locals.drop 1).take body.argumentCount) = false := by
      rw [hParams]; exact hNoRaw
    have hArgLen : ∀ k, k < body.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      rw [hArgCnt] at hk
      cases k with
      | zero => rw [hArgs]; exact ⟨v, rfl⟩
      | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
    have hEval0 : (SymValV2.arg 0).eval q.args = some v := by
      unfold SymValV2.eval; rw [hArgs]; rfl
    have hObsHold : symObligationsHoldV2 q.args (entryMemoryWithCaller q.callerMem) obs := by
      cases hObsForm with
      | inl h1 => rw [h1]; exact ⟨⟨v, hEval0, hCheck⟩, trivial⟩
      | inr h2 => rw [h2]; exact ⟨⟨v, hEval0, hRV⟩, ⟨v, hEval0, hCheck⟩, trivial⟩
    have hRes := symExecV2_exact_of_tree
      (onCutBlock := fun _ _ => False) (onCutCall := fun _ _ _ _ _ => False)
      hBody hAdm hValid hNoRaw' hArgLen hExec
      (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
      ⟨hObsHold, v, hEval0, hRV, hDisj, rfl⟩
    exact ⟨v, hArgs, hRes⟩
  exact ⟨⟨hBody, hAdm, fun q hValid _ =>
    let ⟨_, _, hWf, _, _⟩ := hCore q hValid; hWf⟩,
    fun q hValid =>
      let ⟨v, hArgs, _, hBeh, hSat⟩ := hCore q hValid
      ⟨v, hArgs, hBeh, hSat⟩⟩

end Anneal.MirSymExec.V2

end
