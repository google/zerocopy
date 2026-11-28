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
public import Init.Data.BitVec.BasicAux
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.Framework.StepWp
public import Anneal.MirWp
public import Anneal.MirTotal.Ops
public import Anneal.MirTotal.StepCore
public import Anneal.MirSymExec
public import Anneal.MirSymExecCall

public section

namespace Anneal.MirSymExec.SymTree

open Trusted.MirAst Trusted.MirSemantics Anneal.Framework.StepWp Anneal.MirWp
open Anneal.MirTotal Anneal.MirSymExec Anneal.MirSymExecCall

/-!
# Two-Stage Lazy Symbolic Path-Tree Executor (`Anneal.MirSymExec.SymTree`)

Extends `Anneal.MirSymExec` and `Anneal.MirSymExecCall` with a two-stage
multi-frame symbolic path-tree executor (`0` `._unsafe_rec`, `0`
`_sparseCasesOn`, `["propext"]`-only axioms):

1. **Stage A — Syntax-Directed `SymPathTree` Construction (`symProgExecTree`,
   `symExecTree`):** Steps multi-frame `SymProg` call stacks through statements,
   intra-crate `.call`, `.sysrootCall`, `.return_`, `.goto`, `.assert`, and
   symbolic boolean or scalar `.switchInt` terminators while forcing every
   intermediate `SymProg` (`forceSymProg`) and invoking **zero** intermediate
   `SymBool.simplify` or `BvLin` reductions.
2. **Modular Callee-Summary Cuts (`SymCallCut`, `SymPathTree.callCut`,
   `symProgStepSummary`):** Intercepts designated `.call` terminators with a
   symbolic summary and discharges them compositionally from an already-proved
   callee `Trusted.MirSemantics.Behavior` theorem via push-down call-stack
   framing (`stackOnto`), avoiding re-stepping callee MIR at caller sites.
3. **Stage B — Leaf-Only Pruning & Adequacy (`SymTreeHolds`,
   `SymTreeHolds.of_certCut`, `symProgRunPaths`):** Discharges feasible leaves
   against `WellFormed`, `Behavior`, `¬ Diverges`, `SatisfiesPost`,
   `BodyVerified`, and `BodyContractSatisfied`, prunes infeasible subtrees via
   leaf-only `symPathUnsat` (`BvLin`) or a sealed `BoolCertCut` witness paired
   with a caller-supplied refutation (`check cert = true → False`), and
   normalizes constant `.conc (.bool b)` / `.conc (.scalar sv)` values via
   `SymVal.norm`.
-/

private theorem if_false_eq {α : Type} {t e : α} :
    (if false = true then t else e) = e := rfl

private theorem if_true_eq {α : Type} {t e : α} :
    (if true = true then t else e) = t := rfl

/-! ## 1. Symbolic Value Normalization, `SymCallCut`, and `SymPathTree` -/

/-- Normalize `.conc (.bool b)` to `.bool (.lit b)` and well-formed
`.conc (.scalar sv)` to `.scalar (.lit sv)` so constant assignments and
symbolic expressions share one constructor per primitive domain. -/
@[expose] noncomputable def SymVal.norm (v : SymVal) : SymVal :=
  match v.asBool? with
  | some b => .bool b
  | none =>
    match v.asScalar? with
    | some sc => .scalar sc
    | none => v

theorem symVal_norm_eval (v : SymVal) (env : SymEnv) :
    (SymVal.norm v).eval env = v.eval env := by
  unfold SymVal.norm
  cases hb : v.asBool? with
  | some b => exact (symVal_asBool?_sound hb env).2.symm
  | none =>
    dsimp only
    cases hs : v.asScalar? with
    | some sc => exact (symVal_asScalar?_sound hs env).2.symm
    | none => rfl

private theorem symTree_ite_true {α : Type} {c : Bool}
    {inst : Decidable (c = true)} {t e : α} (hc : c = true) :
    @ite α (c = true) inst t e = t :=
  match inst with
  | .isTrue _ => rfl
  | .isFalse h => False.elim (h hc)

private theorem symTree_ite_false {α : Type} {c : Bool}
    {inst : Decidable (c = true)} {t e : α} (hc : c = false) :
    @ite α (c = true) inst t e = e :=
  match inst with
  | .isTrue h => by rw [hc] at h; cases h
  | .isFalse _ => rfl

theorem symVal_norm_ty? (v : SymVal) : (SymVal.norm v).ty? = v.ty? := by
  cases v with
  | pair _ _ => rfl
  | bool b0 =>
    unfold SymVal.norm
    dsimp only [SymVal.asBool?]
    cases b0.wf with
    | false => rw [if_false_eq]; rfl
    | true => rw [if_true_eq]
  | scalar sc0 =>
    unfold SymVal.norm
    dsimp only [SymVal.asBool?, SymVal.asScalar?]
    cases sc0.wf with
    | false => rw [if_false_eq]
    | true => rw [if_true_eq]
  | conc c =>
    cases c with
    | bool b0 => rfl
    | scalar sv =>
      cases hWf : bv128BeqComp (truncateBitsComp sv.width sv.bits) sv.bits with
      | false =>
        unfold SymVal.norm
        dsimp only [SymVal.asBool?, SymVal.asScalar?, SymVal.ty?, valTy?Comp,
          scalarWfComp]
        rw [symTree_ite_false hWf]
      | true =>
        unfold SymVal.norm
        dsimp only [SymVal.asBool?, SymVal.asScalar?, SymVal.ty?, valTy?Comp,
          scalarWfComp]
        rw [symTree_ite_true hWf]
        rfl
    | ptr _ | slicePtr _ _ | char _ | ordering _ | unit | enumVal _ _
    | tuple _ | array _ | bytes _ | rangeTo _ | rangeFrom _ | optionVal _
    | range _ _ | boxPtr _ _ | vec _ _ _ => rfl

theorem symVal_norm_checkTy {v : SymVal} {ty : MirTy}
    (h : symValCheckTy v ty = true) :
    symValCheckTy (SymVal.norm v) ty = true := by
  unfold symValCheckTy at h
  unfold symValCheckTy
  rw [symVal_norm_ty?]
  exact h

/-- Callee summary rule for `symProgExecTree`: intercepts intra-crate `.call`
terminators targeting `callee` and maps the evaluated symbolic argument list to
`(retVal, extraConds)`. -/
structure SymCallCut where
  callee : DefId
  summary : List SymVal → Option (SymVal × List SymCond)

/-- Look up the first matching `SymCallCut` for `callee` (`0` `._unsafe_rec`).
-/
@[expose] def findCallCut? (cuts : List SymCallCut) (callee : DefId) :
    Option (List SymVal → Option (SymVal × List SymCond)) :=
  cuts.foldr
    (fun c acc => if Nat.beq c.callee callee then some c.summary else acc)
    none

/-- First-order symbolic execution tree over `SymProg` (`0` intermediate
`BvLin` or `SymBool.simplify` calls during Stage-A construction). -/
inductive SymPathTree where
  | ret (val : SymVal) (conds : List SymCond)
  | splitBool (cond : SymBool) (onFalse onTrue : SymPathTree)
  | splitScalar (discr : SymScalar) (caseBits : BitVec 128)
      (onMatch onMiss : SymPathTree)
  | assertGuard (cond : SymBool) (expected : Bool) (next : SymPathTree)
  | callCut (callee : DefId) (args : List SymVal) (retVal : SymVal)
      (next : SymPathTree)

/-- Normalize leaf return values of a `SymPathTree` via `SymVal.norm`. -/
@[expose] noncomputable def SymPathTree.normLeaves (t : SymPathTree) :
    SymPathTree :=
  @SymPathTree.rec (fun _ => SymPathTree)
    (fun val conds => .ret (SymVal.norm val) conds)
    (fun cond _ _ ihF ihT => .splitBool cond ihF ihT)
    (fun discr caseBits _ _ ihM ihMiss =>
      .splitScalar discr caseBits ihM ihMiss)
    (fun cond expected _ ihNext => .assertGuard cond expected ihNext)
    (fun callee args retVal _ ihNext => .callCut callee args retVal ihNext)
    t

/-! ## 2. Push-Down Call-Stack Framing (`stackOnto` & Callee Summary Rule) -/

/-- Replace the return metadata `(retDst?, retTarget?)` of the bottom frame of
a non-empty frame stack (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] noncomputable def retagBottom (dst : Place) (tgt : BasicBlockId) :
    List FrameState → List FrameState :=
  List.foldr
    (fun fr acc =>
      match acc with
      | [] =>
        [FrameMeta.apply ⟨fr.defId, fr.sysrootOp?, some dst, some tgt⟩ fr]
      | h :: tl => fr :: h :: tl)
    []

theorem retagBottom_singleton (dst : Place) (tgt : BasicBlockId)
    (fr : FrameState) :
    retagBottom dst tgt [fr] =
      [FrameMeta.apply ⟨fr.defId, fr.sysrootOp?, some dst, some tgt⟩ fr] :=
  rfl

private theorem retagBottom_step (dst : Place) (tgt : BasicBlockId)
    (f : FrameState) (xs : List FrameState) :
    retagBottom dst tgt (f :: xs) =
      match retagBottom dst tgt xs with
      | [] => [FrameMeta.apply ⟨f.defId, f.sysrootOp?, some dst, some tgt⟩ f]
      | h :: tl => f :: h :: tl := rfl

theorem retagBottom_nonEmpty (dst : Place) (tgt : BasicBlockId) :
    ∀ (f : FrameState) (rest : List FrameState),
      ∃ h tl, retagBottom dst tgt (f :: rest) = h :: tl
  | f, [] => ⟨_, [], rfl⟩
  | f, g :: rest => by
    let ⟨h, tl, hEq⟩ := retagBottom_nonEmpty dst tgt g rest
    rw [retagBottom_step, hEq]
    exact ⟨f, h :: tl, rfl⟩

theorem retagBottom_cons_cons (dst : Place) (tgt : BasicBlockId)
    (f g : FrameState) (rest : List FrameState) :
    retagBottom dst tgt (f :: g :: rest) =
      f :: retagBottom dst tgt (g :: rest) := by
  let ⟨h, tl, hEq⟩ := retagBottom_nonEmpty dst tgt g rest
  rw [retagBottom_step, hEq]

/-- Mount a callee state `s` onto an outer non-empty `callers` stack with
return destination `dst` and continuation block `tgt`. -/
@[expose] noncomputable def stackOnto (dst : Place) (tgt : BasicBlockId)
    (callers : List FrameState) (s : State) : State :=
  { s with frames := retagBottom dst tgt s.frames ++ callers }

/-- Profile v1 value-only stack invariant preserved across every step from
`initState`: non-empty frame stack, empty `callerMem`, `entryMemory`, and no
`.indirect` stack locals in any frame. -/
def CalleeStackInv (s : State) : Prop :=
  s.frames ≠ [] ∧
  s.callerMem = ⟨[]⟩ ∧
  s.mem = entryMemory ∧
  ∀ fr, fr ∈ s.frames → localsHaveIndirect fr.locals = false

private theorem localsHaveIndirect_cons {sl : LocalSlot} {tl : List LocalSlot}
    (h : ∀ mp, sl ≠ .indirect mp) :
    localsHaveIndirect (sl :: tl) = localsHaveIndirect tl := by
  cases sl with
  | indirect mp => exact False.elim (h mp rfl)
  | dead | immediate _ | partialTuple _ => rfl

private theorem liveUninitSlot_not_indirect (ty : MirTy) (mp : MemPlace) :
    liveUninitSlot ty ≠ .indirect mp := by
  cases ty with
  | enum ety =>
    unfold liveUninitSlot
    dsimp only
    cases isZstEnumTy ety with
    | true => rw [if_true_eq]; intro h; cases h
    | false => rw [if_false_eq]; intro h; cases h
  | bool | int _ _ | char | ordering | unit | never | tuple _ | ref _ _
  | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
  | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _
  | recSelf _ | unsupported =>
    intro h; cases h

private theorem localsHaveIndirect_initLocalsLoop (body : Body)
    (args : List Val) :
    ∀ (tys : List MirTy) (idx : Nat),
      localsHaveIndirect (initLocalsLoop body args idx tys) = false
  | [], _ => rfl
  | ty :: rest, idx => by
    have ih := localsHaveIndirect_initLocalsLoop body args rest (idx + 1)
    unfold initLocalsLoop
    cases Nat.beq idx 0 with
    | true =>
      rw [if_true_eq, localsHaveIndirect_cons (liveUninitSlot_not_indirect ty)]
      exact ih
    | false =>
      rw [if_false_eq]
      cases Nat.ble idx body.argumentCount with
      | true =>
        rw [if_true_eq]
        cases Trusted.MirSemantics.getElem? args (idx - 1) <;> exact ih
      | false =>
        rw [if_false_eq]
        cases hasStorageAnnotation body idx with
        | true => rw [if_true_eq]; exact ih
        | false =>
          rw [if_false_eq,
              localsHaveIndirect_cons (liveUninitSlot_not_indirect ty)]
          exact ih

private theorem localsHaveIndirect_setElem? {sl : LocalSlot}
    (hSl : ∀ mp, sl ≠ .indirect mp) :
    ∀ {ls ls' : List LocalSlot} {i : Nat},
      localsHaveIndirect ls = false →
      Trusted.MirSemantics.setElem? ls i sl = some ls' →
      localsHaveIndirect ls' = false
  | [], _, _, _, hSet => by cases hSet
  | x :: tl, ls', 0, hLs, hSet => by
    cases hSet
    rw [localsHaveIndirect_cons hSl]
    cases x with
    | indirect _ => cases hLs
    | dead | immediate _ | partialTuple _ => exact hLs
  | x :: tl, ls', i + 1, hLs, hSet => by
    dsimp only [Trusted.MirSemantics.setElem?] at hSet
    cases hTl : Trusted.MirSemantics.setElem? tl i sl with
    | none => rw [hTl] at hSet; cases hSet
    | some tl' =>
      rw [hTl] at hSet; cases hSet
      cases x with
      | indirect _ => cases hLs
      | dead | immediate _ | partialTuple _ =>
        exact @localsHaveIndirect_setElem? sl hSl tl tl' i hLs hTl

private theorem getElem?_not_indirect :
    ∀ {ls : List LocalSlot} {i : Nat} {sl : LocalSlot},
      localsHaveIndirect ls = false →
      Trusted.MirSemantics.getElem? ls i = some sl →
      ∀ mp, sl ≠ .indirect mp
  | [], _, _, _, hGet, _ => by cases hGet
  | x :: tl, 0, sl, hLs, hGet, mp => by
    cases hGet
    intro hEq; subst hEq
    cases hLs
  | x :: tl, i + 1, sl, hLs, hGet, mp => by
    cases x with
    | indirect _ => cases hLs
    | dead | immediate _ | partialTuple _ =>
      rw [localsHaveIndirect_cons (fun _ h => by cases h)] at hLs
      exact getElem?_not_indirect hLs hGet mp

private theorem evalOperandToSlot_preserves_noIndirect {tys : List MirTy}
    {ls ls' : List LocalSlot} {mem' : MemoryState} {tyOk : MirTy → Bool}
    {op : Operand} {ty : MirTy} {ov : Option Val}
    (hNoInd : localsHaveIndirect ls = false) :
    evalOperandToSlot tys ls entryMemory tyOk op = .ok (ty, ov, ls', mem') →
    localsHaveIndirect ls' = false ∧ mem' = entryMemory := by
  cases op with
  | constant c =>
    dsimp only [evalOperandToSlot]
    cases evalConstLit c.ty c.lit with
    | error _ => intro h; cases h
    | ok _ => intro h; cases h; exact ⟨hNoInd, rfl⟩
  | copy p =>
    dsimp only [evalOperandToSlot]
    cases Trusted.MirSemantics.getElem? tys p.localId with
    | none =>
      cases Trusted.MirSemantics.getElem? ls p.localId <;> (intro h; cases h)
    | some srcTy =>
      cases hS : Trusted.MirSemantics.getElem? ls p.localId with
      | none => intro h; cases h
      | some sl =>
        cases sl with
        | dead | partialTuple _ => intro h; cases h
        | indirect mp =>
          exact False.elim (getElem?_not_indirect hNoInd hS mp rfl)
        | immediate _ =>
          dsimp only
          cases p.projection.isEmpty with
          | false => intro h; cases h
          | true => intro h; cases h; exact ⟨hNoInd, rfl⟩
  | move p =>
    dsimp only [evalOperandToSlot]
    cases Trusted.MirSemantics.getElem? tys p.localId with
    | none =>
      cases Trusted.MirSemantics.getElem? ls p.localId <;> (intro h; cases h)
    | some srcTy =>
      cases hS : Trusted.MirSemantics.getElem? ls p.localId with
      | none => intro h; cases h
      | some sl =>
        cases sl with
        | dead | partialTuple _ => intro h; cases h
        | indirect mp =>
          exact False.elim (getElem?_not_indirect hNoInd hS mp rfl)
        | immediate _ =>
          dsimp only
          cases p.projection.isEmpty with
          | false => intro h; cases h
          | true =>
            rw [Bool.not_true, if_false_eq]
            cases hSet : Trusted.MirSemantics.setElem? ls p.localId
                (liveUninitSlot srcTy) with
            | none => intro h; cases h
            | some l1 =>
              have hNotInd := liveUninitSlot_not_indirect srcTy
              intro h; cases h
              exact ⟨localsHaveIndirect_setElem? hNotInd hNoInd hSet, rfl⟩

private theorem evalPrimitiveOperand_preserves_noIndirect {tys : List MirTy}
    {ls ls' : List LocalSlot} {mem' : MemoryState} {op : Operand} {v : Val}
    (hNoInd : localsHaveIndirect ls = false) :
    evalPrimitiveOperand tys ls entryMemory op = .ok (v, ls', mem') →
    localsHaveIndirect ls' = false ∧ mem' = entryMemory := by
  dsimp only [evalPrimitiveOperand]
  cases hOp : evalOperandToSlot tys ls entryMemory isPrimitiveReadableTy op with
  | error _ => intro h; cases h
  | ok r =>
    cases r with
    | mk srcTy r1 =>
      cases r1 with
      | mk optV r2 =>
        cases r2 with
        | mk l1 m1 =>
          have hSub := evalOperandToSlot_preserves_noIndirect hNoInd hOp
          dsimp only
          cases isPrimitiveReadableTy srcTy with
          | false => intro h; cases h
          | true =>
            rw [Bool.not_true, if_false_eq]
            cases optV with
            | none => intro h; cases h
            | some _ => intro h; cases h; exact hSub

private theorem writePlace_preserves_noIndirect {ls ls' : List LocalSlot}
    {mem' : MemoryState} {dstId : LocalId} {dstTy : MirTy} {val : Val}
    (hNoInd : localsHaveIndirect ls = false) :
    writePlace ls entryMemory dstId dstTy val = .ok (ls', mem') →
    localsHaveIndirect ls' = false ∧ mem' = entryMemory := by
  unfold writePlace
  cases checkVal val dstTy with
  | false => intro h; cases h
  | true =>
    rw [Bool.not_true, if_false_eq]
    cases hG : Trusted.MirSemantics.getElem? ls dstId with
    | none => intro h; cases h
    | some sl =>
      cases sl with
      | dead | partialTuple _ => intro h; cases h
      | indirect mp =>
        exact False.elim (getElem?_not_indirect hNoInd hG mp rfl)
      | immediate _ =>
        dsimp only
        cases hSet : Trusted.MirSemantics.setElem? ls dstId
            (.immediate (some val)) with
        | none => intro h; cases h
        | some _ =>
          intro h; cases h
          exact ⟨localsHaveIndirect_setElem? (fun _ hc => by cases hc)
            hNoInd hSet, rfl⟩

private theorem evalRvalue_preserves_noIndirect {tys : List MirTy}
    {ls ls' : List LocalSlot} {mem' : MemoryState} {dstTy : MirTy}
    {rv : Rvalue} {v : Val}
    (hNoInd : localsHaveIndirect ls = false) :
    evalRvalue tys ls entryMemory dstTy rv = .ok (v, ls', mem') →
    localsHaveIndirect ls' = false ∧ mem' = entryMemory := by
  cases rv with
  | ref _ _ | addressOf _ _ | fakeAddressOf _ | aggregateTuple _
  | aggregateArray _ _ | repeat_ _ _ _ | useRetag _ | aggregateRangeTo _ _
  | aggregateRangeFrom _ _ | unsupported | aggregateOption _ _ _
  | aggregateRange _ _ _ | aggregateStruct _ _
  | aggregateOrdering _ => intro h; cases h
  | use opnd =>
    dsimp only [evalRvalue]
    cases hOp : evalOperandToSlot tys ls entryMemory
        (fun srcTy => MirTy.beq srcTy dstTy) opnd with
    | error _ => intro h; cases h
    | ok r =>
      cases r with
      | mk srcTy r1 =>
        cases r1 with
        | mk optV r2 =>
          cases r2 with
          | mk l1 m1 =>
            have hSub := evalOperandToSlot_preserves_noIndirect hNoInd hOp
            dsimp only
            cases MirTy.beq srcTy dstTy with
            | false => intro h; cases h
            | true =>
              rw [Bool.not_true, if_false_eq]
              cases optV with
              | none => intro h; cases h
              | some _ => intro h; cases h; exact hSub
  | binaryOp bop lhs rhs =>
    dsimp only [evalRvalue]
    cases hL : evalPrimitiveOperand tys ls entryMemory lhs with
    | error _ => intro h; cases h
    | ok rl =>
      cases rl with
      | mk vl rl1 =>
        cases rl1 with
        | mk l1 m1 =>
          have ⟨hNo1, hm1⟩ :=
            evalPrimitiveOperand_preserves_noIndirect hNoInd hL
          subst hm1
          dsimp only
          cases hR : evalPrimitiveOperand tys l1 entryMemory rhs with
          | error _ => intro h; cases h
          | ok rr =>
            cases rr with
            | mk vr rr1 =>
              cases rr1 with
              | mk l2 m2 =>
                have hSub2 := evalPrimitiveOperand_preserves_noIndirect hNo1 hR
                dsimp only
                cases evalBinOp bop vl vr with
                | error _ => intro h; cases h
                | ok _ => intro h; cases h; exact hSub2
  | unaryOp uop opnd =>
    dsimp only [evalRvalue]
    cases hA : evalPrimitiveOperand tys ls entryMemory opnd with
    | error _ => intro h; cases h
    | ok ra =>
      cases ra with
      | mk va ra1 =>
        cases ra1 with
        | mk l1 m1 =>
          have hSub := evalPrimitiveOperand_preserves_noIndirect hNoInd hA
          dsimp only
          cases evalUnOp uop va with
          | error _ => intro h; cases h
          | ok _ => intro h; cases h; exact hSub
  | cast ck opnd castTy =>
    cases ck with
    | ptrToPtr | intToPtr | unsize | unsupported | boxAsRef => intro h; cases h
    | intToInt =>
      dsimp only [evalRvalue]
      cases hOp : evalOperandToSlot tys ls entryMemory isIntLikeTy opnd with
      | error _ => intro h; cases h
      | ok r =>
        cases r with
        | mk srcTy r1 =>
          cases r1 with
          | mk optV r2 =>
            cases r2 with
            | mk l1 m1 =>
              have hSub := evalOperandToSlot_preserves_noIndirect hNoInd hOp
              dsimp only
              cases isIntLikeTy srcTy with
              | false => intro h; cases h
              | true =>
                rw [Bool.not_true, if_false_eq]
                cases optV with
                | none => intro h; cases h
                | some v0 =>
                  dsimp only
                  cases evalIntToIntCast v0 castTy with
                  | error _ => intro h; cases h
                  | ok _ => intro h; cases h; exact hSub
  | discriminant place =>
    dsimp only [evalRvalue]
    cases Trusted.MirSemantics.getElem? tys place.localId with
    | none =>
      cases Trusted.MirSemantics.getElem? ls place.localId <;>
        (intro h; cases h)
    | some srcTy =>
      cases hG : Trusted.MirSemantics.getElem? ls place.localId with
      | none => intro h; cases h
      | some sl =>
        cases sl with
        | dead | partialTuple _ => intro h; cases h
        | indirect mp =>
          exact False.elim (getElem?_not_indirect hNoInd hG mp rfl)
        | immediate optV =>
          dsimp only
          cases place.projection.isEmpty with
          | false => intro h; cases h
          | true =>
            rw [Bool.not_true, if_false_eq]
            cases srcTy with
            | enum ety =>
              dsimp only
              unfold evalDiscriminantOfVal
              cases enumAdmitted ety with
              | false => intro h; cases h
              | true =>
                rw [Bool.not_true, if_false_eq]
                cases ety.tagRepr with
                | zeroSized =>
                  cases optV with
                  | none =>
                    cases Trusted.MirSemantics.getElem? ety.discriminants 0 with
                    | none => intro h; cases h
                    | some _ => intro h; cases h; exact ⟨hNoInd, rfl⟩
                  | some v0 =>
                    cases v0 with
                    | enumVal ety' varIdx =>
                      dsimp only
                      cases (EnumTy.beq ety ety' && Nat.beq varIdx 0) with
                      | false => intro h; cases h
                      | true =>
                        rw [if_true_eq]
                        cases Trusted.MirSemantics.getElem?
                            ety.discriminants 0 with
                        | none => intro h; cases h
                        | some _ => intro h; cases h; exact ⟨hNoInd, rfl⟩
                    | ptr _ | slicePtr _ _ | scalar _ | bool _ | char _
                    | ordering _ | unit | tuple _ | array _ | bytes _
                    | rangeTo _ | rangeFrom _ | optionVal _ | range _ _
                    | boxPtr _ _ | vec _ _ _ => intro h; cases h
                | scalar _ _ =>
                  cases optV with
                  | none => intro h; cases h
                  | some v0 =>
                    cases v0 with
                    | enumVal ety' varIdx =>
                      dsimp only
                      cases (EnumTy.beq ety ety' &&
                          Nat.blt varIdx ety.discriminants.length) with
                      | false => intro h; cases h
                      | true =>
                        rw [if_true_eq]
                        cases Trusted.MirSemantics.getElem?
                            ety.discriminants varIdx with
                        | none => intro h; cases h
                        | some _ => intro h; cases h; exact ⟨hNoInd, rfl⟩
                    | ptr _ | slicePtr _ _ | scalar _ | bool _ | char _
                    | ordering _ | unit | tuple _ | array _ | bytes _
                    | rangeTo _ | rangeFrom _ | optionVal _ | range _ _
                    | boxPtr _ _ | vec _ _ _ => intro h; cases h
            | ordering =>
              unfold evalOrderingDiscriminantOfVal
              cases optV with
              | none => intro h; cases h
              | some v0 =>
                cases v0 with
                | ordering _ => intro h; cases h; exact ⟨hNoInd, rfl⟩
                | ptr _ | slicePtr _ _ | scalar _ | bool _ | char _ | unit
                | enumVal _ _ | tuple _ | array _ | bytes _ | rangeTo _
                | rangeFrom _ | optionVal _ | range _ _ | boxPtr _ _
                | vec _ _ _ => intro h; cases h
            | bool | int _ _ | char | unit | never | tuple _ | ref _ _
            | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
            | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _
            | recSelf _ | unsupported =>
              intro h; cases h

private theorem evalStatement_step_shape {body : Body} {f : FrameState}
    {stmt : StatementKind} {s' : State}
    (hNoInd : localsHaveIndirect f.locals = false) :
    evalStatement body f entryMemory ⟨[]⟩ stmt = .step s' →
    ∃ f', s' = { frames := [f'], callerMem := ⟨[]⟩, mem := entryMemory } ∧
      f'.defId = f.defId ∧ f'.sysrootOp? = f.sysrootOp? ∧
      localsHaveIndirect f'.locals = false := by
  cases stmt with
  | unsupported => intro h; cases h
  | nop => intro h; cases h; exact ⟨_, rfl, rfl, rfl, hNoInd⟩
  | storageLive l =>
    dsimp only [evalStatement]
    cases Trusted.MirSemantics.getElem? body.locals l with
    | none => intro h; cases h
    | some ty =>
      dsimp only
      cases hG : Trusted.MirSemantics.getElem? f.locals l with
      | none => intro h; cases h
      | some old =>
        dsimp only
        cases hSet : Trusted.MirSemantics.setElem? f.locals l
            (liveUninitSlot ty) with
        | none => intro h; cases h
        | some l1 =>
          have hDealloc :
              deallocateLocal entryMemory old = .ok entryMemory := by
            cases old with
            | indirect mp =>
              exact False.elim (getElem?_not_indirect hNoInd hG mp rfl)
            | dead | immediate _ | partialTuple _ => rfl
          dsimp only
          rw [hDealloc]
          intro h; cases h
          exact ⟨_, rfl, rfl, rfl,
            localsHaveIndirect_setElem? (liveUninitSlot_not_indirect ty)
              hNoInd hSet⟩
  | storageDead l =>
    dsimp only [evalStatement]
    cases Nat.beq l 0 with
    | true => intro h; cases h
    | false =>
      rw [if_false_eq]
      cases hG : Trusted.MirSemantics.getElem? f.locals l with
      | none => intro h; cases h
      | some old =>
        dsimp only
        cases hSet : Trusted.MirSemantics.setElem? f.locals l .dead with
        | none => intro h; cases h
        | some l1 =>
          have hDealloc :
              deallocateLocal entryMemory old = .ok entryMemory := by
            cases old with
            | indirect mp =>
              exact False.elim (getElem?_not_indirect hNoInd hG mp rfl)
            | dead | immediate _ | partialTuple _ => rfl
          dsimp only
          rw [hDealloc]
          intro h; cases h
          exact ⟨_, rfl, rfl, rfl,
            localsHaveIndirect_setElem? (fun _ hc => by cases hc) hNoInd hSet⟩
  | assign dst rv =>
    dsimp only [evalStatement]
    cases dst.projection.isEmpty with
    | false => intro h; cases h
    | true =>
      rw [Bool.not_true, if_false_eq]
      cases Trusted.MirSemantics.getElem? body.locals dst.localId with
      | none => intro h; cases h
      | some dstTy =>
        dsimp only
        cases hRv : evalRvalue body.locals f.locals entryMemory dstTy rv with
        | error _ => intro h; cases h
        | ok r1 =>
          cases r1 with
          | mk val r1' =>
            cases r1' with
            | mk l1 m1 =>
              have ⟨hNo1, hm1⟩ := evalRvalue_preserves_noIndirect hNoInd hRv
              subst hm1
              dsimp only
              cases hWr : writePlace l1 entryMemory dst.localId dstTy val with
              | error _ => intro h; cases h
              | ok r2 =>
                cases r2 with
                | mk l2 m2 =>
                  have ⟨hNo2, hm2⟩ := writePlace_preserves_noIndirect hNo1 hWr
                  subst hm2
                  intro h; cases h
                  exact ⟨_, rfl, rfl, rfl, hNo2⟩

private theorem evalCallArg_tail_preserves_noIndirect {tys : List MirTy}
    {opnd : Operand} {pty : MirTy}
    {ls ls' : List LocalSlot} {v : Val} {mem' : MemoryState}
    (hNoInd : localsHaveIndirect ls = false) :
    (match evalOperandToSlot tys ls entryMemory
        (fun srcTy => MirTy.beq srcTy pty) opnd with
      | .error k => (.error k :
          Except FaultKind (Val × List LocalSlot × MemoryState))
      | .ok (srcTy, optVal, locals', mem') =>
        if !MirTy.beq srcTy pty then .error .unsupported
        else
          match optVal with
          | some val => .ok (val, locals', mem')
          | none => .error .undefined) = .ok (v, ls', mem') →
    localsHaveIndirect ls' = false ∧ mem' = entryMemory := by
  cases hOp : evalOperandToSlot tys ls entryMemory
      (fun srcTy => MirTy.beq srcTy pty) opnd with
  | error _ => intro h; cases h
  | ok ro =>
    cases ro with
    | mk sTy ro1 =>
      cases ro1 with
      | mk optV ro2 =>
        cases ro2 with
        | mk lo mo =>
          have hSub := evalOperandToSlot_preserves_noIndirect hNoInd hOp
          dsimp only
          cases MirTy.beq sTy pty with
          | false => intro h; cases h
          | true =>
            rw [Bool.not_true, if_false_eq]
            cases optV with
            | none => intro h; cases h
            | some _ => intro h; cases h; exact hSub

private theorem evalCallArg_preserves_noIndirect {tys : List MirTy}
    {hasMove : Bool} {opnd : Operand} {pty : MirTy}
    {ls ls' : List LocalSlot} {v : Val} {mem' : MemoryState}
    (hNoInd : localsHaveIndirect ls = false) :
    evalCallArg tys ls entryMemory hasMove opnd pty = .ok (v, ls', mem') →
    localsHaveIndirect ls' = false ∧ mem' = entryMemory := by
  have hTail := evalCallArg_tail_preserves_noIndirect (tys := tys)
    (opnd := opnd) (pty := pty) (ls' := ls') (v := v) (mem' := mem') hNoInd
  cases opnd with
  | constant _ => exact hTail
  | copy place =>
    unfold evalCallArg
    dsimp only
    cases Trusted.MirSemantics.getElem? ls place.localId with
    | none =>
      cases hasMove <;> exact hTail
    | some sl =>
      cases sl with
      | indirect _ =>
        cases hasMove with
        | true => intro h; cases h
        | false => exact hTail
      | dead | immediate _ | partialTuple _ =>
        cases hasMove <;> exact hTail
  | move place =>
    unfold evalCallArg
    dsimp only
    cases Trusted.MirSemantics.getElem? ls place.localId with
    | none => exact hTail
    | some sl =>
      cases sl with
      | indirect _ => intro h; cases h
      | dead | immediate _ | partialTuple _ => exact hTail

private theorem evalCallArgs_preserves_noIndirect {tys : List MirTy}
    {hasMove : Bool} :
    ∀ {args : List Operand} {ps : List MirTy} {ls ls' : List LocalSlot}
      {vs : List Val} {mem' : MemoryState},
      localsHaveIndirect ls = false →
      evalCallArgs tys ls entryMemory hasMove args ps =
        .ok (vs, ls', mem') →
      localsHaveIndirect ls' = false ∧ mem' = entryMemory
  | [], [], ls, ls', vs, mem', hNoInd, hEv => by
    cases hEv; exact ⟨hNoInd, rfl⟩
  | [], _ :: _, _, _, _, _, _, hEv => by cases hEv
  | _ :: _, [], _, _, _, _, _, hEv => by cases hEv
  | opnd :: restA, pty :: restP, ls, ls', vs, mem', hNoInd, hEv => by
    dsimp only [evalCallArgs] at hEv
    cases h1 : evalCallArg tys ls entryMemory hasMove opnd pty with
    | error _ => rw [h1] at hEv; cases hEv
    | ok r1 =>
      cases r1 with
      | mk v r1' =>
        cases r1' with
        | mk l1 m1 =>
          rw [h1] at hEv
          have ⟨hNo1, hm1⟩ := evalCallArg_preserves_noIndirect hNoInd h1
          subst hm1
          dsimp only at hEv
          cases h2 : evalCallArgs tys l1 entryMemory hasMove restA restP with
          | error _ => rw [h2] at hEv; cases hEv
          | ok r2 =>
            cases r2 with
            | mk vs2 r2' =>
              cases r2' with
              | mk l2 m2 =>
                rw [h2] at hEv; cases hEv
                exact evalCallArgs_preserves_noIndirect hNo1 h2

private theorem evalTerminator_meta_same (m : FrameMeta) (body : Body)
    (bb : BasicBlock) (f : FrameState) (mem : MemoryState) (cm : CallerMemory)
    (ps : PanicStrategy) (hl : Bool) (hNotRet : bb.terminator ≠ .return_) :
    evalTerminator body bb (m.apply f) mem cm ps hl =
      m.applyRes (evalTerminator body bb f mem cm ps hl) := by
  cases hT : bb.terminator with
  | return_ => exact absurd hT hNotRet
  | assert cond expected msg target unwind =>
    dsimp only [evalTerminator]
    rw [hT]
    dsimp only [FrameMeta.apply]
    cases evalPrimitiveOperand body.locals f.locals mem cond with
    | error _ => rfl
    | ok r =>
      cases r with
      | mk condVal r1 =>
        cases r1 with
        | mk locals1 mem1 =>
          dsimp only
          cases condVal with
          | bool b =>
            dsimp only
            cases b == expected with
            | true => rfl
            | false =>
              dsimp only [if_false_eq]
              unfold evalAssertFailure
              cases msg with
              | misalignedPtrDeref | nullPtrDeref | unsupported => rfl
              | boundsCheck | divByZero | remByZero =>
                cases hl <;> cases ps <;> cases unwind <;> rfl
              | overflowNeg =>
                rfl
              | overflow op =>
                cases op <;> cases hl <;> cases ps <;> cases unwind <;> rfl
          | ptr _ | slicePtr _ _ | scalar _ | char _ | ordering _ | unit
          | enumVal _ _ | tuple _ | array _ | bytes _ | rangeTo _
          | rangeFrom _ | optionVal _ | range _ _ | boxPtr _ _ | vec _ _ _ =>
            rfl
  | goto _ | switchInt _ _ | unreachable | unwindResume | call _ _ _ _ _
  | coreCall _ _ _ _ _ | sysrootCall _ _ _ _ _ | callNe _ _ _ _ _ | drop _ _ _
  | unsupported =>
    exact evalTerminator_meta m body bb f mem cm ps hl ps hl
      (fun c e msg t u hA => by rw [hT] at hA; cases hA) hNotRet

private theorem evalTerminator_step_shape {body : Body} {bb : BasicBlock}
    {f : FrameState} {ps : PanicStrategy} {hl : Bool} {s' : State}
    (hNoInd : localsHaveIndirect f.locals = false)
    (hNotRet : bb.terminator ≠ .return_) :
    evalTerminator body bb f entryMemory ⟨[]⟩ ps hl = .step s' →
    ∃ f', s' = { frames := [f'], callerMem := ⟨[]⟩, mem := entryMemory } ∧
      f'.defId = f.defId ∧ f'.sysrootOp? = f.sysrootOp? ∧
      localsHaveIndirect f'.locals = false := by
  dsimp only [evalTerminator]
  cases hT : bb.terminator with
  | return_ => exact absurd hT hNotRet
  | goto target =>
    intro hTerm; cases hTerm
    exact ⟨_, rfl, rfl, rfl, hNoInd⟩
  | switchInt discr targets =>
    dsimp only
    cases hP : evalPrimitiveOperand body.locals f.locals entryMemory discr with
    | error _ => intro hTerm; cases hTerm
    | ok r =>
      cases r with
      | mk dv r1 =>
        cases r1 with
        | mk l1 m1 =>
          have ⟨hNo1, hm1⟩ := evalPrimitiveOperand_preserves_noIndirect
            hNoInd hP
          subst hm1
          dsimp only
          cases dv with
          | scalar sv =>
            dsimp only
            cases evalSwitchBranches sv.width sv.bits targets.otherwise
                targets.branches with
            | error _ => intro hTerm; cases hTerm
            | ok _ =>
              intro hTerm; cases hTerm; exact ⟨_, rfl, rfl, rfl, hNo1⟩
          | bool b =>
            dsimp only
            cases evalBoolSwitchBranches b targets.otherwise
                targets.branches with
            | error _ => intro hTerm; cases hTerm
            | ok _ =>
              intro hTerm; cases hTerm; exact ⟨_, rfl, rfl, rfl, hNo1⟩
          | char c =>
            dsimp only
            cases evalCharSwitchBranches c targets.otherwise
                targets.branches with
            | error _ => intro hTerm; cases hTerm
            | ok _ =>
              intro hTerm; cases hTerm; exact ⟨_, rfl, rfl, rfl, hNo1⟩
          | ptr _ | slicePtr _ _ | ordering _ | unit | enumVal _ _ | tuple _
          | array _ | bytes _ | rangeTo _ | rangeFrom _ | optionVal _
          | range _ _ | boxPtr _ _ | vec _ _ _ =>
            dsimp only
            cases targets.branches with
            | nil => intro hTerm; cases hTerm; exact ⟨_, rfl, rfl, rfl, hNo1⟩
            | cons _ _ => intro hTerm; cases hTerm
  | assert cond expected msg target unwind =>
    dsimp only
    cases hP : evalPrimitiveOperand body.locals f.locals entryMemory cond with
    | error _ => intro hTerm; cases hTerm
    | ok r =>
      cases r with
      | mk cv r1 =>
        cases r1 with
        | mk l1 m1 =>
          have ⟨hNo1, hm1⟩ := evalPrimitiveOperand_preserves_noIndirect
            hNoInd hP
          subst hm1
          dsimp only
          cases cv with
          | bool b =>
            dsimp only
            cases b == expected with
            | true =>
              rw [if_true_eq]
              intro hTerm; cases hTerm
              exact ⟨_, rfl, rfl, rfl, hNo1⟩
            | false =>
              rw [if_false_eq]
              unfold evalAssertFailure
              cases msg with
              | misalignedPtrDeref | nullPtrDeref | unsupported
              | overflowNeg => intro hTerm; cases hTerm
              | boundsCheck | divByZero | remByZero =>
                cases hl <;> cases ps <;> cases unwind <;>
                  (intro hTerm; cases hTerm)
              | overflow op =>
                cases op <;> cases hl <;> cases ps <;> cases unwind <;>
                  (intro hTerm; cases hTerm)
          | ptr _ | slicePtr _ _ | scalar _ | char _ | ordering _ | unit
          | enumVal _ _ | tuple _ | array _ | bytes _ | rangeTo _
          | rangeFrom _ | optionVal _ | range _ _ | boxPtr _ _ | vec _ _ _ =>
            intro hTerm; cases hTerm
  | unreachable | unwindResume | call _ _ _ _ _ | coreCall _ _ _ _ _
  | sysrootCall _ _ _ _ _ | callNe _ _ _ _ _ | drop _ _ _ | unsupported =>
    intro hTerm; cases hTerm

private theorem evalCallTerminator_step_shape {callerBody : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {calleeDefId : DefId} {sysOp? : Option SysrootNumOp} {cb : Body}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {unwind : UnwindAction} {s' : State}
    (hNoInd : localsHaveIndirect f.locals = false)
    (hCall : evalCallTerminator callerBody bb f callers entryMemory ⟨[]⟩
      calleeDefId sysOp? cb args dst target unwind = .step s') :
    ∃ calleeFr ls',
      s' = { frames := calleeFr :: { f with locals := ls' } :: callers,
             callerMem := ⟨[]⟩, mem := entryMemory } ∧
      localsHaveIndirect calleeFr.locals = false ∧
      localsHaveIndirect ls' = false ∧
      ∀ (m : FrameMeta) (ext : List FrameState),
        evalCallTerminator callerBody bb (m.apply f) ext entryMemory ⟨[]⟩
          calleeDefId sysOp? cb args dst target unwind =
        .step { frames := calleeFr :: (m.apply { f with locals := ls' }) :: ext,
                callerMem := ⟨[]⟩, mem := entryMemory } := by
  unfold evalCallTerminator at hCall
  cases hAdm : (!callTargetAdmitted callerBody bb cb args dst target unwind ||
      cb.basicBlocks.isEmpty || !storageAnnotationsInBounds cb ||
      !discriminantTypesValid cb || !castTypesValid cb ||
      !assignTypesValid cb || !cb.locals.all isSupportedScalarOrUnitTy) with
  | true => rw [hAdm, if_true_eq] at hCall; cases hCall
  | false =>
    rw [hAdm, if_false_eq] at hCall
    dsimp only at hCall
    cases hArgs : evalCallArgs callerBody.locals f.locals entryMemory _ args
        ((cb.locals.drop 1).take cb.argumentCount) with
    | error _ => rw [hArgs] at hCall; cases hCall
    | ok r =>
      cases r with
      | mk argVals r1 =>
        cases r1 with
        | mk ls' mem' =>
          rw [hArgs] at hCall
          have ⟨hNoLs', hm'⟩ := evalCallArgs_preserves_noIndirect hNoInd hArgs
          subst hm'
          dsimp only at hCall
          cases hDst : Trusted.MirSemantics.getElem? ls' dst.localId with
          | none => rw [hDst] at hCall; cases hCall
          | some sl =>
            rw [hDst] at hCall
            cases sl with
            | dead | indirect _ | partialTuple _ => cases hCall
            | immediate _ =>
              cases hCall
              refine ⟨_, ls', rfl,
                localsHaveIndirect_initLocalsLoop cb argVals cb.locals 0,
                hNoLs', fun m ext => ?_⟩
              unfold evalCallTerminator
              rw [hAdm, if_false_eq]
              dsimp only [FrameMeta.apply]
              rw [hArgs]
              dsimp only
              rw [hDst]

private theorem evalCallTerminator_ext {callerBody : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {calleeDefId : DefId}
    {sysOp? : Option SysrootNumOp} {cb : Body} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {unwind : UnwindAction}
    {s' : State}
    (hNoInd : localsHaveIndirect f.locals = false)
    (hCall : evalCallTerminator callerBody bb f callers entryMemory ⟨[]⟩
      calleeDefId sysOp? cb args dst target unwind = .step s') :
    ∃ calleeFr ls',
      s' = { frames := calleeFr :: { f with locals := ls' } :: callers,
             callerMem := ⟨[]⟩, mem := entryMemory } ∧
      localsHaveIndirect calleeFr.locals = false ∧
      localsHaveIndirect ls' = false ∧
      ∀ (ext : List FrameState),
        evalCallTerminator callerBody bb f ext entryMemory ⟨[]⟩ calleeDefId
          sysOp? cb args dst target unwind =
        .step { frames := calleeFr :: { f with locals := ls' } :: ext,
                callerMem := ⟨[]⟩, mem := entryMemory } := by
  let ⟨cFr, ls', hs', hNoC, hNoL, hM⟩ :=
    evalCallTerminator_step_shape hNoInd hCall
  refine ⟨cFr, ls', hs', hNoC, hNoL, fun ext => ?_⟩
  exact hM ⟨f.defId, f.sysrootOp?, f.retDst?, f.retTarget?⟩ ext

private theorem evalNonRootReturn_step_shape {p : Program} {calleeBody : Body}
    {bb : BasicBlock} {callee caller : FrameState}
    {restCallers : List FrameState} {s' : State}
    (hNoCallee : localsHaveIndirect callee.locals = false)
    (hNoCaller : localsHaveIndirect caller.locals = false)
    (hRet : evalNonRootReturn p calleeBody bb callee caller restCallers
      entryMemory ⟨[]⟩ = .step s') :
    ∃ tgt ls',
      s' = { frames := { caller with blockIdx := tgt, stmtIdx := 0,
                                     locals := ls' } :: restCallers,
             callerMem := ⟨[]⟩, mem := entryMemory } ∧
      localsHaveIndirect ls' = false ∧
      ∀ (m : FrameMeta) (ext : List FrameState),
        m.defId = caller.defId → m.sysrootOp? = caller.sysrootOp? →
        evalNonRootReturn p calleeBody bb callee (m.apply caller) ext
          entryMemory ⟨[]⟩ =
        .step { frames := (m.apply { caller with blockIdx := tgt, stmtIdx := 0,
                                                 locals := ls' }) :: ext,
                callerMem := ⟨[]⟩, mem := entryMemory } ∧
        evalNonRootReturn p calleeBody bb callee caller ext entryMemory ⟨[]⟩ =
        .step { frames := { caller with blockIdx := tgt, stmtIdx := 0,
                                        locals := ls' } :: ext,
                callerMem := ⟨[]⟩, mem := entryMemory } := by
  unfold evalNonRootReturn at hRet
  rw [hNoCallee, Bool.or_false] at hRet
  cases hCl : bb.cleanup with
  | true => rw [hCl, if_true_eq] at hRet; cases hRet
  | false =>
    rw [hCl, if_false_eq] at hRet
    dsimp only at hRet
    cases h0 : Trusted.MirSemantics.getElem? callee.locals 0 with
    | none => rw [h0] at hRet; cases hRet
    | some sl0 =>
      rw [h0] at hRet
      cases sl0 with
      | dead | partialTuple _ => cases hRet
      | indirect mp =>
        exact False.elim (getElem?_not_indirect hNoCallee h0 mp rfl)
      | immediate optV =>
        cases optV with
        | none => cases hRet
        | some retVal =>
          dsimp only at hRet
          cases hDst : callee.retDst? with
          | none => rw [hDst] at hRet; cases hRet
          | some dst =>
            rw [hDst] at hRet
            dsimp only at hRet
            cases hProj : !dst.projection.isEmpty with
            | true => rw [hProj, if_true_eq] at hRet; cases hRet
            | false =>
              rw [hProj, if_false_eq] at hRet
              cases hAct : activeFrameBody p caller with
              | none => rw [hAct] at hRet; cases hRet
              | some callerBody =>
                rw [hAct] at hRet
                dsimp only at hRet
                cases hTy : Trusted.MirSemantics.getElem? callerBody.locals
                    dst.localId with
                | none => rw [hTy] at hRet; cases hRet
                | some dstTy =>
                  rw [hTy] at hRet
                  dsimp only at hRet
                  cases hWr : writePlace caller.locals entryMemory dst.localId
                      dstTy retVal with
                  | error _ => rw [hWr] at hRet; cases hRet
                  | ok rw =>
                    cases rw with
                    | mk ls' mem' =>
                      rw [hWr] at hRet
                      have ⟨hNoLs', hm'⟩ :=
                        writePlace_preserves_noIndirect hNoCaller hWr
                      subst hm'
                      dsimp only at hRet
                      cases hTgt : callee.retTarget? with
                      | none => rw [hTgt] at hRet; cases hRet
                      | some tgt =>
                        rw [hTgt] at hRet; cases hRet
                        refine ⟨tgt, ls', rfl, hNoLs',
                          fun m ext hmDef hmSys => ⟨?_, ?_⟩⟩
                        · unfold evalNonRootReturn
                          rw [hCl, hNoCallee, Bool.or_false, if_false_eq]
                          dsimp only
                          rw [h0]
                          dsimp only
                          rw [hDst]
                          dsimp only
                          rw [hProj, if_false_eq]
                          have hActM : activeFrameBody p (m.apply caller) =
                              activeFrameBody p caller := by
                            unfold activeFrameBody FrameMeta.apply
                            dsimp only
                            rw [hmDef, hmSys]
                          rw [hActM, hAct]
                          dsimp only
                          rw [hTy]
                          dsimp only [FrameMeta.apply]
                          rw [hWr]
                          dsimp only
                          rw [hTgt]
                        · unfold evalNonRootReturn
                          rw [hCl, hNoCallee, Bool.or_false, if_false_eq]
                          dsimp only
                          rw [h0]
                          dsimp only
                          rw [hDst]
                          dsimp only
                          rw [hProj, if_false_eq, hAct]
                          dsimp only
                          rw [hTy]
                          dsimp only
                          rw [hWr]
                          dsimp only
                          rw [hTgt]

/-- One step of a root callee run transfers identically onto
`stackOnto dst tgt (caller0 :: restCallers)` while preserving
`CalleeStackInv`. -/
theorem evalStep_stackOnto_step {p : Program} {callee : DefId} {c : Choice}
    {s₁ s₂ : State} (dst : Place) (tgt : BasicBlockId)
    (caller0 : FrameState) (restCallers : List FrameState)
    (hInv : CalleeStackInv s₁)
    (hStep : evalStep (entryProgForBody p callee) c s₁ = .step s₂) :
    CalleeStackInv s₂ ∧
      evalStep p 0 (stackOnto dst tgt (caller0 :: restCallers) s₁) =
        .step (stackOnto dst tgt (caller0 :: restCallers) s₂) := by
  let ⟨hNe, hCm, hMem, hNoIndAll⟩ := hInv
  have hEv : evalStep p 0 s₁ = .step s₂ := hStep
  cases hFs : s₁.frames with
  | nil => exact False.elim (hNe hFs)
  | cons f subCallers =>
    have hNoF : localsHaveIndirect f.locals = false :=
      hNoIndAll f (hFs ▸ List.Mem.head _)
    have hNoSub :
        ∀ fr, fr ∈ subCallers → localsHaveIndirect fr.locals = false :=
      fun fr hMemSub => hNoIndAll fr (hFs ▸ List.Mem.tail _ hMemSub)
    cases subCallers with
    | nil =>
      -- Singleton callee stack `[f]`.
      let m : FrameMeta := ⟨f.defId, f.sysrootOp?, some dst, some tgt⟩
      have hStack1 : stackOnto dst tgt (caller0 :: restCallers) s₁ =
          { frames := (m.apply f) :: caller0 :: restCallers,
            callerMem := ⟨[]⟩, mem := entryMemory } := by
        unfold stackOnto
        rw [hFs, hCm, hMem, retagBottom_singleton]
        rfl
      rw [hStack1]
      dsimp only [evalStep] at hEv
      rw [hFs, hCm, hMem] at hEv
      dsimp only at hEv
      have hActM : activeFrameBody p (m.apply f) = activeFrameBody p f := rfl
      dsimp only [evalStep]
      rw [hActM]
      cases hAct : activeFrameBody p f with
      | none => rw [hAct] at hEv; cases hEv
      | some body =>
        rw [hAct] at hEv; dsimp only at hEv; dsimp only
        have hBlkM : (m.apply f).blockIdx = f.blockIdx := rfl
        have hStIdxM : (m.apply f).stmtIdx = f.stmtIdx := rfl
        rw [hBlkM]
        cases hBb :
            Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx with
        | none => rw [hBb] at hEv; cases hEv
        | some bb =>
          rw [hBb] at hEv; dsimp only at hEv; dsimp only
          rw [hStIdxM]
          cases hStmt :
              Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
          | some stmt =>
            rw [hStmt] at hEv; dsimp only [attachCallers] at hEv; dsimp only
            let ⟨f', hs₂, hDef', hSys', hNoF'⟩ :=
              evalStatement_step_shape hNoF hEv
            rw [evalStatement_meta m body f entryMemory ⟨[]⟩ stmt, hEv]
            subst hs₂
            dsimp only [FrameMeta.applyRes, List.map]
            rw [attachCallers_single]
            refine ⟨⟨(fun h => by cases h), rfl, rfl, fun fr hIn => ?_⟩, ?_⟩
            · cases hIn with
              | head _ => exact hNoF'
              | tail _ ht => cases ht
            · unfold stackOnto retagBottom List.foldr
              dsimp only
              rw [hDef', hSys']
              rfl
          | none =>
            rw [hStmt] at hEv; dsimp only at hEv; dsimp only
            cases hLen : Nat.beq f.stmtIdx bb.statements.length with
            | false => rw [hLen, if_false_eq] at hEv; cases hEv
            | true =>
              rw [hLen, if_true_eq] at hEv
              rw [if_true_eq]
              cases hT : bb.terminator with
              | call calleeId args cDst target unwind =>
                rw [hT] at hEv; dsimp only at hEv; dsimp only
                cases hCb : Trusted.MirSemantics.getElem? p.bodies calleeId with
                | none => rw [hCb] at hEv; cases hEv
                | some cb =>
                  rw [hCb] at hEv; dsimp only at hEv; dsimp only
                  let ⟨cFr, ls', hs₂, hNoC, hNoL, hM⟩ :=
                    evalCallTerminator_step_shape hNoF hEv
                  rw [hM m (caller0 :: restCallers)]
                  subst hs₂
                  refine ⟨⟨(fun h => by cases h), rfl, rfl, fun fr hIn => ?_⟩,
                    ?_⟩
                  · cases hIn with
                    | head _ => exact hNoC
                    | tail _ ht =>
                      cases ht with
                      | head _ => exact hNoL
                      | tail _ ht2 => cases ht2
                  · unfold stackOnto
                    rw [retagBottom_cons_cons, retagBottom_singleton]
                    rfl
              | sysrootCall op args cDst target unwind =>
                rw [hT] at hEv; dsimp only at hEv; dsimp only
                let ⟨cFr, ls', hs₂, hNoC, hNoL, hM⟩ :=
                  evalCallTerminator_step_shape hNoF hEv
                rw [hM m (caller0 :: restCallers)]
                subst hs₂
                refine ⟨⟨(fun h => by cases h), rfl, rfl, fun fr hIn => ?_⟩, ?_⟩
                · cases hIn with
                  | head _ => exact hNoC
                  | tail _ ht =>
                    cases ht with
                    | head _ => exact hNoL
                    | tail _ ht2 => cases ht2
                · unfold stackOnto
                  rw [retagBottom_cons_cons, retagBottom_singleton]
                  rfl
              | return_ =>
                rw [hT] at hEv; dsimp only [evalTerminator] at hEv
                rw [hT] at hEv; dsimp only at hEv
                cases hCl : bb.cleanup with
                | true => rw [hCl, if_true_eq] at hEv; cases hEv
                | false =>
                  rw [hCl, if_false_eq] at hEv
                  cases h0 : Trusted.MirSemantics.getElem? f.locals 0 with
                  | none => rw [h0] at hEv; cases hEv
                  | some sl0 =>
                    rw [h0] at hEv
                    cases sl0 with
                    | dead | partialTuple _ => cases hEv
                    | indirect mp =>
                      exact False.elim (getElem?_not_indirect hNoF h0 mp rfl)
                    | immediate ov => cases ov <;> cases hEv
              | goto _ | switchInt _ _ | unreachable | unwindResume
              | assert _ _ _ _ _ | coreCall _ _ _ _ _ | callNe _ _ _ _ _
              | drop _ _ _ | unsupported =>
                have hNotRet : bb.terminator ≠ .return_ := by
                  rw [hT]; intro h; cases h
                have hEvT : evalTerminator body bb f entryMemory ⟨[]⟩
                    p.panicStrategy p.hasLocalPanicHandler = .step s₂ := by
                  rw [hT] at hEv; exact hEv
                let ⟨f', hs₂, hDef', hSys', hNoF'⟩ :=
                  evalTerminator_step_shape hNoF hNotRet hEvT
                have hGoalEq :
                    attachCallers (caller0 :: restCallers)
                      (evalTerminator body bb (m.apply f) entryMemory ⟨[]⟩
                        p.panicStrategy p.hasLocalPanicHandler) =
                    .step (stackOnto dst tgt (caller0 :: restCallers) s₂) := by
                  rw [evalTerminator_meta_same m body bb f entryMemory ⟨[]⟩
                        p.panicStrategy p.hasLocalPanicHandler hNotRet, hEvT]
                  subst hs₂
                  dsimp only [FrameMeta.applyRes, List.map]
                  rw [attachCallers_single]
                  unfold stackOnto retagBottom List.foldr
                  dsimp only
                  rw [hDef', hSys']
                  rfl
                refine ⟨?_, ?_⟩
                · subst hs₂
                  refine ⟨(fun h => by cases h), rfl, rfl, fun fr hIn => ?_⟩
                  cases hIn with
                  | head _ => exact hNoF'
                  | tail _ ht => cases ht
                · dsimp only; exact hGoalEq
    | cons sub1 subRest =>
      -- Nested call stack `f :: sub1 :: subRest` (depth ≥ 2).
      let ⟨rH, rTl, hRetagSub⟩ := retagBottom_nonEmpty dst tgt sub1 subRest
      have hStack1 : stackOnto dst tgt (caller0 :: restCallers) s₁ =
          { frames := f :: (rH :: (rTl ++ (caller0 :: restCallers))),
            callerMem := ⟨[]⟩, mem := entryMemory } := by
        unfold stackOnto
        rw [hFs, hCm, hMem, retagBottom_cons_cons, hRetagSub]
        rfl
      rw [hStack1]
      dsimp only [evalStep] at hEv
      rw [hFs, hCm, hMem] at hEv
      dsimp only at hEv
      dsimp only [evalStep]
      cases hAct : activeFrameBody p f with
      | none => rw [hAct] at hEv; cases hEv
      | some body =>
        rw [hAct] at hEv; dsimp only at hEv; dsimp only
        cases hBb :
            Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx with
        | none => rw [hBb] at hEv; cases hEv
        | some bb =>
          rw [hBb] at hEv; dsimp only at hEv; dsimp only
          cases hStmt :
              Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
          | some stmt =>
            rw [hStmt] at hEv; dsimp only at hEv; dsimp only
            cases hStR : evalStatement body f entryMemory ⟨[]⟩ stmt with
            | done _ | fault _ => rw [hStR] at hEv; cases hEv
            | step sMid =>
              rw [hStR] at hEv
              let ⟨f', hsMid, _, _, hNoF'⟩ :=
                evalStatement_step_shape hNoF hStR
              subst hsMid
              dsimp only [attachCallers, List.append] at hEv
              cases hEv
              rw [attachCallers_single]
              refine ⟨⟨(fun h => by cases h), rfl, rfl, fun fr hIn => ?_⟩, ?_⟩
              · cases hIn with
                | head _ => exact hNoF'
                | tail _ ht => exact hNoSub fr ht
              · dsimp only [stackOnto, List.cons_append, List.nil_append]
                rw [retagBottom_cons_cons, hRetagSub]
                rfl
          | none =>
            rw [hStmt] at hEv; dsimp only at hEv; dsimp only
            cases hLen : Nat.beq f.stmtIdx bb.statements.length with
            | false => rw [hLen, if_false_eq] at hEv; cases hEv
            | true =>
              rw [hLen, if_true_eq] at hEv
              rw [if_true_eq]
              cases hT : bb.terminator with
              | call calleeId args cDst target unwind =>
                rw [hT] at hEv; dsimp only at hEv; dsimp only
                cases hCb : Trusted.MirSemantics.getElem? p.bodies calleeId with
                | none => rw [hCb] at hEv; cases hEv
                | some cb =>
                  rw [hCb] at hEv; dsimp only at hEv; dsimp only
                  let ⟨cFr, ls', hs₂, hNoC, hNoL, hExt⟩ :=
                    evalCallTerminator_ext hNoF hEv
                  rw [hExt (rH :: (rTl ++ (caller0 :: restCallers)))]
                  subst hs₂
                  refine ⟨⟨(fun h => by cases h), rfl, rfl, fun fr hIn => ?_⟩,
                    ?_⟩
                  · cases hIn with
                    | head _ => exact hNoC
                    | tail _ ht =>
                      cases ht with
                      | head _ => exact hNoL
                      | tail _ ht2 => exact hNoSub fr ht2
                  · dsimp only [stackOnto, List.cons_append, List.nil_append]
                    rw [retagBottom_cons_cons, retagBottom_cons_cons, hRetagSub]
                    rfl
              | sysrootCall op args cDst target unwind =>
                rw [hT] at hEv; dsimp only at hEv; dsimp only
                let ⟨cFr, ls', hs₂, hNoC, hNoL, hExt⟩ :=
                  evalCallTerminator_ext hNoF hEv
                rw [hExt (rH :: (rTl ++ (caller0 :: restCallers)))]
                subst hs₂
                refine ⟨⟨(fun h => by cases h), rfl, rfl, fun fr hIn => ?_⟩, ?_⟩
                · cases hIn with
                  | head _ => exact hNoC
                  | tail _ ht =>
                    cases ht with
                    | head _ => exact hNoL
                    | tail _ ht2 => exact hNoSub fr ht2
                · dsimp only [stackOnto, List.cons_append, List.nil_append]
                  rw [retagBottom_cons_cons, retagBottom_cons_cons, hRetagSub]
                  rfl
              | return_ =>
                rw [hT] at hEv; dsimp only at hEv; dsimp only
                have hNoSub1 : localsHaveIndirect sub1.locals = false :=
                  hNoSub sub1 (List.Mem.head _)
                let ⟨retTgt, ls', hs₂, hNoLs', hRetExt⟩ :=
                  evalNonRootReturn_step_shape hNoF hNoSub1 hEv
                subst hs₂
                cases subRest with
                | nil =>
                  rw [retagBottom_singleton] at hRetagSub
                  injection hRetagSub with hRH hRTl
                  subst hRH; subst hRTl
                  dsimp only [List.nil_append]
                  let mSub : FrameMeta :=
                    ⟨sub1.defId, sub1.sysrootOp?, some dst, some tgt⟩
                  rw [(hRetExt mSub (caller0 :: restCallers) rfl rfl).1]
                  refine ⟨⟨(fun h => by cases h), rfl, rfl, fun fr hIn => ?_⟩,
                    ?_⟩
                  · cases hIn with
                    | head _ => exact hNoLs'
                    | tail _ ht => cases ht
                  · unfold stackOnto
                    dsimp only
                    rw [retagBottom_singleton]
                    rfl
                | cons sub2 subTail =>
                  rw [retagBottom_cons_cons] at hRetagSub
                  injection hRetagSub with hRH hRTl
                  subst hRH; subst hRTl
                  rw [(hRetExt ⟨sub1.defId, sub1.sysrootOp?, sub1.retDst?,
                        sub1.retTarget?⟩
                        (retagBottom dst tgt (sub2 :: subTail) ++
                          (caller0 :: restCallers)) rfl rfl).2]
                  refine ⟨⟨(fun h => by cases h), rfl, rfl, fun fr hIn => ?_⟩,
                    ?_⟩
                  · cases hIn with
                    | head _ => exact hNoLs'
                    | tail _ ht =>
                      exact hNoSub fr (List.Mem.tail _ ht)
                  · unfold stackOnto
                    dsimp only
                    rw [retagBottom_cons_cons, List.cons_append]
              | goto _ | switchInt _ _ | unreachable | unwindResume
              | assert _ _ _ _ _ | coreCall _ _ _ _ _ | callNe _ _ _ _ _
              | drop _ _ _ | unsupported =>
                have hNotRet : bb.terminator ≠ .return_ := by
                  rw [hT]; intro h; cases h
                have hEvT : attachCallers (sub1 :: subRest)
                    (evalTerminator body bb f entryMemory ⟨[]⟩
                      p.panicStrategy p.hasLocalPanicHandler) = .step s₂ := by
                  rw [hT] at hEv; exact hEv
                cases hTR : evalTerminator body bb f entryMemory ⟨[]⟩
                    p.panicStrategy p.hasLocalPanicHandler with
                | done _ | fault _ =>
                  rw [hTR] at hEvT; cases hEvT
                | step sMid =>
                  rw [hTR] at hEvT
                  let ⟨f', hsMid, _, _, hNoF'⟩ :=
                    evalTerminator_step_shape hNoF hNotRet hTR
                  subst hsMid
                  dsimp only [attachCallers, List.append] at hEvT
                  cases hEvT
                  refine ⟨?_, ?_⟩
                  · refine ⟨(fun h => by cases h), rfl, rfl, fun fr hIn => ?_⟩
                    cases hIn with
                    | head _ => exact hNoF'
                    | tail _ ht => exact hNoSub fr ht
                  · dsimp only [attachCallers, List.cons_append,
                      List.nil_append, stackOnto]
                    rw [retagBottom_cons_cons, hRetagSub]
                    rfl

private theorem evalStatement_ne_done (body : Body) (f : FrameState)
    (stmt : StatementKind) (o : TerminalOut) :
    evalStatement body f entryMemory ⟨[]⟩ stmt ≠ .done o := by
  cases stmt with
  | nop | unsupported => intro h; cases h
  | storageLive l =>
    dsimp only [evalStatement]
    cases Trusted.MirSemantics.getElem? body.locals l with
    | none => intro h; cases h
    | some ty =>
      dsimp only
      cases Trusted.MirSemantics.getElem? f.locals l with
      | none => intro h; cases h
      | some old =>
        dsimp only
        cases Trusted.MirSemantics.setElem? f.locals l
            (liveUninitSlot ty) with
        | none => intro h; cases h
        | some _ =>
          dsimp only
          cases deallocateLocal entryMemory old <;> (intro h; cases h)
  | storageDead l =>
    dsimp only [evalStatement]
    cases Nat.beq l 0 with
    | true => intro h; cases h
    | false =>
      rw [if_false_eq]
      cases Trusted.MirSemantics.getElem? f.locals l with
      | none => intro h; cases h
      | some old =>
        dsimp only
        cases Trusted.MirSemantics.setElem? f.locals l .dead with
        | none => intro h; cases h
        | some _ =>
          dsimp only
          cases deallocateLocal entryMemory old <;> (intro h; cases h)
  | assign aDst aRv =>
    dsimp only [evalStatement]
    cases aDst.projection.isEmpty with
    | false => intro h; cases h
    | true =>
      rw [Bool.not_true, if_false_eq]
      cases Trusted.MirSemantics.getElem? body.locals aDst.localId with
      | none => intro h; cases h
      | some dTy =>
        dsimp only
        cases evalRvalue body.locals f.locals entryMemory dTy aRv with
        | error _ => intro h; cases h
        | ok r1 =>
          cases r1 with
          | mk v r1' =>
            cases r1' with
            | mk l1 m1 =>
              dsimp only
              cases writePlace l1 m1 aDst.localId dTy v with
              | error _ => intro h; cases h
              | ok r2 =>
                cases r2 with | mk l2 m2 => intro h; cases h

private theorem evalTerminator_ne_returned {body : Body} {bb : BasicBlock}
    {f : FrameState} {ps : PanicStrategy} {hl : Bool}
    {retVal : Val} {cmOut : CallerMemory}
    (hNotRet : bb.terminator ≠ .return_) :
    evalTerminator body bb f entryMemory ⟨[]⟩ ps hl ≠
      .done (.returned ⟨retVal, cmOut⟩) := by
  dsimp only [evalTerminator]
  cases hT : bb.terminator with
  | return_ => exact absurd hT hNotRet
  | goto _ => intro hC; cases hC
  | switchInt d targets =>
    dsimp only
    cases evalPrimitiveOperand body.locals f.locals entryMemory d with
    | error _ => intro hC; cases hC
    | ok r =>
      cases r with
      | mk dv r1 =>
        cases r1 with
        | mk l1 m1 =>
          dsimp only
          cases dv with
          | scalar sv =>
            dsimp only
            cases evalSwitchBranches sv.width sv.bits
                targets.otherwise targets.branches <;> (intro hC; cases hC)
          | bool b =>
            dsimp only
            cases evalBoolSwitchBranches b targets.otherwise
                targets.branches <;> (intro hC; cases hC)
          | char c =>
            dsimp only
            cases evalCharSwitchBranches c targets.otherwise
                targets.branches <;> (intro hC; cases hC)
          | ptr _ | slicePtr _ _ | ordering _ | unit | enumVal _ _
          | tuple _ | array _ | bytes _ | rangeTo _ | rangeFrom _
          | optionVal _ | range _ _ | boxPtr _ _ | vec _ _ _ =>
            dsimp only
            cases targets.branches <;> (intro hC; cases hC)
  | assert cond expected msg target unwind =>
    dsimp only
    cases evalPrimitiveOperand body.locals f.locals entryMemory cond with
    | error _ => intro hC; cases hC
    | ok r =>
      cases r with
      | mk cv r1 =>
        cases r1 with
        | mk l1 m1 =>
          dsimp only
          cases cv with
          | bool b =>
            dsimp only
            cases b == expected with
            | true => rw [if_true_eq]; intro hC; cases hC
            | false =>
              rw [if_false_eq]
              unfold evalAssertFailure
              cases msg with
              | misalignedPtrDeref | nullPtrDeref | unsupported
              | overflowNeg => intro hC; cases hC
              | boundsCheck | divByZero | remByZero =>
                cases hl <;> cases ps <;> cases unwind <;>
                  (intro hC; cases hC)
              | overflow op =>
                cases op <;> cases hl <;> cases ps <;> cases unwind <;>
                  (intro hC; cases hC)
          | ptr _ | slicePtr _ _ | scalar _ | char _ | ordering _
          | unit | enumVal _ _ | tuple _ | array _ | bytes _
          | rangeTo _ | rangeFrom _ | optionVal _ | range _ _
          | boxPtr _ _ | vec _ _ _ => intro hC; cases hC
  | unreachable | unwindResume | call _ _ _ _ _ | coreCall _ _ _ _ _
  | sysrootCall _ _ _ _ _ | callNe _ _ _ _ _ | drop _ _ _
  | unsupported => intro hC; cases hC

private theorem evalCallTerminator_ne_done {cB : Body} {bb : BasicBlock}
    {f : FrameState} {fs : List FrameState} {cid : DefId}
    {sop : Option SysrootNumOp} {cb : Body} {as_ : List Operand}
    {d : Place} {tg : Option BasicBlockId} {uw : UnwindAction}
    {o : TerminalOut} :
    evalCallTerminator cB bb f fs entryMemory ⟨[]⟩ cid sop cb as_ d tg uw ≠
      .done o := by
  intro hC
  unfold evalCallTerminator at hC
  cases hAdm : (!callTargetAdmitted cB bb cb as_ d tg uw ||
      cb.basicBlocks.isEmpty || !storageAnnotationsInBounds cb ||
      !discriminantTypesValid cb || !castTypesValid cb ||
      !assignTypesValid cb || !cb.locals.all isSupportedScalarOrUnitTy) with
  | true => rw [hAdm, if_true_eq] at hC; cases hC
  | false =>
    rw [hAdm, if_false_eq] at hC
    dsimp only at hC
    cases hArgs : evalCallArgs cB.locals f.locals entryMemory _ as_
        ((cb.locals.drop 1).take cb.argumentCount) with
    | error _ => rw [hArgs] at hC; cases hC
    | ok r =>
      cases r with
      | mk vs r1 =>
        cases r1 with
        | mk l1 m1 =>
          rw [hArgs] at hC; dsimp only at hC
          cases hD : Trusted.MirSemantics.getElem? l1 d.localId with
          | none => rw [hD] at hC; cases hC
          | some sl => rw [hD] at hC; cases sl <;> cases hC

private theorem evalNonRootReturn_ne_done {p : Program} {body : Body}
    {bb : BasicBlock} {f sub1 : FrameState} {subRest : List FrameState}
    {o : TerminalOut} :
    evalNonRootReturn p body bb f sub1 subRest entryMemory ⟨[]⟩ ≠ .done o := by
  unfold evalNonRootReturn
  cases (bb.cleanup || localsHaveIndirect f.locals) with
  | true => intro hEv; cases hEv
  | false =>
    rw [if_false_eq]
    cases Trusted.MirSemantics.getElem? f.locals 0 with
    | none => intro hEv; cases hEv
    | some sl0 =>
      cases sl0 with
      | dead | partialTuple _ => intro hEv; cases hEv
      | indirect mp =>
        dsimp only
        cases Trusted.MirSemantics.getElem? body.locals 0 with
        | none => intro hEv; cases hEv
        | some rTy =>
          dsimp only
          cases loadIndirect entryMemory rTy mp with
          | error _ => intro hEv; cases hEv
          | ok ov =>
            cases ov with
            | none => intro hEv; cases hEv
            | some rv =>
              dsimp only
              cases f.retDst? with
              | none => intro hEv; cases hEv
              | some d =>
                dsimp only
                cases d.projection.isEmpty with
                | false => intro hEv; cases hEv
                | true =>
                  rw [Bool.not_true, if_false_eq]
                  cases activeFrameBody p sub1 with
                  | none => intro hEv; cases hEv
                  | some cB =>
                    dsimp only
                    cases Trusted.MirSemantics.getElem? cB.locals d.localId with
                    | none => intro hEv; cases hEv
                    | some dTy =>
                      dsimp only
                      cases writePlace sub1.locals entryMemory d.localId dTy
                          rv with
                      | error _ => intro hEv; cases hEv
                      | ok rw =>
                        cases rw with
                        | mk l' m' =>
                          dsimp only
                          cases f.retTarget? <;> (intro hEv; cases hEv)
      | immediate ov =>
        cases ov with
        | none => intro hEv; cases hEv
        | some rv =>
          dsimp only
          cases f.retDst? with
          | none => intro hEv; cases hEv
          | some d =>
            dsimp only
            cases d.projection.isEmpty with
            | false => intro hEv; cases hEv
            | true =>
              rw [Bool.not_true, if_false_eq]
              cases activeFrameBody p sub1 with
              | none => intro hEv; cases hEv
              | some cB =>
                dsimp only
                cases Trusted.MirSemantics.getElem? cB.locals d.localId with
                | none => intro hEv; cases hEv
                | some dTy =>
                  dsimp only
                  cases writePlace sub1.locals entryMemory d.localId dTy rv with
                  | error _ => intro hEv; cases hEv
                  | ok rw =>
                    cases rw with
                    | mk l' m' =>
                      dsimp only
                      cases f.retTarget? <;> (intro hEv; cases hEv)

/-- When a root callee run finishes with `.done (.returned ⟨retVal, cmOut⟩)`,
the stacked execution performs `evalNonRootReturn` into `caller0` and resumes
at `tgt`. -/
theorem evalStep_stackOnto_returned {p : Program} {callee : DefId} {c : Choice}
    {sEnd : State} {retVal : Val} {cmOut : CallerMemory}
    {dst : Place} {tgt : BasicBlockId}
    {caller0 : FrameState} {restCallers : List FrameState}
    {callerBody : Body} {dstTy : MirTy} {callerLocals' : List LocalSlot}
    (hInv : CalleeStackInv sEnd)
    (hDone : evalStep (entryProgForBody p callee) c sEnd =
      .done (.returned ⟨retVal, cmOut⟩))
    (hProj : dst.projection.isEmpty = true)
    (hCallerBody : activeFrameBody p caller0 = some callerBody)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hWrite : writePlace caller0.locals entryMemory dst.localId dstTy retVal =
      .ok (callerLocals', entryMemory)) :
    evalStep p 0 (stackOnto dst tgt (caller0 :: restCallers) sEnd) =
      .step { frames := ({ caller0 with blockIdx := tgt, stmtIdx := 0,
                                        locals := callerLocals' }) ::
                          restCallers,
              callerMem := ⟨[]⟩, mem := entryMemory } := by
  let ⟨hNe, hCm, hMem, hNoIndAll⟩ := hInv
  have hEv : evalStep p 0 sEnd = .done (.returned ⟨retVal, cmOut⟩) := hDone
  cases hFs : sEnd.frames with
  | nil => exact False.elim (hNe hFs)
  | cons f subCallers =>
    have hNoF : localsHaveIndirect f.locals = false :=
      hNoIndAll f (hFs ▸ List.Mem.head _)
    dsimp only [evalStep] at hEv
    rw [hFs, hCm, hMem] at hEv
    dsimp only at hEv
    cases hAct : activeFrameBody p f with
    | none => rw [hAct] at hEv; cases hEv
    | some body =>
      rw [hAct] at hEv; dsimp only at hEv
      cases hBb : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx with
      | none => rw [hBb] at hEv; cases hEv
      | some bb =>
        rw [hBb] at hEv; dsimp only at hEv
        cases hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
        | some stmt =>
          rw [hStmt] at hEv; dsimp only at hEv
          cases hStR : evalStatement body f entryMemory ⟨[]⟩ stmt with
          | step sMid =>
            rw [hStR] at hEv
            cases subCallers <;> cases hEv
          | fault _ =>
            rw [hStR] at hEv
            cases subCallers <;> cases hEv
          | done o =>
            exact False.elim (evalStatement_ne_done body f stmt o hStR)
        | none =>
          rw [hStmt] at hEv; dsimp only at hEv
          cases hLen : Nat.beq f.stmtIdx bb.statements.length with
          | false => rw [hLen, if_false_eq] at hEv; cases hEv
          | true =>
            rw [hLen, if_true_eq] at hEv
            have hAttachDone : ∀ {cs : List FrameState}
                {res : StepResult State TerminalOut} {o : TerminalOut},
                attachCallers cs res = .done o → res = .done o := by
              intro cs res o hA
              cases cs with
              | nil => exact hA
              | cons _ _ =>
                cases res <;> first | exact hA | cases hA
            cases hT : bb.terminator with
            | call cid as_ d tg uw =>
              rw [hT] at hEv; dsimp only at hEv
              cases hCb : Trusted.MirSemantics.getElem? p.bodies cid with
              | none => rw [hCb] at hEv; cases hEv
              | some cb =>
                rw [hCb] at hEv
                exact False.elim (evalCallTerminator_ne_done hEv)
            | sysrootCall sop as_ d tg uw =>
              rw [hT] at hEv
              exact False.elim (evalCallTerminator_ne_done hEv)
            | goto _ | switchInt _ _ | unreachable | unwindResume
            | assert _ _ _ _ _ | coreCall _ _ _ _ _ | callNe _ _ _ _ _
            | drop _ _ _ | unsupported =>
              have hNR : bb.terminator ≠ .return_ := by
                rw [hT]; intro h; cases h
              have hEvA : attachCallers subCallers
                  (evalTerminator body bb f entryMemory ⟨[]⟩ p.panicStrategy
                    p.hasLocalPanicHandler) =
                  .done (.returned ⟨retVal, cmOut⟩) := by
                rw [hT] at hEv; exact hEv
              exact False.elim (evalTerminator_ne_returned hNR
                (hAttachDone hEvA))
            | return_ =>
              rw [hT] at hEv; dsimp only at hEv
              cases subCallers with
              | cons sub1 subRest =>
                exact False.elim (evalNonRootReturn_ne_done hEv)
              | nil =>
                dsimp only [evalTerminator] at hEv
                rw [hT] at hEv; dsimp only at hEv
                cases hCl : bb.cleanup with
                | true => rw [hCl, if_true_eq] at hEv; cases hEv
                | false =>
                  rw [hCl, if_false_eq] at hEv
                  cases h0 : Trusted.MirSemantics.getElem? f.locals 0 with
                  | none => rw [h0] at hEv; cases hEv
                  | some sl0 =>
                    rw [h0] at hEv
                    cases sl0 with
                    | dead | partialTuple _ => cases hEv
                    | indirect mp =>
                      exact False.elim (getElem?_not_indirect hNoF h0 mp rfl)
                    | immediate ov =>
                      cases ov with
                      | none => cases hEv
                      | some rv =>
                        cases hEv
                        unfold stackOnto
                        rw [hFs, hCm, hMem, retagBottom_singleton]
                        dsimp only [List.cons_append, List.nil_append, evalStep]
                        let fm : FrameMeta :=
                          ⟨f.defId, f.sysrootOp?, some dst, some tgt⟩
                        have hActM : activeFrameBody p (fm.apply f) =
                            some body := hAct
                        rw [hActM]
                        dsimp only
                        rw [show (fm.apply f).blockIdx = f.blockIdx from rfl,
                            hBb]
                        dsimp only
                        rw [show (fm.apply f).stmtIdx = f.stmtIdx from rfl,
                            hStmt]
                        dsimp only
                        rw [hLen, if_true_eq, hT]
                        dsimp only [evalNonRootReturn, fm, FrameMeta.apply]
                        rw [hCl, hNoF, Bool.or_false, if_false_eq]
                        rw [h0]
                        dsimp only
                        rw [hProj, Bool.not_true, if_false_eq, hCallerBody]
                        dsimp only
                        rw [hDstTy]
                        dsimp only
                        rw [hWrite]

private theorem reaches_stackOnto {p : Program} {callee : DefId}
    {s₀ sEnd : State} (dst : Place) (tgt : BasicBlockId)
    (caller0 : FrameState) (restCallers : List FrameState)
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hInv0 : CalleeStackInv s₀)
    (hReach : Reaches (entryProgForBody p callee) s₀ sEnd) :
    CalleeStackInv sEnd ∧
      ∀ {kRem : Nat},
        execOutcomeState p onDone onFault kRem
          (stackOnto dst tgt (caller0 :: restCallers) sEnd) →
        ∃ kTot : Nat,
          execOutcomeState p onDone onFault kTot
            (stackOnto dst tgt (caller0 :: restCallers) s₀) := by
  induction hReach with
  | refl =>
    exact ⟨hInv0, fun hRem => ⟨_, hRem⟩⟩
  | @tail sMid sNext _ hStep ih =>
    let ⟨hInvMid, hTrMid⟩ := ih
    let ⟨c, _, hEvMid⟩ := hStep
    let ⟨hInvNext, hStackStep⟩ :=
      evalStep_stackOnto_step dst tgt caller0 restCallers hInvMid hEvMid
    refine ⟨hInvNext, fun {kRem} hRem => ?_⟩
    have hMidExec : execOutcomeState p onDone onFault (kRem + 1)
        (stackOnto dst tgt (caller0 :: restCallers) sMid) := by
      dsimp only [execOutcomeState, execStepOutcome]
      rw [execStepPred_succ_iff, hStackStep]
      exact hRem
    exact hTrMid hMidExec

private theorem initState_entryProg_callee_shape {p : Program} {callee : DefId}
    {cb : Body} {argVals : List Val} {s₀ : State}
    (hCb : Trusted.MirSemantics.getElem? p.bodies callee = some cb)
    (hInit : initState (entryProgForBody p callee) { args := argVals } =
      .ok s₀) :
    s₀ = { frames := [{ defId := callee, blockIdx := 0, stmtIdx := 0,
                        locals := initLocalsLoop cb argVals 0 cb.locals,
                        sysrootOp? := none, retDst? := none,
                        retTarget? := none }],
           callerMem := ⟨[]⟩, mem := entryMemory } ∧
      CalleeStackInv s₀ := by
  unfold initState at hInit
  rw [show (entryProgForBody p callee).pointerWidthBits = p.pointerWidthBits
        from rfl,
      show (entryProgForBody p callee).mirProfileVersion = p.mirProfileVersion
        from rfl,
      show (entryProgForBody p callee).bodies = p.bodies from rfl,
      show (entryProgForBody p callee).entryDefId = callee from rfl,
      show ({ args := argVals } : Query).callerMem = ⟨[]⟩ from rfl,
      show ({ args := argVals } : Query).args = argVals from rfl] at hInit
  cases h1 : (!Nat.beq p.pointerWidthBits 64 ||
      !Nat.beq p.mirProfileVersion 1) with
  | true => rw [h1, if_true_eq] at hInit; cases hInit
  | false =>
    rw [h1, if_false_eq] at hInit
    rw [show (!({ allocations := [] } : CallerMemory).allocations.isEmpty) =
          false from rfl,
        if_false_eq, hCb] at hInit
    dsimp only at hInit
    cases h2 : cb.basicBlocks.isEmpty with
    | true => rw [symTree_ite_true h2] at hInit; cases hInit
    | false =>
      rw [symTree_ite_false h2] at hInit
      cases h3 : (!Nat.blt cb.argumentCount cb.locals.length) with
      | true => rw [symTree_ite_true h3] at hInit; cases hInit
      | false =>
        rw [symTree_ite_false h3] at hInit
        cases h4 : (!storageAnnotationsInBounds cb) with
        | true => rw [symTree_ite_true h4] at hInit; cases hInit
        | false =>
          rw [symTree_ite_false h4] at hInit
          cases h5 : (!discriminantTypesValid cb) with
          | true => rw [symTree_ite_true h5] at hInit; cases hInit
          | false =>
            rw [symTree_ite_false h5] at hInit
            cases h6 : (!castTypesValid cb) with
            | true => rw [symTree_ite_true h6] at hInit; cases hInit
            | false =>
              rw [symTree_ite_false h6] at hInit
              cases h7 : (!assertConditionTypesValid cb) with
              | true => rw [symTree_ite_true h7] at hInit; cases hInit
              | false =>
                rw [symTree_ite_false h7] at hInit
                cases h8 : (!cb.locals.all isSupportedScalarOrUnitTy) with
                | true => rw [symTree_ite_true h8] at hInit; cases hInit
                | false =>
                  rw [symTree_ite_false h8] at hInit
                  cases h9 : (!callsAdmitted
                      (entryProgForBody p callee) cb) with
                  | true => rw [symTree_ite_true h9] at hInit; cases hInit
                  | false =>
                    rw [symTree_ite_false h9] at hInit
                    cases h10 : (!allCallBodiesStaticAdmitted
                        (entryProgForBody p callee) cb) with
                    | true => rw [symTree_ite_true h10] at hInit; cases hInit
                    | false =>
                      rw [symTree_ite_false h10] at hInit
                      cases h11 : (!checkArgsMatch argVals
                          ((cb.locals.drop 1).take cb.argumentCount)) with
                      | true => rw [symTree_ite_true h11] at hInit; cases hInit
                      | false =>
                        rw [symTree_ite_false h11] at hInit
                        cases hInit
                        refine ⟨rfl, (fun h => by cases h), rfl, rfl,
                          fun fr hIn => ?_⟩
                        cases hIn with
                        | head _ =>
                          exact localsHaveIndirect_initLocalsLoop cb argVals
                            cb.locals 0
                        | tail _ ht => cases ht

/-- Symbolic 1-step intra-crate call summary transition: checks the static call
site, evaluates `args`, validates `retVal`'s type against the caller's
destination `dst`, writes `retVal` into `dst`, and jumps to `target`. -/
@[expose] noncomputable def symCallCutStep (p : Program) (callerBody : Body)
    (bb : BasicBlock) (f : SymFrame) (callers : List SymFrame)
    (conds : List SymCond) (callee : DefId) (args : List Operand)
    (dst : Place) (target : Option BasicBlockId) (unwind : UnwindAction)
    (retVal : SymVal) (cutConds : List SymCond) :
    Option (List SymVal × SymProg) :=
  match compGetElem? p.bodies callee, target with
  | some cb, some tgt =>
    if callGuard callerBody bb cb args dst (some tgt) unwind then none
    else if !dst.projection.isEmpty then none
    else
      match symCallArgs callerBody.locals args
          ((cb.locals.drop 1).take cb.argumentCount) f.core.slots with
      | none => none
      | some (argVals, lsAfterArgs) =>
        match compGetElem? callerBody.locals dst.localId with
        | none => none
        | some dstTy =>
          if symValCheckTy retVal dstTy then
            match compGetElem? lsAfterArgs dst.localId with
            | some (.immediate _) =>
              match compSetElem? lsAfterArgs dst.localId
                  (.immediate (some retVal)) with
              | some lsAfterRet =>
                some (argVals,
                  { frames := { f with core := { block := tgt, stmt := 0,
                                                 slots := lsAfterRet } } ::
                              callers,
                    conds := cutConds ++ conds })
              | none => none
            | some .dead => none
            | none => none
          else none
  | some _, none => none
  | none, _ => none

/-- Standalone `SymProg` callee-summary step for proofs composing
`symProgRunSteps` checkpoints with an already-proved callee `Behavior`. -/
@[expose] noncomputable def symProgStepSummary (p : Program) (retVal : SymVal)
    (cutConds : List SymCond) (s : SymProg) :
    Option (DefId × List SymVal × SymProg) :=
  match s.frames with
  | [] => none
  | f :: callers =>
    match symActiveBody p f.hdr with
    | none => none
    | some body =>
      match compGetElem? body.basicBlocks f.core.block with
      | none => none
      | some bb =>
        match compGetElem? bb.statements f.core.stmt with
        | some _ => none
        | none =>
          if Nat.beq f.core.stmt bb.statements.length then
            match bb.terminator with
            | .call callee args dst target unwind =>
              match symCallCutStep p body bb f callers s.conds callee args dst
                  target unwind retVal cutConds with
              | some (argVals, s') =>
                match forceSymProg s' some with
                | some s'' => some (callee, argVals, s'')
                | none => none
              | none => none
            | .goto _ | .return_ | .switchInt _ _ | .unreachable
            | .unwindResume | .assert _ _ _ _ _ | .coreCall _ _ _ _ _
            | .sysrootCall _ _ _ _ _ | .callNe _ _ _ _ _ | .drop _ _ _
            | .unsupported => none
          else none

/-- Core compositional callee-summary adequacy theorem: if `symCallCutStep`
succeeds from active frame `f :: callers` and `entryProgForBody p callee`
exhibits `Behavior ... (.returned ⟨retVal.eval env, ⟨[]⟩⟩)` on the evaluated
arguments, then any `execOutcomeState` from the post-call caller state `s'`
lifts to `s`. -/
theorem symCallCutStep_exec {p : Program} {callerBody : Body} {bb : BasicBlock}
    {f : SymFrame} {callers : List SymFrame} {conds : List SymCond}
    {callee : DefId} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {unwind : UnwindAction}
    {retVal : SymVal} {cutConds : List SymCond}
    {argVals : List SymVal} {s' : SymProg}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hAct : symActiveBody p f.hdr = some callerBody)
    (hBb : compGetElem? callerBody.basicBlocks f.core.block = some bb)
    (hStmt : compGetElem? bb.statements f.core.stmt = none)
    (hLen : Nat.beq f.core.stmt bb.statements.length = true)
    (hTerm : bb.terminator = .call callee args dst target unwind)
    (hCut : symCallCutStep p callerBody bb f callers conds callee args dst
      target unwind retVal cutConds = some (argVals, s'))
    (env : SymEnv)
    (hBeh : Trusted.MirSemantics.Behavior (entryProgForBody p callee)
      { args := argVals.map (SymVal.eval env) }
      (.returned ⟨retVal.eval env, ⟨[]⟩⟩))
    {kRem : Nat}
    (hCont : execOutcomeState p onDone onFault kRem (s'.toState env)) :
    ∃ kTot : Nat,
      execOutcomeState p onDone onFault kTot
        (SymProg.toState env { frames := f :: callers, conds := conds }) := by
  unfold symCallCutStep at hCut
  cases hCb : compGetElem? p.bodies callee with
  | none => rw [hCb] at hCut; cases hCut
  | some cb =>
    rw [hCb] at hCut
    cases target with
    | none => cases hCut
    | some tgt =>
      dsimp only at hCut
      cases hG : callGuard callerBody bb cb args dst (some tgt) unwind with
      | true => rw [hG, if_true_eq] at hCut; cases hCut
      | false =>
        rw [hG, if_false_eq] at hCut
        cases hProj : dst.projection.isEmpty with
        | false => rw [hProj] at hCut; cases hCut
        | true =>
          rw [hProj, Bool.not_true, if_false_eq] at hCut
          cases hCA : symCallArgs callerBody.locals args
              ((cb.locals.drop 1).take cb.argumentCount) f.core.slots with
          | none => rw [hCA] at hCut; cases hCut
          | some rA =>
            cases rA with
            | mk avs lsAfterArgs =>
              rw [hCA] at hCut; dsimp only at hCut
              cases hDstTy : compGetElem? callerBody.locals dst.localId with
              | none => rw [hDstTy] at hCut; cases hCut
              | some dstTy =>
                rw [hDstTy] at hCut; dsimp only at hCut
                cases hChk : symValCheckTy retVal dstTy with
                | false => rw [hChk, if_false_eq] at hCut; cases hCut
                | true =>
                  rw [hChk, if_true_eq] at hCut
                  cases hSlot : compGetElem? lsAfterArgs dst.localId with
                  | none => rw [hSlot] at hCut; cases hCut
                  | some sl =>
                    rw [hSlot] at hCut
                    cases sl with
                    | dead => cases hCut
                    | immediate o =>
                      dsimp only at hCut
                      cases hSet : compSetElem? lsAfterArgs dst.localId
                          (.immediate (some retVal)) with
                      | none => rw [hSet] at hCut; cases hCut
                      | some lsAfterRet =>
                        rw [hSet] at hCut; cases hCut
                        -- 1. First step: `symCall` pushes the callee frame.
                        have hSymCall : symCall callerBody bb f callers conds
                            callee none cb args dst (some tgt) unwind =
                            .step {
                              frames :=
                                { core := symEntry cb argVals,
                                  hdr := ⟨callee, none, some dst, some tgt⟩ } ::
                                { f with core :=
                                    { f.core with slots := lsAfterArgs } } ::
                                callers,
                              conds := conds } := by
                          unfold symCall
                          rw [hG, if_false_eq, hCA]
                          dsimp only
                          rw [hSlot]
                        have hPushStep : evalStep p 0
                            (SymProg.toState env
                              { frames := f :: callers, conds := conds }) =
                            .step (SymProg.toState env {
                              frames :=
                                { core := symEntry cb argVals,
                                  hdr := ⟨callee, none, some dst, some tgt⟩ } ::
                                { f with core :=
                                    { f.core with slots := lsAfterArgs } } ::
                                callers,
                              conds := conds }) := by
                          dsimp only [SymProg.toState, evalStep, List.map]
                          rw [activeFrameBody_sym, hAct]
                          dsimp only
                          rw [show (f.toFrame env).blockIdx = f.core.block
                                from rfl,
                              ← compGetElem?_eq, hBb]
                          dsimp only
                          rw [show (f.toFrame env).stmtIdx = f.core.stmt
                                from rfl,
                              ← compGetElem?_eq, hStmt]
                          dsimp only
                          rw [hLen, if_true_eq, hTerm]
                          dsimp only
                          rw [← compGetElem?_eq, hCb]
                          exact (symCall_step hSymCall env).1
                        -- 2. Unpack `hBeh` into `initState` and `Reaches`.
                        unfold Trusted.MirSemantics.Behavior
                          ReachesResult at hBeh
                        cases hInit : initState (entryProgForBody p callee)
                            { args := argVals.map (SymVal.eval env) } with
                        | error k => rw [hInit] at hBeh; cases hBeh
                        | ok s₀ =>
                          rw [hInit] at hBeh; dsimp only at hBeh
                          let ⟨sEnd, hReach, cEnd, _, hEndStep⟩ := hBeh
                          have hCbG : Trusted.MirSemantics.getElem? p.bodies
                              callee = some cb := by
                            rw [← compGetElem?_eq]; exact hCb
                          let ⟨hs₀, hInv0⟩ :=
                            initState_entryProg_callee_shape hCbG hInit
                          let callerFrame' : FrameState :=
                            ({ f with core :=
                                 { f.core with slots := lsAfterArgs } }).toFrame
                              env
                          let restFrames : List FrameState :=
                            callers.map (SymFrame.toFrame env)
                          have hPushedEq :
                              SymProg.toState env {
                                frames :=
                                  { core := symEntry cb argVals,
                                    hdr := ⟨callee, none, some dst,
                                            some tgt⟩ } ::
                                  { f with core :=
                                      { f.core with slots := lsAfterArgs } } ::
                                  callers,
                                conds := conds } =
                              stackOnto dst tgt (callerFrame' :: restFrames)
                                s₀ := by
                            subst hs₀
                            unfold SymProg.toState stackOnto retagBottom
                              List.foldr
                            dsimp only [List.map, SymFrame.toFrame,
                              FrameMeta.apply, SymState.toFrame,
                              List.cons_append, List.nil_append]
                            rw [symEntry_locals cb argVals env]
                            rfl
                          -- 3. Non-root return step from `sEnd`.
                          let ⟨hInvEnd, hLiftReach⟩ := reaches_stackOnto dst tgt
                            callerFrame' restFrames
                            (onDone := onDone) (onFault := onFault) hInv0 hReach
                          have hCallerAct : activeFrameBody p callerFrame' =
                              some callerBody := by
                            rw [activeFrameBody_sym]; exact hAct
                          have hDstTyG : Trusted.MirSemantics.getElem?
                              callerBody.locals dst.localId = some dstTy := by
                            rw [← compGetElem?_eq]; exact hDstTy
                          have hWr : writePlace callerFrame'.locals entryMemory
                              dst.localId dstTy (retVal.eval env) =
                              .ok (lsAfterRet.map (SymSlot.eval env),
                                   entryMemory) := by
                            rw [SymFrame.toFrame_locals]
                            exact writePlace_sym env hChk hSlot hSet
                          have hPopStep := evalStep_stackOnto_returned
                            (tgt := tgt) (restCallers := restFrames) hInvEnd
                            hEndStep hProj hCallerAct hDstTyG hWr
                          let callerFrameAfter : FrameState :=
                            { callerFrame' with
                              blockIdx := tgt
                              stmtIdx := 0
                              locals := lsAfterRet.map (SymSlot.eval env) }
                          have hAfterEq :
                              ({ frames := callerFrameAfter :: restFrames,
                                 callerMem := ⟨[]⟩,
                                 mem := entryMemory } : State) =
                              SymProg.toState env
                                { frames :=
                                    ({ f with core :=
                                        { block := tgt, stmt := 0,
                                          slots := lsAfterRet } }) :: callers,
                                  conds := cutConds ++ conds } := rfl
                          rw [hAfterEq] at hPopStep
                          have hAtEnd : execOutcomeState p onDone onFault
                              (kRem + 1)
                              (stackOnto dst tgt (callerFrame' :: restFrames)
                                sEnd) := by
                            dsimp only [execOutcomeState, execStepOutcome]
                            rw [execStepPred_succ_iff, hPopStep]
                            exact hCont
                          let ⟨kCallee, hAtStart⟩ := hLiftReach hAtEnd
                          rw [← hPushedEq] at hAtStart
                          refine ⟨kCallee + 1, ?_⟩
                          dsimp only [execOutcomeState, execStepOutcome]
                          rw [execStepPred_succ_iff, hPushStep]
                          exact hAtStart

private theorem symCallCutStep_conds {p : Program} {callerBody : Body}
    {bb : BasicBlock} {f : SymFrame} {callers : List SymFrame}
    {conds : List SymCond} {callee : DefId} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {unwind : UnwindAction}
    {retVal : SymVal} {cutConds : List SymCond} {avs : List SymVal}
    {s' : SymProg} :
    symCallCutStep p callerBody bb f callers conds callee args dst target
      unwind retVal cutConds = some (avs, s') →
    s'.conds = cutConds ++ conds := by
  unfold symCallCutStep
  cases compGetElem? p.bodies callee with
  | none => intro hCut; cases hCut
  | some cb =>
    cases target with
    | none => intro hCut; cases hCut
    | some tgt =>
      dsimp only
      cases callGuard callerBody bb cb args dst (some tgt) unwind with
      | true => intro hCut; cases hCut
      | false =>
        rw [if_false_eq]
        cases dst.projection.isEmpty with
        | false => intro hCut; cases hCut
        | true =>
          rw [Bool.not_true, if_false_eq]
          cases symCallArgs callerBody.locals args
              ((cb.locals.drop 1).take cb.argumentCount) f.core.slots with
          | none => intro hCut; cases hCut
          | some rA =>
            cases rA with
            | mk _ lA =>
              dsimp only
              cases compGetElem? callerBody.locals dst.localId with
              | none => intro hCut; cases hCut
              | some dTy =>
                dsimp only
                cases symValCheckTy retVal dTy with
                | false => intro hCut; cases hCut
                | true =>
                  rw [if_true_eq]
                  cases compGetElem? lA dst.localId with
                  | none => intro hCut; cases hCut
                  | some sl =>
                    cases sl with
                    | dead => intro hCut; cases hCut
                    | immediate _ =>
                      dsimp only
                      cases compSetElem? lA dst.localId
                          (.immediate (some retVal)) with
                      | none => intro hCut; cases hCut
                      | some _ => intro hCut; cases hCut; rfl

/-- Soundness of standalone `symProgStepSummary` for checkpointed
`symProgRunSteps` proofs. -/
theorem symProgStepSummary_exec {p : Program} {retVal : SymVal}
    {cutConds : List SymCond} {s s' : SymProg} {callee : DefId}
    {argVals : List SymVal} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (hSum : symProgStepSummary p retVal cutConds s = some (callee, argVals, s'))
    (env : SymEnv)
    (hBeh : Trusted.MirSemantics.Behavior (entryProgForBody p callee)
      { args := argVals.map (SymVal.eval env) }
      (.returned ⟨retVal.eval env, ⟨[]⟩⟩))
    {kRem : Nat}
    (hCont : execOutcomeState p onDone onFault kRem (s'.toState env)) :
    (s'.conds = cutConds ++ s.conds) ∧
      ∃ kTot : Nat, execOutcomeState p onDone onFault kTot (s.toState env) := by
  unfold symProgStepSummary at hSum
  cases hFs : s.frames with
  | nil => rw [hFs] at hSum; cases hSum
  | cons f callers =>
    rw [hFs] at hSum; dsimp only at hSum
    cases hAct : symActiveBody p f.hdr with
    | none => rw [hAct] at hSum; cases hSum
    | some body =>
      rw [hAct] at hSum; dsimp only at hSum
      cases hBb : compGetElem? body.basicBlocks f.core.block with
      | none => rw [hBb] at hSum; cases hSum
      | some bb =>
        rw [hBb] at hSum; dsimp only at hSum
        cases hSt : compGetElem? bb.statements f.core.stmt with
        | some _ => rw [hSt] at hSum; cases hSum
        | none =>
          rw [hSt] at hSum; dsimp only at hSum
          cases hLen : Nat.beq f.core.stmt bb.statements.length with
          | false => rw [hLen, if_false_eq] at hSum; cases hSum
          | true =>
            rw [hLen, if_true_eq] at hSum
            cases hT : bb.terminator with
            | goto _ | return_ | switchInt _ _ | unreachable | unwindResume
            | assert _ _ _ _ _ | coreCall _ _ _ _ _ | sysrootCall _ _ _ _ _
            | callNe _ _ _ _ _ | drop _ _ _ | unsupported =>
              rw [hT] at hSum; cases hSum
            | call cId args dst target unwind =>
              rw [hT] at hSum; dsimp only at hSum
              cases hCut : symCallCutStep p body bb f callers s.conds cId args
                  dst target unwind retVal cutConds with
              | none => rw [hCut] at hSum; cases hSum
              | some r =>
                cases r with
                | mk avs sMid =>
                  rw [hCut] at hSum; dsimp only at hSum
                  rw [forceSymProg_eq] at hSum
                  cases hSum
                  have hCondsEq := symCallCutStep_conds hCut
                  have hStateEq : s.toState env =
                      SymProg.toState env
                        { frames := f :: callers, conds := s.conds } := by
                    cases s; dsimp only at hFs; subst hFs; rfl
                  rw [hStateEq]
                  exact ⟨hCondsEq, symCallCutStep_exec hAct hBb hSt hLen hT
                    hCut env hBeh hCont⟩

/-! ## 3. Stage A: Syntax-Directed `symProgExecTree` (`0` Intermediate `BvLin`)
-/

@[expose] noncomputable def symBoolLit? : SymBool → Option Bool
  | .lit b => some b
  | .var _ => none
  | .not _ => none
  | .bin _ _ _ => none
  | .cmp _ _ _ => none

@[expose] noncomputable def symScalarLit? : SymScalar → Option ScalarVal
  | .lit sv => some sv
  | .var _ _ _ => none
  | .unOp _ _ => none
  | .binOp _ _ _ => none
  | .shift _ _ _ => none
  | .cast _ _ _ => none

/-- Step into a forced successor `SymProg` and continue tree construction. -/
@[expose] noncomputable def forceAndContinue
    (ih : SymProg → Option SymPathTree) (next : SymProg) :
    Option SymPathTree :=
  match forceSymProg next some with
  | some forced => ih forced
  | none => none

/-- Fold scalar `switchInt` arms right-to-left into `splitScalar` nodes
(`0` `._unsafe_rec`, `0` `BvLin`). -/
@[expose] noncomputable def buildScalarSwitchTree
    (ih : SymProg → Option SymPathTree) (sc : SymScalar)
    (f : SymFrame) (callers : List SymFrame) (conds : List SymCond)
    (ls : List SymSlot) (otherwise : BasicBlockId)
    (branches : List (BitVec 128 × BasicBlockId)) : Option SymPathTree :=
  match forceAndContinue ih
      { frames := { f with core := { block := otherwise, stmt := 0,
                                     slots := ls } } :: callers,
        conds := conds } with
  | none => none
  | some othTree =>
    branches.foldr
      (fun arm acc? =>
        match acc? with
        | none => none
        | some restTree =>
          if !bv128BeqComp (truncateBitsComp sc.width arm.1) arm.1 then none
          else
            match forceAndContinue ih
                { frames := { f with core := { block := arm.2, stmt := 0,
                                               slots := ls } } :: callers,
                  conds := conds } with
            | some armTree => some (.splitScalar sc arm.1 armTree restTree)
            | none => none)
      (some othTree)

/-- One syntax-directed tree construction step given recursive continuation
`ih`. -/
@[expose] noncomputable def symProgExecTreeStep (p : Program)
    (cuts : List SymCallCut) (ih : SymProg → Option SymPathTree)
    (st : SymProg) : Option SymPathTree :=
  match st.frames with
  | [] => none
  | f :: callers =>
    match symActiveBody p f.hdr with
    | none => none
    | some body =>
      match compGetElem? body.basicBlocks f.core.block with
      | none => none
      | some bb =>
        match compGetElem? bb.statements f.core.stmt with
        | some stmt =>
          match symFrameStmt body f.hdr.sysrootOp? f.core stmt with
          | some (c', cs) =>
            forceAndContinue ih
              { frames := { f with core := c' } :: callers,
                conds := cs ++ st.conds }
          | none => none
        | none =>
          if Nat.beq f.core.stmt bb.statements.length then
            match bb.terminator with
            | .call callee args dst target unwind =>
              match findCallCut? cuts callee with
              | some summaryFn =>
                match compGetElem? p.bodies callee with
                | none => none
                | some cb =>
                  match symCallArgs body.locals args
                      ((cb.locals.drop 1).take cb.argumentCount)
                      f.core.slots with
                  | none => none
                  | some (argVals, _) =>
                    match summaryFn argVals with
                    | none => none
                    | some (retVal, cutConds) =>
                      match symCallCutStep p body bb f callers st.conds
                          callee args dst target unwind retVal cutConds with
                      | some (avs, sAfter) =>
                        match forceAndContinue ih sAfter with
                        | some nextTree =>
                          some (.callCut callee avs retVal nextTree)
                        | none => none
                      | none => none
              | none =>
                match compGetElem? p.bodies callee with
                | none => none
                | some cb =>
                  match symCall body bb f callers st.conds callee none cb
                      args dst target unwind with
                  | .step s' => forceAndContinue ih s'
                  | .ret _ _ => none
                  | .stuck => none
            | .sysrootCall op args dst target unwind =>
              match symCall body bb f callers st.conds 0 (some op)
                  (sysrootNumBody op) args dst target unwind with
              | .step s' => forceAndContinue ih s'
              | .ret _ _ => none
              | .stuck => none
            | .return_ =>
              match callers with
              | [] =>
                match symTerminator body bb f.core with
                | .ret v => some (.ret v st.conds)
                | .step _ => none
                | .stuck => none
              | caller :: rest =>
                match symReturn p bb f caller rest st.conds with
                | .step s' => forceAndContinue ih s'
                | .ret _ _ => none
                | .stuck => none
            | .goto t =>
              forceAndContinue ih
                { frames := { f with core :=
                    { f.core with block := t, stmt := 0 } } :: callers,
                  conds := st.conds }
            | .switchInt discr targets =>
              match symTerminator body bb f.core with
              | .step c' =>
                forceAndContinue ih
                  { frames := { f with core := c' } :: callers,
                    conds := st.conds }
              | .ret _ => none
              | .stuck =>
                match symPrim body.locals f.core.slots discr with
                | none => none
                | some (dv, ls) =>
                  match dv with
                  | .conc _ => none
                  | .pair _ _ => none
                  | .bool b =>
                    if b.wf then
                      match symBoolLit? b with
                      | some cb =>
                        match evalBoolSwitchBranchesComp cb
                            targets.otherwise targets.branches with
                        | .ok tgt =>
                          forceAndContinue ih
                            { frames := { f with core :=
                                { block := tgt, stmt := 0,
                                  slots := ls } } :: callers,
                              conds := st.conds }
                        | .error _ => none
                      | none =>
                        match evalBoolSwitchBranchesComp false
                            targets.otherwise targets.branches,
                            evalBoolSwitchBranchesComp true
                              targets.otherwise targets.branches with
                        | .ok fTgt, .ok tTgt =>
                          if Nat.beq fTgt tTgt then
                            forceAndContinue ih
                              { frames := { f with core :=
                                  { block := fTgt, stmt := 0,
                                    slots := ls } } :: callers,
                                conds := st.conds }
                          else
                            match forceAndContinue ih
                                { frames := { f with core :=
                                    { block := fTgt, stmt := 0,
                                      slots := ls } } :: callers,
                                  conds := st.conds },
                                forceAndContinue ih
                                  { frames := { f with core :=
                                      { block := tTgt, stmt := 0,
                                        slots := ls } } :: callers,
                                    conds := st.conds } with
                            | some onF, some onT =>
                              some (.splitBool b onF onT)
                            | some _, none => none
                            | none, _ => none
                        | .ok _, .error _ => none
                        | .error _, _ => none
                    else none
                  | .scalar sc =>
                    if sc.wf then
                      match symScalarLit? sc with
                      | some sv =>
                        match evalSwitchBranchesComp sv.width sv.bits
                            targets.otherwise targets.branches with
                        | .ok tgt =>
                          forceAndContinue ih
                            { frames := { f with core :=
                                { block := tgt, stmt := 0,
                                  slots := ls } } :: callers,
                              conds := st.conds }
                        | .error _ => none
                      | none =>
                        buildScalarSwitchTree ih sc f callers st.conds ls
                          targets.otherwise targets.branches
                    else none
            | .assert cond expected _ target _ =>
              match symPrim body.locals f.core.slots cond with
              | none => none
              | some (dv, ls) =>
                match dv.asBool? with
                | none => none
                | some b =>
                  match symBoolLit? b with
                  | some cb =>
                    if cb == expected then
                      forceAndContinue ih
                        { frames := { f with core :=
                            { block := target, stmt := 0,
                              slots := ls } } :: callers,
                          conds := st.conds }
                    else none
                  | none =>
                    match forceAndContinue ih
                        { frames := { f with core :=
                            { block := target, stmt := 0,
                              slots := ls } } :: callers,
                          conds := st.conds } with
                    | some nextTree =>
                      some (.assertGuard b expected nextTree)
                    | none => none
            | .unreachable | .unwindResume | .coreCall _ _ _ _ _
            | .callNe _ _ _ _ _ | .drop _ _ _ | .unsupported => none
          else none

/-- Fuel-bounded multi-frame symbolic path-tree constructor (`@Nat.rec`, `0`
`._unsafe_rec`, `0` intermediate `BvLin`). -/
@[expose] noncomputable def symProgExecTree (p : Program)
    (cuts : List SymCallCut) (fuel : Nat) (s : SymProg) :
    Option SymPathTree :=
  @Nat.rec (fun _ => SymProg → Option SymPathTree)
    (fun _ => none)
    (fun _ ih => symProgExecTreeStep p cuts ih)
    fuel s

private theorem symProgExecTree_succ (p : Program) (cuts : List SymCallCut)
    (fuel : Nat) (s : SymProg) :
    symProgExecTree p cuts (fuel + 1) s =
      symProgExecTreeStep p cuts (symProgExecTree p cuts fuel) s := rfl

/-- Single-frame wrapper around `symProgExecTree` over `bodyProg body`. -/
@[expose] noncomputable def symExecTree (body : Body) (fuel : Nat)
    (st : SymState) : Option SymPathTree :=
  symProgExecTree (bodyProg body) [] fuel
    { frames := [{ core := st, hdr := ⟨0, none, none, none⟩ }], conds := [] }

/-! ## 4. Stage B: Obligation Discharge, `BoolCertCut` Pruning, & Adequacy -/

/-- Leaf-and-cut verification obligation induced by `SymPathTree` under `env`.
Defined via `@SymPathTree.rec` (`0` `._unsafe_rec`). -/
@[expose] noncomputable def SymTreeHolds (p : Program) (env : SymEnv)
    (post : Val → Prop) (t : SymPathTree) : Prop :=
  @SymPathTree.rec (fun _ => Prop)
    (fun val conds => condsHold env conds = true ∧ post (val.eval env))
    (fun cond _ _ ihF ihT =>
      (cond.eval env = false → ihF) ∧ (cond.eval env = true → ihT))
    (fun discr caseBits _ _ ihM ihMiss =>
      let hit :=
        (truncateBits (discr.eval env).width (discr.eval env).bits == caseBits)
      (hit = true → ihM) ∧ (hit = false → ihMiss))
    (fun cond expected _ ihNext =>
      (cond.eval env == expected) = true ∧ ihNext)
    (fun callee args retVal _ ihNext =>
      Trusted.MirSemantics.Behavior (entryProgForBody p callee)
        { args := args.map (SymVal.eval env) }
        (.returned ⟨retVal.eval env, ⟨[]⟩⟩) ∧ ihNext)
    t

/-- Prune any unreachable `SymPathTree` subtree from `False`. -/
theorem SymTreeHolds.of_false {p : Program} {env : SymEnv} {post : Val → Prop}
    {t : SymPathTree} (hFalse : False) : SymTreeHolds p env post t :=
  False.elim hFalse

/-- Prune an infeasible `SymPathTree` subtree in `O(1)` kernel steps from a
sealed `BoolCertCut` certificate and a caller-supplied refutation
`check cert = true → False` (for example,
`Anneal.LinearArith.checkNatCutGoal_sound` or `Anneal.BitTrieLrat`). -/
theorem SymTreeHolds.of_certCut {Code : Type} {check : Code → Bool}
    {cert : Code} {p : Program} {env : SymEnv} {post : Val → Prop}
    (t : SymPathTree) (hRefute : check cert = true → False)
    (hCut : BoolCertCut check cert) : SymTreeHolds p env post t :=
  False.elim (BoolCertCut.elim hRefute hCut)

/-- Prune an infeasible `SymPathTree` subtree via leaf-only `symPathUnsat`
(`BvLin` + `SymBool.simplify`). -/
theorem SymTreeHolds.of_unsat {pc : SymBool} {p : Program} {env : SymEnv}
    {post : Val → Prop} (t : SymPathTree) (hWf : pc.wf = true)
    (hEv : pc.eval env = true) (hUnsat : symPathUnsat pc = true) :
    SymTreeHolds p env post t := by
  have hF := symPathUnsat_sound hWf hUnsat env
  rw [hF] at hEv
  cases hEv

/-- Monotonicity of `SymTreeHolds` in `post`. -/
theorem SymTreeHolds.mono {p : Program} {env : SymEnv}
    {post₁ post₂ : Val → Prop} (hImp : ∀ v, post₁ v → post₂ v) :
    ∀ {t : SymPathTree},
      SymTreeHolds p env post₁ t → SymTreeHolds p env post₂ t
  | .ret _ _, ⟨hc, hp⟩ => ⟨hc, hImp _ hp⟩
  | .splitBool _ _ _, ⟨hF, hT⟩ =>
    ⟨fun hf => SymTreeHolds.mono hImp (hF hf),
     fun ht => SymTreeHolds.mono hImp (hT ht)⟩
  | .splitScalar _ _ _ _, ⟨hM, hMiss⟩ =>
    ⟨fun hm => SymTreeHolds.mono hImp (hM hm),
     fun hn => SymTreeHolds.mono hImp (hMiss hn)⟩
  | .assertGuard _ _ _, ⟨ha, hn⟩ => ⟨ha, SymTreeHolds.mono hImp hn⟩
  | .callCut _ _ _ _, ⟨hb, hn⟩ => ⟨hb, SymTreeHolds.mono hImp hn⟩

theorem SymTreeHolds.normLeaves_iff {p : Program} {env : SymEnv}
    {post : Val → Prop} :
    ∀ (t : SymPathTree),
      SymTreeHolds p env post t.normLeaves ↔ SymTreeHolds p env post t
  | .ret val conds => by
    change (condsHold env conds = true ∧ post ((SymVal.norm val).eval env)) ↔
      (condsHold env conds = true ∧ post (val.eval env))
    rw [symVal_norm_eval]
  | .splitBool cond onF onT => by
    change ((cond.eval env = false → SymTreeHolds p env post onF.normLeaves) ∧
        (cond.eval env = true → SymTreeHolds p env post onT.normLeaves)) ↔
      ((cond.eval env = false → SymTreeHolds p env post onF) ∧
        (cond.eval env = true → SymTreeHolds p env post onT))
    rw [SymTreeHolds.normLeaves_iff onF, SymTreeHolds.normLeaves_iff onT]
  | .splitScalar discr caseBits onM onMiss => by
    change (((truncateBits (discr.eval env).width (discr.eval env).bits ==
            caseBits) = true → SymTreeHolds p env post onM.normLeaves) ∧
        ((truncateBits (discr.eval env).width (discr.eval env).bits ==
            caseBits) = false → SymTreeHolds p env post onMiss.normLeaves)) ↔
      (((truncateBits (discr.eval env).width (discr.eval env).bits ==
            caseBits) = true → SymTreeHolds p env post onM) ∧
        ((truncateBits (discr.eval env).width (discr.eval env).bits ==
            caseBits) = false → SymTreeHolds p env post onMiss))
    rw [SymTreeHolds.normLeaves_iff onM, SymTreeHolds.normLeaves_iff onMiss]
  | .assertGuard cond expected next => by
    change ((cond.eval env == expected) = true ∧
        SymTreeHolds p env post next.normLeaves) ↔
      ((cond.eval env == expected) = true ∧ SymTreeHolds p env post next)
    rw [SymTreeHolds.normLeaves_iff next]
  | .callCut callee args retVal next => by
    change (Trusted.MirSemantics.Behavior (entryProgForBody p callee)
          { args := args.map (SymVal.eval env) }
          (.returned ⟨retVal.eval env, ⟨[]⟩⟩) ∧
        SymTreeHolds p env post next.normLeaves) ↔
      (Trusted.MirSemantics.Behavior (entryProgForBody p callee)
          { args := args.map (SymVal.eval env) }
          (.returned ⟨retVal.eval env, ⟨[]⟩⟩) ∧
        SymTreeHolds p env post next)
    rw [SymTreeHolds.normLeaves_iff next]

private theorem forceAndContinue_eq (ih : SymProg → Option SymPathTree)
    (next : SymProg) :
    forceAndContinue ih next = ih next := by
  unfold forceAndContinue
  rw [forceSymProg_eq]

private theorem evalSwitchBranches_cons_of_trunc (w : IntWidth)
    (discrBits caseBits : BitVec 128) (target otherwise : BasicBlockId)
    (rest : List (BitVec 128 × BasicBlockId))
    (hCase : truncateBits w caseBits = caseBits) :
    evalSwitchBranches w discrBits otherwise ((caseBits, target) :: rest) =
      if truncateBits w discrBits == caseBits then .ok target
      else evalSwitchBranches w discrBits otherwise rest := by
  change (if truncateBits w caseBits != caseBits then
            Except.error FaultKind.unsupported
          else if truncateBits w discrBits == truncateBits w caseBits then
            Except.ok target
          else evalSwitchBranches w discrBits otherwise rest) = _
  rw [hCase]
  have hBne : (caseBits != caseBits) = false := bne_self_eq_false caseBits
  rw [hBne, if_false_eq]

private theorem buildScalarSwitchTree_sound {p : Program}
    {ih : SymProg → Option SymPathTree} {sc : SymScalar}
    {f : SymFrame} {callers : List SymFrame} {conds : List SymCond}
    {ls : List SymSlot} {otherwise : BasicBlockId} {post : Val → Prop}
    {env : SymEnv}
    (hsc : sc.wf = true)
    (hIh : ∀ (st' : SymProg) (t' : SymPathTree),
      ih st' = some t' → SymTreeHolds p env post t' →
      condsHold env st'.conds = true ∧
        ∃ k, execOutcomeState p
          (fun o => ∃ v, o = .returned ⟨v, ⟨[]⟩⟩ ∧ post v)
          (fun _ => False) k (st'.toState env)) :
    ∀ (branches : List (BitVec 128 × BasicBlockId)) (t : SymPathTree),
      buildScalarSwitchTree ih sc f callers conds ls otherwise branches =
        some t →
      SymTreeHolds p env post t →
      ∃ tgt : BasicBlockId,
        evalSwitchBranches (sc.eval env).width (sc.eval env).bits otherwise
          branches = .ok tgt ∧
        condsHold env conds = true ∧
        ∃ k, execOutcomeState p
          (fun o => ∃ v, o = .returned ⟨v, ⟨[]⟩⟩ ∧ post v)
          (fun _ => False) k
          (SymProg.toState env
            { frames := { f with core := { block := tgt, stmt := 0,
                                           slots := ls } } :: callers,
              conds := conds })
  | [], t, hBuild, hHolds => by
    unfold buildScalarSwitchTree at hBuild
    rw [forceAndContinue_eq] at hBuild
    cases hOth : ih { frames := { f with core := { block := otherwise,
                                                   stmt := 0,
                                                   slots := ls } } :: callers,
                      conds := conds } with
    | none => rw [hOth] at hBuild; cases hBuild
    | some othTree =>
      rw [hOth] at hBuild; cases hBuild
      have ⟨hc, hEx⟩ := hIh _ t hOth hHolds
      exact ⟨otherwise, rfl, hc, hEx⟩
  | (caseBits, target) :: rest, t, hBuild, hHolds => by
    unfold buildScalarSwitchTree at hBuild
    rw [forceAndContinue_eq] at hBuild
    cases hOth : ih { frames := { f with core := { block := otherwise,
                                                   stmt := 0,
                                                   slots := ls } } :: callers,
                      conds := conds } with
    | none => rw [hOth] at hBuild; cases hBuild
    | some othTree =>
      rw [hOth] at hBuild
      dsimp only [List.foldr] at hBuild
      have hSubEq :
          buildScalarSwitchTree ih sc f callers conds ls otherwise rest =
          List.foldr
            (fun arm acc? =>
              match acc? with
              | none => none
              | some restTree =>
                if !bv128BeqComp (truncateBitsComp sc.width arm.1) arm.1 then
                  none
                else
                  match forceAndContinue ih
                      { frames := { f with core := { block := arm.2, stmt := 0,
                                                     slots := ls } } :: callers,
                        conds := conds } with
                  | some armTree =>
                    some (.splitScalar sc arm.1 armTree restTree)
                  | none => none)
            (some othTree) rest := by
        unfold buildScalarSwitchTree
        rw [forceAndContinue_eq, hOth]
      rw [← hSubEq] at hBuild
      cases hRest : buildScalarSwitchTree ih sc f callers conds ls otherwise
          rest with
      | none => rw [hRest] at hBuild; cases hBuild
      | some restTree =>
        rw [hRest] at hBuild; dsimp only at hBuild
        cases hCb : bv128BeqComp (truncateBitsComp sc.width caseBits)
            caseBits with
        | false => rw [hCb, Bool.not_false, if_true_eq] at hBuild; cases hBuild
        | true =>
          rw [hCb, Bool.not_true, if_false_eq, forceAndContinue_eq] at hBuild
          cases hArm : ih { frames := { f with core := { block := target,
                                                         stmt := 0,
                                                         slots := ls } } ::
                                      callers,
                            conds := conds } with
          | none => rw [hArm] at hBuild; cases hBuild
          | some armTree =>
            rw [hArm] at hBuild; cases hBuild
            have hM := symScalar_eval_meta env sc hsc
            have hTrCase : truncateBits (sc.eval env).width caseBits =
                caseBits := by
              rw [hM.1]
              rw [bv128BeqComp_eq_beq, truncateBitsComp_eq] at hCb
              exact beq_iff_eq.mp hCb
            dsimp only [SymTreeHolds] at hHolds
            cases hHit : (truncateBits (sc.eval env).width (sc.eval env).bits ==
                caseBits) with
            | true =>
              have ⟨hc, hEx⟩ := hIh _ armTree hArm (hHolds.1 hHit)
              refine ⟨target, ?_, hc, hEx⟩
              rw [evalSwitchBranches_cons_of_trunc _ _ _ _ _ _ hTrCase, hHit,
                if_true_eq]
            | false =>
              let ⟨tgtR, hSwR, hc, hEx⟩ :=
                buildScalarSwitchTree_sound hsc hIh rest restTree hRest
                  (hHolds.2 hHit)
              refine ⟨tgtR, ?_, hc, hEx⟩
              rw [evalSwitchBranches_cons_of_trunc _ _ _ _ _ _ hTrCase, hHit,
                if_false_eq]
              exact hSwR

private theorem symProgExecTree_sound_aux {p : Program}
    {cuts : List SymCallCut} {post : Val → Prop} (env : SymEnv) :
    ∀ {fuel : Nat} {s : SymProg} {t : SymPathTree},
      symProgExecTree p cuts fuel s = some t →
      SymTreeHolds p env post t →
      condsHold env s.conds = true ∧
        ∃ k : Nat,
          execOutcomeState p
            (fun o => ∃ v : Val, o = .returned ⟨v, ⟨[]⟩⟩ ∧ post v)
            (fun _ => False) k (s.toState env)
  | 0, _, _, h, _ => by cases h
  | fuel + 1, s, t, h, hHolds => by
    rw [symProgExecTree_succ] at h
    unfold symProgExecTreeStep at h
    cases hFs : s.frames with
    | nil => rw [hFs] at h; cases h
    | cons f callers =>
      rw [hFs] at h; dsimp only at h
      have hStEq : s.toState env =
          SymProg.toState env { frames := f :: callers, conds := s.conds } := by
        cases s; dsimp only at hFs; subst hFs; rfl
      cases hAct : symActiveBody p f.hdr with
      | none => rw [hAct] at h; cases h
      | some body =>
        rw [hAct] at h; dsimp only at h
        cases hBb : compGetElem? body.basicBlocks f.core.block with
        | none => rw [hBb] at h; cases h
        | some bb =>
          rw [hBb] at h; dsimp only at h
          cases hStmt : compGetElem? bb.statements f.core.stmt with
          | some stmt =>
            rw [hStmt] at h; dsimp only at h
            cases hSim : symFrameStmt body f.hdr.sysrootOp? f.core stmt with
            | none => rw [hSim] at h; cases h
            | some r =>
              cases r with
              | mk c' cs =>
                rw [hSim] at h; dsimp only at h
                rw [forceAndContinue_eq] at h
                let ⟨hcNext, kSub, hExecSub⟩ :=
                  symProgExecTree_sound_aux env h hHolds
                have ⟨hcs, hCondsS⟩ := condsHold_of_append hcNext
                have hStepSym : symProgStep p
                    { frames := f :: callers, conds := s.conds } =
                    .step { frames := { f with core := c' } :: callers,
                            conds := cs ++ s.conds } := by
                  unfold symProgStep
                  dsimp only
                  rw [hAct]; dsimp only
                  rw [hBb]; dsimp only
                  rw [hStmt]; dsimp only
                  rw [hSim]
                have hEv := (symProgStep_sound hStepSym env).2 hcNext
                refine ⟨hCondsS, kSub + 1, ?_⟩
                rw [hStEq]
                dsimp only [execOutcomeState, execStepOutcome]
                rw [execStepPred_succ_iff, hEv]
                exact hExecSub
          | none =>
            rw [hStmt] at h; dsimp only at h
            cases hLen : Nat.beq f.core.stmt bb.statements.length with
            | false => rw [hLen, if_false_eq] at h; cases h
            | true =>
              rw [hLen, if_true_eq] at h
              cases hT : bb.terminator with
              | call callee args dst target unwind =>
                rw [hT] at h; dsimp only at h
                cases hFind : findCallCut? cuts callee with
                | some summaryFn =>
                  rw [hFind] at h; dsimp only at h
                  cases hCb : compGetElem? p.bodies callee with
                  | none => rw [hCb] at h; cases h
                  | some cb =>
                    rw [hCb] at h; dsimp only at h
                    cases hCA : symCallArgs body.locals args
                        ((cb.locals.drop 1).take cb.argumentCount)
                        f.core.slots with
                    | none => rw [hCA] at h; cases h
                    | some rA =>
                      cases rA with
                      | mk argVals0 _ =>
                        rw [hCA] at h; dsimp only at h
                        cases hSumFn : summaryFn argVals0 with
                        | none => rw [hSumFn] at h; cases h
                        | some rSum =>
                          cases rSum with
                          | mk retVal cutConds =>
                            rw [hSumFn] at h; dsimp only at h
                            cases hCut : symCallCutStep p body bb f callers
                                s.conds callee args dst target unwind retVal
                                cutConds with
                            | none => rw [hCut] at h; cases h
                            | some rCut =>
                              cases rCut with
                              | mk avs sAfter =>
                                rw [hCut] at h; dsimp only at h
                                rw [forceAndContinue_eq] at h
                                cases hNext : symProgExecTree p cuts fuel
                                    sAfter with
                                | none => rw [hNext] at h; cases h
                                | some nextTree =>
                                  rw [hNext] at h; cases h
                                  dsimp only [SymTreeHolds] at hHolds
                                  let ⟨hBeh, hHoldsNext⟩ := hHolds
                                  let ⟨hcAfter, kRem, hExecRem⟩ :=
                                    symProgExecTree_sound_aux env hNext
                                      hHoldsNext
                                  rw [symCallCutStep_conds hCut] at hcAfter
                                  have hcS := (condsHold_of_append hcAfter).2
                                  rw [hStEq]
                                  exact ⟨hcS, symCallCutStep_exec hAct hBb
                                    hStmt hLen hT hCut env hBeh hExecRem⟩
                | none =>
                  rw [hFind] at h; dsimp only at h
                  cases hCb : compGetElem? p.bodies callee with
                  | none => rw [hCb] at h; cases h
                  | some cb =>
                    rw [hCb] at h; dsimp only at h
                    cases hCall : symCall body bb f callers s.conds callee none
                        cb args dst target unwind with
                    | ret _ _ | stuck => rw [hCall] at h; cases h
                    | step s' =>
                      rw [hCall] at h; dsimp only at h
                      rw [forceAndContinue_eq] at h
                      let ⟨hc', kSub, hExecSub⟩ :=
                        symProgExecTree_sound_aux env h hHolds
                      have ⟨hEvCall, hCondEq⟩ := symCall_step hCall env
                      rw [hCondEq] at hc'
                      refine ⟨hc', kSub + 1, ?_⟩
                      rw [hStEq]
                      dsimp only [execOutcomeState, execStepOutcome]
                      rw [execStepPred_succ_iff]
                      dsimp only [SymProg.toState, evalStep, List.map]
                      rw [activeFrameBody_sym, hAct]; dsimp only
                      rw [show (f.toFrame env).blockIdx = f.core.block from rfl,
                          ← compGetElem?_eq, hBb]; dsimp only
                      rw [show (f.toFrame env).stmtIdx = f.core.stmt from rfl,
                          ← compGetElem?_eq, hStmt]; dsimp only
                      rw [symTree_ite_true hLen, hT]; dsimp only
                      rw [← compGetElem?_eq, hCb]; dsimp only
                      rw [hEvCall]
                      exact hExecSub
              | sysrootCall op args dst target unwind =>
                rw [hT] at h; dsimp only at h
                cases hCall : symCall body bb f callers s.conds 0 (some op)
                    (sysrootNumBody op) args dst target unwind with
                | ret _ _ | stuck => rw [hCall] at h; cases h
                | step s' =>
                  rw [hCall] at h; dsimp only at h
                  rw [forceAndContinue_eq] at h
                  let ⟨hc', kSub, hExecSub⟩ :=
                    symProgExecTree_sound_aux env h hHolds
                  have ⟨hEvCall, hCondEq⟩ := symCall_step hCall env
                  rw [hCondEq] at hc'
                  refine ⟨hc', kSub + 1, ?_⟩
                  rw [hStEq]
                  dsimp only [execOutcomeState, execStepOutcome]
                  rw [execStepPred_succ_iff]
                  dsimp only [SymProg.toState, evalStep, List.map]
                  rw [activeFrameBody_sym, hAct]; dsimp only
                  rw [show (f.toFrame env).blockIdx = f.core.block from rfl,
                      ← compGetElem?_eq, hBb]; dsimp only
                  rw [show (f.toFrame env).stmtIdx = f.core.stmt from rfl,
                      ← compGetElem?_eq, hStmt]; dsimp only
                  rw [symTree_ite_true hLen, hT]; dsimp only
                  rw [hEvCall]
                  exact hExecSub
              | return_ =>
                rw [hT] at h; dsimp only at h
                cases callers with
                | nil =>
                  dsimp only at h
                  cases hR : symTerminator body bb f.core with
                  | step _ | stuck => rw [hR] at h; cases h
                  | ret v =>
                    rw [hR] at h; cases h
                    dsimp only [SymTreeHolds] at hHolds
                    have hStepRet : symProgStep p
                        { frames := [f], conds := s.conds } =
                        .ret v s.conds := by
                      unfold symProgStep; dsimp only
                      rw [hAct]; dsimp only
                      rw [hBb]; dsimp only
                      rw [hStmt]; dsimp only
                      rw [hLen, if_true_eq, hT]; dsimp only
                      rw [hR]
                    have hEv := (symProgStep_ret hStepRet env).2
                    refine ⟨hHolds.1, 1, ?_⟩
                    rw [hStEq]
                    dsimp only [execOutcomeState, execStepOutcome]
                    rw [execStepPred_succ_iff, hEv]
                    exact ⟨v.eval env, rfl, hHolds.2⟩
                | cons caller rest =>
                  dsimp only at h
                  cases hR : symReturn p bb f caller rest s.conds with
                  | ret _ _ | stuck => rw [hR] at h; cases h
                  | step s' =>
                    rw [hR] at h; dsimp only at h
                    rw [forceAndContinue_eq] at h
                    let ⟨hc', kSub, hExecSub⟩ :=
                      symProgExecTree_sound_aux env h hHolds
                    have ⟨hEvRet, hCondEq⟩ := symReturn_step hR body env
                    rw [hCondEq] at hc'
                    refine ⟨hc', kSub + 1, ?_⟩
                    rw [hStEq]
                    dsimp only [execOutcomeState, execStepOutcome]
                    rw [execStepPred_succ_iff]
                    dsimp only [SymProg.toState, evalStep, List.map]
                    rw [activeFrameBody_sym, hAct]; dsimp only
                    rw [show (f.toFrame env).blockIdx = f.core.block from rfl,
                        ← compGetElem?_eq, hBb]; dsimp only
                    rw [show (f.toFrame env).stmtIdx = f.core.stmt from rfl,
                        ← compGetElem?_eq, hStmt]; dsimp only
                    rw [symTree_ite_true hLen, hT]; dsimp only
                    rw [hEvRet]
                    exact hExecSub
              | goto tgt =>
                rw [hT] at h; dsimp only at h
                rw [forceAndContinue_eq] at h
                let ⟨hc', kSub, hExecSub⟩ :=
                  symProgExecTree_sound_aux env h hHolds
                refine ⟨hc', kSub + 1, ?_⟩
                rw [hStEq]
                dsimp only [execOutcomeState, execStepOutcome]
                rw [execStepPred_succ_iff]
                dsimp only [SymProg.toState, evalStep, List.map]
                rw [activeFrameBody_sym, hAct]; dsimp only
                rw [show (f.toFrame env).blockIdx = f.core.block from rfl,
                    ← compGetElem?_eq, hBb]; dsimp only
                rw [show (f.toFrame env).stmtIdx = f.core.stmt from rfl,
                    ← compGetElem?_eq, hStmt]; dsimp only
                rw [symTree_ite_true hLen, hT]; dsimp only
                rw [SymFrame.toFrame_eq,
                    evalTerminator_meta f.hdr body bb (f.core.toFrame env)
                      entryMemory ⟨[]⟩ _ _ .unwind true
                      (fun c e msg t u hA => by rw [hT] at hA; cases hA)
                      (fun hA => by rw [hT] at hA; cases hA)]
                dsimp only [evalTerminator]
                rw [hT]
                dsimp only [jumpToBlock, FrameMeta.applyRes, List.map]
                rw [attachCallers_single]
                exact hExecSub
              | switchInt discr targets =>
                rw [hT] at h; dsimp only at h
                have hEvalSw : ∀ (ls : List SymSlot) (tgt : BasicBlockId),
                    evalTerminator body bb (f.core.toFrame env) entryMemory ⟨[]⟩
                      .unwind true =
                      .step (SymState.toState env
                        { block := tgt, stmt := 0, slots := ls }) →
                    evalStep p 0 (SymProg.toState env
                      { frames := f :: callers, conds := s.conds }) =
                      .step (SymProg.toState env
                        { frames := { f with core :=
                            { block := tgt, stmt := 0, slots := ls } } ::
                            callers,
                          conds := s.conds }) := by
                  intro ls tgt hTermStep
                  dsimp only [SymProg.toState, evalStep, List.map]
                  rw [activeFrameBody_sym, hAct]; dsimp only
                  rw [show (f.toFrame env).blockIdx = f.core.block from rfl,
                      ← compGetElem?_eq, hBb]; dsimp only
                  rw [show (f.toFrame env).stmtIdx = f.core.stmt from rfl,
                      ← compGetElem?_eq, hStmt]; dsimp only
                  rw [symTree_ite_true hLen, hT]; dsimp only
                  rw [SymFrame.toFrame_eq,
                      evalTerminator_meta f.hdr body bb (f.core.toFrame env)
                        entryMemory ⟨[]⟩ _ _ .unwind true
                        (fun c e msg t u hA => by rw [hT] at hA; cases hA)
                        (fun hA => by rw [hT] at hA; cases hA),
                      hTermStep]
                  dsimp only [FrameMeta.applyRes, SymState.toState, List.map]
                  exact attachCallers_single _ _ _ _
                cases hTerm : symTerminator body bb f.core with
                | ret _ => rw [hTerm] at h; cases h
                | step c' =>
                  rw [hTerm] at h; dsimp only at h
                  rw [forceAndContinue_eq] at h
                  let ⟨hc', kSub, hExecSub⟩ :=
                    symProgExecTree_sound_aux env h hHolds
                  refine ⟨hc', kSub + 1, ?_⟩
                  rw [hStEq]
                  dsimp only [execOutcomeState, execStepOutcome]
                  rw [execStepPred_succ_iff]
                  dsimp only [SymProg.toState, evalStep, List.map]
                  rw [activeFrameBody_sym, hAct]; dsimp only
                  rw [show (f.toFrame env).blockIdx = f.core.block from rfl,
                      ← compGetElem?_eq, hBb]; dsimp only
                  rw [show (f.toFrame env).stmtIdx = f.core.stmt from rfl,
                      ← compGetElem?_eq, hStmt]; dsimp only
                  rw [symTree_ite_true hLen, hT]; dsimp only
                  rw [SymFrame.toFrame_eq,
                      evalTerminator_meta f.hdr body bb (f.core.toFrame env)
                        entryMemory ⟨[]⟩ _ _ .unwind true
                        (fun c e msg t u hA => by rw [hT] at hA; cases hA)
                        (fun hA => by rw [hT] at hA; cases hA),
                      symTerminator_step hTerm env]
                  dsimp only [FrameMeta.applyRes, SymState.toState, List.map]
                  rw [attachCallers_single]
                  exact hExecSub
                | stuck =>
                  rw [hTerm] at h; dsimp only at h
                  cases hPr : symPrim body.locals f.core.slots discr with
                  | none => rw [hPr] at h; cases h
                  | some pair =>
                    cases pair with
                    | mk dv ls =>
                      rw [hPr] at h; dsimp only at h
                      have hPSound := symPrim_sound hPr env
                      cases dv with
                      | conc _ | pair _ _ => cases h
                      | bool b =>
                        dsimp only at h
                        cases hWf : b.wf with
                        | false => rw [hWf, if_false_eq] at h; cases h
                        | true =>
                          rw [hWf, if_true_eq] at h
                          cases hLit : symBoolLit? b with
                          | some cb =>
                            rw [hLit] at h; dsimp only at h
                            have hBEv : b.eval env = cb := by
                              cases b <;> cases hLit; rfl
                            cases hSw : evalBoolSwitchBranchesComp cb
                                targets.otherwise targets.branches with
                            | error _ => rw [hSw] at h; cases h
                            | ok tgt =>
                              rw [hSw] at h; dsimp only at h
                              rw [forceAndContinue_eq] at h
                              rw [evalBoolSwitchBranchesComp_eq] at hSw
                              let ⟨hc', kSub, hExecSub⟩ :=
                                symProgExecTree_sound_aux env h hHolds
                              refine ⟨hc', kSub + 1, ?_⟩
                              rw [hStEq]
                              dsimp only [execOutcomeState, execStepOutcome]
                              rw [execStepPred_succ_iff, hEvalSw ls tgt (by
                                dsimp only [evalTerminator, SymState.toFrame]
                                rw [hT]; dsimp only; rw [hPSound]
                                dsimp only [SymVal.eval]
                                rw [hBEv, hSw]; rfl)]
                              exact hExecSub
                          | none =>
                            rw [hLit] at h; dsimp only at h
                            cases hSwF : evalBoolSwitchBranchesComp false
                                targets.otherwise targets.branches with
                            | error _ => rw [hSwF] at h; cases h
                            | ok fTgt =>
                              rw [hSwF] at h
                              cases hSwT : evalBoolSwitchBranchesComp true
                                  targets.otherwise targets.branches with
                              | error _ => rw [hSwT] at h; cases h
                              | ok tTgt =>
                                rw [hSwT] at h; dsimp only at h
                                rw [evalBoolSwitchBranchesComp_eq] at hSwF hSwT
                                cases hSame : Nat.beq fTgt tTgt with
                                | true =>
                                  rw [hSame, if_true_eq,
                                    forceAndContinue_eq] at h
                                  have hEqTgt : tTgt = fTgt :=
                                    (Eq.mp (@Nat.beq_eq fTgt tTgt) hSame).symm
                                  let ⟨hc', kSub, hExecSub⟩ :=
                                    symProgExecTree_sound_aux env h hHolds
                                  refine ⟨hc', kSub + 1, ?_⟩
                                  rw [hStEq]
                                  dsimp only [execOutcomeState, execStepOutcome]
                                  rw [execStepPred_succ_iff, hEvalSw ls fTgt (by
                                    dsimp only [evalTerminator,
                                      SymState.toFrame]
                                    rw [hT]; dsimp only; rw [hPSound]
                                    dsimp only [SymVal.eval]
                                    cases b.eval env with
                                    | false => rw [hSwF]; rfl
                                    | true => rw [hSwT, hEqTgt]; rfl)]
                                  exact hExecSub
                                | false =>
                                  rw [hSame, if_false_eq, forceAndContinue_eq,
                                    forceAndContinue_eq] at h
                                  cases hOnF : symProgExecTree p cuts fuel
                                      { frames := { f with core :=
                                          { block := fTgt, stmt := 0,
                                            slots := ls } } :: callers,
                                        conds := s.conds } with
                                  | none => rw [hOnF] at h; cases h
                                  | some onF =>
                                    rw [hOnF] at h
                                    cases hOnT : symProgExecTree p cuts fuel
                                        { frames := { f with core :=
                                            { block := tTgt, stmt := 0,
                                              slots := ls } } :: callers,
                                          conds := s.conds } with
                                    | none => rw [hOnT] at h; cases h
                                    | some onT =>
                                      rw [hOnT] at h; cases h
                                      dsimp only [SymTreeHolds] at hHolds
                                      cases hBv : b.eval env with
                                      | false =>
                                        let ⟨hc', kSub, hExecSub⟩ :=
                                          symProgExecTree_sound_aux env hOnF
                                            (hHolds.1 hBv)
                                        refine ⟨hc', kSub + 1, ?_⟩
                                        rw [hStEq]
                                        dsimp only [execOutcomeState,
                                          execStepOutcome]
                                        rw [execStepPred_succ_iff,
                                          hEvalSw ls fTgt (by
                                            dsimp only [evalTerminator,
                                              SymState.toFrame]
                                            rw [hT]; dsimp only; rw [hPSound]
                                            dsimp only [SymVal.eval]
                                            rw [hBv, hSwF]; rfl)]
                                        exact hExecSub
                                      | true =>
                                        let ⟨hc', kSub, hExecSub⟩ :=
                                          symProgExecTree_sound_aux env hOnT
                                            (hHolds.2 hBv)
                                        refine ⟨hc', kSub + 1, ?_⟩
                                        rw [hStEq]
                                        dsimp only [execOutcomeState,
                                          execStepOutcome]
                                        rw [execStepPred_succ_iff,
                                          hEvalSw ls tTgt (by
                                            dsimp only [evalTerminator,
                                              SymState.toFrame]
                                            rw [hT]; dsimp only; rw [hPSound]
                                            dsimp only [SymVal.eval]
                                            rw [hBv, hSwT]; rfl)]
                                        exact hExecSub
                      | scalar sc =>
                        dsimp only at h
                        cases hWf : sc.wf with
                        | false => rw [hWf, if_false_eq] at h; cases h
                        | true =>
                          rw [hWf, if_true_eq] at h
                          cases hLit : symScalarLit? sc with
                          | some sv =>
                            rw [hLit] at h; dsimp only at h
                            have hScEq : sc = .lit sv := by
                              cases sc <;> cases hLit; rfl
                            subst hScEq
                            have hLitEv : (SymScalar.lit sv).eval env = sv :=
                              symScalar_lit_eval hWf
                            cases hSw : evalSwitchBranchesComp sv.width sv.bits
                                targets.otherwise targets.branches with
                            | error _ => rw [hSw] at h; cases h
                            | ok tgt =>
                              rw [hSw] at h; dsimp only at h
                              rw [forceAndContinue_eq] at h
                              rw [evalSwitchBranchesComp_eq] at hSw
                              let ⟨hc', kSub, hExecSub⟩ :=
                                symProgExecTree_sound_aux env h hHolds
                              refine ⟨hc', kSub + 1, ?_⟩
                              rw [hStEq]
                              dsimp only [execOutcomeState, execStepOutcome]
                              rw [execStepPred_succ_iff, hEvalSw ls tgt (by
                                dsimp only [evalTerminator, SymState.toFrame]
                                rw [hT]; dsimp only; rw [hPSound]
                                dsimp only [SymVal.eval]
                                rw [hLitEv, hSw]; rfl)]
                              exact hExecSub
                          | none =>
                            rw [hLit] at h; dsimp only at h
                            let ⟨tgt, hSw, hc', kSub, hExecSub⟩ :=
                              buildScalarSwitchTree_sound (p := p)
                                (post := post) (env := env) hWf
                                (fun _ _ hIh hH' =>
                                  symProgExecTree_sound_aux env hIh hH')
                                targets.branches t h hHolds
                            refine ⟨hc', kSub + 1, ?_⟩
                            rw [hStEq]
                            dsimp only [execOutcomeState, execStepOutcome]
                            rw [execStepPred_succ_iff, hEvalSw ls tgt (by
                              dsimp only [evalTerminator, SymState.toFrame]
                              rw [hT]; dsimp only; rw [hPSound]
                              dsimp only [SymVal.eval]
                              rw [hSw]; rfl)]
                            exact hExecSub
              | assert cond expected msg target unwind =>
                rw [hT] at h; dsimp only at h
                cases hPr : symPrim body.locals f.core.slots cond with
                | none => rw [hPr] at h; cases h
                | some pair =>
                  cases pair with
                  | mk dv ls =>
                    rw [hPr] at h; dsimp only at h
                    cases hAsB : dv.asBool? with
                    | none => rw [hAsB] at h; cases h
                    | some b =>
                      rw [hAsB] at h; dsimp only at h
                      have hPSound := symPrim_sound hPr env
                      have hBSound := (symVal_asBool?_sound hAsB env).2
                      cases hLit : symBoolLit? b with
                      | some cb =>
                        rw [hLit] at h; dsimp only at h
                        have hBEv : b.eval env = cb := by
                          cases b <;> cases hLit; rfl
                        cases hEqExp : cb == expected with
                        | false => rw [hEqExp, if_false_eq] at h; cases h
                        | true =>
                          rw [hEqExp, if_true_eq, forceAndContinue_eq] at h
                          let ⟨hc', kSub, hExecSub⟩ :=
                            symProgExecTree_sound_aux env h hHolds
                          refine ⟨hc', kSub + 1, ?_⟩
                          rw [hStEq]
                          dsimp only [execOutcomeState, execStepOutcome]
                          rw [execStepPred_succ_iff]
                          dsimp only [SymProg.toState, evalStep, List.map]
                          rw [activeFrameBody_sym, hAct]; dsimp only
                          rw [show (f.toFrame env).blockIdx = f.core.block
                                from rfl,
                              ← compGetElem?_eq, hBb]; dsimp only
                          rw [show (f.toFrame env).stmtIdx = f.core.stmt
                                from rfl,
                              ← compGetElem?_eq, hStmt]; dsimp only
                          rw [symTree_ite_true hLen, hT]; dsimp only
                          rw [SymFrame.toFrame_eq,
                              evalTerminator_meta_same f.hdr body bb
                                (f.core.toFrame env) entryMemory ⟨[]⟩
                                p.panicStrategy p.hasLocalPanicHandler
                                (fun hA => by rw [hT] at hA; cases hA)]
                          dsimp only [evalTerminator, SymState.toFrame]
                          rw [hT]; dsimp only
                          rw [hPSound, hBSound]; dsimp only
                          rw [hBEv, symTree_ite_true hEqExp]
                          dsimp only [jumpToBlock, FrameMeta.applyRes, List.map]
                          rw [attachCallers_single]
                          exact hExecSub
                      | none =>
                        rw [hLit] at h; dsimp only at h
                        rw [forceAndContinue_eq] at h
                        cases hNext : symProgExecTree p cuts fuel
                            { frames := { f with core :=
                                { block := target, stmt := 0,
                                  slots := ls } } :: callers,
                              conds := s.conds } with
                        | none => rw [hNext] at h; cases h
                        | some nextTree =>
                          rw [hNext] at h; cases h
                          dsimp only [SymTreeHolds] at hHolds
                          let ⟨hExpEq, hHoldsNext⟩ := hHolds
                          let ⟨hc', kSub, hExecSub⟩ :=
                            symProgExecTree_sound_aux env hNext hHoldsNext
                          refine ⟨hc', kSub + 1, ?_⟩
                          rw [hStEq]
                          dsimp only [execOutcomeState, execStepOutcome]
                          rw [execStepPred_succ_iff]
                          dsimp only [SymProg.toState, evalStep, List.map]
                          rw [activeFrameBody_sym, hAct]; dsimp only
                          rw [show (f.toFrame env).blockIdx = f.core.block
                                from rfl,
                              ← compGetElem?_eq, hBb]; dsimp only
                          rw [show (f.toFrame env).stmtIdx = f.core.stmt
                                from rfl,
                              ← compGetElem?_eq, hStmt]; dsimp only
                          rw [symTree_ite_true hLen, hT]; dsimp only
                          rw [SymFrame.toFrame_eq,
                              evalTerminator_meta_same f.hdr body bb
                                (f.core.toFrame env) entryMemory ⟨[]⟩
                                p.panicStrategy p.hasLocalPanicHandler
                                (fun hA => by rw [hT] at hA; cases hA)]
                          dsimp only [evalTerminator, SymState.toFrame]
                          rw [hT]; dsimp only
                          rw [hPSound, hBSound]; dsimp only
                          rw [symTree_ite_true hExpEq]
                          dsimp only [jumpToBlock, FrameMeta.applyRes, List.map]
                          rw [attachCallers_single]
                          exact hExecSub
              | unreachable | unwindResume | coreCall _ _ _ _ _
              | callNe _ _ _ _ _ | drop _ _ _ | unsupported =>
                rw [hT] at h; cases h

/-- Master soundness theorem for `symProgExecTree`. -/
theorem symProgExecTree_sound {p : Program} {cuts : List SymCallCut}
    {fuel : Nat} {s : SymProg} {t : SymPathTree} {post : Val → Prop}
    (hTree : symProgExecTree p cuts fuel s = some t)
    (env : SymEnv) (hHolds : SymTreeHolds p env post t) :
    ∃ k : Nat,
      execOutcomeState p
        (fun o => ∃ v : Val, o = .returned ⟨v, ⟨[]⟩⟩ ∧ post v)
        (fun _ => False) k (s.toState env) :=
  (symProgExecTree_sound_aux env hTree hHolds).2

/-- Entry adequacy theorem lifting `symProgExecTree` + `SymTreeHolds` into
`WellFormed`, `¬ Diverges`, `SatisfiesPost`, and `Behavior`. -/
theorem symProgExecTree_entry_behavior {p : Program} {defId : DefId}
    {body : Body} {cuts : List SymCallCut} {fuel : Nat} {args : List SymVal}
    {t : SymPathTree} {post : Val → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmitted p body = true) (env : SymEnv)
    (hArgs : ValidEntryArgs body (args.map (SymVal.eval env)))
    (hTree : symProgExecTree (entryProgForBody p defId) cuts fuel
      (symProgEntry defId body args) = some t)
    (hHolds : SymTreeHolds (entryProgForBody p defId) env post t) :
    let ep := entryProgForBody p defId
    let q : Query := { args := args.map (SymVal.eval env) }
    WellFormed ep q ∧
      ¬ Diverges ep q ∧
      SatisfiesPost ep q
        (fun o => ∃ v : Val, o = .returned ⟨v, ⟨[]⟩⟩ ∧ post v) ∧
      ∃ v : Val,
        Trusted.MirSemantics.Behavior ep q (.returned ⟨v, ⟨[]⟩⟩) ∧ post v := by
  let ⟨k, hExecSt⟩ := symProgExecTree_sound hTree env hHolds
  have hExec : execProg (entryProgForBody p defId) k
      { args := args.map (SymVal.eval env) }
      (fun o => ∃ v : Val, o = .returned ⟨v, ⟨[]⟩⟩ ∧ post v) := by
    unfold execProg
    rw [initState_entryProgForBody hBody hAdm hArgs,
        ← symProgEntry_toState defId body args env]
    exact hExecSt
  let ⟨hSat, hNDiv, out, hBeh, v, hOutEq, hPostV⟩ :=
    wellFormed_and_spec_of_wp_base (entryProgForBody p defId)
      { args := args.map (SymVal.eval env) } k _ (wpProg_of_execProg hExec)
  subst hOutEq
  exact ⟨hSat.1, hNDiv, hSat, v, hBeh, hPostV⟩

/-- Exact-value specialization of `symProgExecTree_entry_behavior` suitable for
plugging directly into a caller's `SymPathTree.callCut` obligation. -/
theorem symProgExecTree_entry_eq_behavior {p : Program} {defId : DefId}
    {body : Body} {cuts : List SymCallCut} {fuel : Nat} {args : List SymVal}
    {t : SymPathTree} {expected : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmitted p body = true) (env : SymEnv)
    (hArgs : ValidEntryArgs body (args.map (SymVal.eval env)))
    (hTree : symProgExecTree (entryProgForBody p defId) cuts fuel
      (symProgEntry defId body args) = some t)
    (hHolds : SymTreeHolds (entryProgForBody p defId) env
      (fun v => v = expected) t) :
    let ep := entryProgForBody p defId
    let q : Query := { args := args.map (SymVal.eval env) }
    WellFormed ep q ∧
      Trusted.MirSemantics.Behavior ep q (.returned ⟨expected, ⟨[]⟩⟩) ∧
      ¬ Diverges ep q ∧
      ∀ post : TerminalOut → Prop, post (.returned ⟨expected, ⟨[]⟩⟩) →
        SatisfiesPost ep q post := by
  let ⟨hWf, hNDiv, hSat, v, hBeh, hvEq⟩ :=
    symProgExecTree_entry_behavior hBody hAdm env hArgs hTree hHolds
  subst hvEq
  refine ⟨hWf, hBeh, hNDiv, fun post hP => ⟨hWf, fun o ho => ?_⟩⟩
  let ⟨v', hoEq, hv'Eq⟩ := hSat.2 o ho
  subst hoEq; subst hv'Eq
  exact hP

/-- Discharge `BodyVerified` across arbitrary multi-frame calls and branches
using `symProgExecTree`. -/
theorem bodyVerified_of_symProgExecTree {p : Program} {defId : DefId}
    {body : Body} {cuts : List SymCallCut} {fuel : Nat}
    {argsTemplate : List SymVal} {t : SymPathTree} {safetyPre : List Val → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmitted p body = true)
    (hTree : symProgExecTree (entryProgForBody p defId) cuts fuel
      (symProgEntry defId body argsTemplate) = some t)
    (hCover : ∀ args : List Val, ValidEntryArgs body args →
      (body.isUnsafe = true → safetyPre args) →
      ∃ env : SymEnv, argsTemplate.map (SymVal.eval env) = args ∧
        SymTreeHolds (entryProgForBody p defId) env (fun _ => True) t) :
    BodyVerified p defId body safetyPre := by
  refine ⟨hBody, hAdm, fun args hValid hSafe => ?_⟩
  let ⟨env, hMap, hHolds⟩ := hCover args hValid hSafe
  have hValidSym :
      ValidEntryArgs body (argsTemplate.map (SymVal.eval env)) := by
    rw [hMap]; exact hValid
  have hRes := symProgExecTree_entry_behavior hBody hAdm env hValidSym hTree
    hHolds
  rw [hMap] at hRes
  exact hRes.1

/-- Discharge `BodyContractSatisfied` across arbitrary multi-frame calls and
branches using `symProgExecTree`. -/
theorem bodyContractSatisfied_of_symProgExecTree {p : Program} {defId : DefId}
    {body : Body} {cuts : List SymCallCut} {fuel : Nat}
    {argsTemplate : List SymVal} {t : SymPathTree} {c : FnContract}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmitted p body = true)
    (hTree : symProgExecTree (entryProgForBody p defId) cuts fuel
      (symProgEntry defId body argsTemplate) = some t)
    (hSafety : ∀ args : List Val, ValidEntryArgs body args →
      c.effectiveSafetyPre body.isUnsafe { args := args } →
      ∃ env : SymEnv, argsTemplate.map (SymVal.eval env) = args ∧
        SymTreeHolds (entryProgForBody p defId) env (fun _ => True) t)
    (hBehave : ∀ args : List Val, ValidEntryArgs body args →
      c.effectiveBehaviorPre body.isUnsafe { args := args } →
      ∃ env : SymEnv, argsTemplate.map (SymVal.eval env) = args ∧
        SymTreeHolds (entryProgForBody p defId) env
          (fun v => c.postReturn { args := args } ⟨v, ⟨[]⟩⟩) t) :
    BodyContractSatisfied p defId body c := by
  refine ⟨hBody, hAdm, fun args hValid => ⟨fun hS => ?_, fun hB => ?_⟩⟩
  · let ⟨env, hMap, hHolds⟩ := hSafety args hValid hS
    have hVS : ValidEntryArgs body (argsTemplate.map (SymVal.eval env)) := by
      rw [hMap]; exact hValid
    have hRes := symProgExecTree_entry_behavior hBody hAdm env hVS hTree hHolds
    rw [hMap] at hRes
    exact hRes.1
  · let ⟨env, hMap, hHolds⟩ := hBehave args hValid hB
    have hVS : ValidEntryArgs body (argsTemplate.map (SymVal.eval env)) := by
      rw [hMap]; exact hValid
    have hRes := symProgExecTree_entry_behavior hBody hAdm env hVS hTree hHolds
    rw [hMap] at hRes
    refine ⟨fun out hOut => ?_, fun _ => hRes.2.1⟩
    let ⟨v, hOutEq, hPostV⟩ := hRes.2.2.1.2 out hOut
    subst hOutEq
    exact hPostV

/-! ## 5. Multi-Frame Branching Path Explorer (`symProgRunPaths`) -/

/-- Leaf summary emitted by `symProgRunPaths` (path condition, normalized or raw
symbolic return value, and accumulated side conditions). -/
structure SymProgLeaf where
  pathCond : SymBool
  retVal : SymVal
  conds : List SymCond

@[expose] noncomputable def isTrueSymLit : SymBool → Bool
  | .lit true => true
  | .lit false => false
  | .var _ => false
  | .not _ => false
  | .bin _ _ _ => false
  | .cmp _ _ _ => false

/-- O(1) syntactic conjunction without intermediate `BvLin` or `simplify`. -/
@[expose] noncomputable def rawSymAnd (a b : SymBool) : SymBool :=
  if isTrueSymLit a then b
  else if isTrueSymLit b then a
  else .bin .bitAnd a b

theorem rawSymAnd_wf {a b : SymBool} (ha : a.wf = true) (hb : b.wf = true) :
    (rawSymAnd a b).wf = true := by
  unfold rawSymAnd
  cases isTrueSymLit a with
  | true => exact hb
  | false =>
    dsimp only [if_false_eq]
    cases isTrueSymLit b with
    | true => exact ha
    | false =>
      dsimp only [if_false_eq, SymBool.wf]
      rw [ha, hb]
      rfl

theorem rawSymAnd_eval (a b : SymBool) (env : SymEnv) :
    (rawSymAnd a b).eval env = (a.eval env && b.eval env) := by
  unfold rawSymAnd
  cases ha : isTrueSymLit a with
  | true =>
    rw [if_true_eq]
    have hEvA : a.eval env = true := by
      cases a with
      | lit x => cases x <;> first | rfl | cases ha
      | var _ | not _ | bin _ _ _ | cmp _ _ _ => cases ha
    rw [hEvA, Bool.true_and]
  | false =>
    rw [if_false_eq]
    cases hb : isTrueSymLit b with
    | true =>
      rw [if_true_eq]
      have hEvB : b.eval env = true := by
        cases b with
        | lit x => cases x <;> first | rfl | cases hb
        | var _ | not _ | bin _ _ _ | cmp _ _ _ => cases hb
      rw [hEvB, Bool.and_true]
    | false =>
      rw [if_false_eq]
      dsimp only [SymBool.eval]
      cases a.eval env <;> cases b.eval env <;> rfl

/-- Flatten a cut-free `SymPathTree` into `List SymProgLeaf`, running
`symPathUnsat` (`BvLin`) **at leaves only** when `pruneLeaves = true` (`0`
`._unsafe_rec`). Fails closed (`none`) if `assertGuard` or `callCut` nodes are
present (use `SymTreeHolds` directly for trees with `assertGuard`/`callCut`). -/
@[expose] noncomputable def collectSymProgLeaves (pruneLeaves : Bool)
    (t : SymPathTree) (pc : SymBool) : Option (List SymProgLeaf) :=
  @SymPathTree.rec (fun _ => SymBool → Option (List SymProgLeaf))
    (fun val conds curPc =>
      if pruneLeaves && symPathUnsat curPc then some []
      else some [⟨curPc, SymVal.norm val, conds⟩])
    (fun cond _ _ ihF ihT curPc =>
      if !cond.wf then none
      else
        match ihF (rawSymAnd curPc (.not cond)),
              ihT (rawSymAnd curPc cond) with
        | some lf, some lt => some (lf ++ lt)
        | some _, none => none
        | none, _ => none)
    (fun discr caseBits _ _ ihM ihMiss curPc =>
      if !discr.wf ||
          !bv128BeqComp (truncateBitsComp discr.width caseBits) caseBits then
        none
      else
        let litVal : SymScalar := .lit ⟨discr.width, discr.signed, caseBits⟩
        match ihM (rawSymAnd curPc (.cmp .eq discr litVal)),
              ihMiss (rawSymAnd curPc (.cmp .ne discr litVal)) with
        | some lm, some lmiss => some (lm ++ lmiss)
        | some _, none => none
        | none, _ => none)
    (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ _ => none)
    t pc

private theorem collectSymProgLeaves_ret (pruneLeaves : Bool) (val : SymVal)
    (conds : List SymCond) (pc : SymBool) :
    collectSymProgLeaves pruneLeaves (.ret val conds) pc =
      if pruneLeaves && symPathUnsat pc then some []
      else some [⟨pc, SymVal.norm val, conds⟩] := rfl

private theorem collectSymProgLeaves_splitBool (pruneLeaves : Bool)
    (cond : SymBool) (onF onT : SymPathTree) (pc : SymBool) :
    collectSymProgLeaves pruneLeaves (.splitBool cond onF onT) pc =
      if !cond.wf then none
      else
        match collectSymProgLeaves pruneLeaves onF (rawSymAnd pc (.not cond)),
              collectSymProgLeaves pruneLeaves onT (rawSymAnd pc cond) with
        | some lf, some lt => some (lf ++ lt)
        | some _, none => none
        | none, _ => none := rfl

private theorem collectSymProgLeaves_splitScalar (pruneLeaves : Bool)
    (discr : SymScalar) (caseBits : BitVec 128) (onM onMiss : SymPathTree)
    (pc : SymBool) :
    collectSymProgLeaves pruneLeaves (.splitScalar discr caseBits onM onMiss)
      pc =
      if !discr.wf ||
          !bv128BeqComp (truncateBitsComp discr.width caseBits) caseBits then
        none
      else
        match collectSymProgLeaves pruneLeaves onM
                (rawSymAnd pc
                  (.cmp .eq discr
                    (.lit ⟨discr.width, discr.signed, caseBits⟩))),
              collectSymProgLeaves pruneLeaves onMiss
                (rawSymAnd pc
                  (.cmp .ne discr
                    (.lit ⟨discr.width, discr.signed, caseBits⟩))) with
        | some lm, some lmiss => some (lm ++ lmiss)
        | some _, none => none
        | none, _ => none := rfl

/-- Multi-frame branching symbolic explorer: builds a `SymPathTree` with `0`
intermediate `BvLin` calls, normalizes leaf literals (`SymVal.norm`), and
optionally prunes contradictory leaves once at the leaves. -/
@[expose] noncomputable def symProgRunPaths (p : Program) (fuel : Nat)
    (s : SymProg) (pruneLeaves : Bool := true) : Option (List SymProgLeaf) :=
  match symProgExecTree p [] fuel s with
  | none => none
  | some t => collectSymProgLeaves pruneLeaves t (.lit true)

private theorem scalarVal_bits_eq_local {w : IntWidth} {a b : ScalarVal}
    (hWa : a.width = w) (hWb : b.width = w) (_hSa : a.signed = b.signed)
    (hWfa : ScalarVal.wf a = true) (hWfb : ScalarVal.wf b = true)
    (hDec : (decodeScalar a == decodeScalar b) = true) :
    a.bits = b.bits := by
  have hMod : intWidthModulus w = Nat.pow 2 w.bitWidth := by
    cases w <;> rfl
  have hDecEq := int_beq_iff_eq.mp hDec
  have hDl := bvOfInt_decodeScalar a
  have hDr := bvOfInt_decodeScalar b
  rw [hWa] at hDl; rw [hWb] at hDr
  have hBv : BitVec.ofNat w.bitWidth a.bits.toNat =
      BitVec.ofNat w.bitWidth b.bits.toNat := by
    rw [← hDl, ← hDr, hDecEq]
  have hTa : a.bits.toNat < Nat.pow 2 w.bitWidth := by
    have hWf : truncateBits a.width a.bits = a.bits := beq_iff_eq.mp hWfa
    rw [← hWf, hWa, toNat_truncateBits, hMod]
    exact Nat.mod_lt _ (Nat.two_pow_pos w.bitWidth)
  have hTb : b.bits.toNat < Nat.pow 2 w.bitWidth := by
    have hWf : truncateBits b.width b.bits = b.bits := beq_iff_eq.mp hWfb
    rw [← hWf, hWb, toNat_truncateBits, hMod]
    exact Nat.mod_lt _ (Nat.two_pow_pos w.bitWidth)
  have hNat : a.bits.toNat = b.bits.toNat := by
    have h1 := congrArg BitVec.toNat hBv
    rw [Anneal.PureLift.BvLin.bv_toNat_ofNat,
        Anneal.PureLift.BvLin.bv_toNat_ofNat] at h1
    exact (Nat.mod_eq_of_lt hTa).symm.trans (h1.trans (Nat.mod_eq_of_lt hTb))
  exact bitVec_eq_of_toNat_eq hNat

/-- Relates `.cmp .eq` / `.cmp .ne` against a truncated `SymScalar.lit` arm to
the `truncateBits == caseBits` guard emitted by `SymPathTree.splitScalar`. -/
theorem scalar_cmp_eq_bits {sc : SymScalar} {caseBits : BitVec 128}
    (hsc : sc.wf = true)
    (hCb : bv128BeqComp (truncateBitsComp sc.width caseBits) caseBits = true)
    (env : SymEnv) :
    (SymBool.cmp .eq sc (.lit ⟨sc.width, sc.signed, caseBits⟩)).eval env =
      (truncateBits (sc.eval env).width (sc.eval env).bits == caseBits) ∧
    (SymBool.cmp .ne sc (.lit ⟨sc.width, sc.signed, caseBits⟩)).eval env =
      !(truncateBits (sc.eval env).width (sc.eval env).bits == caseBits) := by
  have hM := symScalar_eval_meta env sc hsc
  have hLitWf : (SymScalar.lit ⟨sc.width, sc.signed, caseBits⟩).wf = true := hCb
  have hTrCase : truncateBits sc.width caseBits = caseBits := by
    rw [bv128BeqComp_eq_beq, truncateBitsComp_eq] at hCb
    exact beq_iff_eq.mp hCb
  have hCaseWf : ScalarVal.wf ⟨sc.width, sc.signed, caseBits⟩ = true :=
    beq_iff_eq.mpr hTrCase
  have hTrEv : truncateBits (sc.eval env).width (sc.eval env).bits =
      (sc.eval env).bits := beq_iff_eq.mp hM.2.2
  cases hSv : sc.eval env with
  | mk ew es ebits =>
    rw [hSv] at hM hTrEv
    repeat dsimp only at hM hTrEv
    have hew : ew = sc.width := hM.1
    have hes : es = sc.signed := hM.2.1
    subst hew; subst hes
    have hCmp := Anneal.MirWp.evalBinOp_cmp_eq sc.width sc.signed ebits caseBits
    have hDecEq : (decodeScalar ⟨sc.width, sc.signed, ebits⟩ ==
        decodeScalar ⟨sc.width, sc.signed, caseBits⟩) =
        (ebits == caseBits) := by
      cases hB : ebits == caseBits with
      | true =>
        have hEqB := beq_iff_eq.mp hB
        subst hEqB
        exact int_beq_self_eq_true _
      | false =>
        cases hD : decodeScalar ⟨sc.width, sc.signed, ebits⟩ ==
            decodeScalar ⟨sc.width, sc.signed, caseBits⟩ with
        | false => rfl
        | true =>
          have hEqB : ebits = caseBits :=
            scalarVal_bits_eq_local
              (a := ⟨sc.width, sc.signed, ebits⟩)
              (b := ⟨sc.width, sc.signed, caseBits⟩)
              rfl rfl rfl hM.2.2 hCaseWf hD
          subst hEqB
          rw [beq_self_eq_true] at hB
          cases hB
    refine ⟨?_, ?_⟩
    · dsimp only [SymBool.eval]
      rw [hSv, symScalar_lit_eval hLitWf, evalBinOpComp_eq, hCmp.1]
      dsimp only
      rw [hDecEq, hTrEv]
    · dsimp only [SymBool.eval]
      rw [hSv, symScalar_lit_eval hLitWf, evalBinOpComp_eq, hCmp.2.1]
      dsimp only
      change (!(decodeScalar ⟨sc.width, sc.signed, ebits⟩ ==
        decodeScalar ⟨sc.width, sc.signed, caseBits⟩)) = _
      rw [hDecEq, hTrEv]

private theorem list_mem_append_left {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs → x ∈ xs ++ ys
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ h => .tail _ (list_mem_append_left h)

private theorem list_mem_append_right {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ ys → x ∈ xs ++ ys
  | [], _, h => h
  | _ :: _, _, h => .tail _ (list_mem_append_right h)

private theorem collectSymProgLeaves_holds {pruneLeaves : Bool} {p : Program}
    {env : SymEnv} :
    ∀ (t : SymPathTree) (pc : SymBool) (leaves : List SymProgLeaf),
      pc.wf = true → pc.eval env = true →
      collectSymProgLeaves pruneLeaves t pc = some leaves →
      (∀ lf, lf ∈ leaves → lf.pathCond.eval env = true →
        condsHold env lf.conds = true) →
      SymTreeHolds p env
        (fun v => ∃ lf, lf ∈ leaves ∧ lf.pathCond.eval env = true ∧
          lf.retVal.eval env = v) t
  | .ret val conds, pc, leaves, hPcWf, hPcEv, hCol, hCondsOk => by
    rw [collectSymProgLeaves_ret] at hCol
    cases hPr : (pruneLeaves && symPathUnsat pc) with
    | true =>
      have hUnsat : symPathUnsat pc = true := by
        cases pruneLeaves with
        | false => cases hPr
        | true => exact hPr
      have hF := symPathUnsat_sound hPcWf hUnsat env
      rw [hF] at hPcEv; cases hPcEv
    | false =>
      rw [symTree_ite_false hPr] at hCol; cases hCol
      have hMem : (⟨pc, SymVal.norm val, conds⟩ : SymProgLeaf) ∈
          [⟨pc, SymVal.norm val, conds⟩] := .head _
      exact ⟨hCondsOk _ hMem hPcEv,
        ⟨⟨pc, SymVal.norm val, conds⟩, hMem, hPcEv, symVal_norm_eval val env⟩⟩
  | .splitBool cond onF onT, pc, leaves, hPcWf, hPcEv, hCol, hCondsOk => by
    rw [collectSymProgLeaves_splitBool] at hCol
    cases hCWf : cond.wf with
    | false => rw [hCWf, Bool.not_false, if_true_eq] at hCol; cases hCol
    | true =>
      rw [hCWf, Bool.not_true, if_false_eq] at hCol
      cases hLF : collectSymProgLeaves pruneLeaves onF
          (rawSymAnd pc (.not cond)) with
      | none => rw [hLF] at hCol; cases hCol
      | some lf =>
        rw [hLF] at hCol
        cases hLT : collectSymProgLeaves pruneLeaves onT
            (rawSymAnd pc cond) with
        | none => rw [hLT] at hCol; cases hCol
        | some lt =>
          rw [hLT] at hCol; cases hCol
          change ((cond.eval env = false →
              SymTreeHolds p env
                (fun v => ∃ x0, x0 ∈ (lf ++ lt) ∧
                  x0.pathCond.eval env = true ∧ x0.retVal.eval env = v) onF) ∧
            (cond.eval env = true →
              SymTreeHolds p env
                (fun v => ∃ x0, x0 ∈ (lf ++ lt) ∧
                  x0.pathCond.eval env = true ∧ x0.retVal.eval env = v) onT))
          refine ⟨fun hEvF => ?_, fun hEvT => ?_⟩
          · have hAndEv : (rawSymAnd pc (.not cond)).eval env = true := by
              rw [rawSymAnd_eval, hPcEv, Bool.true_and]
              dsimp only [SymBool.eval]; rw [hEvF]; rfl
            have ih := collectSymProgLeaves_holds (p := p) onF
              (rawSymAnd pc (.not cond)) lf (rawSymAnd_wf hPcWf hCWf) hAndEv
              hLF (fun x hx hxEv => hCondsOk x (list_mem_append_left hx) hxEv)
            exact SymTreeHolds.mono
              (fun v ⟨x, hx, hxEv, hxV⟩ =>
                ⟨x, list_mem_append_left hx, hxEv, hxV⟩) ih
          · have hAndEv : (rawSymAnd pc cond).eval env = true := by
              rw [rawSymAnd_eval, hPcEv, Bool.true_and, hEvT]
            have ih := collectSymProgLeaves_holds (p := p) onT
              (rawSymAnd pc cond) lt
              (rawSymAnd_wf hPcWf hCWf) hAndEv hLT
              (fun x hx hxEv => hCondsOk x (list_mem_append_right hx) hxEv)
            exact SymTreeHolds.mono
              (fun v ⟨x, hx, hxEv, hxV⟩ =>
                ⟨x, list_mem_append_right hx, hxEv, hxV⟩) ih
  | .splitScalar discr caseBits onM onMiss, pc, leaves, hPcWf, hPcEv, hCol,
      hCondsOk => by
    rw [collectSymProgLeaves_splitScalar] at hCol
    cases hDWf : discr.wf with
    | false =>
      rw [hDWf, Bool.not_false, Bool.true_or, if_true_eq] at hCol; cases hCol
    | true =>
      rw [hDWf, Bool.not_true, Bool.false_or] at hCol
      cases hCb : bv128BeqComp (truncateBitsComp discr.width caseBits)
          caseBits with
      | false => rw [hCb, Bool.not_false, if_true_eq] at hCol; cases hCol
      | true =>
        rw [hCb, Bool.not_true, if_false_eq] at hCol
        have hEqWf : (SymBool.cmp .eq discr
            (.lit ⟨discr.width, discr.signed, caseBits⟩)).wf = true := by
          dsimp only [SymBool.wf, SymScalar.width, SymScalar.signed]
          have hLW : (SymScalar.lit ⟨discr.width, discr.signed, caseBits⟩).wf =
              true := hCb
          rw [hDWf, hLW, intWidthBeqComp_eq, boolBeqComp_eq]
          cases discr.width <;> cases discr.signed <;> rfl
        have hNeWf : (SymBool.cmp .ne discr
            (.lit ⟨discr.width, discr.signed, caseBits⟩)).wf = true := by
          dsimp only [SymBool.wf, SymScalar.width, SymScalar.signed]
          have hLW : (SymScalar.lit ⟨discr.width, discr.signed, caseBits⟩).wf =
              true := hCb
          rw [hDWf, hLW, intWidthBeqComp_eq, boolBeqComp_eq]
          cases discr.width <;> cases discr.signed <;> rfl
        have ⟨hCmpEq, hCmpNe⟩ := scalar_cmp_eq_bits hDWf hCb env
        cases hLM : collectSymProgLeaves pruneLeaves onM
            (rawSymAnd pc
              (.cmp .eq discr (.lit ⟨discr.width, discr.signed, caseBits⟩)))
            with
        | none => rw [hLM] at hCol; cases hCol
        | some lm =>
          rw [hLM] at hCol
          cases hLMiss : collectSymProgLeaves pruneLeaves onMiss
              (rawSymAnd pc
                (.cmp .ne discr (.lit ⟨discr.width, discr.signed, caseBits⟩)))
              with
          | none => rw [hLMiss] at hCol; cases hCol
          | some lmiss =>
            rw [hLMiss] at hCol; cases hCol
            change (((truncateBits (discr.eval env).width
                  (discr.eval env).bits == caseBits) = true →
                SymTreeHolds p env
                  (fun v => ∃ x0, x0 ∈ (lm ++ lmiss) ∧
                    x0.pathCond.eval env = true ∧ x0.retVal.eval env = v)
                  onM) ∧
              ((truncateBits (discr.eval env).width
                  (discr.eval env).bits == caseBits) = false →
                SymTreeHolds p env
                  (fun v => ∃ x0, x0 ∈ (lm ++ lmiss) ∧
                    x0.pathCond.eval env = true ∧ x0.retVal.eval env = v)
                  onMiss))
            refine ⟨fun hHitT => ?_, fun hHitF => ?_⟩
            · have hAndEv :
                (rawSymAnd pc (.cmp .eq discr
                  (.lit ⟨discr.width, discr.signed, caseBits⟩))).eval env =
                  true := by
                rw [rawSymAnd_eval, hPcEv, Bool.true_and, hCmpEq, hHitT]
              have ih := collectSymProgLeaves_holds (p := p) onM _ lm
                (rawSymAnd_wf hPcWf hEqWf) hAndEv hLM
                (fun x hx hxEv => hCondsOk x (list_mem_append_left hx) hxEv)
              exact SymTreeHolds.mono
                (fun v ⟨x, hx, hxEv, hxV⟩ =>
                  ⟨x, list_mem_append_left hx, hxEv, hxV⟩) ih
            · have hAndEv :
                (rawSymAnd pc (.cmp .ne discr
                  (.lit ⟨discr.width, discr.signed, caseBits⟩))).eval env =
                  true := by
                rw [rawSymAnd_eval, hPcEv, Bool.true_and, hCmpNe, hHitF]
                rfl
              have ih := collectSymProgLeaves_holds (p := p) onMiss _ lmiss
                (rawSymAnd_wf hPcWf hNeWf) hAndEv hLMiss
                (fun x hx hxEv => hCondsOk x (list_mem_append_right hx) hxEv)
              exact SymTreeHolds.mono
                (fun v ⟨x, hx, hxEv, hxV⟩ =>
                  ⟨x, list_mem_append_right hx, hxEv, hxV⟩) ih
  | .assertGuard _ _ _, _, _, _, _, hCol, _ => by cases hCol
  | .callCut _ _ _ _, _, _, _, _, hCol, _ => by cases hCol

/-- Soundness of `symProgRunPaths`: if `symProgRunPaths` returns `some leaves`,
then for every `env` whose matching leaf side conditions hold, `s.toState env`
executes cleanly to that leaf's `retVal.eval env`. -/
theorem symProgRunPaths_sound {p : Program} {fuel : Nat} {s : SymProg}
    {pruneLeaves : Bool} {leaves : List SymProgLeaf}
    (hPaths : symProgRunPaths p fuel s pruneLeaves = some leaves)
    (env : SymEnv)
    (hConds : ∀ lf, lf ∈ leaves → lf.pathCond.eval env = true →
      condsHold env lf.conds = true) :
    ∃ k : Nat,
      execOutcomeState p
        (fun o => ∃ lf, lf ∈ leaves ∧ lf.pathCond.eval env = true ∧
          o = .returned ⟨lf.retVal.eval env, ⟨[]⟩⟩)
        (fun _ => False) k (s.toState env) := by
  unfold symProgRunPaths at hPaths
  cases hTree : symProgExecTree p [] fuel s with
  | none => rw [hTree] at hPaths; cases hPaths
  | some t =>
    rw [hTree] at hPaths
    have hHolds := collectSymProgLeaves_holds (p := p) t (.lit true) leaves
      rfl rfl hPaths hConds
    let ⟨k, hExec⟩ := symProgExecTree_sound hTree env hHolds
    refine ⟨k, execOutcomeState_of_wpOutcomeState
      (wpOutcomeState_mono ?_ (fun _ h => h)
        (wpOutcomeState_of_execOutcomeState hExec))⟩
    intro o ⟨v, hoEq, lf, hMem, hEv, hRetEq⟩
    subst hoEq; subst hRetEq
    exact ⟨lf, hMem, hEv, rfl⟩

/-- Entry adequacy corollary for `symProgRunPaths`. -/
theorem symProgRunPaths_entry_behavior {p : Program} {defId : DefId}
    {body : Body} {fuel : Nat} {args : List SymVal} {pruneLeaves : Bool}
    {leaves : List SymProgLeaf}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmitted p body = true) (env : SymEnv)
    (hArgs : ValidEntryArgs body (args.map (SymVal.eval env)))
    (hPaths : symProgRunPaths (entryProgForBody p defId) fuel
      (symProgEntry defId body args) pruneLeaves = some leaves)
    (hConds : ∀ lf, lf ∈ leaves → lf.pathCond.eval env = true →
      condsHold env lf.conds = true) :
    let ep := entryProgForBody p defId
    let q : Query := { args := args.map (SymVal.eval env) }
    WellFormed ep q ∧
      ¬ Diverges ep q ∧
      ∃ lf, lf ∈ leaves ∧ lf.pathCond.eval env = true ∧
        Trusted.MirSemantics.Behavior ep q
          (.returned ⟨lf.retVal.eval env, ⟨[]⟩⟩) := by
  unfold symProgRunPaths at hPaths
  cases hTree : symProgExecTree (entryProgForBody p defId) [] fuel
      (symProgEntry defId body args) with
  | none => rw [hTree] at hPaths; cases hPaths
  | some t =>
    rw [hTree] at hPaths
    have hHolds := collectSymProgLeaves_holds (p := entryProgForBody p defId) t
      (.lit true) leaves rfl rfl hPaths hConds
    let ⟨hWf, hNDiv, _, v, hBeh, lf, hMem, hEv, hRetEq⟩ :=
      symProgExecTree_entry_behavior hBody hAdm env hArgs hTree hHolds
    subst hRetEq
    exact ⟨hWf, hNDiv, lf, hMem, hEv, hBeh⟩

end Anneal.MirSymExec.SymTree

end
