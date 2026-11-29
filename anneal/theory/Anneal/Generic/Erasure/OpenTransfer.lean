-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Char.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.Generic.Syntax
public import Anneal.Generic.TypeSpec
public import Anneal.Generic.OpenSemantics
public import Anneal.Generic.Erasure.Normalize

public section

namespace Anneal.Generic

open Trusted.MirAst Trusted.MirSemantics

/-!
# Open-Semantics Congruence & Closed-Open Instantiation Transfer
(`Anneal.Generic.Erasure.OpenTransfer`)

Operational congruence on parameter-free open terms, call-free `toDay1?`
preservation, trait-bound discharge (`allWhereParamsSem_of_discharged`),
and `ClosedOpenInstantiationTransfer`.
-/

namespace ErasureInternal
end ErasureInternal
open ErasureInternal

/-- Helper: `checkOpenArgsMatch` and `checkOpenVal` agree across `env₁, env₂`
on `openMirTyListNoParam`. -/
theorem checkOpenVal_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (v : Val) (ty : OpenMirTy) (hNoP : openMirTyNoParam ty = true) :
    checkOpenVal prog env₁ v ty = checkOpenVal prog env₂ v ty := by
  unfold checkOpenVal
  rw [evalOpenTySpec_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc ty hNoP]

theorem checkOpenArgsMatch_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx) :
    ∀ (vs : List Val) (tys : List OpenMirTy),
      openMirTyListNoParam tys = true →
      checkOpenArgsMatch prog env₁ vs tys = checkOpenArgsMatch prog env₂ vs tys
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | v :: vs, t :: ts, hNoP => by
      dsimp only [openMirTyListNoParam] at hNoP
      unfold checkOpenArgsMatch
      rw [checkOpenVal_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc v t
          (bool_and_left hNoP),
        checkOpenArgsMatch_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc vs ts
          (bool_and_right hNoP)]

theorem openLocalsAdmitted_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx) :
    ∀ tys : List OpenMirTy, openMirTyListNoParam tys = true →
      (openLocalsAdmitted prog env₁ tys ↔ openLocalsAdmitted prog env₂ tys)
  | [], _ => Iff.rfl
  | t :: ts, hNoP => by
      dsimp only [openMirTyListNoParam] at hNoP
      unfold openLocalsAdmitted
      rw [evalOpenTySpec_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc t
          (bool_and_left hNoP)]
      exact ⟨fun ⟨a, b⟩ => ⟨a, (openLocalsAdmitted_noParam_congr prog hRegWf
          env₁ env₂ hAdt hAssoc ts (bool_and_right hNoP)).mp b⟩,
        fun ⟨a, b⟩ => ⟨a, (openLocalsAdmitted_noParam_congr prog hRegWf
          env₁ env₂ hAdt hAssoc ts (bool_and_right hNoP)).mpr b⟩⟩

/-- Invariant that every active frame in `os.frames` points to a body in `prog`
with `openBodyNoParam = true`. -/
def FramesNoParam (prog : OpenProgram) :
    List OpenFrameState → Prop
  | [] => True
  | f :: fs =>
      (∃ b : OpenBody, openListGet? prog.bodies f.defId = some b ∧
        openBodyNoParam b = true) ∧
      FramesNoParam prog fs

/-- Helper unpacking `openBodyNoParam` conjuncts. -/
theorem openBodyNoParam_parts (ob : OpenBody) (h : openBodyNoParam ob = true) :
    openMirTyListNoParam ob.locals = true ∧
    openMirTyListNoParam ob.sig.argTys = true ∧
    openMirTyNoParam ob.sig.retTy = true ∧
    ob.sig.whereClauses.all openWhereNoParam = true ∧
    ob.basicBlocks.all (fun bb =>
      bb.statements.all openStmtNoParam && openTermNoParam bb.terminator) =
      true := by
  unfold openBodyNoParam at h
  exact ⟨bool_and_left (bool_and_left (bool_and_left (bool_and_left h))),
    bool_and_right (bool_and_left (bool_and_left (bool_and_left h))),
    bool_and_right (bool_and_left (bool_and_left h)),
    bool_and_right (bool_and_left h),
    bool_and_right h⟩

theorem openListGet?_openBodyNoParam_local (ob : OpenBody)
    (hNoP : openBodyNoParam ob = true) (lid : Nat) (ty : OpenMirTy)
    (hGet : openListGet? ob.locals lid = some ty) :
    openMirTyNoParam ty = true := by
  rw [← getElem?_eq_openListGet?] at hGet
  have hL := (openBodyNoParam_parts ob hNoP).1
  have hAll : ∀ (xs : List OpenMirTy) (i : Nat) (t : OpenMirTy),
      openMirTyListNoParam xs = true →
      Trusted.MirSemantics.getElem? xs i = some t →
      openMirTyNoParam t = true := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h; cases h
    | cons x xs ih =>
        intro i t hList hEl
        dsimp only [openMirTyListNoParam] at hList
        cases i with
        | zero => cases hEl; exact bool_and_left hList
        | succ j => exact ih j t (bool_and_right hList) hEl
  exact hAll ob.locals lid ty hL hGet

theorem openMirTyListNoParam_drop_take (xs : List OpenMirTy) (k : Nat)
    (hL : openMirTyListNoParam xs = true) :
    openMirTyListNoParam ((xs.drop 1).take k) = true := by
  have hDrop : ∀ (ys : List OpenMirTy) (m : Nat),
      openMirTyListNoParam ys = true →
      openMirTyListNoParam (ys.drop m) = true := by
    intro ys
    induction ys with
    | nil => intro m _; cases m <;> rfl
    | cons y ys ih =>
        intro m hYs
        cases m with
        | zero => exact hYs
        | succ j => exact ih j (bool_and_right hYs)
  have hTake : ∀ (ys : List OpenMirTy) (m : Nat),
      openMirTyListNoParam ys = true →
      openMirTyListNoParam (ys.take m) = true := by
    intro ys
    induction ys with
    | nil => intro m _; cases m <;> rfl
    | cons y ys ih =>
        intro m hYs
        cases m with
        | zero => rfl
        | succ j =>
            dsimp only [List.take, openMirTyListNoParam]
            exact bool_and_eq_true (bool_and_left hYs)
              (ih j (bool_and_right hYs))
  exact hTake _ k (hDrop xs 1 hL)

theorem initOpenLocals_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (ob : OpenBody) (hNoP : openBodyNoParam ob = true) (args : List Val) :
    initOpenLocals prog env₁ ob args = initOpenLocals prog env₂ ob args := by
  unfold initOpenLocals
  have hParamNoP := openMirTyListNoParam_drop_take ob.locals ob.argumentCount
    (openBodyNoParam_parts ob hNoP).1
  have hChk := checkOpenArgsMatch_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc
    args ((ob.locals.drop 1).take ob.argumentCount) hParamNoP
  dsimp only
  rw [hChk]

/-- For any `openBodyNoParam` execution (`env₁` vs `env₂`), `openInitState` is
identical. -/
theorem openInitState_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (ob : OpenBody) (hGet : openListGet? prog.bodies prog.entryDefId = some ob)
    (hNoP : openBodyNoParam ob = true) (q : Query) :
    openInitState prog env₁ q = openInitState prog env₂ q := by
  unfold openInitState openInitStateAux
  cases OpenProgram.toDay1? prog with
  | some _ => rfl
  | none =>
      dsimp only
      cases hMem : (!q.callerMem.allocations.isEmpty) with
      | true => rfl
      | false =>
          rw [hGet]
          dsimp only
          cases hHdr : (!Nat.beq prog.pointerWidthBits 64 ||
              !Nat.beq prog.mirProfileVersion 1 ||
              ob.basicBlocks.isEmpty ||
              !Nat.blt ob.argumentCount ob.locals.length) with
          | true => rfl
          | false =>
              rw [initOpenLocals_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc
                ob hNoP q.args]

/-- Helper proving `evalOpenOperand` agrees across `env₁`, `env₂`. -/
theorem evalOpenOperand_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (ob : OpenBody) (frame : OpenFrameState) (op : OpenOperand)
    (hOp : openOperandNoParam op = true) :
    evalOpenOperand prog env₁ ob frame op =
      evalOpenOperand prog env₂ ob frame op := by
  cases op with
  | copy _ | move _ => rfl
  | constant c =>
      dsimp only [openOperandNoParam] at hOp
      cases hClosed : OpenMirTy.toClosedMirTy? c.ty with
      | some mty =>
          dsimp only [evalOpenOperand]
          rw [hClosed]
      | none =>
          cases hLit : c.lit with
          | scalar _ | rodataBytes _ | rodataRef _ _ _ _ =>
              dsimp only [evalOpenOperand]
              rw [hClosed, hLit]
          | zeroSized =>
              dsimp only [evalOpenOperand]
              rw [hClosed, hLit]
              dsimp only
              rw [evalOpenTySpec_noParam_congr prog hRegWf env₁ env₂ hAdt
                hAssoc c.ty hOp]

theorem evalOpenOperands_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (ob : OpenBody) (frame : OpenFrameState) :
    ∀ ops : List OpenOperand, ops.all openOperandNoParam = true →
      evalOpenOperands prog env₁ ob frame ops =
        evalOpenOperands prog env₂ ob frame ops
  | [], _ => rfl
  | op :: ops, hAll => by
      simp only [List.all_cons] at hAll
      have h1 := evalOpenOperand_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc
        ob frame op (bool_and_left hAll)
      unfold evalOpenOperands
      rw [h1]
      cases evalOpenOperand prog env₂ ob frame op with
      | error _ => rfl
      | ok res =>
          dsimp only
          rw [evalOpenOperands_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc ob
            res.2.2 ops (bool_and_right hAll)]

universe u v

private theorem if_true_eq {α : Sort u} {inst : Decidable (true = true)}
    (a b : α) :
    @ite α (true = true) inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hF => exact absurd rfl hF

private theorem if_false_eq {α : Sort u} {inst : Decidable (false = true)}
    (a b : α) :
    @ite α (false = true) inst a b = b := by
  cases inst with
  | isTrue hT => cases hT
  | isFalse _ => rfl

private theorem if_not_false_eq {α : Sort u}
    {inst : Decidable ((!false) = true)} (a b : α) :
    @ite α ((!false) = true) inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hF => exact absurd rfl hF

private theorem if_not_true_eq {α : Sort u}
    {inst : Decidable ((!true) = true)} (a b : α) :
    @ite α ((!true) = true) inst a b = b := by
  cases inst with
  | isTrue hT => cases hT
  | isFalse _ => rfl

private theorem prop_ite_true {inst : Decidable (true = true)} {P Q : Prop} :
    @ite Prop (true = true) inst P Q = P := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hF => exact absurd rfl hF

private theorem prop_ite_false {inst : Decidable (false = true)} {P Q : Prop} :
    @ite Prop (false = true) inst P Q = Q := by
  cases inst with
  | isTrue hT => cases hT
  | isFalse _ => rfl

theorem ErasureInternal.ite_cond_true {α : Sort u} {c : Bool}
    {inst : Decidable (c = true)} (hc : c = true) (a b : α) :
    @ite α (c = true) inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hF => exact absurd hc hF

theorem ErasureInternal.ite_cond_false {α : Sort u} {c : Bool}
    {inst : Decidable (c = true)} (hc : c = false) (a b : α) :
    @ite α (c = true) inst a b = b := by
  cases inst with
  | isTrue hT => rw [hc] at hT; cases hT
  | isFalse _ => rfl

theorem ErasureInternal.ite_not_true {α : Sort u} {b : Bool}
    {inst : Decidable ((!b) = true)} (hb : b = true) (x y : α) :
    @ite α ((!b) = true) inst x y = y := by
  cases inst with
  | isTrue hT => rw [hb] at hT; cases hT
  | isFalse _ => rfl

theorem ErasureInternal.ite_not_false {α : Sort u} {b : Bool}
    {inst : Decidable ((!b) = true)} (hb : b = false) (x y : α) :
    @ite α ((!b) = true) inst x y = x := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hF => exact absurd (by rw [hb]; rfl) hF

theorem ErasureInternal.nat_beq_succ_zero (j : Nat) : Nat.beq (j + 1) 0 = false := rfl

theorem ErasureInternal.nat_beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

private theorem prop_ite_true_mp {b : Bool} {inst : Decidable (b = true)}
    {P Q : Prop} (hb : b = true) (h : @ite Prop (b = true) inst P Q) : P := by
  cases inst with
  | isTrue _ => exact h
  | isFalse hF => exact absurd hb hF

private theorem prop_ite_false_mp {b : Bool} {inst : Decidable (b = true)}
    {P Q : Prop} (hb : b = false) (h : @ite Prop (b = true) inst P Q) : Q := by
  cases inst with
  | isTrue hT => rw [hb] at hT; cases hT
  | isFalse _ => exact h

private theorem prop_ite_iff {b : Bool} {inst₁ inst₂ : Decidable (b = true)}
    {P₁ P₂ Q₁ Q₂ : Prop} (hP : b = true → (P₁ ↔ P₂))
    (hQ : b = false → (Q₁ ↔ Q₂)) :
    @ite Prop (b = true) inst₁ P₁ Q₁ ↔
      @ite Prop (b = true) inst₂ P₂ Q₂ := by
  cases b with
  | true =>
      rw [ite_eq_left_of_eq_true P₁ Q₁ (eq_true rfl),
        ite_eq_left_of_eq_true P₂ Q₂ (eq_true rfl)]
      exact hP rfl
  | false =>
      have hF : (false = true) = False := eq_false (fun h => by cases h)
      rw [ite_eq_right_of_eq_false P₁ Q₁ hF,
        ite_eq_right_of_eq_false P₂ Q₂ hF]
      exact hQ rfl

private theorem prop_ite_congr_same {b : Bool} {inst₁ inst₂ : Decidable (b = true)}
    {P Q₁ Q₂ : Prop} (hQ : b = false → (Q₁ ↔ Q₂)) :
    @ite Prop (b = true) inst₁ P Q₁ ↔ @ite Prop (b = true) inst₂ P Q₂ :=
  prop_ite_iff (fun _ => Iff.rfl) hQ

private theorem prop_ite_elim_step {b : Bool} {inst : Decidable (b = true)}
    {Out : Type} {k : FaultKind} {s' : OpenState} {Q : Prop}
    (h : @ite Prop (b = true) inst
        (@StepResult.step OpenState Out s' =
          @StepResult.fault OpenState Out k) Q) :
    b = false ∧ Q := by
  cases b with
  | true =>
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
      cases h
  | false =>
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => by cases hc))] at h
      exact ⟨rfl, h⟩

private theorem prop_ite_step_rhs {P : Prop} {inst : Decidable P}
    {Out : Type} {k : FaultKind} {s' : OpenState} {Q : Prop}
    (h : @ite Prop P inst
        (@StepResult.step OpenState Out s' =
          @StepResult.fault OpenState Out k) Q) : Q := by
  cases inst with
  | isTrue _ => cases h
  | isFalse _ => exact h

/-- `prop_ite_step_rhs` for a hypothesis still in the goal. Use it via
`revert h; refine prop_ite_step_rhs_imp ?_; intro h` when the `ite`
condition is expensive to reduce: elaborating `prop_ite_step_rhs h` puts
the type of `h` in weak head normal form, which evaluates the condition,
whereas unifying against the goal does not. -/
private theorem prop_ite_step_rhs_imp {P : Prop} {inst : Decidable P}
    {Out : Type} {k : FaultKind} {s' : OpenState} {Q G : Prop}
    (hQ : Q → G) :
    @ite Prop P inst
        (@StepResult.step OpenState Out s' =
          @StepResult.fault OpenState Out k) Q → G :=
  fun h => hQ (prop_ite_step_rhs h)

private theorem except_ite_ok {α : Type} {b : Bool}
    {inst : Decidable (b = true)} {k : FaultKind} {x y : α}
    (h : @ite (Except FaultKind α) (b = true) inst (Except.ok x)
        (Except.error k) = Except.ok y) :
    x = y := by
  cases b with
  | true =>
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
      cases h; rfl
  | false =>
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => by cases hc))] at h
      cases h

private theorem binop_match_congr
    (c1 c2 c3 : Option MirTy) (eb : Except FaultKind Val)
    (wf wf' : Val → StepResult OpenState TerminalOut)
    (hWf : ∀ resV, wf resV = wf' resV) :
    (match c1, c2, c3, eb with
    | some ml, some mr, some mDst, .ok resV =>
        if !isPrimitiveReadableTy ml || !isPrimitiveReadableTy mr ||
           !checkVal resV mDst then StepResult.fault FaultKind.unsupported
        else wf resV
    | _, _, _, .error k => StepResult.fault k
    | _, _, _, _ => StepResult.fault FaultKind.unsupported) =
    (match c1, c2, c3, eb with
    | some ml, some mr, some mDst, .ok resV =>
        if !isPrimitiveReadableTy ml || !isPrimitiveReadableTy mr ||
           !checkVal resV mDst then StepResult.fault FaultKind.unsupported
        else wf' resV
    | _, _, _, .error k => StepResult.fault k
    | _, _, _, _ => StepResult.fault FaultKind.unsupported) := by
  cases eb with
  | error k => cases c1 <;> cases c2 <;> cases c3 <;> rfl
  | ok resV =>
      cases c1 with
      | none => rfl
      | some ml =>
          cases c2 with
          | none => rfl
          | some mr =>
              cases c3 with
              | none => rfl
              | some mDst =>
                  dsimp only
                  cases hR : (!isPrimitiveReadableTy ml ||
                    !isPrimitiveReadableTy mr || !checkVal resV mDst) with
                  | true => rw [if_true_eq, if_true_eq]
                  | false => rw [if_false_eq, if_false_eq, hWf resV]

private theorem unop_match_congr
    (c1 c2 : Option MirTy) (eu : Except FaultKind Val)
    (wf wf' : Val → StepResult OpenState TerminalOut)
    (hWf : ∀ resV, wf resV = wf' resV) :
    (match c1, c2, eu with
    | some mSrc, some mDst, .ok resV =>
        if !isPrimitiveReadableTy mSrc || !checkVal resV mDst
        then StepResult.fault FaultKind.unsupported
        else wf resV
    | _, _, .error k => StepResult.fault k
    | _, _, _ => StepResult.fault FaultKind.unsupported) =
    (match c1, c2, eu with
    | some mSrc, some mDst, .ok resV =>
        if !isPrimitiveReadableTy mSrc || !checkVal resV mDst
        then StepResult.fault FaultKind.unsupported
        else wf' resV
    | _, _, .error k => StepResult.fault k
    | _, _, _ => StepResult.fault FaultKind.unsupported) := by
  cases eu with
  | error k => cases c1 <;> cases c2 <;> rfl
  | ok resV =>
      cases c1 with
      | none => rfl
      | some mSrc =>
          cases c2 with
          | none => rfl
          | some mDst =>
              dsimp only
              cases hR :
                  (!isPrimitiveReadableTy mSrc || !checkVal resV mDst) with
              | true => rw [if_true_eq, if_true_eq]
              | false => rw [if_false_eq, if_false_eq, hWf resV]

private theorem binop_match_step
    (c1 c2 c3 : Option MirTy) (eb : Except FaultKind Val)
    (wf : Val → StepResult OpenState TerminalOut) {s' : OpenState}
    (h : (match c1, c2, c3, eb with
      | some ml, some mr, some mDst, .ok resV =>
          if !isPrimitiveReadableTy ml || !isPrimitiveReadableTy mr ||
             !checkVal resV mDst then StepResult.fault FaultKind.unsupported
          else wf resV
      | _, _, _, .error k => StepResult.fault k
      | _, _, _, _ => StepResult.fault FaultKind.unsupported) = .step s') :
    ∃ resV, eb = .ok resV ∧ wf resV = .step s' := by
  cases eb with
  | error k => cases c1 <;> cases c2 <;> cases c3 <;> cases h
  | ok resV =>
      cases c1 with
      | none => cases h
      | some ml =>
          cases c2 with
          | none => cases h
          | some mr =>
              cases c3 with
              | none => cases h
              | some mDst =>
                  dsimp only at h
                  revert h
                  cases hR : (!isPrimitiveReadableTy ml ||
                    !isPrimitiveReadableTy mr || !checkVal resV mDst) with
                  | true => intro h; rw [if_true_eq] at h; cases h
                  | false =>
                      intro h
                      rw [if_false_eq] at h; exact ⟨resV, rfl, h⟩

private theorem unop_match_step
    (c1 c2 : Option MirTy) (eu : Except FaultKind Val)
    (wf : Val → StepResult OpenState TerminalOut) {s' : OpenState}
    (h : (match c1, c2, eu with
      | some mSrc, some mDst, .ok resV =>
          if !isPrimitiveReadableTy mSrc || !checkVal resV mDst
          then StepResult.fault FaultKind.unsupported
          else wf resV
      | _, _, .error k => StepResult.fault k
      | _, _, _ => StepResult.fault FaultKind.unsupported) = .step s') :
    ∃ resV, eu = .ok resV ∧ wf resV = .step s' := by
  cases eu with
  | error k => cases c1 <;> cases c2 <;> cases h
  | ok resV =>
      cases c1 with
      | none => cases h
      | some mSrc =>
          cases c2 with
          | none => cases h
          | some mDst =>
              dsimp only at h
              cases hR :
                  (!isPrimitiveReadableTy mSrc || !checkVal resV mDst) with
              | true => rw [hR, if_true_eq] at h; cases h
              | false => rw [hR, if_false_eq] at h; exact ⟨resV, rfl, h⟩

private theorem prop_and_congr {A₁ A₂ B₁ B₂ : Prop}
    (hA : A₁ ↔ A₂) (hB : B₁ ↔ B₂) :
    (A₁ ∧ B₁) ↔ (A₂ ∧ B₂) :=
  ⟨fun h => ⟨hA.mp h.1, hB.mp h.2⟩, fun h => ⟨hA.mpr h.1, hB.mpr h.2⟩⟩

private theorem prop_or_congr {A₁ A₂ B₁ B₂ : Prop}
    (hA : A₁ ↔ A₂) (hB : B₁ ↔ B₂) :
    (A₁ ∨ B₁) ↔ (A₂ ∨ B₂) :=
  ⟨fun h => h.elim (fun a => Or.inl (hA.mp a)) (fun b => Or.inr (hB.mp b)),
   fun h => h.elim (fun a => Or.inl (hA.mpr a)) (fun b => Or.inr (hB.mpr b))⟩

private theorem prop_exists_congr {α : Sort u} {P Q : α → Prop}
    (h : ∀ a, P a ↔ Q a) : (∃ a, P a) ↔ (∃ a, Q a) :=
  ⟨fun ⟨a, ha⟩ => ⟨a, (h a).mp ha⟩, fun ⟨a, ha⟩ => ⟨a, (h a).mpr ha⟩⟩

private theorem cast_match_congr
    (eo : Except FaultKind (Val × OpenMirTy × OpenFrameState))
    (cc : Option MirTy)
    (wf wf' : OpenFrameState → Val → StepResult OpenState TerminalOut)
    (hWf : ∀ f₁ resV, wf f₁ resV = wf' f₁ resV) :
    (match eo, cc with
    | .ok (v, srcTy, f₁), some mCast =>
        match OpenMirTy.toClosedMirTy? srcTy with
        | some mSrc =>
            if !isIntLikeTy mSrc then StepResult.fault FaultKind.unsupported
            else
              match evalIntToIntCast v mCast with
              | .error k => StepResult.fault k
              | .ok resV => wf f₁ resV
        | none => StepResult.fault FaultKind.unsupported
    | .error k, _ => StepResult.fault k
    | _, none => StepResult.fault FaultKind.unsupported) =
    (match eo, cc with
    | .ok (v, srcTy, f₁), some mCast =>
        match OpenMirTy.toClosedMirTy? srcTy with
        | some mSrc =>
            if !isIntLikeTy mSrc then StepResult.fault FaultKind.unsupported
            else
              match evalIntToIntCast v mCast with
              | .error k => StepResult.fault k
              | .ok resV => wf' f₁ resV
        | none => StepResult.fault FaultKind.unsupported
    | .error k, _ => StepResult.fault k
    | _, none => StepResult.fault FaultKind.unsupported) := by
  cases eo with
  | error k => cases cc <;> rfl
  | ok r₁ =>
      cases cc with
      | none => rfl
      | some mCast =>
          dsimp only
          cases OpenMirTy.toClosedMirTy? r₁.2.1 with
          | none => rfl
          | some mSrc =>
              dsimp only
              cases hInt : (!isIntLikeTy mSrc) with
              | true => rw [if_true_eq, if_true_eq]
              | false =>
                  rw [if_false_eq, if_false_eq]
                  cases evalIntToIntCast r₁.1 mCast with
                  | error _ => rfl
                  | ok resV => exact hWf r₁.2.2 resV

private theorem map_nil' {α : Type u} {β : Type v} (f : α → β) :
    List.map f [] = [] :=
  rfl

private theorem map_cons' {α : Type u} {β : Type v} (f : α → β) (x : α)
    (xs : List α) :
    List.map f (x :: xs) = f x :: List.map f xs :=
  rfl

theorem ErasureInternal.ite_err_ok {α : Type} {k : FaultKind} {b : Bool}
    {e : Except FaultKind α} {v : α}
    (h : (if b = true then Except.error k else e) = .ok v) :
    b = false ∧ e = .ok v := by
  cases b with
  | false => exact ⟨rfl, h⟩
  | true => cases h

private theorem ite_fault_step {α β : Type} {k : FaultKind} {b : Bool}
    {s' : α} {s2 : StepResult α β}
    (h : (if b = true then StepResult.fault k else s2) = .step s') :
    s2 = .step s' := by
  cases b with
  | false => exact h
  | true => cases h

private theorem ite_step_fault_false {α β : Type} {k : FaultKind} {b : Bool}
    {s' : α} {s2 : StepResult α β}
    (h : (if b = true then s2 else StepResult.fault k) = .step s') :
    s2 = .step s' := by
  cases b with
  | true => exact h
  | false => cases h

theorem writeOpenPlace_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (ob : OpenBody) (hNoP : openBodyNoParam ob = true)
    (frame : OpenFrameState) (dst : OpenPlace) (v : Val) :
    writeOpenPlace prog env₁ ob frame dst v =
      writeOpenPlace prog env₂ ob frame dst v := by
  cases hEmp : dst.projection.isEmpty with
  | false =>
      dsimp only [writeOpenPlace]
      rw [hEmp, if_not_false_eq]
      rw [if_not_false_eq]
  | true =>
      dsimp only [writeOpenPlace]
      rw [hEmp, if_not_true_eq]
      rw [if_not_true_eq]
      cases hGet : openListGet? ob.locals dst.localId with
      | none => rfl
      | some dstTy =>
          have hTyNoP := openListGet?_openBodyNoParam_local ob hNoP dst.localId
            dstTy hGet
          have hChk := checkOpenVal_noParam_congr prog hRegWf env₁ env₂ hAdt
            hAssoc v dstTy hTyNoP
          dsimp only
          rw [hChk]

theorem resolveTraitAssocSpecsAux_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (selfTy : OpenMirTy) (tr : TraitDefId) (args : List OpenMirTy)
    (hS : openMirTyNoParam selfTy = true)
    (hA : openMirTyListNoParam args = true) :
    ∀ idx rem : Nat,
      resolveTraitAssocSpecsAux prog env₁ selfTy tr args idx rem =
        resolveTraitAssocSpecsAux prog env₂ selfTy tr args idx rem
  | _, 0 => rfl
  | idx, rem + 1 => by
      unfold resolveTraitAssocSpecsAux
      have hP : openMirTyNoParam (.assocProj selfTy tr args idx) = true :=
        bool_and_eq_true hS hA
      rw [evalOpenTySpec_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc _ hP,
        resolveTraitAssocSpecsAux_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc
          selfTy tr args hS hA (idx + 1) rem]

/-- Helper for `openEvalDetStep_noParam_congr` on `.assign`. -/
theorem openEvalDetStep_assign_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (s : OpenState) (ob : OpenBody) (hNoP : openBodyNoParam ob = true)
    (frame : OpenFrameState) (restFrames : List OpenFrameState)
    (dst : OpenPlace) (rv : OpenRvalue) :
    openRvalueNoParam rv = true →
    ((if !dst.projection.isEmpty then .fault .unsupported
      else match openListGet? ob.locals dst.localId with
      | none => .fault .unsupported
      | some dstTy =>
          let dstN := normalizeOpenTy prog.traitRegistry normFuel dstTy
          match rv with
          | .use op =>
              match evalOpenOperand prog env₁ ob frame op with
              | .error k => .fault k
              | .ok (v, srcTy, f₁) =>
                  let srcN := normalizeOpenTy prog.traitRegistry normFuel srcTy
                  if !OpenMirTy.beq srcN dstN then .fault .unsupported
                  else match writeOpenPlace prog env₁ ob f₁ dst v with
                    | .error k => .fault k
                    | .ok f₂ => .step { s with frames :=
                        { f₂ with stmtIdx := frame.stmtIdx + 1 } :: restFrames }
          | .binaryOp op lhs rhs =>
              match evalOpenOperand prog env₁ ob frame lhs with
              | .error k => .fault k
              | .ok (vl, srcL, f₁) =>
                  match evalOpenOperand prog env₁ ob f₁ rhs with
                  | .error k => .fault k
                  | .ok (vr, srcR, f₂) =>
                      match OpenMirTy.toClosedMirTy? srcL,
                            OpenMirTy.toClosedMirTy? srcR,
                            OpenMirTy.toClosedMirTy? dstN,
                            evalBinOp op vl vr with
                      | some ml, some mr, some mDst, .ok resV =>
                          if !isPrimitiveReadableTy ml ||
                             !isPrimitiveReadableTy mr || !checkVal resV mDst
                          then .fault .unsupported
                          else match writeOpenPlace prog env₁ ob f₂ dst resV with
                            | .error k => .fault k
                            | .ok f₃ => .step { s with frames :=
                                { f₃ with stmtIdx := frame.stmtIdx + 1 } ::
                                  restFrames }
                      | _, _, _, .error k => .fault k
                      | _, _, _, _ => .fault .unsupported
          | .unaryOp op opnd =>
              match evalOpenOperand prog env₁ ob frame opnd with
              | .error k => .fault k
              | .ok (v, srcTy, f₁) =>
                  match OpenMirTy.toClosedMirTy? srcTy,
                        OpenMirTy.toClosedMirTy? dstN, evalUnOp op v with
                  | some mSrc, some mDst, .ok resV =>
                      if !isPrimitiveReadableTy mSrc || !checkVal resV mDst
                      then .fault .unsupported
                      else match writeOpenPlace prog env₁ ob f₁ dst resV with
                        | .error k => .fault k
                        | .ok f₂ => .step { s with frames :=
                            { f₂ with stmtIdx := frame.stmtIdx + 1 } ::
                              restFrames }
                  | _, _, .error k => .fault k
                  | _, _, _ => .fault .unsupported
          | .cast .intToInt opnd castTy =>
              let castN := normalizeOpenTy prog.traitRegistry normFuel castTy
              if !OpenMirTy.beq castN dstN then .fault .unsupported
              else match evalOpenOperand prog env₁ ob frame opnd,
                         OpenMirTy.toClosedMirTy? castN with
                | .ok (v, srcTy, f₁), some mCast =>
                    match OpenMirTy.toClosedMirTy? srcTy with
                    | some mSrc =>
                        if !isIntLikeTy mSrc then .fault .unsupported
                        else match evalIntToIntCast v mCast with
                          | .error k => .fault k
                          | .ok resV =>
                              match writeOpenPlace prog env₁ ob f₁ dst resV with
                              | .error k => .fault k
                              | .ok f₂ => .step { s with frames :=
                                  { f₂ with stmtIdx := frame.stmtIdx + 1 } ::
                                    restFrames }
                    | none => .fault .unsupported
                | .error k, _ => .fault k
                | _, none => .fault .unsupported
          | _ => .fault .unsupported : StepResult OpenState TerminalOut)) =
      ((if !dst.projection.isEmpty then .fault .unsupported
      else match openListGet? ob.locals dst.localId with
      | none => .fault .unsupported
      | some dstTy =>
          let dstN := normalizeOpenTy prog.traitRegistry normFuel dstTy
          match rv with
          | .use op =>
              match evalOpenOperand prog env₂ ob frame op with
              | .error k => .fault k
              | .ok (v, srcTy, f₁) =>
                  let srcN := normalizeOpenTy prog.traitRegistry normFuel srcTy
                  if !OpenMirTy.beq srcN dstN then .fault .unsupported
                  else match writeOpenPlace prog env₂ ob f₁ dst v with
                    | .error k => .fault k
                    | .ok f₂ => .step { s with frames :=
                        { f₂ with stmtIdx := frame.stmtIdx + 1 } :: restFrames }
          | .binaryOp op lhs rhs =>
              match evalOpenOperand prog env₂ ob frame lhs with
              | .error k => .fault k
              | .ok (vl, srcL, f₁) =>
                  match evalOpenOperand prog env₂ ob f₁ rhs with
                  | .error k => .fault k
                  | .ok (vr, srcR, f₂) =>
                      match OpenMirTy.toClosedMirTy? srcL,
                            OpenMirTy.toClosedMirTy? srcR,
                            OpenMirTy.toClosedMirTy? dstN,
                            evalBinOp op vl vr with
                      | some ml, some mr, some mDst, .ok resV =>
                          if !isPrimitiveReadableTy ml ||
                             !isPrimitiveReadableTy mr || !checkVal resV mDst
                          then .fault .unsupported
                          else match writeOpenPlace prog env₂ ob f₂ dst resV with
                            | .error k => .fault k
                            | .ok f₃ => .step { s with frames :=
                                { f₃ with stmtIdx := frame.stmtIdx + 1 } ::
                                  restFrames }
                      | _, _, _, .error k => .fault k
                      | _, _, _, _ => .fault .unsupported
          | .unaryOp op opnd =>
              match evalOpenOperand prog env₂ ob frame opnd with
              | .error k => .fault k
              | .ok (v, srcTy, f₁) =>
                  match OpenMirTy.toClosedMirTy? srcTy,
                        OpenMirTy.toClosedMirTy? dstN, evalUnOp op v with
                  | some mSrc, some mDst, .ok resV =>
                      if !isPrimitiveReadableTy mSrc || !checkVal resV mDst
                      then .fault .unsupported
                      else match writeOpenPlace prog env₂ ob f₁ dst resV with
                        | .error k => .fault k
                        | .ok f₂ => .step { s with frames :=
                            { f₂ with stmtIdx := frame.stmtIdx + 1 } ::
                              restFrames }
                  | _, _, .error k => .fault k
                  | _, _, _ => .fault .unsupported
          | .cast .intToInt opnd castTy =>
              let castN := normalizeOpenTy prog.traitRegistry normFuel castTy
              if !OpenMirTy.beq castN dstN then .fault .unsupported
              else match evalOpenOperand prog env₂ ob frame opnd,
                         OpenMirTy.toClosedMirTy? castN with
                | .ok (v, srcTy, f₁), some mCast =>
                    match OpenMirTy.toClosedMirTy? srcTy with
                    | some mSrc =>
                        if !isIntLikeTy mSrc then .fault .unsupported
                        else match evalIntToIntCast v mCast with
                          | .error k => .fault k
                          | .ok resV =>
                              match writeOpenPlace prog env₂ ob f₁ dst resV with
                              | .error k => .fault k
                              | .ok f₂ => .step { s with frames :=
                                  { f₂ with stmtIdx := frame.stmtIdx + 1 } ::
                                    restFrames }
                    | none => .fault .unsupported
                | .error k, _ => .fault k
                | _, none => .fault .unsupported
          | _ => .fault .unsupported : StepResult OpenState TerminalOut)) := by
  intro hRv
  cases hEmp : dst.projection.isEmpty with
  | false =>
      dsimp only
      rw [if_not_false_eq]
      rw [if_not_false_eq]
  | true =>
      dsimp only
      rw [if_not_true_eq]
      rw [if_not_true_eq]
      cases hLoc : openListGet? ob.locals dst.localId with
      | none => rfl
      | some dstTy =>
          dsimp only
          cases rv with
          | discriminant _ | ref _ _ | addressOf _ _ | aggregateTuple _
          | unsupported => rfl
          | «use» op =>
              dsimp only
              dsimp only [openRvalueNoParam] at hRv
              have hOp := evalOpenOperand_noParam_congr prog hRegWf env₁ env₂
                hAdt hAssoc ob frame op hRv
              rw [hOp]
              cases evalOpenOperand prog env₂ ob frame op with
              | error _ => rfl
              | ok r =>
                  dsimp only
                  cases hGuard : (!OpenMirTy.beq
                      (normalizeOpenTy prog.traitRegistry normFuel r.2.1)
                      (normalizeOpenTy prog.traitRegistry normFuel dstTy)) with
                  | true =>
                      rw [if_true_eq]
                      rw [if_true_eq]
                  | false =>
                      rw [if_false_eq]
                      rw [if_false_eq]
                      rw [writeOpenPlace_noParam_congr prog hRegWf env₁ env₂
                        hAdt hAssoc ob hNoP r.2.2 dst r.1]
          | binaryOp op lhs rhs =>
              dsimp only
              dsimp only [openRvalueNoParam] at hRv
              have hL := evalOpenOperand_noParam_congr prog hRegWf env₁ env₂
                hAdt hAssoc ob frame lhs (bool_and_left hRv)
              rw [hL]
              cases evalOpenOperand prog env₂ ob frame lhs with
              | error _ => rfl
              | ok r₁ =>
                  dsimp only
                  have hR := evalOpenOperand_noParam_congr prog hRegWf env₁ env₂
                    hAdt hAssoc ob r₁.2.2 rhs (bool_and_right hRv)
                  rw [hR]
                  cases evalOpenOperand prog env₂ ob r₁.2.2 rhs with
                  | error _ => rfl
                  | ok r₂ =>
                      dsimp only
                      refine binop_match_congr _ _ _ _ _ _ (fun resV => ?_)
                      rw [writeOpenPlace_noParam_congr prog hRegWf env₁ env₂
                        hAdt hAssoc ob hNoP r₂.2.2 dst resV]
          | unaryOp op opnd =>
              dsimp only
              dsimp only [openRvalueNoParam] at hRv
              have hOp := evalOpenOperand_noParam_congr prog hRegWf env₁ env₂
                hAdt hAssoc ob frame opnd hRv
              rw [hOp]
              cases evalOpenOperand prog env₂ ob frame opnd with
              | error _ => rfl
              | ok r₁ =>
                  dsimp only
                  refine unop_match_congr _ _ _ _ _ (fun resV => ?_)
                  rw [writeOpenPlace_noParam_congr prog hRegWf env₁ env₂
                    hAdt hAssoc ob hNoP r₁.2.2 dst resV]
          | cast kind opnd castTy =>
              cases kind with
              | unsupported | ptrToPtr | intToPtr | unsize | boxAsRef => rfl
              | intToInt =>
                  dsimp only
                  dsimp only [openRvalueNoParam] at hRv
                  cases (!OpenMirTy.beq
                      (normalizeOpenTy prog.traitRegistry normFuel castTy)
                      (normalizeOpenTy prog.traitRegistry normFuel dstTy)) with
                  | true =>
                      rw [if_true_eq]
                      rw [if_true_eq]
                  | false =>
                      rw [if_false_eq]
                      rw [if_false_eq]
                      have hOp := evalOpenOperand_noParam_congr prog hRegWf env₁
                        env₂ hAdt hAssoc ob frame opnd (bool_and_left hRv)
                      rw [hOp]
                      refine cast_match_congr _ _ _ _ (fun f₁ resV => ?_)
                      rw [writeOpenPlace_noParam_congr prog hRegWf env₁ env₂
                        hAdt hAssoc ob hNoP f₁ dst resV]

/-- `openEvalDetStep` return-terminator congruence across environments. -/
private theorem openTerm_return_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (s : OpenState) (frame : OpenFrameState)
    (restFrames : List OpenFrameState) (retV : Val) :
    FramesNoParam prog restFrames →
    (match restFrames with
    | [] => StepResult.done (TerminalOut.returned ⟨retV, s.callerMem⟩)
    | caller :: tail =>
        match frame.retDst with
        | some (dst, some retBlk, _) =>
            match openListGet? prog.bodies caller.defId with
            | some callerBody =>
                match writeOpenPlace prog env₁ callerBody caller dst retV with
                | .error k => .fault k
                | .ok caller' =>
                    .step
                      { s with
                        frames :=
                          { caller' with blockIdx := retBlk, stmtIdx := 0 } ::
                          tail }
            | none => .fault .unsupported
        | some (_, none, _) => .fault .undefined
        | none => .fault .unsupported) =
    (match restFrames with
    | [] => StepResult.done (TerminalOut.returned ⟨retV, s.callerMem⟩)
    | caller :: tail =>
        match frame.retDst with
        | some (dst, some retBlk, _) =>
            match openListGet? prog.bodies caller.defId with
            | some callerBody =>
                match writeOpenPlace prog env₂ callerBody caller dst retV with
                | .error k => .fault k
                | .ok caller' =>
                    .step
                      { s with
                        frames :=
                          { caller' with blockIdx := retBlk, stmtIdx := 0 } ::
                          tail }
            | none => .fault .unsupported
        | some (_, none, _) => .fault .undefined
        | none => .fault .unsupported) := by
  intro hRest
  cases restFrames with
  | nil => rfl
  | cons caller tail =>
      cases frame.retDst with
      | none => rfl
      | some p =>
          cases p with
          | mk dstP uwPair =>
              cases uwPair with
              | mk tgtOpt uwP =>
                  cases tgtOpt with
                  | none => rfl
                  | some retBlk =>
                      dsimp only
                      cases hCB : openListGet? prog.bodies caller.defId with
                      | none => rfl
                      | some cb =>
                          let ⟨cb0, hCB0, hNoPCB0⟩ := hRest.1
                          have hEqCB : cb = cb0 := by
                            rw [hCB] at hCB0; cases hCB0; rfl
                          subst hEqCB
                          dsimp only
                          rw [writeOpenPlace_noParam_congr prog hRegWf env₁ env₂
                            hAdt hAssoc cb hNoPCB0 caller dstP retV]

/-- `openEvalDetStep` agrees across `env₁, env₂` on any state satisfying
`FramesNoParam prog s.frames`. -/
theorem openEvalDetStep_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (s : OpenState) (hFrames : FramesNoParam prog s.frames) :
    openEvalDetStep prog env₁ s = openEvalDetStep prog env₂ s := by
  unfold openEvalDetStep openEvalDetStepAux
  cases hD : OpenProgram.toDay1? prog with
  | some _ => rfl
  | none =>
      dsimp only
      cases hFr : s.frames with
      | nil => rfl
      | cons frame restFrames =>
          dsimp only
          rw [hFr] at hFrames
          let ⟨ob0, hGet0, hNoP0⟩ := hFrames.1
          cases hB : openListGet? prog.bodies frame.defId with
          | none => rfl
          | some ob =>
              dsimp only
              have hEqOb : ob = ob0 := by
                rw [hB] at hGet0; cases hGet0; rfl
              subst hEqOb
              cases hBb : openListGet? ob.basicBlocks frame.blockIdx with
              | none => rfl
              | some bb =>
                  dsimp only
                  have hBbNoP : (bb.statements.all openStmtNoParam &&
                      openTermNoParam bb.terminator) = true := by
                    rw [← getElem?_eq_openListGet?] at hBb
                    exact all_getElem?_eq_true
                      (p := fun b : OpenBasicBlock =>
                        b.statements.all openStmtNoParam &&
                          openTermNoParam b.terminator)
                      (openBodyNoParam_parts ob hNoP0).2.2.2.2 hBb
                  cases hSt : openListGet? bb.statements frame.stmtIdx with
                  | some stmt =>
                      dsimp only
                      have hStmtNoP : openStmtNoParam stmt = true := by
                        rw [← getElem?_eq_openListGet?] at hSt
                        exact all_getElem?_eq_true (p := openStmtNoParam)
                          (bool_and_left hBbNoP) hSt
                      cases stmt with
                      | nop | storageLive _ | storageDead _ | unsupported => rfl
                      | assign dst rv =>
                          dsimp only [openStmtNoParam] at hStmtNoP
                          exact openEvalDetStep_assign_noParam_congr prog hRegWf
                            env₁ env₂ hAdt hAssoc s ob hNoP0 frame restFrames
                            dst rv (bool_and_right hStmtNoP)
                  | none =>
                      dsimp only
                      cases hEnd : Nat.beq frame.stmtIdx bb.statements.length
                        with
                      | false =>
                          rw [if_not_false_eq]
                          rw [if_not_false_eq]
                      | true =>
                          rw [if_not_true_eq]
                          rw [if_not_true_eq]
                          have hTermNoP := bool_and_right hBbNoP
                          cases hTerm : bb.terminator with
                          | goto _ | unreachable | call _ _ _ _ _ _
                          | traitCall _ _ _ _ _ _ _ _ | unsupported => rfl
                          | return_ =>
                              dsimp only
                              cases hCl : bb.cleanup with
                              | true =>
                                  rw [if_true_eq]
                                  rw [if_true_eq]
                              | false =>
                                  rw [if_false_eq]
                                  rw [if_false_eq]
                                  cases Trusted.MirSemantics.getElem?
                                      frame.locals 0 with
                                  | none => rfl
                                  | some sl =>
                                      cases sl with
                                      | dead | partialTuple _ | indirect _ => rfl
                                      | immediate opt =>
                                          cases opt with
                                          | none => rfl
                                          | some retV =>
                                              dsimp only
                                              exact
                                                openTerm_return_noParam_congr
                                                  prog hRegWf env₁ env₂ hAdt
                                                  hAssoc s frame restFrames
                                                  retV hFrames.2
                          | unwindResume => rfl
                          | switchInt discr tgts =>
                              dsimp only [openTermNoParam] at hTermNoP
                              rw [hTerm] at hTermNoP
                              dsimp only
                              rw [evalOpenOperand_noParam_congr prog hRegWf env₁
                                env₂ hAdt hAssoc ob frame discr hTermNoP]
                          | assert cond exp msg tgt uw =>
                              dsimp only [openTermNoParam] at hTermNoP
                              rw [hTerm] at hTermNoP
                              dsimp only
                              rw [evalOpenOperand_noParam_congr prog hRegWf env₁
                                env₂ hAdt hAssoc ob frame cond hTermNoP]

/-- `openInitState` produces `FramesNoParam` when the entry body satisfies
`openBodyNoParam`. -/
theorem openInitState_framesNoParam (prog : OpenProgram) (env : OpenExecEnv)
    (q : Query) (s₀ : OpenState)
    (hEntry : ∃ b, openListGet? prog.bodies prog.entryDefId = some b ∧
      openBodyNoParam b = true)
    (hInit : openInitState prog env q = .ok s₀) :
    FramesNoParam prog s₀.frames := by
  unfold openInitState openInitStateAux at hInit
  revert hInit
  cases hD : OpenProgram.toDay1? prog with
  | some day1Prog =>
      intro hInit
      dsimp only at hInit
      revert hInit
      cases hIS : initState day1Prog q with
      | error _ => intro hInit; cases hInit
      | ok ds =>
          intro hInit
          cases hInit
          unfold initState at hIS
          have hIS := (ite_err_ok hIS).2
          have hIS := (ite_err_ok hIS).2
          revert hIS
          cases hB : Trusted.MirSemantics.getElem? day1Prog.bodies
              day1Prog.entryDefId with
          | none =>
              intro hIS
              dsimp only at hIS
              cases hIS
          | some body =>
              intro hIS
              dsimp only at hIS
              have hIS := (ite_err_ok hIS).2
              have hIS := (ite_err_ok hIS).2
              have hIS := (ite_err_ok hIS).2
              have hIS := (ite_err_ok hIS).2
              have hIS := (ite_err_ok hIS).2
              have hIS := (ite_err_ok hIS).2
              have hIS := (ite_err_ok hIS).2
              have hIS := (ite_err_ok hIS).2
              have hIS := (ite_err_ok hIS).2
              have hIS := (ite_err_ok hIS).2
              cases hIS
              have hEntryId : day1Prog.entryDefId = prog.entryDefId := by
                unfold OpenProgram.toDay1? at hD
                revert hD
                cases hL : OpenProgram.toDay1List? prog.bodies with
                | none => intro hD; cases hD
                | some bs => intro hD; cases hD; rfl
              change FramesNoParam prog
                [{ defId := day1Prog.entryDefId, blockIdx := 0, stmtIdx := 0,
                   locals := _, retDst := none }]
              rw [hEntryId]
              exact ⟨hEntry, True.intro⟩
  | none =>
      intro hInit
      dsimp only at hInit
      have hInit := (ite_err_ok hInit).2
      revert hInit
      cases hB : openListGet? prog.bodies prog.entryDefId with
      | none => intro hInit; cases hInit
      | some ob =>
          intro hInit
          dsimp only at hInit
          have hInit := (ite_err_ok hInit).2
          revert hInit
          cases hLoc : initOpenLocals prog env ob q.args with
          | none => intro hInit; cases hInit
          | some ls =>
              intro hInit
              cases hInit
              exact ⟨hEntry, True.intro⟩

/-- Whether a Day-1 terminator is `.call` or `.sysrootCall` (the per-block test
inside `bodyHasAnyCall`). -/
private noncomputable def day1TermIsCall (t : TerminatorKind) : Bool :=
  match t with
  | .call _ _ _ _ _ | .sysrootCall _ _ _ _ _ => true
  | _ => false

private theorem openTerm_toDay1_noCall (t : OpenTerminatorKind)
    (dt : TerminatorKind) (h : OpenTerminatorKind.toDay1? t = some dt) :
    day1TermIsCall dt = false := by
  cases t with
  | goto _ =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      injection h with h; subst h; rfl
  | switchInt d tgts =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      revert h
      cases hd : OpenOperand.toDay1? d with
      | none => intro h; cases h
      | some _ => intro h; injection h with h; subst h; rfl
  | return_ =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      injection h with h; subst h; rfl
  | unreachable =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      injection h with h; subst h; rfl
  | unwindResume =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      injection h with h; subst h; rfl
  | assert cond _ _ _ _ =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      revert h
      cases hc : OpenOperand.toDay1? cond with
      | none => intro h; cases h
      | some _ => intro h; injection h with h; subst h; rfl
  | call _ _ _ _ _ _ =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      cases h
  | traitCall _ _ _ _ _ _ _ _ =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      cases h
  | unsupported =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      injection h with h; subst h; rfl

private theorem openBlocks_toDay1_noCall :
    ∀ (obs : List OpenBasicBlock) (bs : List BasicBlock),
      OpenBasicBlock.toDay1List? obs = some bs →
      bs.any (fun b =>
        match b.terminator with
        | .call _ _ _ _ _ | .sysrootCall _ _ _ _ _ => true
        | _ => false) = false
  | [], bs, h => by
      dsimp only [OpenBasicBlock.toDay1List?] at h
      injection h with h; subst h; rfl
  | ob :: rest, bs, h => by
      dsimp only [OpenBasicBlock.toDay1List?] at h
      cases hb : OpenBasicBlock.toDay1? ob with
      | none => rw [hb] at h; cases h
      | some db =>
          cases hr : OpenBasicBlock.toDay1List? rest with
          | none => rw [hb, hr] at h; cases h
          | some drest =>
              rw [hb, hr] at h
              injection h with h; subst h
              have hRest := openBlocks_toDay1_noCall rest drest hr
              unfold OpenBasicBlock.toDay1? at hb
              cases hs : OpenStatementKind.toDay1List? ob.statements with
              | none => rw [hs] at hb; cases hb
              | some stmts =>
                  cases ht : OpenTerminatorKind.toDay1? ob.terminator with
                  | none => rw [hs, ht] at hb; cases hb
                  | some term =>
                      rw [hs, ht] at hb
                      injection hb with hb; subst hb
                      have hT := openTerm_toDay1_noCall ob.terminator term ht
                      unfold List.any
                      dsimp only
                      change (day1TermIsCall term || drest.any _) = false
                      rw [hT, Bool.false_or]
                      exact hRest

theorem ErasureInternal.openBody_toDay1_noCall (ob : OpenBody) (b : Body)
    (h : OpenBody.toDay1? ob = some b) : bodyHasAnyCall b = false := by
  unfold OpenBody.toDay1? at h
  cases hl : OpenMirTy.toClosedMirTyList? ob.locals with
  | none => rw [hl] at h; cases h
  | some dLocals =>
      cases hbs : OpenBasicBlock.toDay1List? ob.basicBlocks with
      | none => rw [hl, hbs] at h; cases h
      | some dBlocks =>
          rw [hl, hbs] at h
          injection h with h; subst h
          unfold bodyHasAnyCall
          exact openBlocks_toDay1_noCall ob.basicBlocks dBlocks hbs

private theorem openProgList_toDay1_noCall :
    ∀ (obs : List OpenBody) (bs : List Body),
      OpenProgram.toDay1List? obs = some bs →
      bs.all (fun b => !bodyHasAnyCall b) = true
  | [], bs, h => by
      dsimp only [OpenProgram.toDay1List?] at h
      injection h with h; subst h; rfl
  | ob :: rest, bs, h => by
      dsimp only [OpenProgram.toDay1List?] at h
      cases hb : OpenBody.toDay1? ob with
      | none => rw [hb] at h; cases h
      | some db =>
          cases hr : OpenProgram.toDay1List? rest with
          | none => rw [hb, hr] at h; cases h
          | some drest =>
              rw [hb, hr] at h
              injection h with h; subst h
              unfold List.all
              dsimp only
              rw [openBody_toDay1_noCall ob db hb, Bool.not_false,
                Bool.true_and]
              exact openProgList_toDay1_noCall rest drest hr

/-- Every Day-1 program produced by `OpenProgram.toDay1?` is call-free. -/
theorem toDay1?_noCall (prog : OpenProgram) (p : Program)
    (h : OpenProgram.toDay1? prog = some p) :
    p.bodies.all (fun b => !bodyHasAnyCall b) = true := by
  unfold OpenProgram.toDay1? at h
  revert h
  cases hl : OpenProgram.toDay1List? prog.bodies with
  | none => intro h; cases h
  | some bs =>
      intro h
      injection h with h; subst h
      exact openProgList_toDay1_noCall prog.bodies bs hl

private theorem bodies_all_noCall_getElem? :
    ∀ (bodies : List Body) (defId : DefId) (b : Body),
      bodies.all (fun b => !bodyHasAnyCall b) = true →
      Trusted.MirSemantics.getElem? bodies defId = some b →
      bodyHasAnyCall b = false
  | [], _, _, _, hb => by cases hb
  | b0 :: rest, defId, b, hAll, hb => by
      unfold List.all at hAll
      dsimp only at hAll
      revert hAll
      cases h0 : bodyHasAnyCall b0 with
      | true =>
          intro hAll; rw [Bool.not_true, Bool.false_and] at hAll; cases hAll
      | false =>
          intro hAll; rw [Bool.not_false, Bool.true_and] at hAll
          cases defId with
          | zero =>
              dsimp only [Trusted.MirSemantics.getElem?] at hb
              injection hb with hb; subst hb; exact h0
          | succ k =>
              dsimp only [Trusted.MirSemantics.getElem?] at hb
              exact bodies_all_noCall_getElem? rest k b hAll hb

/-- In a call-free program, every frame's active body (including a pinned
`sysrootNumBody`) is call-free. -/
theorem activeFrameBody_noCall (p : Program) (f : FrameState)
    (hAll : p.bodies.all (fun b => !bodyHasAnyCall b) = true) :
    ∀ b, activeFrameBody p f = some b → bodyHasAnyCall b = false := by
  intro b hb
  unfold activeFrameBody at hb
  revert hb
  cases hs : f.sysrootOp? with
  | some op =>
      intro hb
      injection hb with hb; subst hb
      unfold bodyHasAnyCall
      cases op with
      | mk kind _ _ => cases kind <;> rfl
  | none =>
      intro hb
      exact bodies_all_noCall_getElem? p.bodies f.defId b hAll hb

private theorem basicBlocks_noCall_term_aux
    {bbs : List BasicBlock} {blk : BasicBlockId} {bb : BasicBlock}
    (hNo : bbs.any (fun b =>
      match b.terminator with
      | .call _ _ _ _ _ | .sysrootCall _ _ _ _ _ => true
      | _ => false) = false)
    (hBb : Trusted.MirSemantics.getElem? bbs blk = some bb) :
    (match bb.terminator with
     | .call _ _ _ _ _ | .sysrootCall _ _ _ _ _ => true
     | _ => false) = false := by
  induction bbs generalizing blk with
  | nil => cases hBb
  | cons b rest ih =>
    unfold List.any at hNo
    dsimp only at hNo
    cases hOr : (match b.terminator with
      | .call _ _ _ _ _ | .sysrootCall _ _ _ _ _ => true
      | _ => false)
    · rw [hOr, Bool.false_or] at hNo
      cases blk with
      | zero =>
        injection hBb with hEq; subst hEq; exact hOr
      | succ blk' =>
        exact ih hNo hBb
    · rw [hOr, Bool.true_or] at hNo
      cases hNo

/-- A basic block of a call-free body (`bodyHasAnyCall body = false`) never
ends in `.call` or `.sysrootCall`. -/
theorem basicBlocks_noCall_term {body : Body} {blk : BasicBlockId}
    {bb : BasicBlock} (hNo : bodyHasAnyCall body = false)
    (hBb : Trusted.MirSemantics.getElem? body.basicBlocks blk = some bb) :
    (match bb.terminator with
     | .call _ _ _ _ _ | .sysrootCall _ _ _ _ _ => true
     | _ => false) = false := by
  unfold bodyHasAnyCall at hNo
  exact basicBlocks_noCall_term_aux hNo hBb

/-- Day-1 `evalStep` on a singleton frame whose active body is call-free
preserves the active `defId` and `sysrootOp?` whenever it steps. -/
theorem evalStep_single_preserves_defId (p : Program) (df : FrameState)
    (mem : MemoryState) (cm : CallerMemory) (next : State)
    (hNoCall : ∀ b, activeFrameBody p df = some b → bodyHasAnyCall b = false)
    (h : evalStep p 0 { frames := [df], callerMem := cm, mem := mem } =
      .step next) :
    ∃ df', next.frames = [df'] ∧ df'.defId = df.defId ∧
      df'.sysrootOp? = df.sysrootOp? := by
  unfold evalStep at h
  dsimp only at h
  revert h
  cases hB : activeFrameBody p df with
  | none => intro h; cases h
  | some body =>
      intro h
      dsimp only at h
      revert h
      cases hBb : Trusted.MirSemantics.getElem? body.basicBlocks df.blockIdx with
      | none => intro h; cases h
      | some bb =>
          intro h
          dsimp only at h
          revert h
          cases hSt : Trusted.MirSemantics.getElem? bb.statements df.stmtIdx
              with
          | some stmt =>
              intro h
              dsimp only [attachCallers] at h
              unfold evalStatement at h
              cases stmt with
              | nop => cases h; exact ⟨_, rfl, rfl, rfl⟩
              | storageLive lid =>
                  dsimp only at h
                  revert h
                  cases h1 : Trusted.MirSemantics.getElem? body.locals lid with
                  | none => intro h; cases h
                  | some lty =>
                      intro h
                      dsimp only at h
                      revert h
                      cases h2 : Trusted.MirSemantics.getElem? df.locals lid
                        with
                      | none => intro h; cases h
                      | some _ =>
                          intro h
                          dsimp only at h
                          revert h
                          cases h3 : setElem? df.locals lid
                              (liveUninitSlot lty) with
                          | none => intro h; cases h
                          | some _ =>
                              intro h
                              dsimp only at h
                              revert h
                              cases h4 : deallocateLocal mem _ with
                              | error _ => intro h; cases h
                              | ok _ =>
                                  intro h
                                  cases h; exact ⟨_, rfl, rfl, rfl⟩
              | storageDead lid =>
                  dsimp only at h
                  have h := ite_fault_step h
                  revert h
                  cases h1 : Trusted.MirSemantics.getElem? df.locals lid with
                  | none => intro h; cases h
                  | some _ =>
                      intro h
                      dsimp only at h
                      revert h
                      cases h2 : setElem? df.locals lid .dead with
                      | none => intro h; cases h
                      | some _ =>
                          intro h
                          dsimp only at h
                          revert h
                          cases h3 : deallocateLocal mem _ with
                          | error _ => intro h; cases h
                          | ok _ => intro h; cases h; exact ⟨_, rfl, rfl, rfl⟩
              | assign dst rv =>
                  dsimp only at h
                  have h := ite_fault_step h
                  revert h
                  cases h1 : Trusted.MirSemantics.getElem? body.locals
                      dst.localId with
                  | none => intro h; cases h
                  | some dstTy =>
                      intro h
                      dsimp only at h
                      revert h
                      cases h2 : evalRvalue body.locals df.locals mem dstTy rv
                        with
                      | error _ => intro h; cases h
                      | ok r2 =>
                          intro h
                          dsimp only at h
                          revert h
                          cases h3 : writePlace r2.2.1 r2.2.2 dst.localId dstTy
                              r2.1 with
                          | error _ => intro h; cases h
                          | ok r3 => intro h; cases h; exact ⟨_, rfl, rfl, rfl⟩
              | unsupported => cases h
          | none =>
              intro h
              dsimp only at h
              have h := ite_step_fault_false h
              unfold evalTerminator at h
              revert h
              cases hTerm : bb.terminator with
              | goto tgt =>
                  intro h
                  dsimp only [attachCallers] at h
                  unfold jumpToBlock at h
                  cases h; exact ⟨_, rfl, rfl, rfl⟩
              | switchInt discr tgts =>
                  intro h
                  dsimp only [attachCallers] at h
                  revert h
                  cases h1 : evalPrimitiveOperand body.locals df.locals mem
                      discr with
                  | error _ => intro h; cases h
                  | ok r1 =>
                      intro h
                      dsimp only at h
                      revert h
                      cases hDv : r1.1 with
                      | scalar sv =>
                          intro h; dsimp only at h
                          revert h
                          cases h2 : evalSwitchBranches sv.width sv.bits
                              tgts.otherwise tgts.branches with
                          | error _ => intro h; cases h
                          | ok _ =>
                              intro h; dsimp only at h
                              unfold jumpToBlock at h
                              cases h; exact ⟨_, rfl, rfl, rfl⟩
                      | bool b =>
                          intro h; dsimp only at h
                          revert h
                          cases h2 : evalBoolSwitchBranches b tgts.otherwise
                              tgts.branches with
                          | error _ => intro h; cases h
                          | ok _ =>
                              intro h; dsimp only at h
                              unfold jumpToBlock at h
                              cases h; exact ⟨_, rfl, rfl, rfl⟩
                      | char c =>
                          intro h; dsimp only at h
                          revert h
                          cases h2 : evalCharSwitchBranches c tgts.otherwise
                              tgts.branches with
                          | error _ => intro h; cases h
                          | ok _ =>
                              intro h; dsimp only at h
                              unfold jumpToBlock at h
                              cases h; exact ⟨_, rfl, rfl, rfl⟩
                      | unit | enumVal _ _ | ordering _ | tuple _
                      | bytes _ | ptr _ | slicePtr _ _ | rangeTo _
                      | rangeFrom _ | array _ | optionVal _ | range _ _
                      | vec _ _ _ | boxPtr _ _ =>
                          intro h; dsimp only at h
                          revert h
                          cases hBr : tgts.branches with
                          | nil =>
                              intro h
                              unfold jumpToBlock at h
                              cases h; exact ⟨_, rfl, rfl, rfl⟩
                          | cons _ _ =>
                              intro h; cases h
              | return_ =>
                  intro h
                  dsimp only [attachCallers] at h
                  have h := ite_fault_step h
                  revert h
                  cases h1 : Trusted.MirSemantics.getElem? df.locals 0 with
                  | none => intro h; cases h
                  | some sl =>
                      intro h
                      cases sl with
                      | dead => cases h
                      | partialTuple _ => cases h
                      | immediate opt =>
                          cases opt with
                          | none => cases h
                          | some _ => cases h
                      | indirect mp =>
                          revert h
                          cases h2 : Trusted.MirSemantics.getElem? body.locals 0
                            with
                          | none => intro h; cases h
                          | some rty =>
                              intro h
                              dsimp only at h
                              revert h
                              cases h3 : loadIndirect mem rty mp with
                              | error _ => intro h; cases h
                              | ok opt =>
                                  intro h
                                  cases opt <;> cases h
              | call _ _ _ _ _ | sysrootCall _ _ _ _ _ =>
                  intro h
                  have hc := basicBlocks_noCall_term (hNoCall body hB) hBb
                  rw [hTerm] at hc; cases hc
              | assert cond expected msg target unwind =>
                  intro h
                  dsimp only [attachCallers] at h
                  revert h
                  cases hOp : evalPrimitiveOperand body.locals df.locals mem cond with
                  | error _ => intro h; cases h
                  | ok res =>
                      intro h
                      cases res with
                      | mk cv rest =>
                          cases rest with
                          | mk l₁ m₁ =>
                              dsimp only at h
                              cases cv with
                              | bool b =>
                                  dsimp only at h
                                  cases hEq : (b == expected) with
                                  | true =>
                                      rw [ite_cond_true hEq] at h
                                      unfold jumpToBlock at h
                                      cases h
                                      exact ⟨_, rfl, rfl, rfl⟩
                                  | false =>
                                      rw [ite_cond_false hEq] at h
                                      have hNe : ∀ (m : AssertKind) (ps : PanicStrategy)
                                          (uw : UnwindAction) (c : CallerMemory)
                                          (lh : Bool) (st : State),
                                          evalAssertFailure m ps uw c lh ≠ .step st := by
                                        intro m ps uw c lh st hEq'
                                        cases m with
                                        | misalignedPtrDeref | nullPtrDeref | overflowNeg
                                        | unsupported => cases hEq'
                                        | boundsCheck | divByZero | remByZero =>
                                            cases lh <;> cases ps <;> cases uw <;> cases hEq'
                                        | overflow op =>
                                            cases op <;>
                                              (first
                                                | cases hEq'
                                                | (cases lh <;> cases ps <;> cases uw <;>
                                                   cases hEq'))
                                      exact False.elim (hNe _ _ _ _ _ _ h)
                              | scalar _ | char _ | unit | enumVal _ _ | tuple _ | ptr _
                              | slicePtr _ _ | rangeTo _ | rangeFrom _ | bytes _
                              | array _ | ordering _ | range _ _ | boxPtr _ _
                              | vec _ _ _ => cases h
                              | optionVal optV => cases optV <;> (cases h)
              | unreachable | unwindResume
              | coreCall _ _ _ _ _ | unsupported | callNe _ _ _ _ _
              | drop _ _ _ =>
                  intro h; dsimp only [attachCallers] at h; cases h

/-- `evalOpenOperand` preserves `frame.defId`. -/
theorem evalOpenOperand_preserves_defId (prog : OpenProgram) (env : OpenExecEnv)
    (ob : OpenBody) (frame : OpenFrameState) (op : OpenOperand)
    (v : Val) (ty : OpenMirTy) (f' : OpenFrameState)
    (h : evalOpenOperand prog env ob frame op = .ok (v, ty, f')) :
    f'.defId = frame.defId := by
  cases op with
  | copy p =>
      dsimp only [evalOpenOperand] at h
      revert h
      cases h1 : openListGet? ob.locals p.localId with
      | none => intro h; cases h
      | some ty =>
          intro h
          revert h
          cases h2 : Trusted.MirSemantics.getElem? frame.locals p.localId with
          | none => intro h; cases h
          | some sl =>
              intro h
              cases sl with
              | dead => cases h
              | partialTuple _ => cases h
              | indirect _ => cases h
              | immediate opt =>
                  revert h
                  cases hEmp : (!p.projection.isEmpty) with
                  | true => intro h; cases h
                  | false =>
                      intro h
                      cases opt with
                      | none => cases h
                      | some _ => cases h; rfl
  | move p =>
      dsimp only [evalOpenOperand] at h
      revert h
      cases h1 : openListGet? ob.locals p.localId with
      | none => intro h; cases h
      | some ty₁ =>
          intro h
          revert h
          cases h2 : Trusted.MirSemantics.getElem? frame.locals p.localId with
          | none => intro h; cases h
          | some sl =>
              intro h
              cases sl with
              | dead => cases h
              | partialTuple _ => cases h
              | indirect _ => cases h
              | immediate opt =>
                  dsimp only at h
                  revert h
                  cases hEmp : (!p.projection.isEmpty) with
                  | true => intro h; rw [if_true_eq] at h; cases h
                  | false =>
                      intro h; rw [if_false_eq] at h
                      cases opt with
                      | none => cases h
                      | some _ =>
                          revert h
                          cases h3 : setElem? frame.locals p.localId
                              (openLiveUninitSlot prog ty₁) with
                          | none => intro h; cases h
                          | some ls' => intro h; cases h; rfl
  | constant c =>
      cases hCl : OpenMirTy.toClosedMirTy? c.ty with
      | some mty =>
          dsimp only [evalOpenOperand] at h
          rw [hCl] at h
          dsimp only at h
          revert h
          cases hEv : evalConstLit mty c.lit with
          | error _ => intro h; cases h
          | ok _ => intro h; cases h; rfl
      | none =>
          cases hLit : c.lit with
          | scalar _ | rodataBytes _ | rodataRef _ _ _ _ =>
              dsimp only [evalOpenOperand] at h
              rw [hCl, hLit] at h
              cases h
          | zeroSized =>
              dsimp only [evalOpenOperand] at h
              rw [hCl, hLit] at h
              dsimp only at h
              revert h
              cases hE : evalOpenTySpec prog.traitRegistry normFuel
                  env.typeSpecs c.ty with
              | none => intro h; cases h
              | some sp =>
                  intro h
                  dsimp only at h
                  have hOk := except_ite_ok h
                  cases hOk; rfl

/-- `evalOpenOperands` preserves `frame.defId`. -/
theorem evalOpenOperands_preserves_defId (prog : OpenProgram)
    (env : OpenExecEnv) (ob : OpenBody) :
    ∀ (ops : List OpenOperand) (frame : OpenFrameState) (vs : List Val)
      (f' : OpenFrameState),
      evalOpenOperands prog env ob frame ops = .ok (vs, f') →
      f'.defId = frame.defId
  | [], frame, vs, f', h => by cases h; rfl
  | op :: ops, frame, vs, f', h => by
      unfold evalOpenOperands at h
      revert h
      cases h1 : evalOpenOperand prog env ob frame op with
      | error _ => intro h; cases h
      | ok r₁ =>
          intro h
          dsimp only at h
          revert h
          cases h2 : evalOpenOperands prog env ob r₁.2.2 ops with
          | error _ => intro h; cases h
          | ok r₂ =>
              intro h
              have hd1 := evalOpenOperand_preserves_defId prog env ob frame op
                r₁.1 r₁.2.1 r₁.2.2 h1
              have hd2 := evalOpenOperands_preserves_defId prog env ob ops
                r₁.2.2 r₂.1 r₂.2 h2
              cases h
              exact Eq.trans hd2 hd1

/-- `writeOpenPlace` preserves `frame.defId`. -/
theorem writeOpenPlace_preserves_defId (prog : OpenProgram) (env : OpenExecEnv)
    (ob : OpenBody) (frame : OpenFrameState) (dst : OpenPlace) (v : Val)
    (f' : OpenFrameState)
    (h : writeOpenPlace prog env ob frame dst v = .ok f') :
    f'.defId = frame.defId := by
  cases hEmp : dst.projection.isEmpty with
  | false =>
      unfold writeOpenPlace at h
      rw [hEmp, if_not_false_eq] at h
      cases h
  | true =>
      unfold writeOpenPlace at h
      rw [hEmp, if_not_true_eq] at h
      revert h
      cases hGet : openListGet? ob.locals dst.localId with
      | none => intro h; cases h
      | some dstTy =>
          intro h
          dsimp only at h
          revert h
          cases hChk : (!checkOpenVal prog env v dstTy) with
          | true => intro h; cases h
          | false =>
              intro h
              revert h
              cases hLoc : Trusted.MirSemantics.getElem? frame.locals dst.localId
                with
              | none => intro h; cases h
              | some sl =>
                  intro h
                  cases sl with
                  | dead | partialTuple _ | indirect _ => cases h
                  | immediate _ =>
                      revert h
                      cases hSet : setElem? frame.locals dst.localId
                          (.immediate (some v)) with
                      | none => intro h; cases h
                      | some ls' => intro h; cases h; rfl

/-- `openUnwindWith` preserves `FramesNoParam prog`. -/
theorem openUnwindWith_preserves_framesNoParam (prog : OpenProgram) :
    ∀ (restFrames : List OpenFrameState) (s : OpenState) (cm : CallerMemory)
      (uw : UnwindAction) (cf? : Option OpenFrameState) (s' : OpenState),
      FramesNoParam prog restFrames →
      (∀ cf, cf? = some cf → ∃ b : OpenBody,
        openListGet? prog.bodies cf.defId = some b ∧
        openBodyNoParam b = true) →
      openUnwindWith s cm restFrames uw cf? = .step s' →
      FramesNoParam prog s'.frames
  | [], s, cm, uw, cf?, s', hRest, hCf, hStep => by
      unfold openUnwindWith at hStep
      cases uw with
      | continue_ | unreachable | terminate => cases hStep
      | cleanup blk =>
          cases cf? with
          | none => cases hStep
          | some f =>
              cases hStep
              exact ⟨hCf f rfl, hRest⟩
  | caller :: tail, s, cm, uw, cf?, s', hRest, hCf, hStep => by
      unfold openUnwindWith at hStep
      cases uw with
      | continue_ =>
          dsimp only at hStep
          revert hStep
          cases hRet : caller.retDst with
          | none => intro hStep; cases hStep
          | some p =>
              intro hStep
              exact openUnwindWith_preserves_framesNoParam prog tail
                { s with callerMem := cm } cm p.2.2 none s' hRest.2
                (fun _ h => by cases h) hStep
      | unreachable | terminate => cases hStep
      | cleanup blk =>
          cases cf? with
          | some f =>
              cases hStep
              exact ⟨hCf f rfl, hRest⟩
          | none =>
              cases hStep
              exact hRest

private theorem openReturn_preserves_framesNoParam (prog : OpenProgram)
    (env : OpenExecEnv) (s : OpenState) (frame : OpenFrameState) (retV : Val)
    (restFrames : List OpenFrameState) (hRest : FramesNoParam prog restFrames)
    (s' : OpenState)
    (hStep : (match restFrames with
      | [] => StepResult.done (TerminalOut.returned ⟨retV, s.callerMem⟩)
      | caller :: tail =>
          match frame.retDst with
          | some (dst, some retBlk, _) =>
              match openListGet? prog.bodies caller.defId with
              | some callerBody =>
                  match writeOpenPlace prog env callerBody caller dst retV with
                  | .error k => .fault k
                  | .ok caller' =>
                      .step
                        { s with
                          frames :=
                            { caller' with blockIdx := retBlk, stmtIdx := 0 } ::
                            tail }
              | none => .fault .unsupported
          | some (_, none, _) => .fault .undefined
          | none => .fault .unsupported) = .step s') :
    FramesNoParam prog s'.frames := by
  cases restFrames with
  | nil => cases hStep
  | cons caller tail =>
      cases hRet : frame.retDst with
      | none => rw [hRet] at hStep; cases hStep
      | some p =>
          cases p with
          | mk dstSnd uwPair =>
              cases uwPair with
              | mk tgtOpt uwSnd =>
                  rw [hRet] at hStep
                  dsimp only at hStep
                  cases tgtOpt with
                  | none => cases hStep
                  | some _ =>
                      revert hStep
                      cases h4 : openListGet? prog.bodies caller.defId with
                      | none => intro hStep; cases hStep
                      | some cb =>
                          intro hStep
                          dsimp only at hStep
                          revert hStep
                          cases h5 : writeOpenPlace prog env cb caller dstSnd
                              retV with
                          | error _ => intro hStep; cases hStep
                          | ok c' =>
                              intro hStep
                              cases hStep
                              have hc := writeOpenPlace_preserves_defId prog env
                                cb caller dstSnd retV c' h5
                              refine ⟨?_, hRest.2⟩
                              change ∃ b,
                                openListGet? prog.bodies c'.defId = some b ∧
                                  openBodyNoParam b = true
                              rw [hc]
                              exact hRest.1

/-- `openEvalDetStep` preserves `FramesNoParam` whenever it steps. -/
theorem openEvalDetStep_preserves_framesNoParam (prog : OpenProgram)
    (env : OpenExecEnv) (s s' : OpenState)
    (hFrames : FramesNoParam prog s.frames)
    (hStep : openEvalDetStep prog env s = .step s') :
    FramesNoParam prog s'.frames := by
  unfold openEvalDetStep openEvalDetStepAux at hStep
  revert hStep
  cases hD : OpenProgram.toDay1? prog with
  | some day1Prog =>
      intro hStep
      dsimp only at hStep
      cases hSf : s.frames with
      | nil =>
          unfold OpenState.toState evalStep at hStep
          rw [hSf] at hStep
          cases hStep
      | cons of_ rt =>
          cases rt with
          | cons _ _ =>
              unfold OpenState.toState evalStep at hStep
              rw [hSf] at hStep
              cases hStep
          | nil =>
              rw [hSf] at hFrames hStep
              dsimp only at hStep
              have hStep' :
                  liftStepResult
                      (evalStep day1Prog 0
                        { frames := [OpenFrameState.toFrameState of_],
                          callerMem := s.callerMem, mem := s.mem }) =
                    .step s' := by
                change liftStepResult (evalStep day1Prog 0 (OpenState.toState s)) =
                  .step s' at hStep
                unfold OpenState.toState at hStep
                rw [hSf] at hStep
                exact hStep
              revert hStep'
              cases hEval : evalStep day1Prog 0
                  { frames := [OpenFrameState.toFrameState of_],
                    callerMem := s.callerMem, mem := s.mem } with
              | done _ => intro hStep'; cases hStep'
              | fault _ => intro hStep'; cases hStep'
              | step next =>
                  intro hStep'
                  cases hStep'
                  let ⟨df', hNextFr, hDefEq, _⟩ :=
                    evalStep_single_preserves_defId day1Prog
                      (OpenFrameState.toFrameState of_) s.mem s.callerMem next
                      (activeFrameBody_noCall day1Prog _
                        (toDay1?_noCall prog day1Prog hD))
                      hEval
                  change FramesNoParam prog
                    (next.frames.map OpenFrameState.ofFrameState)
                  rw [hNextFr]
                  dsimp only [List.map]
                  refine ⟨?_, True.intro⟩
                  change ∃ b, openListGet? prog.bodies df'.defId = some b ∧
                    openBodyNoParam b = true
                  rw [hDefEq]
                  exact hFrames.1
  | none =>
      intro hStep
      dsimp only at hStep
      cases hFr : s.frames with
      | nil => rw [hFr] at hStep; cases hStep
      | cons frame restFrames =>
          rw [hFr] at hFrames hStep
          dsimp only at hStep
          revert hStep
          cases hB : openListGet? prog.bodies frame.defId with
          | none => intro hStep; cases hStep
          | some ob =>
              intro hStep
              dsimp only at hStep
              revert hStep
              cases hBb : openListGet? ob.basicBlocks frame.blockIdx with
              | none => intro hStep; cases hStep
              | some bb =>
                  intro hStep
                  dsimp only at hStep
                  revert hStep
                  cases hSt : openListGet? bb.statements frame.stmtIdx with
                  | some stmt =>
                      intro hStep
                      dsimp only at hStep
                      cases stmt with
                      | nop => cases hStep; exact hFrames
                      | storageLive lid =>
                          dsimp only at hStep
                          revert hStep
                          cases h1 : openListGet? ob.locals lid with
                          | none => intro hStep; cases hStep
                          | some ty =>
                              intro hStep
                              revert hStep
                              cases h2 : Trusted.MirSemantics.getElem?
                                  frame.locals lid with
                              | none => intro hStep; cases hStep
                              | some old =>
                                  intro hStep
                                  dsimp only at hStep
                                  revert hStep
                                  cases h3 : setElem? frame.locals lid
                                      (openLiveUninitSlot prog ty) with
                                  | none => intro hStep; cases hStep
                                  | some ls' =>
                                      intro hStep
                                      revert hStep
                                      cases h4 : deallocateLocal s.mem old with
                                      | error _ => intro hStep; cases hStep
                                      | ok mem' =>
                                          intro hStep
                                          cases hStep; exact hFrames
                      | storageDead lid =>
                          dsimp only at hStep
                          have hStep := ite_fault_step hStep
                          revert hStep
                          cases h2 : Trusted.MirSemantics.getElem? frame.locals
                              lid with
                          | none => intro hStep; cases hStep
                          | some old =>
                              intro hStep
                              dsimp only at hStep
                              revert hStep
                              cases h3 : setElem? frame.locals lid .dead with
                              | none => intro hStep; cases hStep
                              | some ls' =>
                                  intro hStep
                                  revert hStep
                                  cases h4 : deallocateLocal s.mem old with
                                  | error _ => intro hStep; cases hStep
                                  | ok mem' =>
                                      intro hStep
                                      cases hStep; exact hFrames
                      | assign dst rv =>
                          dsimp only at hStep
                          have hStep := ite_fault_step hStep
                          revert hStep
                          cases h2 : openListGet? ob.locals dst.localId with
                          | none => intro hStep; cases hStep
                          | some dstTy =>
                              intro hStep
                              cases rv with
                              | discriminant _ | ref _ _ | addressOf _ _
                              | aggregateTuple _ | unsupported => cases hStep
                              | «use» op =>
                                  dsimp only at hStep
                                  revert hStep
                                  cases h3 : evalOpenOperand prog env ob frame op
                                    with
                                  | error _ => intro hStep; cases hStep
                                  | ok r =>
                                      intro hStep
                                      dsimp only at hStep
                                      have hStep := ite_fault_step hStep
                                      revert hStep
                                      cases h5 : writeOpenPlace prog env ob
                                          r.2.2 dst r.1 with
                                      | error _ => intro hStep; cases hStep
                                      | ok f' =>
                                          intro hStep
                                          cases hStep
                                          have hd1 :=
                                            evalOpenOperand_preserves_defId
                                              prog env ob frame op r.1 r.2.1
                                              r.2.2 h3
                                          have hd2 :=
                                            writeOpenPlace_preserves_defId
                                              prog env ob r.2.2 dst r.1 f' h5
                                          refine ⟨?_, hFrames.2⟩
                                          change ∃ b,
                                            openListGet? prog.bodies f'.defId =
                                                some b ∧
                                              openBodyNoParam b = true
                                          rw [hd2, hd1]
                                          exact hFrames.1
                              | binaryOp op lhs rhs =>
                                  dsimp only at hStep
                                  revert hStep
                                  cases h3 : evalOpenOperand prog env ob frame lhs
                                    with
                                  | error _ => intro hStep; cases hStep
                                  | ok r₁ =>
                                      intro hStep
                                      dsimp only at hStep
                                      revert hStep
                                      cases h4 : evalOpenOperand prog env ob
                                          r₁.2.2 rhs with
                                      | error _ => intro hStep; cases hStep
                                      | ok r₂ =>
                                          intro hStep
                                          dsimp only at hStep
                                          have ⟨resV, _, hWr⟩ :=
                                            binop_match_step _ _ _ _ _ hStep
                                          revert hWr
                                          cases h5 : writeOpenPlace prog env ob
                                              r₂.2.2 dst resV with
                                          | error _ =>
                                              intro hWr; cases hWr
                                          | ok f' =>
                                              intro hWr; cases hWr
                                              have hd1 :=
                                                evalOpenOperand_preserves_defId
                                                  prog env ob frame lhs r₁.1
                                                  r₁.2.1 r₁.2.2 h3
                                              have hd2 :=
                                                evalOpenOperand_preserves_defId
                                                  prog env ob r₁.2.2 rhs r₂.1
                                                  r₂.2.1 r₂.2.2 h4
                                              have hd3 :=
                                                writeOpenPlace_preserves_defId
                                                  prog env ob r₂.2.2 dst resV f'
                                                  h5
                                              refine ⟨?_, hFrames.2⟩
                                              change ∃ b,
                                                openListGet? prog.bodies
                                                    f'.defId = some b ∧
                                                  openBodyNoParam b = true
                                              rw [hd3, hd2, hd1]
                                              exact hFrames.1
                              | unaryOp op opnd =>
                                  dsimp only at hStep
                                  revert hStep
                                  cases h3 : evalOpenOperand prog env ob frame
                                      opnd with
                                  | error _ => intro hStep; cases hStep
                                  | ok r₁ =>
                                      intro hStep
                                      dsimp only at hStep
                                      have ⟨resV, _, hWr⟩ :=
                                        unop_match_step _ _ _ _ hStep
                                      revert hWr
                                      cases h5 : writeOpenPlace prog env ob
                                          r₁.2.2 dst resV with
                                      | error _ => intro hWr; cases hWr
                                      | ok f' =>
                                          intro hWr; cases hWr
                                          have hd1 :=
                                            evalOpenOperand_preserves_defId
                                              prog env ob frame opnd r₁.1
                                              r₁.2.1 r₁.2.2 h3
                                          have hd2 :=
                                            writeOpenPlace_preserves_defId
                                              prog env ob r₁.2.2 dst resV f' h5
                                          refine ⟨?_, hFrames.2⟩
                                          change ∃ b,
                                            openListGet? prog.bodies
                                                f'.defId = some b ∧
                                              openBodyNoParam b = true
                                          rw [hd2, hd1]
                                          exact hFrames.1
                              | cast kind opnd castTy =>
                                  cases kind with
                                  | unsupported | ptrToPtr | intToPtr
                                  | unsize | boxAsRef =>
                                      cases hStep
                                  | intToInt =>
                                      dsimp only at hStep
                                      have hStep := ite_fault_step hStep
                                      revert hStep
                                      cases h3 : evalOpenOperand prog env ob
                                          frame opnd with
                                      | error _ => intro hStep; cases hStep
                                      | ok r₁ =>
                                          intro hStep
                                          revert hStep
                                          cases hc1 : OpenMirTy.toClosedMirTy?
                                              (normalizeOpenTy
                                                prog.traitRegistry normFuel
                                                castTy) with
                                          | none => intro hStep; cases hStep
                                          | some mCast =>
                                              intro hStep
                                              dsimp only at hStep
                                              cases hc2 :
                                                  OpenMirTy.toClosedMirTy?
                                                    r₁.2.1 with
                                              | none =>
                                                  rw [hc2] at hStep; cases hStep
                                              | some mSrc =>
                                                  rw [hc2] at hStep
                                                  dsimp only at hStep
                                                  have hStep :=
                                                    ite_fault_step hStep
                                                  revert hStep
                                                  cases hev : evalIntToIntCast
                                                      r₁.1 mCast with
                                                  | error _ =>
                                                      intro hStep
                                                      cases hStep
                                                  | ok resV =>
                                                      intro hStep
                                                      dsimp only at hStep
                                                      revert hStep
                                                      cases h5 : writeOpenPlace
                                                          prog env ob r₁.2.2 dst
                                                          resV with
                                                      | error _ =>
                                                          intro hStep
                                                          cases hStep
                                                      | ok f' =>
                                                          intro hStep
                                                          cases hStep
                                                          have hd1 :=
                                                            evalOpenOperand_preserves_defId
                                                              prog env ob frame
                                                              opnd r₁.1 r₁.2.1
                                                              r₁.2.2 h3
                                                          have hd2 :=
                                                            writeOpenPlace_preserves_defId
                                                              prog env ob r₁.2.2
                                                              dst resV f' h5
                                                          refine ⟨?_, hFrames.2⟩
                                                          change ∃ b,
                                                            openListGet?
                                                                prog.bodies
                                                                f'.defId =
                                                              some b ∧
                                                            openBodyNoParam b =
                                                              true
                                                          rw [hd2, hd1]
                                                          exact hFrames.1
                      | unsupported => cases hStep
                  | none =>
                      intro hStep
                      dsimp only at hStep
                      have hStep := ite_fault_step hStep
                      revert hStep
                      cases hTerm : bb.terminator with
                      | goto _ =>
                          intro hStep; cases hStep; exact hFrames
                      | return_ =>
                          intro hStep
                          dsimp only at hStep
                          have hStep := ite_fault_step hStep
                          revert hStep
                          cases h3 : Trusted.MirSemantics.getElem? frame.locals
                              0 with
                          | none => intro hStep; cases hStep
                          | some sl =>
                              intro hStep
                              cases sl with
                              | dead | partialTuple _ | indirect _ => cases hStep
                              | immediate opt =>
                                  cases opt with
                                  | none => cases hStep
                                  | some retV =>
                                      exact openReturn_preserves_framesNoParam
                                        prog env s frame retV restFrames
                                        hFrames.2 s' hStep
                      | unreachable => intro hStep; cases hStep
                      | unwindResume =>
                          intro hStep
                          dsimp only at hStep
                          have hStep := ite_fault_step hStep
                          cases restFrames with
                          | nil => cases hStep
                          | cons caller tail =>
                              cases hRet : frame.retDst with
                              | none => rw [hRet] at hStep; cases hStep
                              | some p =>
                                  cases p with
                                  | mk dstSnd uwPair =>
                                      cases uwPair with
                                      | mk tgtOpt uw =>
                                          rw [hRet] at hStep
                                          dsimp only at hStep
                                          exact
                                            openUnwindWith_preserves_framesNoParam
                                              prog (caller :: tail) s
                                              s.callerMem uw none s' hFrames.2
                                              (fun _ hc => by cases hc) hStep
                      | switchInt discr tgts =>
                          intro hStep
                          dsimp only at hStep
                          revert hStep
                          cases h2 : evalOpenOperand prog env ob frame discr with
                          | error _ => intro hStep; cases hStep
                          | ok r =>
                              intro hStep
                              dsimp only at hStep
                              revert hStep
                              cases hc : OpenMirTy.toClosedMirTy? r.2.1 with
                              | none => intro hStep; cases hStep
                              | some mTy =>
                                  intro hStep
                                  dsimp only at hStep
                                  have hStep := ite_fault_step hStep
                                  revert hStep
                                  cases hV : r.1 with
                                  | scalar sv =>
                                      intro hStep; dsimp only at hStep
                                      revert hStep
                                      cases hTgt : evalSwitchBranches sv.width
                                          sv.bits tgts.otherwise
                                          tgts.branches with
                                      | error _ => intro hStep; cases hStep
                                      | ok _ =>
                                          intro hStep
                                          cases hStep
                                          have hd := evalOpenOperand_preserves_defId
                                            prog env ob frame discr r.1 r.2.1
                                            r.2.2 h2
                                          refine ⟨?_, hFrames.2⟩
                                          change ∃ b,
                                            openListGet? prog.bodies
                                                r.2.2.defId = some b ∧
                                              openBodyNoParam b = true
                                          rw [hd]
                                          exact hFrames.1
                                  | bool b =>
                                      intro hStep; dsimp only at hStep
                                      revert hStep
                                      cases hTgt : evalBoolSwitchBranches b
                                          tgts.otherwise tgts.branches with
                                      | error _ => intro hStep; cases hStep
                                      | ok _ =>
                                          intro hStep
                                          cases hStep
                                          have hd := evalOpenOperand_preserves_defId
                                            prog env ob frame discr r.1 r.2.1
                                            r.2.2 h2
                                          refine ⟨?_, hFrames.2⟩
                                          change ∃ b,
                                            openListGet? prog.bodies
                                                r.2.2.defId = some b ∧
                                              openBodyNoParam b = true
                                          rw [hd]
                                          exact hFrames.1
                                  | char c =>
                                      intro hStep; dsimp only at hStep
                                      revert hStep
                                      cases hTgt : evalCharSwitchBranches c
                                          tgts.otherwise tgts.branches with
                                      | error _ => intro hStep; cases hStep
                                      | ok _ =>
                                          intro hStep
                                          cases hStep
                                          have hd := evalOpenOperand_preserves_defId
                                            prog env ob frame discr r.1 r.2.1
                                            r.2.2 h2
                                          refine ⟨?_, hFrames.2⟩
                                          change ∃ b,
                                            openListGet? prog.bodies
                                                r.2.2.defId = some b ∧
                                              openBodyNoParam b = true
                                          rw [hd]
                                          exact hFrames.1
                                  | unit | enumVal _ _ | ordering _ | tuple _
                                  | bytes _ | ptr _ | slicePtr _ _ | rangeTo _
                                  | rangeFrom _ | array _ | optionVal _
                                  | range _ _ | vec _ _ _ | boxPtr _ _ =>
                                      intro hStep; dsimp only at hStep
                                      revert hStep
                                      cases hBr : tgts.branches with
                                      | nil =>
                                          intro hStep
                                          cases hStep
                                          have hd := evalOpenOperand_preserves_defId
                                            prog env ob frame discr r.1 r.2.1
                                            r.2.2 h2
                                          refine ⟨?_, hFrames.2⟩
                                          change ∃ b,
                                            openListGet? prog.bodies
                                                r.2.2.defId = some b ∧
                                              openBodyNoParam b = true
                                          rw [hd]
                                          exact hFrames.1
                                      | cons _ _ =>
                                          intro hStep; cases hStep
                      | assert cond exp _ tgt uw =>
                          intro hStep
                          dsimp only at hStep
                          revert hStep
                          cases h2 : evalOpenOperand prog env ob frame cond with
                          | error _ => intro hStep; cases hStep
                          | ok r =>
                              intro hStep
                              dsimp only at hStep
                              have hd := evalOpenOperand_preserves_defId prog env
                                ob frame cond r.1 r.2.1 r.2.2 h2
                              have hrFr : FramesNoParam prog (r.2.2 :: restFrames) := by
                                refine ⟨?_, hFrames.2⟩
                                change ∃ b,
                                  openListGet? prog.bodies r.2.2.defId = some b ∧
                                    openBodyNoParam b = true
                                rw [hd]
                                exact hFrames.1
                              revert hStep
                              cases hVal : r.1 with
                              | bool b =>
                                  intro hStep
                                  dsimp only at hStep
                                  revert hStep
                                  cases h3 : b == exp with
                                  | true =>
                                      intro hStep; rw [if_true_eq] at hStep
                                      cases hStep; exact hrFr
                                  | false =>
                                      intro hStep; rw [if_false_eq] at hStep
                                      exact openUnwindWith_preserves_framesNoParam
                                        prog restFrames s s.callerMem uw
                                        (some r.2.2) s' hFrames.2
                                        (fun cf hCf => by cases hCf; exact hrFr.1)
                                        hStep
                              | _ =>
                                  intro hStep
                                  dsimp only at hStep
                                  cases hStep
                      | call _ _ _ _ _ _ | traitCall _ _ _ _ _ _ _ _
                      | unsupported => intro hStep; cases hStep

mutual
  /-- Reverse `.param`-absence preservation for single-step normalization. -/
  theorem normalizeOpenTyStep_noParam_rev (reg : TraitRegistry)
      (hWf : TraitRegistryWf reg = true) :
      ∀ ty : OpenMirTy,
        openMirTyNoParam (normalizeOpenTyStep reg ty) = true →
        openMirTyNoParam ty = true
    | .bool, _ | .int _ _, _ | .unit, _ | .never, _ | .char, _ | .ordering, _
    | .enum _, _ | .unsupported, _ => rfl
    | .param _, h => by cases h
    | .slice e, h => normalizeOpenTyStep_noParam_rev reg hWf e h
    | .array e _, h => normalizeOpenTyStep_noParam_rev reg hWf e h
    | .ref _ p, h => normalizeOpenTyStep_noParam_rev reg hWf p h
    | .rawPtr _ p, h => normalizeOpenTyStep_noParam_rev reg hWf p h
    | .tuple fs, h => normalizeOpenTyStepList_noParam_rev reg hWf fs h
    | .adt _ args, h => normalizeOpenTyStepList_noParam_rev reg hWf args h
    | .assocProj s tr args idx, h => by
        dsimp only [normalizeOpenTyStep] at h
        revert h
        cases hRes : resolveAssocType reg (normalizeOpenTyStep reg s) tr
            (normalizeOpenTyStepList reg args) idx with
        | some rhs =>
            intro h; have hInfo := resolveAssocType_wf_info reg hWf
              (normalizeOpenTyStep reg s) tr
              (normalizeOpenTyStepList reg args) idx rhs hRes
            have hS := normalizeOpenTyStep_closed_subst reg hWf [] s hInfo.1
            have hA :=
              (normalizeOpenTyStepList_closed_subst
                reg hWf [] args hInfo.2.1).1
            exact bool_and_eq_true hS.1 hA
        | none =>
            intro h
            dsimp only [openMirTyNoParam] at h
            exact bool_and_eq_true
              (normalizeOpenTyStep_noParam_rev reg hWf s (bool_and_left h))
              (normalizeOpenTyStepList_noParam_rev reg hWf args
                (bool_and_right h))

  theorem normalizeOpenTyStepList_noParam_rev (reg : TraitRegistry)
        (hWf : TraitRegistryWf reg = true) :
        ∀ fs : List OpenMirTy,
          openMirTyListNoParam (normalizeOpenTyStepList reg fs) = true →
          openMirTyListNoParam fs = true
      | [], _ => rfl
      | x :: xs, h => by
          dsimp only [normalizeOpenTyStepList, openMirTyListNoParam] at h
          exact bool_and_eq_true
            (normalizeOpenTyStep_noParam_rev reg hWf x (bool_and_left h))
            (normalizeOpenTyStepList_noParam_rev reg hWf xs (bool_and_right h))
end

/-- `openTyListsNormEq` preserves `openMirTyListNoParam` from LHS to RHS. -/
theorem openTyListsNormEq_noParam (reg : TraitRegistry)
    (hWf : TraitRegistryWf reg = true) :
    ∀ xs ys : List OpenMirTy,
      openTyListsNormEq reg xs ys = true →
      openMirTyListNoParam xs = true →
      openMirTyListNoParam ys = true := by
  intro xs
  induction xs with
  | nil =>
      intro ys hEq _
      cases ys with
      | nil => rfl
      | cons _ _ => cases hEq
  | cons x xs ih =>
      intro ys hEq hNoP
      cases ys with
      | nil => cases hEq
      | cons y ys =>
          unfold openTyListsNormEq at hEq
          unfold openMirTyListNoParam at hNoP
          unfold openMirTyListNoParam
          have hBeq := openMirTy_beq_eq (bool_and_left hEq)
          rw [normalizeOpenTy_normFuel_eq_step reg hWf x,
            normalizeOpenTy_normFuel_eq_step reg hWf y] at hBeq
          have hXNoP := normalizeOpenTyStep_noParam reg hWf x
            (bool_and_left hNoP)
          rw [hBeq] at hXNoP
          exact bool_and_eq_true
            (normalizeOpenTyStep_noParam_rev reg hWf y hXNoP)
            (ih ys (bool_and_right hEq) (bool_and_right hNoP))

/-- Every `wc ∈ wcs` satisfies `WhereClause.isClosed wc = true` when
`WhereClause.isClosedList wcs = true`. -/
theorem whereClause_isClosedList_mem :
    ∀ (wcs : List WhereClause) (wc : WhereClause),
      WhereClause.isClosedList wcs = true → wc ∈ wcs →
      WhereClause.isClosed wc = true
  | [], _, _, h => by cases h
  | w :: ws, wc, hCl, hMem => by
      dsimp only [WhereClause.isClosedList] at hCl
      cases hMem with
      | head _ => exact bool_and_left hCl
      | tail _ hTail =>
          exact whereClause_isClosedList_mem ws wc (bool_and_right hCl) hTail

/-- Elementwise `noParam` preservation for
`List.map (normalizeOpenTy reg normFuel)`. -/
theorem map_normalizeOpenTy_noParam (reg : TraitRegistry)
    (hRegWf : TraitRegistryWf reg = true) :
    ∀ ts : List OpenMirTy,
      openMirTyListNoParam ts = true →
      openMirTyListNoParam (ts.map (normalizeOpenTy reg normFuel)) = true := by
  intro ts hTs
  induction ts with
  | nil => rfl
  | cons a as ih =>
      change (openMirTyNoParam a && openMirTyListNoParam as) = true at hTs
      change (openMirTyNoParam (normalizeOpenTy reg normFuel a) &&
          openMirTyListNoParam (as.map (normalizeOpenTy reg normFuel))) = true
      rw [normalizeOpenTy_normFuel_eq_step reg hRegWf a]
      exact bool_and_eq_true
        (normalizeOpenTyStep_noParam reg hRegWf a (bool_and_left hTs))
        (ih (bool_and_right hTs))

/-- `concreteTraitCallStep` agrees across `env₁, env₂` when inputs have no
`.param`. -/
theorem concreteTraitCallStep_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (s : OpenState) (ob : OpenBody) (frame : OpenFrameState)
    (restFrames : List OpenFrameState) (selfN : OpenMirTy) (tr : TraitDefId)
    (argsN : List OpenMirTy) (mIdx : AssocItemIdx) (args : List OpenOperand)
    (hAArgs : args.all openOperandNoParam = true)
    (dst : OpenPlace) (tgt : Option BasicBlockId) (uw : UnwindAction) :
    concreteTraitCallStep prog env₁ s ob frame restFrames selfN tr argsN mIdx
        args dst tgt uw =
      concreteTraitCallStep prog env₂ s ob frame restFrames selfN tr argsN mIdx
        args dst tgt uw := by
  unfold concreteTraitCallStep
  rw [hRegWf, if_not_true_eq]
  rw [if_not_true_eq]
  dsimp only
  cases hL : lookupImpl prog.traitRegistry ⟨selfN, tr, argsN⟩ with
  | none => rfl
  | some binding =>
      dsimp only
      cases hB0 : (!Nat.beq binding.implTyParamCount 0) with
      | true =>
          rw [if_true_eq]
          rw [if_true_eq]
      | false =>
          rw [if_false_eq]
          rw [if_false_eq]
          cases hM : lookupImplMethod binding.methodDefIds mIdx with
          | none => rfl
          | some calleeId =>
              dsimp only
              cases hCB : openListGet? prog.bodies calleeId with
              | none => rfl
              | some calleeBody =>
                  dsimp only
                  cases hBad :
                      (!Nat.beq calleeBody.sig.tyParamCount 0 ||
                        !openBodyNoParam calleeBody ||
                        !openSigMatchesLocals prog calleeBody ||
                        calleeBody.basicBlocks.isEmpty) with
                  | true =>
                      rw [if_true_eq]
                      rw [if_true_eq]
                  | false =>
                      rw [if_false_eq]
                      rw [if_false_eq]
                      have hNoP_c : openBodyNoParam calleeBody = true :=
                        not_bool_eq_false
                          (bool_or_eq_false_right
                            (bool_or_eq_false_left
                              (bool_or_eq_false_left hBad)))
                      cases hProj : (!dst.projection.isEmpty) with
                      | true =>
                          rw [if_true_eq]
                          rw [if_true_eq]
                      | false =>
                          rw [if_false_eq]
                          rw [if_false_eq]
                          cases openListGet? ob.locals dst.localId with
                          | none => rfl
                          | some dstTy =>
                              dsimp only
                              cases
                                  (!OpenMirTy.beq
                                    (normalizeOpenTy prog.traitRegistry normFuel
                                      dstTy)
                                    (normalizeOpenTy prog.traitRegistry normFuel
                                      calleeBody.sig.retTy)) with
                              | true =>
                                  rw [if_true_eq]
                                  rw [if_true_eq]
                              | false =>
                                  rw [if_false_eq]
                                  rw [if_false_eq]
                                  rw [evalOpenOperands_noParam_congr prog hRegWf
                                    env₁ env₂ hAdt hAssoc ob frame args hAArgs]
                                  cases evalOpenOperands prog env₂ ob frame args
                                    with
                                  | error _ => rfl
                                  | ok r =>
                                      dsimp only
                                      rw [initOpenLocals_noParam_congr prog
                                        hRegWf env₁ env₂ hAdt hAssoc calleeBody
                                        hNoP_c r.1]

/-- `concreteTraitCallStep` preserves `FramesNoParam prog` whenever it steps.
-/
theorem concreteTraitCallStep_preserves_framesNoParam (prog : OpenProgram)
    (env : OpenExecEnv) (s : OpenState) (defId : DefId) (ob : OpenBody)
    (hB : openListGet? prog.bodies defId = some ob)
    (hNoP0 : openBodyNoParam ob = true)
    (frame : OpenFrameState) (hFrameDef : frame.defId = defId)
    (restFrames : List OpenFrameState) (hRest : FramesNoParam prog restFrames)
    (selfN : OpenMirTy) (tr : TraitDefId) (argsN : List OpenMirTy)
    (mIdx : AssocItemIdx) (args : List OpenOperand)
    (dst : OpenPlace) (tgt : Option BasicBlockId) (uw : UnwindAction)
    (s' : OpenState)
    (hStep : concreteTraitCallStep prog env s ob frame restFrames selfN tr
        argsN mIdx args dst tgt uw = .step s') :
    FramesNoParam prog s'.frames := by
  unfold concreteTraitCallStep at hStep
  revert hStep
  cases hReg : (!TraitRegistryWf prog.traitRegistry) with
  | true => intro hStep; rw [if_true_eq] at hStep; cases hStep
  | false =>
      intro hStep; rw [if_false_eq] at hStep
      dsimp only at hStep
      revert hStep
      cases hL : lookupImpl prog.traitRegistry ⟨selfN, tr, argsN⟩ with
      | none => intro hStep; cases hStep
      | some binding =>
          intro hStep
          dsimp only at hStep
          revert hStep
          cases hB0 : (!Nat.beq binding.implTyParamCount 0) with
          | true => intro hStep; rw [if_true_eq] at hStep; cases hStep
          | false =>
              intro hStep; rw [if_false_eq] at hStep
              revert hStep
              cases hM : lookupImplMethod binding.methodDefIds mIdx with
              | none => intro hStep; cases hStep
              | some calleeId =>
                  intro hStep
                  dsimp only at hStep
                  revert hStep
                  cases hCB : openListGet? prog.bodies calleeId with
                  | none => intro hStep; cases hStep
                  | some calleeBody =>
                      intro hStep
                      dsimp only at hStep
                      cases hBad :
                          (!Nat.beq calleeBody.sig.tyParamCount 0 ||
                            !openBodyNoParam calleeBody ||
                            !openSigMatchesLocals prog calleeBody ||
                            calleeBody.basicBlocks.isEmpty) with
                      | true => rw [hBad, if_true_eq] at hStep; cases hStep
                      | false =>
                          rw [hBad, if_false_eq] at hStep
                          have hNoP_c : openBodyNoParam calleeBody = true :=
                            not_bool_eq_false
                              (bool_or_eq_false_right
                                (bool_or_eq_false_left
                                  (bool_or_eq_false_left hBad)))
                          revert hStep
                          cases hProj : (!dst.projection.isEmpty) with
                          | true =>
                              intro hStep
                              rw [if_true_eq] at hStep; cases hStep
                          | false =>
                              intro hStep; rw [if_false_eq] at hStep
                              revert hStep
                              cases hDst : openListGet? ob.locals dst.localId
                                with
                              | none => intro hStep; cases hStep
                              | some dstTy =>
                                  intro hStep
                                  dsimp only at hStep
                                  cases hRetEq :
                                      (!OpenMirTy.beq
                                        (normalizeOpenTy prog.traitRegistry
                                          normFuel dstTy)
                                        (normalizeOpenTy prog.traitRegistry
                                          normFuel calleeBody.sig.retTy)) with
                                  | true =>
                                      rw [hRetEq, if_true_eq] at hStep
                                      cases hStep
                                  | false =>
                                      rw [hRetEq, if_false_eq] at hStep
                                      cases hOps :
                                          evalOpenOperands prog env ob frame
                                            args with
                                      | error _ =>
                                          rw [hOps] at hStep; cases hStep
                                      | ok r =>
                                          rw [hOps] at hStep
                                          dsimp only at hStep
                                          cases hInit :
                                              initOpenLocals prog env calleeBody
                                                r.1 with
                                          | none =>
                                              rw [hInit] at hStep; cases hStep
                                          | some ls =>
                                              rw [hInit] at hStep
                                              cases hStep
                                              have hDef1 :=
                                                evalOpenOperands_preserves_defId
                                                  prog env ob args frame r.1 r.2
                                                  hOps
                                              have hFr1 :
                                                  ∃ b,
                                                    openListGet? prog.bodies
                                                        r.2.defId = some b ∧
                                                      openBodyNoParam b =
                                                        true := by
                                                rw [hDef1, hFrameDef]
                                                exact ⟨ob, hB, hNoP0⟩
                                              exact
                                                ⟨⟨calleeBody, hCB, hNoP_c⟩,
                                                 hFr1, hRest⟩

/-- `AssumeGuaranteeTraitCall` agrees across `env₁, env₂` when `selfTy`,
`trArgs`, `args`, and `ob` have no `.param`. -/
theorem assumeGuaranteeTraitCall_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hContracts : env₁.traitContracts = env₂.traitContracts)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (wcs : List WhereClause) (s : OpenState) (ob : OpenBody)
    (hNoP0 : openBodyNoParam ob = true) (frame : OpenFrameState)
    (restFrames : List OpenFrameState) (selfTy : OpenMirTy)
    (hASelf : openMirTyNoParam selfTy = true) (tr : TraitDefId)
    (trArgs : List OpenMirTy) (hATrArgs : openMirTyListNoParam trArgs = true)
    (mIdx : AssocItemIdx) (args : List OpenOperand)
    (hAArgs : args.all openOperandNoParam = true)
    (dst : OpenPlace) (tgt : Option BasicBlockId) (uw : UnwindAction)
    (res : StepResult OpenState TerminalOut) :
    AssumeGuaranteeTraitCall prog env₁ wcs s ob frame restFrames selfTy tr
        trArgs mIdx args dst tgt uw res ↔
      AssumeGuaranteeTraitCall prog env₂ wcs s ob frame restFrames selfTy tr
        trArgs mIdx args dst tgt uw res := by
  have hSelfN :
      openMirTyNoParam (normalizeOpenTy prog.traitRegistry normFuel selfTy) =
        true := by
    rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf selfTy]
    exact normalizeOpenTyStep_noParam prog.traitRegistry hRegWf selfTy hASelf
  have hArgsN :
      openMirTyListNoParam
          (trArgs.map (normalizeOpenTy prog.traitRegistry normFuel)) = true :=
    map_normalizeOpenTy_noParam prog.traitRegistry hRegWf trArgs hATrArgs
  unfold AssumeGuaranteeTraitCall
  dsimp only
  rw [hContracts]
  refine prop_ite_congr_same (fun _ => ?_)
  cases env₂.traitContracts tr with
  | none => exact Iff.rfl
  | some contract =>
      refine prop_ite_congr_same (fun _ => ?_)
      cases lookupMethodSpec contract.methodSpecs mIdx with
      | none => exact Iff.rfl
      | some mspec =>
          dsimp only
          refine prop_ite_congr_same (fun _ => ?_)
          cases hDst : openListGet? ob.locals dst.localId with
          | none => exact Iff.rfl
          | some dstTy =>
              dsimp only
              refine prop_ite_congr_same (fun hBadR => ?_)
              have hDstEq := openMirTy_beq_eq
                (not_bool_eq_false (bool_or_eq_false_left hBadR))
              have hDstNoP :
                  openMirTyNoParam
                      (normalizeOpenTy prog.traitRegistry normFuel dstTy) =
                    true := by
                rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
                  dstTy]
                exact normalizeOpenTyStep_noParam prog.traitRegistry hRegWf
                  dstTy
                  (openListGet?_openBodyNoParam_local ob hNoP0 dst.localId
                    dstTy hDst)
              have hRetNoP :
                  openMirTyNoParam
                      (OpenMirTy.substAndNormalize prog.traitRegistry normFuel
                        (normalizeOpenTy prog.traitRegistry normFuel selfTy ::
                          trArgs.map
                            (normalizeOpenTy prog.traitRegistry normFuel))
                        mspec.sig.retTy) = true := by
                rw [← hDstEq]
                exact hDstNoP
              have hNotArgs := bool_or_eq_false_right hBadR
              rw [hSelfN, hArgsN] at hNotArgs
              have hArgsNoP :
                  openMirTyListNoParam
                      (mspec.sig.argTys.map
                        (OpenMirTy.substAndNormalize prog.traitRegistry
                          normFuel
                          (normalizeOpenTy prog.traitRegistry normFuel selfTy ::
                            trArgs.map
                              (normalizeOpenTy prog.traitRegistry normFuel)))) =
                    true :=
                not_bool_eq_false
                  (bool_or_eq_false_left (bool_or_eq_false_left hNotArgs))
              have hSpecS := evalOpenTySpec_noParam_congr prog hRegWf env₁ env₂
                hAdt hAssoc (normalizeOpenTy prog.traitRegistry normFuel selfTy)
                hSelfN
              have hSpecAs :=
                evalNormOpenTySpecList_noParam_congr
                  env₁.typeSpecs env₂.typeSpecs hAdt hAssoc
                  (trArgs.map (normalizeOpenTy prog.traitRegistry normFuel))
                  hArgsN
              have hSpecAss :=
                resolveTraitAssocSpecsAux_noParam_congr prog hRegWf env₁ env₂
                  hAdt hAssoc
                  (normalizeOpenTy prog.traitRegistry normFuel selfTy) tr
                  (trArgs.map (normalizeOpenTy prog.traitRegistry normFuel))
                  hSelfN hArgsN 0 contract.assocTypeCount
              have hOps := evalOpenOperands_noParam_congr prog hRegWf env₁ env₂
                hAdt hAssoc ob frame args hAArgs
              unfold resolveTraitAssocSpecs
              rw [hSpecS, hSpecAs, hSpecAss]
              cases evalOpenTySpec prog.traitRegistry normFuel env₂.typeSpecs
                  (normalizeOpenTy prog.traitRegistry normFuel selfTy) with
              | none => exact Iff.rfl
              | some _ =>
                  cases evalNormOpenTySpecList env₂.typeSpecs
                      (trArgs.map
                        (normalizeOpenTy prog.traitRegistry normFuel)) with
                  | none => exact Iff.rfl
                  | some _ =>
                      cases hAss2 : resolveTraitAssocSpecsAux prog env₂
                          (normalizeOpenTy prog.traitRegistry normFuel selfTy) tr
                          (trArgs.map
                            (normalizeOpenTy prog.traitRegistry normFuel))
                          0 contract.assocTypeCount with
                      | none => exact Iff.rfl
                      | some _ =>
                          rw [hOps]
                          cases evalOpenOperands prog env₂ ob frame args with
                          | error _ => exact Iff.rfl
                          | ok r =>
                              dsimp only
                              have hCamEq := checkOpenArgsMatch_noParam_congr
                                prog hRegWf env₁ env₂ hAdt hAssoc r.1 _ hArgsNoP
                              rw [hCamEq]
                              refine prop_ite_congr_same (fun _ => ?_)
                              refine prop_or_congr Iff.rfl
                                (prop_and_congr Iff.rfl (prop_exists_congr ?_))
                              intro out
                              refine prop_and_congr Iff.rfl ?_
                              cases out with
                              | unwound _ => exact Iff.rfl
                              | aborted _ => exact Iff.rfl
                              | returned rv =>
                                  dsimp only
                                  have hCvEq := checkOpenVal_noParam_congr prog
                                    hRegWf env₁ env₂ hAdt hAssoc rv.ret _
                                    hRetNoP
                                  rw [hCvEq]
                                  refine prop_ite_congr_same (fun _ => ?_)
                                  cases tgt with
                                  | none => exact Iff.rfl
                                  | some _ =>
                                      dsimp only
                                      rw [writeOpenPlace_noParam_congr prog
                                        hRegWf env₁ env₂ hAdt hAssoc ob hNoP0
                                        r.2 dst rv.ret]

/-- `AssumeGuaranteeTraitCall` preserves `FramesNoParam prog` when it steps. -/
theorem assumeGuaranteeTraitCall_preserves_framesNoParam (prog : OpenProgram)
    (env : OpenExecEnv) (wcs : List WhereClause) (s : OpenState)
    (defId : DefId) (ob : OpenBody)
    (hB : openListGet? prog.bodies defId = some ob)
    (hNoP0 : openBodyNoParam ob = true)
    (frame : OpenFrameState) (hFrameDef : frame.defId = defId)
    (restFrames : List OpenFrameState) (hRest : FramesNoParam prog restFrames)
    (selfTy : OpenMirTy) (tr : TraitDefId) (trArgs : List OpenMirTy)
    (mIdx : AssocItemIdx) (args : List OpenOperand)
    (dst : OpenPlace) (tgt : Option BasicBlockId) (uw : UnwindAction)
    (s' : OpenState)
    (hStep : AssumeGuaranteeTraitCall prog env wcs s ob frame restFrames
        selfTy tr trArgs mIdx args dst tgt uw (.step s')) :
    FramesNoParam prog s'.frames := by
  unfold AssumeGuaranteeTraitCall at hStep
  dsimp only at hStep
  have hStep := prop_ite_step_rhs hStep
  revert hStep
  cases hTc : env.traitContracts tr with
  | none => intro hStep; cases hStep
  | some contract =>
      intro hStep
      dsimp only at hStep
      have hStep := prop_ite_step_rhs hStep
      revert hStep
      cases hMs : lookupMethodSpec contract.methodSpecs mIdx with
      | none => intro hStep; cases hStep
      | some mspec =>
          intro hStep
          dsimp only at hStep
          have hStep := prop_ite_step_rhs hStep
          revert hStep
          cases hDst : openListGet? ob.locals dst.localId with
          | none => intro hStep; cases hStep
          | some _ =>
              intro hStep
              dsimp only at hStep
              rw [ite_eq_right_of_eq_false _ _
                (eq_false (fun hBad => by
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hBad)] at hStep
                  cases hStep))] at hStep
              revert hStep
              cases hSS : evalOpenTySpec prog.traitRegistry normFuel
                  env.typeSpecs
                  (normalizeOpenTy prog.traitRegistry normFuel selfTy)
                with
              | none => intro hStep; cases hStep
              | some _ =>
                  intro hStep
                  revert hStep
                  cases hSA : evalNormOpenTySpecList env.typeSpecs
                      (trArgs.map
                        (normalizeOpenTy prog.traitRegistry normFuel))
                    with
                  | none => intro hStep; cases hStep
                  | some _ =>
                      intro hStep
                      revert hStep
                      cases hSAss : resolveTraitAssocSpecs prog env
                          (normalizeOpenTy prog.traitRegistry normFuel
                            selfTy)
                          tr
                          (trArgs.map
                            (normalizeOpenTy prog.traitRegistry
                              normFuel))
                          contract.assocTypeCount with
                      | none => intro hStep; cases hStep
                      | some _ =>
                          intro hStep
                          revert hStep
                          cases hOps : evalOpenOperands prog env ob
                              frame args with
                          | error _ => intro hStep; cases hStep
                          | ok r =>
                              intro hStep
                              dsimp only at hStep
                              have hStep := prop_ite_step_rhs hStep
                              cases hStep with
                              | inl hL => cases hL.2
                              | inr hR =>
                                  let ⟨_, out, _, hOut⟩ := hR
                                  have hDef1 :=
                                    evalOpenOperands_preserves_defId
                                      prog env ob args frame r.1 r.2
                                      hOps
                                  have hFr1 :
                                      ∃ b,
                                        openListGet? prog.bodies
                                            r.2.defId = some b ∧
                                          openBodyNoParam b = true := by
                                    rw [hDef1, hFrameDef]
                                    exact ⟨ob, hB, hNoP0⟩
                                  cases out with
                                  | unwound cm' =>
                                      exact
                                        openUnwindWith_preserves_framesNoParam
                                          prog restFrames s cm' uw
                                          (some r.2) s' hRest
                                          (fun cf hCf => by
                                            cases hCf; exact hFr1)
                                          (Eq.symm hOut)
                                  | aborted _ => cases hOut
                                  | returned rv =>
                                      cases rv with
                                      | mk retVal cm' =>
                                          dsimp only at hOut
                                          revert hOut
                                          refine prop_ite_step_rhs_imp ?_
                                          intro hOut
                                          cases tgt with
                                          | none => cases hOut
                                          | some nextBlk =>
                                                          dsimp only at hOut
                                                          cases hWr :
                                                              writeOpenPlace
                                                                prog env ob r.2
                                                                dst retVal with
                                                          | error _ =>
                                                              rw [hWr] at hOut
                                                              cases hOut
                                                          | ok f₂ =>
                                                              rw [hWr] at hOut
                                                              cases hOut
                                                              have hDef2 :=
                                                                writeOpenPlace_preserves_defId
                                                                  prog env ob
                                                                  r.2 dst retVal
                                                                  f₂ hWr
                                                              have hFr2 :
                                                                  ∃ b,
                                                                    openListGet?
                                                                        prog.bodies
                                                                        f₂.defId =
                                                                      some b ∧
                                                                      openBodyNoParam
                                                                        b =
                                                                        true := by
                                                                rw [hDef2]
                                                                exact hFr1
                                                              exact
                                                                ⟨hFr2, hRest⟩

/-- `OpenStep` preserves `FramesNoParam prog` and agrees across `env₁, env₂`
when `traitContracts`, `adtSpecs`, and `assocSpecs` (on `noParam` types) agree.
-/
theorem openStep_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hContracts : env₁.traitContracts = env₂.traitContracts)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (wcs : List WhereClause) (s : OpenState)
    (hFrames : FramesNoParam prog s.frames)
    (res : StepResult OpenState TerminalOut) :
    (OpenStep prog env₁ wcs s res ↔ OpenStep prog env₂ wcs s res) ∧
    (∀ s', res = .step s' → OpenStep prog env₁ wcs s (.step s') →
      FramesNoParam prog s'.frames) := by
  have hDet := openEvalDetStep_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc s
    hFrames
  unfold OpenStep OpenStepOnFrames
  revert hFrames
  cases hFr : s.frames with
  | nil =>
      intro hFrames; refine ⟨Iff.rfl, ?_⟩
      intro s' hEq hStep
      subst hEq
      cases hStep
  | cons frame restFrames =>
      intro hFrames
      dsimp only
      let ⟨ob0, hGet0, hNoP0⟩ := hFrames.1
      unfold OpenStepOnBodyOpt
      cases hB : openListGet? prog.bodies frame.defId with
      | none =>
          refine ⟨Iff.rfl, ?_⟩
          intro s' hEq hStep
          subst hEq
          cases hStep
      | some ob =>
          dsimp only
          have hEqOb : ob = ob0 := by
            rw [hB] at hGet0; cases hGet0; rfl
          subst hEqOb
          unfold OpenStepOnBlockOpt
          cases hBb : openListGet? ob.basicBlocks frame.blockIdx with
          | none =>
              refine ⟨Iff.rfl, ?_⟩
              intro s' hEq hStep
              subst hEq
              cases hStep
          | some bb =>
              dsimp only
              unfold OpenStepOnStmtEnd
              cases hEnd : Nat.beq frame.stmtIdx bb.statements.length with
              | false =>
                  dsimp only
                  refine ⟨by rw [hDet], ?_⟩
                  intro s' hEq hStep
                  subst hEq
                  exact openEvalDetStep_preserves_framesNoParam prog env₁ s s'
                    (by rw [hFr]; exact hFrames) (Eq.symm hStep)
              | true =>
                  dsimp only
                  unfold OpenStepOnTerm
                  cases hTerm : bb.terminator with
                  | goto _ | switchInt _ _ | return_ | unreachable
                  | unwindResume | assert _ _ _ _ _ | call _ _ _ _ _ _
                  | unsupported =>
                      dsimp only
                      refine ⟨by rw [hDet], ?_⟩
                      intro s' hEq hStep
                      subst hEq
                      exact openEvalDetStep_preserves_framesNoParam prog env₁ s
                        s' (by rw [hFr]; exact hFrames) (Eq.symm hStep)
                  | traitCall selfTy tr trArgs mIdx args dst tgt uw =>
                      dsimp only
                      have hBbNoP : (bb.statements.all openStmtNoParam &&
                          openTermNoParam bb.terminator) = true := by
                        rw [← getElem?_eq_openListGet?] at hBb
                        exact all_getElem?_eq_true
                          (p := fun b : OpenBasicBlock =>
                            b.statements.all openStmtNoParam &&
                              openTermNoParam b.terminator)
                          (openBodyNoParam_parts ob hNoP0).2.2.2.2 hBb
                      have hTermNoP := bool_and_right hBbNoP
                      rw [hTerm] at hTermNoP
                      unfold openTermNoParam at hTermNoP
                      have hADst := bool_and_right hTermNoP
                      have hAArgs := bool_and_right (bool_and_left hTermNoP)
                      have hATrArgs := bool_and_right
                        (bool_and_left (bool_and_left hTermNoP))
                      have hASelf := bool_and_left
                        (bool_and_left (bool_and_left hTermNoP))
                      cases hCl : (OpenMirTy.isClosed
                          (normalizeOpenTy prog.traitRegistry normFuel selfTy)
                          && OpenMirTy.isClosedList
                            (trArgs.map
                              (normalizeOpenTy prog.traitRegistry normFuel)))
                          with
                      | true =>
                          rw [prop_ite_true]
                          rw [prop_ite_true]
                          have hConc := concreteTraitCallStep_noParam_congr prog
                            hRegWf env₁ env₂ hAdt hAssoc s ob frame restFrames
                            (normalizeOpenTy prog.traitRegistry normFuel selfTy)
                            tr
                            (trArgs.map
                              (normalizeOpenTy prog.traitRegistry normFuel))
                            mIdx args hAArgs dst tgt uw
                          refine ⟨by rw [hConc], ?_⟩
                          intro s' hEq hStep
                          subst hEq
                          rw [prop_ite_true] at hStep
                          exact concreteTraitCallStep_preserves_framesNoParam
                            prog env₁ s frame.defId ob hB hNoP0 frame rfl
                            restFrames hFrames.2
                            (normalizeOpenTy prog.traitRegistry normFuel selfTy)
                            tr
                            (trArgs.map
                              (normalizeOpenTy prog.traitRegistry normFuel))
                            mIdx args dst tgt uw s' (Eq.symm hStep)
                      | false =>
                          rw [prop_ite_false]
                          rw [prop_ite_false]
                          refine ⟨assumeGuaranteeTraitCall_noParam_congr prog
                            hRegWf env₁ env₂ hContracts hAdt hAssoc wcs s ob
                            hNoP0 frame restFrames selfTy hASelf tr trArgs
                            hATrArgs mIdx args hAArgs dst tgt uw res, ?_⟩
                          intro s' hEq hStep
                          subst hEq
                          rw [prop_ite_false] at hStep
                          exact assumeGuaranteeTraitCall_preserves_framesNoParam
                            prog env₁ wcs s frame.defId ob hB hNoP0 frame rfl
                            restFrames hFrames.2 selfTy tr trArgs mIdx args dst
                            tgt uw s' hStep

/-- `OpenReaches` transfers across `env₁, env₂` from any state satisfying
`FramesNoParam prog`. -/
theorem openReaches_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hContracts : env₁.traitContracts = env₂.traitContracts)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (wcs : List WhereClause) {s₀ s : OpenState}
    (hReach : OpenReaches prog env₁ wcs s₀ s)
    (hFrames : FramesNoParam prog s₀.frames) :
    OpenReaches prog env₂ wcs s₀ s ∧ FramesNoParam prog s.frames := by
  induction hReach with
  | refl s₁ => exact ⟨.refl s₁, hFrames⟩
  | @step s₁ s₂ s₃ hStep _ ih =>
      have hC := openStep_noParam_congr prog hRegWf env₁ env₂ hContracts hAdt
        hAssoc wcs s₁ hFrames (.step s₂)
      have hFr2 := hC.2 s₂ rfl hStep
      have hStep2 := hC.1.mp hStep
      let ⟨hTail, hFr3⟩ := ih hFr2
      exact ⟨.step hStep2 hTail, hFr3⟩

/-- `OpenWellFormed` transfers across `env₁, env₂` when the entry body satisfies
`openBodyNoParam = true`. -/
theorem openWellFormed_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hContracts : env₁.traitContracts = env₂.traitContracts)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (wcs : List WhereClause) (q : Query) (ob : OpenBody)
    (hGet : openListGet? prog.bodies prog.entryDefId = some ob)
    (hNoP : openBodyNoParam ob = true)
    (hWf : OpenWellFormed prog env₁ wcs q) :
    OpenWellFormed prog env₂ wcs q := by
  have hInit := openInitState_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc ob
    hGet hNoP q
  constructor
  · let ⟨s₀, hI1, hProg⟩ := hWf.1
    refine ⟨s₀, by rw [← hInit]; exact hI1, ?_⟩
    intro s hReach2
    have hFr0 := openInitState_framesNoParam prog env₁ q s₀ ⟨ob, hGet, hNoP⟩ hI1
    have hSymAssoc : ∀ st tr as idx, openMirTyNoParam st = true →
        openMirTyListNoParam as = true →
        env₂.typeSpecs.assocSpecs st tr as idx =
          env₁.typeSpecs.assocSpecs st tr as idx :=
      fun st tr as idx h1 h2 => Eq.symm (hAssoc st tr as idx h1 h2)
    let ⟨hReach1, hFrS⟩ := openReaches_noParam_congr prog hRegWf env₂ env₁
      (Eq.symm hContracts) (Eq.symm hAdt) hSymAssoc wcs hReach2 hFr0
    let ⟨res, hStep1⟩ := hProg s hReach1
    have hC := openStep_noParam_congr prog hRegWf env₁ env₂ hContracts hAdt
      hAssoc wcs s hFrS res
    exact ⟨res, hC.1.mp hStep1⟩
  · intro s₀ hI2 s k hReach2 hFault2
    rw [← hInit] at hI2
    have hFr0 := openInitState_framesNoParam prog env₁ q s₀ ⟨ob, hGet, hNoP⟩ hI2
    have hSymAssoc : ∀ st tr as idx, openMirTyNoParam st = true →
        openMirTyListNoParam as = true →
        env₂.typeSpecs.assocSpecs st tr as idx =
          env₁.typeSpecs.assocSpecs st tr as idx :=
      fun st tr as idx h1 h2 => Eq.symm (hAssoc st tr as idx h1 h2)
    let ⟨hReach1, hFrS⟩ := openReaches_noParam_congr prog hRegWf env₂ env₁
      (Eq.symm hContracts) (Eq.symm hAdt) hSymAssoc wcs hReach2 hFr0
    have hC := openStep_noParam_congr prog hRegWf env₁ env₂ hContracts hAdt
      hAssoc wcs s hFrS (.fault k)
    exact hWf.2 s₀ hI2 s k hReach1 (hC.1.mpr hFault2)

/-- `OpenBehavior` transfers backward from `env₂` to `env₁` when the entry body
satisfies `openBodyNoParam = true`. -/
theorem openBehavior_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hContracts : env₁.traitContracts = env₂.traitContracts)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (wcs : List WhereClause) (q : Query) (out : TerminalOut) (ob : OpenBody)
    (hGet : openListGet? prog.bodies prog.entryDefId = some ob)
    (hNoP : openBodyNoParam ob = true)
    (hBeh : OpenBehavior prog env₂ wcs q out) :
    OpenBehavior prog env₁ wcs q out := by
  have hInit := openInitState_noParam_congr prog hRegWf env₁ env₂ hAdt hAssoc ob
    hGet hNoP q
  let ⟨s₀, s, hI2, hReach2, hStep2⟩ := hBeh
  rw [← hInit] at hI2
  have hFr0 := openInitState_framesNoParam prog env₁ q s₀ ⟨ob, hGet, hNoP⟩ hI2
  have hSymAssoc : ∀ st tr as idx, openMirTyNoParam st = true →
      openMirTyListNoParam as = true →
      env₂.typeSpecs.assocSpecs st tr as idx =
        env₁.typeSpecs.assocSpecs st tr as idx :=
    fun st tr as idx h1 h2 => Eq.symm (hAssoc st tr as idx h1 h2)
  let ⟨hReach1, hFrS⟩ := openReaches_noParam_congr prog hRegWf env₂ env₁
    (Eq.symm hContracts) (Eq.symm hAdt) hSymAssoc wcs hReach2 hFr0
  have hC := openStep_noParam_congr prog hRegWf env₁ env₂ hContracts hAdt
    hAssoc wcs s hFrS (.done out)
  exact ⟨s₀, s, hI2, hReach1, hC.1.mpr hStep2⟩

/-- Directional congruence for `SatisfiesTraitSemDepth` across `env₁, env₂`
agreeing on `traitContracts`, `adtSpecs`, and `assocSpecs` (on `noParam` types).
-/
theorem satisfiesTraitSemDepth_noParam_congr_dir (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true) :
    ∀ (d : Nat) (env₁ env₂ : OpenExecEnv),
      env₁.traitContracts = env₂.traitContracts →
      env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs →
      (∀ s tr as idx, openMirTyNoParam s = true →
        openMirTyListNoParam as = true →
        env₁.typeSpecs.assocSpecs s tr as idx =
          env₂.typeSpecs.assocSpecs s tr as idx) →
      ∀ (selfTy : OpenMirTy) (tr : TraitDefId) (traitArgs : List OpenMirTy)
        (contract : TraitContract),
        SatisfiesTraitSemDepth prog env₁ d selfTy tr traitArgs contract →
        SatisfiesTraitSemDepth prog env₂ d selfTy tr traitArgs contract
  | 0, _, _, _, _, _, _, _, _, _, hSat => hSat
  | d + 1, env₁, env₂, hContracts, hAdt, hAssoc, selfTy, traitId, traitArgs,
      contract, hSat => by
      unfold SatisfiesTraitSemDepth at hSat
      unfold SatisfiesTraitSemDepth
      let env₁C : OpenExecEnv :=
        { env₁ with
          typeSpecs :=
            { env₁.typeSpecs with paramSpecs := [], paramInvs := [] } }
      let env₂C : OpenExecEnv :=
        { env₂ with
          typeSpecs :=
            { env₂.typeSpecs with paramSpecs := [], paramInvs := [] } }
      have hCC : env₁C.traitContracts = env₂C.traitContracts := hContracts
      have hCAdt : env₁C.typeSpecs.adtSpecs = env₂C.typeSpecs.adtSpecs := hAdt
      have hCAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
          openMirTyListNoParam as = true →
          env₁C.typeSpecs.assocSpecs s tr as idx =
            env₂C.typeSpecs.assocSpecs s tr as idx := hAssoc
      let selfN := normalizeOpenTy prog.traitRegistry normFuel selfTy
      let argsN := traitArgs.map (normalizeOpenTy prog.traitRegistry normFuel)
      refine ⟨hSat.1, by rw [← hContracts]; exact hSat.2.1, hSat.2.2.1,
        hSat.2.2.2.1, hSat.2.2.2.2.1, ?_, ?_, ?_⟩
      · intro a hMem
        let ⟨hACl, hASupp, aSp, hAEval, hAWf⟩ := hSat.2.2.2.2.2.1 a hMem
        refine ⟨hACl, hASupp, aSp, ?_, hAWf⟩
        rw [← evalOpenTySpec_noParam_congr prog hRegWf env₁C env₂C hCAdt hCAssoc
          a (openMirTy_isClosed_noParam a hACl)]
        exact hAEval
      · let ⟨selfSpec, hSEval, hSWf, hSInv⟩ := hSat.2.2.2.2.2.2.1
        refine ⟨selfSpec, ?_, hSWf, hSInv⟩
        rw [← evalOpenTySpec_noParam_congr prog hRegWf env₁C env₂C hCAdt hCAssoc
          selfN (openMirTy_isClosed_noParam selfN hSat.2.2.1)]
        exact hSEval
      · let ⟨binding, hBind, hZero, hWcs, assocSpecs, hAssEq, hAssWf,
            hAssTypes, selfSpec, argSpecs, hSelfSp, hArgSp, hMethods⟩ :=
          hSat.2.2.2.2.2.2.2
        have hBindWcs := implRegistryEntriesWf_whereClosed prog.traitRegistry
          ⟨selfN, traitId, argsN⟩ binding (bool_and_right hRegWf) hBind
        have hSelfNoP := openMirTy_isClosed_noParam selfN hSat.2.2.1
        have hArgsNoP : openMirTyListNoParam argsN = true := by
          have hAux : ∀ xs : List OpenMirTy,
              (∀ a, a ∈ xs → OpenMirTy.isClosed a = true) →
              openMirTyListNoParam xs = true := by
            intro xs hAll
            induction xs with
            | nil => rfl
            | cons a as ih =>
                exact bool_and_eq_true
                  (openMirTy_isClosed_noParam a (hAll a (List.Mem.head as)))
                  (ih (fun x hx => hAll x (List.Mem.tail a hx)))
          exact hAux argsN (fun a hMem => (hSat.2.2.2.2.2.1 a hMem).1)
        refine ⟨binding, hBind, hZero, ?_, assocSpecs, ?_, hAssWf, ?_,
          selfSpec, argSpecs, ?_, ?_, ?_⟩
        · intro wc hMem
          have hWcCl := whereClause_isClosedList_mem binding.whereClauses wc
            hBindWcs hMem
          cases wc with
          | traitBound wSelf wTr wArgs =>
              let ⟨wC, hWC, hWSat⟩ := hWcs (.traitBound wSelf wTr wArgs) hMem
              refine ⟨wC, by rw [← hCC]; exact hWC, ?_⟩
              exact satisfiesTraitSemDepth_noParam_congr_dir prog hRegWf d env₁C
                env₂C hCC hCAdt hCAssoc wSelf wTr wArgs wC hWSat
          | isSized ty =>
              let ⟨hSzSupp, sp, hSp, hWf, hSz⟩ := hWcs (.isSized ty) hMem
              refine ⟨hSzSupp, sp, ?_, hWf, hSz⟩
              rw [← evalOpenTySpec_noParam_congr prog hRegWf env₁C env₂C hCAdt
                hCAssoc ty (openMirTy_isClosed_noParam ty hWcCl)]
              exact hSp
          | typeEq lhs rhs =>
              let ⟨hEqSupp, hBeq, sp, hL, hR, hWf⟩ :=
                hWcs (.typeEq lhs rhs) hMem
              refine ⟨hEqSupp, hBeq, sp, ?_, ?_, hWf⟩
              · rw [← evalOpenTySpec_noParam_congr prog hRegWf env₁C env₂C hCAdt
                  hCAssoc lhs
                  (openMirTy_isClosed_noParam lhs (bool_and_left hWcCl))]
                exact hL
              · rw [← evalOpenTySpec_noParam_congr prog hRegWf env₁C env₂C hCAdt
                  hCAssoc rhs
                  (openMirTy_isClosed_noParam rhs (bool_and_right hWcCl))]
                exact hR
        · unfold resolveTraitAssocSpecs
          rw [← resolveTraitAssocSpecsAux_noParam_congr prog hRegWf env₁C env₂C
            hCAdt hCAssoc selfN traitId argsN hSelfNoP hArgsNoP 0
            contract.assocTypeCount]
          exact hAssEq
        · intro idx hLt
          let ⟨rhsTy, rhsSpec, hLook, hRhsCl, hRhsEval, hRhsWf⟩ :=
            hAssTypes idx hLt
          refine ⟨rhsTy, rhsSpec, hLook, hRhsCl, ?_, hRhsWf⟩
          rw [← evalOpenTySpec_noParam_congr prog hRegWf env₁C env₂C hCAdt
            hCAssoc rhsTy (openMirTy_isClosed_noParam rhsTy hRhsCl)]
          exact hRhsEval
        · rw [← evalOpenTySpec_noParam_congr prog hRegWf env₁C env₂C hCAdt
            hCAssoc selfN hSelfNoP]
          exact hSelfSp
        · rw [← evalNormOpenTySpecList_noParam_congr
            env₁C.typeSpecs env₂C.typeSpecs hCAdt hCAssoc argsN hArgsNoP]
          exact hArgSp
        · intro mspec hMem
          let ⟨calleeId, calleeBody, hCalId, hCalGet, hCalP0, hCalNoP,
              hCalUns, hCalAdm, hArgLen, hRetEq, hArgsEq, hBehs⟩ :=
            hMethods mspec hMem
          refine ⟨calleeId, calleeBody, hCalId, hCalGet, hCalP0, hCalNoP,
            hCalUns, ?_, hArgLen, hRetEq, hArgsEq, ?_⟩
          · refine ⟨hCalAdm.1, hCalAdm.2.1, hCalAdm.2.2.1, hCalAdm.2.2.2.1,
              hCalAdm.2.2.2.2.1, hCalAdm.2.2.2.2.2.1, hCalAdm.2.2.2.2.2.2.1,
              hCalAdm.2.2.2.2.2.2.2.1, hCalAdm.2.2.2.2.2.2.2.2.1, ?_⟩
            exact (openLocalsAdmitted_noParam_congr prog hRegWf env₁C env₂C hCAdt
              hCAssoc calleeBody.locals
              (openBodyNoParam_parts calleeBody hCalNoP).1).mp
              hCalAdm.2.2.2.2.2.2.2.2.2
          · intro argVals hMatch hPre
            have hInstArgNoP := openTyListsNormEq_noParam prog.traitRegistry
              hRegWf calleeBody.sig.argTys _ hArgsEq
              (openBodyNoParam_parts calleeBody hCalNoP).2.1
            rw [← checkOpenArgsMatch_noParam_congr prog hRegWf env₁C env₂C hCAdt
              hAssoc argVals _ hInstArgNoP] at hMatch
            let ⟨hCWf, hCBeh⟩ := hBehs argVals hMatch hPre
            refine ⟨?_, ?_⟩
            · exact openWellFormed_noParam_congr
                (entryOpenProgForBody prog calleeId) hRegWf env₁C env₂C hCC
                hCAdt hCAssoc calleeBody.sig.whereClauses { args := argVals }
                calleeBody hCalGet hCalNoP hCWf
            · intro out hBeh2
              exact hCBeh out
                (openBehavior_noParam_congr
                  (entryOpenProgForBody prog calleeId) hRegWf env₁C env₂C hCC
                  hCAdt hCAssoc calleeBody.sig.whereClauses { args := argVals }
                  out calleeBody hCalGet hCalNoP hBeh2)

/-- `SatisfiesTraitSem` is invariant under changing `paramSpecs`/`paramInvs`
and out-of-scope `assocSpecs` (requiring equality only on `noParam` types). -/
theorem satisfiesTraitSem_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hContracts : env₁.traitContracts = env₂.traitContracts)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (selfTy : OpenMirTy) (tr : TraitDefId) (traitArgs : List OpenMirTy)
    (contract : TraitContract) :
    SatisfiesTraitSem prog env₁ selfTy tr traitArgs contract ↔
      SatisfiesTraitSem prog env₂ selfTy tr traitArgs contract :=
  ⟨satisfiesTraitSemDepth_noParam_congr_dir prog hRegWf traitCheckDepth env₁ env₂
      hContracts hAdt hAssoc selfTy tr traitArgs contract,
   satisfiesTraitSemDepth_noParam_congr_dir prog hRegWf traitCheckDepth env₂ env₁
      (Eq.symm hContracts) (Eq.symm hAdt)
      (fun s tr as idx h1 h2 => Eq.symm (hAssoc s tr as idx h1 h2))
      selfTy tr traitArgs contract⟩

/-- Congruence on normalized `ty`: evaluating `normalizeOpenTy ... ty` under
`env'` equals evaluating `substAndNormalize σ ty` under `baseClosed`. -/
theorem evalOpenTySpec_subst_param_eq_norm (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (paramInvs : List (List AllocByte → Prop))
    (hLenEq : paramSpecs.length = σ.length)
    (hMap : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        OpenMirTy.isClosed ty = true)
    (ty : OpenMirTy) (hNoTup : openTyNoOpenTuple ty = true) :
    let baseClosed : TypeSpecEnv :=
      { env.typeSpecs with paramSpecs := [], paramInvs := [] }
    let assocSpecFn := instAssocSpecs prog.traitRegistry env.typeSpecs σ
    let env' : OpenExecEnv :=
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          paramInvs assocSpecFn) }
    evalOpenTySpec prog.traitRegistry normFuel env'.typeSpecs
        (normalizeOpenTy prog.traitRegistry normFuel ty) =
      evalOpenTySpec prog.traitRegistry normFuel baseClosed
        (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) := by
  intro baseClosed assocSpecFn env'
  have h1 :
      evalOpenTySpec prog.traitRegistry normFuel env'.typeSpecs
          (normalizeOpenTy prog.traitRegistry normFuel ty) =
        evalOpenTySpec prog.traitRegistry normFuel env'.typeSpecs ty := by
    unfold evalOpenTySpec
    rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf ty,
      normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
        (normalizeOpenTyStep prog.traitRegistry ty),
      normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf ty]
  rw [h1]
  exact evalOpenTySpec_subst_param_eq prog hRegWf env σ paramSpecs paramInvs
    hLenEq hMap ty hNoTup

/-- `substAndNormalize` produces a fixed point of `normalizeOpenTy`. -/
theorem normalizeOpenTy_substAndNormalize_idem (reg : TraitRegistry)
    (hRegWf : TraitRegistryWf reg = true) (σ : List OpenMirTy)
    (ty : OpenMirTy) :
    normalizeOpenTy reg normFuel (OpenMirTy.substAndNormalize reg normFuel σ ty) =
      OpenMirTy.substAndNormalize reg normFuel σ ty := by
  dsimp only [OpenMirTy.substAndNormalize]
  rw [normalizeOpenTy_normFuel_eq_step reg hRegWf (OpenMirTy.subst σ ty),
    normalizeOpenTy_normFuel_eq_step reg hRegWf
      (normalizeOpenTyStep reg (OpenMirTy.subst σ ty)),
    normalizeOpenTyStep_idempotent reg hRegWf (OpenMirTy.subst σ ty)]

/-- Elementwise fixed-point law for `substAndNormalize`. -/
theorem map_normalizeOpenTy_substAndNormalize_idem (reg : TraitRegistry)
    (hRegWf : TraitRegistryWf reg = true) (σ : List OpenMirTy) :
    ∀ args : List OpenMirTy,
      List.map (normalizeOpenTy reg normFuel)
          (List.map (OpenMirTy.substAndNormalize reg normFuel σ) args) =
        List.map (OpenMirTy.substAndNormalize reg normFuel σ) args := by
  intro args
  induction args with
  | nil =>
      rw [map_nil', map_nil']
  | cons a as ih =>
      rw [map_cons', map_cons']
      rw [normalizeOpenTy_substAndNormalize_idem reg hRegWf σ a, ih]

/-- Elementwise `substAndNormalize (normalizeOpenTy ...)` equality. -/
theorem map_substAndNormalize_normalize_eq (reg : TraitRegistry)
    (hRegWf : TraitRegistryWf reg = true) (σ : List OpenMirTy) :
    ∀ args : List OpenMirTy,
      List.map (OpenMirTy.substAndNormalize reg normFuel σ)
          (List.map (normalizeOpenTy reg normFuel) args) =
        List.map (OpenMirTy.substAndNormalize reg normFuel σ) args := by
  intro args
  induction args with
  | nil =>
      rw [map_nil', map_nil']
  | cons a as ih =>
      rw [map_cons', map_cons', map_cons']
      rw [substAndNormalize_normalize_eq reg hRegWf σ a, ih]

/-- Elementwise invariance of `substAndNormalize` on `isClosedList` inputs. -/
theorem map_substAndNormalize_isClosed_eq (reg : TraitRegistry)
    (hRegWf : TraitRegistryWf reg = true) (σ : List OpenMirTy) :
    ∀ args : List OpenMirTy,
      OpenMirTy.isClosedList (args.map (normalizeOpenTy reg normFuel)) = true →
      List.map (OpenMirTy.substAndNormalize reg normFuel σ) args =
        args.map (normalizeOpenTy reg normFuel) := by
  intro args hCl
  induction args with
  | nil =>
      rw [map_nil', map_nil']
  | cons a as ih =>
      rw [map_cons'] at hCl
      unfold OpenMirTy.isClosedList at hCl
      have ha := bool_and_left hCl
      have hSub :
          OpenMirTy.substAndNormalize reg normFuel σ a =
            normalizeOpenTy reg normFuel a := by
        rw [← substAndNormalize_normalize_eq reg hRegWf σ a]
        dsimp only [OpenMirTy.substAndNormalize]
        rw [normalizeOpenTy_normFuel_eq_step reg hRegWf
            (OpenMirTy.subst σ (normalizeOpenTy reg normFuel a)),
          openMirTy_subst_isClosed σ (normalizeOpenTy reg normFuel a) ha,
          normalizeOpenTyStep_isClosed reg (normalizeOpenTy reg normFuel a) ha]
      rw [map_cons', map_cons']
      rw [hSub, ih (bool_and_right hCl)]

/-- Transfer `WhereClauseSem` on `WhereClause.substAndNormalize σ wc` into
`WhereClauseParamSem` on `wc` at the constructed environment with
`(paramSpecs, paramInvs, assocSpecFn)`. -/
theorem whereClauseParamSem_of_discharged (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (hLenEq : paramSpecs.length = σ.length)
    (hMap : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        WellFormedTypeLayoutSpec sp ∧
        OpenMirTy.isClosed ty = true)
    (wc : WhereClause)
    (hBound : openWhereClausesBounded normFuel [wc] = true)
    (hSem : WhereClauseSem prog env
      (WhereClause.substAndNormalize prog.traitRegistry normFuel σ wc)) :
    let paramInvs := List.replicate paramSpecs.length (fun _ : List AllocByte => True)
    let assocSpecFn := instAssocSpecs prog.traitRegistry env.typeSpecs σ
    let env' : OpenExecEnv :=
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          paramInvs assocSpecFn) }
    WhereClauseParamSem prog env' wc := by
  intro paramInvs assocSpecFn env'
  have hMap' : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        OpenMirTy.isClosed ty = true := by
    intro i ty hG
    let ⟨sp, h1, h2, _, h4⟩ := hMap i ty hG
    exact ⟨sp, h1, h2, h4⟩
  cases wc with
  | isSized ty =>
      dsimp only [openWhereClausesBounded] at hBound
      have hOk := bool_and_left hBound
      have hNoTup := bool_and_right hOk
      dsimp only [WhereClause.substAndNormalize, WhereClauseSem] at hSem
      let ⟨_, sp, hEval, hWf, hSz⟩ := hSem
      dsimp only [WhereClauseParamSem]
      refine ⟨sp, ?_, hWf, hSz⟩
      rw [evalOpenTySpec_subst_param_eq prog hRegWf env σ paramSpecs paramInvs
        hLenEq hMap' ty hNoTup]
      exact hEval
  | typeEq lhs rhs =>
      dsimp only [openWhereClausesBounded] at hBound
      have hOk := bool_and_left hBound
      have hLTup := bool_and_right (bool_and_left hOk)
      have hRTup := bool_and_right hOk
      dsimp only [WhereClause.substAndNormalize, WhereClauseSem] at hSem
      let ⟨_, _, sp, hL, hR, hWf⟩ := hSem
      dsimp only [WhereClauseParamSem]
      refine ⟨sp, ?_, ?_, hWf⟩
      · rw [evalOpenTySpec_subst_param_eq prog hRegWf env σ paramSpecs paramInvs
          hLenEq hMap' lhs hLTup]
        exact hL
      · rw [evalOpenTySpec_subst_param_eq prog hRegWf env σ paramSpecs paramInvs
          hLenEq hMap' rhs hRTup]
        exact hR
  | traitBound selfTy tr args =>
      dsimp only [openWhereClausesBounded] at hBound
      have hOk := bool_and_left hBound
      have hSTup := bool_and_right (bool_and_left hOk)
      have hATups := bool_and_right hOk
      dsimp only [WhereClause.substAndNormalize, WhereClauseSem] at hSem
      let ⟨contract, hContract, hSat⟩ := hSem
      let envC : OpenExecEnv :=
        { env with
          typeSpecs :=
            { env.typeSpecs with paramSpecs := [], paramInvs := [] } }
      let selfSub := OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
        selfTy
      let argsSub := args.map
        (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
      have hSatOrig :
          SatisfiesTraitSem prog envC selfSub tr argsSub contract := hSat
      have hSat' := hSat
      unfold SatisfiesTraitSem at hSat'
      rw [traitCheckDepth] at hSat'
      unfold SatisfiesTraitSemDepth at hSat'
      have hSelfSubIdem :
          normalizeOpenTy prog.traitRegistry normFuel selfSub = selfSub :=
        normalizeOpenTy_substAndNormalize_idem prog.traitRegistry hRegWf σ
          selfTy
      have hArgsSubIdem :
          List.map (normalizeOpenTy prog.traitRegistry normFuel) argsSub =
            argsSub :=
        map_normalizeOpenTy_substAndNormalize_idem prog.traitRegistry hRegWf σ
          args
      let ⟨_, _, _, _, hArgsSubLen, hArgsSubWf, hSelfSpecBox, hBindEx⟩ := hSat'
      let ⟨_, _, _, _, assocSpecs, hAssEq, hAssWf, _⟩ := hBindEx
      rw [hSelfSubIdem] at hSelfSpecBox hAssEq
      rw [hArgsSubIdem] at hArgsSubLen hArgsSubWf hAssEq
      dsimp only [WhereClauseParamSem]
      refine ⟨contract, hContract,
        by rw [length_map_eq]; rw [length_map_eq] at hArgsSubLen; exact hArgsSubLen,
        ?_, ?_, ?_, ?_⟩
      · intro a hMem
        let ⟨a₀, ha₀Mem, ha₀Eq⟩ := mem_of_mem_map
          (normalizeOpenTy prog.traitRegistry normFuel) hMem
        subst ha₀Eq
        have ha₀Tup : openTyNoOpenTuple a₀ = true :=
          openTyListNoOpenTuple_mem args a₀ hATups ha₀Mem
        have haSubMem :
            OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ a₀ ∈
              argsSub :=
          mem_map_of_mem
            (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ) ha₀Mem
        let ⟨_, _, aSp, hAEval, hAWf⟩ := hArgsSubWf _ haSubMem
        refine ⟨aSp, ?_, hAWf⟩
        rw [evalOpenTySpec_subst_param_eq_norm prog hRegWf env σ paramSpecs
          paramInvs hLenEq hMap' a₀ ha₀Tup]
        exact hAEval
      · let ⟨selfSpec, hSEval, hSWf, hSInv⟩ := hSelfSpecBox
        have hSEval' :
            evalOpenTySpec prog.traitRegistry normFuel env'.typeSpecs
                (normalizeOpenTy prog.traitRegistry normFuel selfTy) =
              some selfSpec := by
          rw [evalOpenTySpec_subst_param_eq_norm prog hRegWf env σ paramSpecs
            paramInvs hLenEq hMap' selfTy hSTup]
          exact hSEval
        refine ⟨selfSpec, hSEval', hSWf, ?_⟩
        revert hSEval'
        cases hSN : normalizeOpenTy prog.traitRegistry normFuel selfTy with
        | param i =>
            intro hSEval'
            unfold evalOpenTySpec at hSEval'
            rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
              (.param i)] at hSEval'
            dsimp only [normalizeOpenTyStep, evalNormOpenTySpec, env',
              substTypeSpecEnv] at hSEval'
            have hInvGet :
                openListGet? env'.typeSpecs.paramInvs i =
                  some (fun _ => True) :=
              openListGet?_replicate (fun _ : List AllocByte => True)
                paramSpecs i selfSpec hSEval'
            dsimp only [env', substTypeSpecEnv, paramInvs] at hInvGet
            dsimp only [env', substTypeSpecEnv, paramInvs]
            rw [hInvGet]
            exact fun bs hLang _ => hSInv .none bs hLang
        | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
        | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _
        | assocProj _ _ _ _ | unsupported =>
            intro hSEval'; exact hSInv
      · refine ⟨assocSpecs, ?_, hAssWf⟩
        have hAuxEq :
            ∀ rem idx : Nat,
              resolveTraitAssocSpecsAux prog env'
                  (normalizeOpenTy prog.traitRegistry normFuel selfTy) tr
                  (args.map (normalizeOpenTy prog.traitRegistry normFuel)) idx
                  rem =
                resolveTraitAssocSpecsAux prog envC selfSub tr argsSub idx
                  rem := by
          intro rem
          induction rem with
          | zero => intro _; rfl
          | succ r ih =>
              intro idx
              unfold resolveTraitAssocSpecsAux
              have hSIdem :
                  OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                      (normalizeOpenTy prog.traitRegistry normFuel selfTy) =
                    selfSub :=
                substAndNormalize_normalize_eq prog.traitRegistry hRegWf σ
                  selfTy
              have hAIdem :
                  List.map
                      (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
                      (List.map (normalizeOpenTy prog.traitRegistry normFuel)
                        args) =
                    argsSub :=
                map_substAndNormalize_normalize_eq prog.traitRegistry hRegWf σ
                  args
              have hProj := evalOpenTySpec_subst_assocProj prog hRegWf env σ
                paramSpecs paramInvs
                (normalizeOpenTy prog.traitRegistry normFuel selfTy) tr
                (args.map (normalizeOpenTy prog.traitRegistry normFuel)) idx
              rw [hSIdem, hAIdem] at hProj
              dsimp only [env', envC] at hProj
              dsimp only [env', envC]
              rw [hProj, ih (idx + 1)]
        unfold resolveTraitAssocSpecs at hAssEq
        unfold resolveTraitAssocSpecs
        rw [hAuxEq contract.assocTypeCount 0]
        exact hAssEq
      · intro hSelfCl hArgsCl
        have hSelfSubEq :
            selfSub = normalizeOpenTy prog.traitRegistry normFuel selfTy := by
          dsimp only [selfSub]
          rw [← substAndNormalize_normalize_eq prog.traitRegistry hRegWf σ
            selfTy]
          dsimp only [OpenMirTy.substAndNormalize]
          rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
            openMirTy_subst_isClosed σ _ hSelfCl,
            normalizeOpenTyStep_isClosed prog.traitRegistry _ hSelfCl]
        have hArgsSubEq :
            argsSub = args.map (normalizeOpenTy prog.traitRegistry normFuel) :=
          map_substAndNormalize_isClosed_eq prog.traitRegistry hRegWf σ args
            hArgsCl
        have hSatClosed :
            SatisfiesTraitSem prog envC
              (normalizeOpenTy prog.traitRegistry normFuel selfTy) tr
              (args.map (normalizeOpenTy prog.traitRegistry normFuel))
              contract := by
          rw [← hSelfSubEq, ← hArgsSubEq]
          exact hSatOrig
        have hAssocNoP :
            ∀ s tr' as' idx, openMirTyNoParam s = true →
              openMirTyListNoParam as' = true →
              envC.typeSpecs.assocSpecs s tr' as' idx =
                env'.typeSpecs.assocSpecs s tr' as' idx := by
          intro s tr' as' idx h1 h2
          dsimp only [env', envC, substTypeSpecEnv, assocSpecFn, instAssocSpecs]
          rw [bool_and_eq_true h1 h2]
          rfl
        exact (satisfiesTraitSem_noParam_congr prog hRegWf envC env' rfl rfl
          hAssocNoP _ tr _ contract).mp hSatClosed

/-- Lift `whereClauseParamSem_of_discharged` across `wcs`. -/
theorem allWhereParamsSem_of_discharged (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (hLenEq : paramSpecs.length = σ.length)
    (hMap : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        WellFormedTypeLayoutSpec sp ∧
        OpenMirTy.isClosed ty = true) :
    ∀ wcs : List WhereClause,
      openWhereClausesBounded normFuel wcs = true →
      AllWhereDischarged prog env σ wcs →
      let paramInvs :=
        List.replicate paramSpecs.length (fun _ : List AllocByte => True)
      let assocSpecFn := instAssocSpecs prog.traitRegistry env.typeSpecs σ
      let env' : OpenExecEnv :=
        { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
            paramInvs assocSpecFn) }
      AllWhereParamsSem prog env' wcs
  | [], _, _ => True.intro
  | wc :: rest, hBound, hDisch => by
      dsimp only [openWhereClausesBounded] at hBound
      have hHeadB := bool_and_left hBound
      have hRestB := bool_and_right hBound
      have hOneB : openWhereClausesBounded normFuel [wc] = true := by
        dsimp only [openWhereClausesBounded]
        exact bool_and_eq_true hHeadB rfl
      have hHead := whereClauseParamSem_of_discharged prog hRegWf env σ
        paramSpecs hLenEq hMap wc hOneB (hDisch wc (List.Mem.head rest))
      have hTail := allWhereParamsSem_of_discharged prog hRegWf env σ
        paramSpecs hLenEq hMap rest hRestB
        (fun w hw => hDisch w (List.Mem.tail wc hw))
      exact ⟨hHead, hTail⟩

/-- `ClosedOpenInstantiationTransfer`: constructs concrete `paramSpecs`,
`paramInvs`, and `assocSpecs`, discharges `AllWhereParamsSem` **from**
`AllWhereDischarged`, and invokes `ParametricBodyVerified` to yield
`OpenWellFormed` without any trust-bypassing `wellFormedTransfer` parameter. -/
theorem ClosedOpenInstantiationTransfer (prog : OpenProgram) (env : OpenExecEnv)
    (defId : DefId) (ob : OpenBody) (σ : List OpenMirTy)
    (safetyPre : OpenExecEnv → List Val → Prop)
    (hParam : ParametricBodyVerified prog env defId ob safetyPre)
    (hLen : σ.length = ob.sig.tyParamCount)
    (hWfSubst : AllSubstTypesWellFormed prog env σ)
    (hWhereDisch : AllWhereDischarged prog env σ ob.sig.whereClauses)
    (hBounded : openWhereClausesBounded normFuel ob.sig.whereClauses = true) :
    ∃ paramSpecs : List TypeLayoutSpec,
      ∃ paramInvs : List (List AllocByte → Prop),
      let assocSpecFn := instAssocSpecs prog.traitRegistry env.typeSpecs σ
      let env' : OpenExecEnv :=
        { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
            paramInvs assocSpecFn) }
      paramSpecs.length = ob.sig.tyParamCount ∧
      AllParamSpecsWf paramSpecs ∧
      AllParamInvsWf paramSpecs paramInvs ∧
      AllWhereParamsSem prog env' ob.sig.whereClauses ∧
      OpenBodyStaticAdmitted prog env' ob ∧
      ∀ args : List Val,
        ValidOpenEntryArgs prog env' ob args →
        (ob.isUnsafe = true → safetyPre env' args) →
        OpenWellFormed (entryOpenProgForBody prog defId) env'
          ob.sig.whereClauses { args := args } := by
  let ⟨paramSpecs, hPsLen, hPsWf, _, hMap⟩ :=
    substSpecs_of_allSubstTypesWellFormed prog env σ hWfSubst
  let paramInvs :=
    List.replicate paramSpecs.length (fun _ : List AllocByte => True)
  let assocSpecFn := instAssocSpecs prog.traitRegistry env.typeSpecs σ
  let env' : OpenExecEnv :=
    { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
        paramInvs assocSpecFn) }
  have hInvsWf : AllParamInvsWf paramSpecs paramInvs :=
    replicate_true_paramInvsWf paramSpecs hPsWf
  have hWhereSem : AllWhereParamsSem prog env' ob.sig.whereClauses :=
    allWhereParamsSem_of_discharged prog hParam.2.1 env σ paramSpecs hPsLen
      hMap ob.sig.whereClauses hBounded hWhereDisch
  have hPsLenTy : paramSpecs.length = ob.sig.tyParamCount :=
    Eq.trans hPsLen hLen
  let ⟨hAdm, hWfs⟩ := hParam.2.2.2 paramSpecs paramInvs assocSpecFn hPsLenTy
    hPsWf hInvsWf hWhereSem
  exact ⟨paramSpecs, paramInvs, hPsLenTy, hPsWf, hInvsWf, hWhereSem, hAdm, hWfs⟩

end Anneal.Generic

end
