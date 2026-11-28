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
public import Anneal.Generic.Erasure.OpenTransfer
public import Anneal.Generic.Erasure.Day1Bridge

public section

namespace Anneal.Generic

open Trusted.MirAst Trusted.MirSemantics
open ErasureInternal

/-!
# Lockstep Simulation & `ClosedInstantiationTransfer`
(`Anneal.Generic.Erasure.Simulation`)

Simulation relations (`ValRel`, `SlotRel`, `LocalsRel`, `StateRel`),
lockstep execution simulation between erased Day-1 `evalStep` and
`OpenStep`, and the top-level `ClosedInstantiationTransfer` theorem.
-/

noncomputable def erasedTy (prog : OpenProgram) (σ : List OpenMirTy)
    (ty : OpenMirTy) : MirTy :=
  eraseOpenTy (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty)

private theorem erasedTy_def (prog : OpenProgram) (σ : List OpenMirTy)
    (ty : OpenMirTy) :
    eraseOpenTy (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) =
      erasedTy prog σ ty := by
  unfold erasedTy; rfl

private theorem map_substAndNormalize_eq_erasedTy (prog : OpenProgram)
    (σ : List OpenMirTy) (tys : List OpenMirTy) :
    tys.map (fun ty =>
      eraseOpenTy
        (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty)) =
      tys.map (erasedTy prog σ) := by
  unfold erasedTy; rfl

def ValRel (mty : MirTy) (vd vo : Val) : Prop :=
  checkVal vd mty = true ∧
  (vd = vo ∨
   (mty = .unit ∧ vd = .unit ∧ vo = .bytes []) ∨
   (∃ ety : EnumTy, mty = .enum ety ∧ isZstEnumTy ety = true ∧
     vd = .enumVal ety 0 ∧ vo = .bytes []))

def SlotRel (mty : MirTy) (sd so : LocalSlot) : Prop :=
  (sd = .dead ∧ so = .dead) ∨
  (sd = .immediate none ∧ so = .immediate none) ∨
  (∃ vd vo : Val, sd = .immediate (some vd) ∧ so = .immediate (some vo) ∧
    ValRel mty vd vo) ∨
  (sd = liveUninitSlot mty ∧
    (mty = .unit ∨ ∃ ety : EnumTy, mty = .enum ety ∧ isZstEnumTy ety = true) ∧
    so = .immediate none)

def LocalsRel (prog : OpenProgram) (σ : List OpenMirTy) :
    List OpenMirTy → List LocalSlot → List LocalSlot → Prop
  | [], [], [] => True
  | ty :: tys, sd :: sds, so :: sos =>
      SlotRel (erasedTy prog σ ty) sd so ∧ LocalsRel prog σ tys sds sos
  | _, _, _ => False

def StateRel (prog : OpenProgram) (σ : List OpenMirTy)
    (defId : DefId) (ob : OpenBody) (ds : State) (os : OpenState) : Prop :=
  ∃ (df : FrameState) (of_ : OpenFrameState),
    ds.frames = [df] ∧
    os.frames = [of_] ∧
    df.defId = defId ∧
    of_.defId = defId ∧
    df.blockIdx = of_.blockIdx ∧
    df.stmtIdx = of_.stmtIdx ∧
    of_.retDst = none ∧
    ds.callerMem = ⟨[]⟩ ∧
    os.callerMem = ⟨[]⟩ ∧
    ds.mem = entryMemory ∧
    os.mem = MemoryState.empty ∧
    LocalsRel prog σ ob.locals df.locals of_.locals

private theorem openLiveUninitSlot_slotRel (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (σ : List OpenMirTy) (ty : OpenMirTy) :
    SlotRel (erasedTy prog σ ty) (liveUninitSlot (erasedTy prog σ ty))
      (openLiveUninitSlot prog ty) := by
  unfold openLiveUninitSlot erasedTy
  cases hCl : OpenMirTy.toClosedMirTy?
      (normalizeOpenTy prog.traitRegistry normFuel ty) with
  | some m₀ =>
      have hSub : OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty =
          normalizeOpenTy prog.traitRegistry normFuel ty := by
        rw [← substAndNormalize_normalize_eq prog.traitRegistry hRegWf σ ty]
        exact toClosedMirTy?_substAndNormalize_eq prog.traitRegistry σ hCl
      rw [hSub]
      dsimp only [eraseOpenTy]
      rw [hCl]
      cases m₀ with
      | unit =>
          exact .inr (.inr (.inl ⟨.unit, .unit, rfl, rfl, ⟨rfl, .inl rfl⟩⟩))
      | enum ety =>
          cases hZ : isZstEnumTy ety with
          | false =>
              dsimp only [liveUninitSlot]
              rw [hZ]
              exact .inr (.inl ⟨rfl, rfl⟩)
          | true =>
              dsimp only [liveUninitSlot]
              rw [hZ]
              have hChk : checkVal (.enumVal ety 0) (.enum ety) = true := by
                unfold isZstEnumTy at hZ
                revert hZ
                cases hTag : ety.tagRepr with
                | scalar _ _ => intro hZ; cases hZ
                | zeroSized =>
                    intro hZ
                    have hAdm : enumAdmitted ety = true := by
                      rw [← hZ]
                    have hNE : (!ety.discriminants.isEmpty) = true := by
                      unfold enumAdmitted at hAdm
                      exact bool_and_left (bool_and_left (bool_and_left
                        (bool_and_left hAdm)))
                    dsimp only [checkVal, Val.ty?]
                    rw [hAdm, nat_list_nonempty_zero_lt ety.discriminants hNE]
                    exact enumTy_beq_self ety
              exact .inr (.inr (.inl ⟨.enumVal ety 0, .enumVal ety 0, rfl, rfl,
                ⟨hChk, .inl rfl⟩⟩))
      | bool | int _ _ | never | char | ordering | tuple _ | ref _ _
      | rawPtr _ _ | slice _ | str | rangeTo _ | rangeFrom _ | array _ _
      | unsupported | option _ | range _ | box _ | vec _
      | struct_ _ _ | recAdt _ _ | recSelf _ =>
          exact .inr (.inl ⟨rfl, rfl⟩)
  | none =>
      cases hM : eraseOpenTy
          (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) with
      | unit =>
          exact .inr (.inr (.inr ⟨rfl, .inl rfl, rfl⟩))
      | enum ety =>
          cases hZ : isZstEnumTy ety with
          | true =>
              refine .inr (.inr (.inr ⟨?_, .inr ⟨ety, rfl, hZ⟩, rfl⟩))
              rfl
          | false =>
              refine .inr (.inl ⟨?_, rfl⟩)
              dsimp only [liveUninitSlot]; rw [ite_cond_false hZ]
      | bool | int _ _ | never | char | ordering | tuple _ | ref _ _
      | rawPtr _ _ | slice _ | str | rangeTo _ | rangeFrom _ | array _ _
      | unsupported | option _ | range _ | box _ | vec _
      | struct_ _ _ | recAdt _ _ | recSelf _ =>
          exact .inr (.inl ⟨rfl, rfl⟩)

private theorem localsRel_getElem? (prog : OpenProgram) (σ : List OpenMirTy) :
    ∀ {tys : List OpenMirTy} {sds sos : List LocalSlot} (lid : Nat),
      LocalsRel prog σ tys sds sos →
      (openListGet? tys lid = none ∧
       Trusted.MirSemantics.getElem? sds lid = none ∧
       Trusted.MirSemantics.getElem? sos lid = none) ∨
      (∃ (ty : OpenMirTy) (sd so : LocalSlot),
        openListGet? tys lid = some ty ∧
        Trusted.MirSemantics.getElem? sds lid = some sd ∧
        Trusted.MirSemantics.getElem? sos lid = some so ∧
        SlotRel (erasedTy prog σ ty) sd so)
  | [], [], [], _, _ => .inl ⟨rfl, rfl, rfl⟩
  | [], [], _ :: _, _, h => by cases h
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h
  | ty :: tys, sd :: sds, so :: sos, lid, h => by
      cases lid with
      | zero => exact .inr ⟨ty, sd, so, rfl, rfl, rfl, h.1⟩
      | succ j => exact localsRel_getElem? prog σ j h.2

private theorem localsRel_setElem? (prog : OpenProgram) (σ : List OpenMirTy) :
    ∀ {tys : List OpenMirTy} {sds sos : List LocalSlot} (lid : Nat)
      {ty : OpenMirTy} {sd' so' : LocalSlot},
      LocalsRel prog σ tys sds sos →
      openListGet? tys lid = some ty →
      SlotRel (erasedTy prog σ ty) sd' so' →
      ∃ sds' sos',
        setElem? sds lid sd' = some sds' ∧
        setElem? sos lid so' = some sos' ∧
        LocalsRel prog σ tys sds' sos' := by
  intro tys sds sos lid
  induction lid generalizing tys sds sos with
  | zero =>
      intro ty sd' so' hRel hGet hSlot
      cases tys with
      | nil => cases hGet
      | cons ty0 tys' =>
          cases sds with
          | nil => cases hRel
          | cons sd0 sds' =>
              cases sos with
              | nil => cases hRel
              | cons so0 sos' =>
                  cases hGet
                  exact ⟨sd' :: sds', so' :: sos', rfl, rfl, ⟨hSlot, hRel.2⟩⟩
  | succ j ih =>
      intro ty sd' so' hRel hGet hSlot
      cases tys with
      | nil => cases hGet
      | cons ty0 tys' =>
          cases sds with
          | nil => cases hRel
          | cons sd0 sds' =>
              cases sos with
              | nil => cases hRel
              | cons so0 sos' =>
                  let ⟨sds'', sos'', hs1, hs2, hTail⟩ :=
                    ih hRel.2 hGet hSlot
                  dsimp only [setElem?]
                  rw [hs1, hs2]
                  exact ⟨sd0 :: sds'', so0 :: sos'', rfl, rfl, ⟨hRel.1, hTail⟩⟩

private theorem hasStorageAnnotation_eq_open (prog : OpenProgram)
    (σ : List OpenMirTy) (ob : OpenBody) (erasedOb : Body)
    (hObEq : OpenBody.toDay1? (OpenBody.subst prog.traitRegistry normFuel σ ob) =
      some erasedOb) (idx : Nat) :
    hasStorageAnnotation erasedOb idx = openHasStorageAnnotation ob idx := by
  have hBbs := (erasedOb_locals_eq_map prog σ ob erasedOb hObEq).2.2
  unfold hasStorageAnnotation openHasStorageAnnotation
  rw [hBbs]
  have hAux : ∀ bbs : List OpenBasicBlock,
      ((bbs.map (OpenBasicBlock.subst prog.traitRegistry normFuel σ)).map
        eraseOpenBasicBlock).any
        (fun bb => bb.statements.any (stmtHasStorageMarker idx)) =
      bbs.any (fun bb => bb.statements.any (fun st =>
        match st with
        | .storageLive id | .storageDead id => Nat.beq id idx
        | _ => false)) := by
    intro bbs
    induction bbs with
    | nil => rfl
    | cons b bs ih =>
        dsimp only [List.map, List.any, OpenBasicBlock.subst,
          eraseOpenBasicBlock]
        have hStmts :
            ((b.statements.map
              (OpenStatementKind.subst prog.traitRegistry normFuel σ)).map
                eraseOpenStatementKind).any (stmtHasStorageMarker idx) =
            b.statements.any (fun st =>
              match st with
              | .storageLive id | .storageDead id => Nat.beq id idx
              | _ => false) := by
          induction b.statements with
          | nil => rfl
          | cons s ss ihs =>
              dsimp only [List.map, List.any]
              have hHead : stmtHasStorageMarker idx (eraseOpenStatementKind
                  (OpenStatementKind.subst prog.traitRegistry normFuel σ s)) =
                  match s with
                  | .storageLive id | .storageDead id => Nat.beq id idx
                  | _ => false := by
                cases s <;> rfl
              rw [hHead, ihs]
        rw [hStmts, ih]
  exact hAux ob.basicBlocks

private theorem list_drop_cons_getElem? {α : Type} :
    ∀ (xs : List α) (j : Nat) (v : α) (vs : List α),
      xs.drop j = v :: vs →
      Trusted.MirSemantics.getElem? xs j = some v ∧ xs.drop (j + 1) = vs
  | [], j, v, vs, h => by cases j <;> cases h
  | x :: xs, 0, v, vs, h => by cases h; exact ⟨rfl, rfl⟩
  | _ :: xs, j + 1, v, vs, h => list_drop_cons_getElem? xs j v vs h

private theorem list_drop_nil_length_le {α : Type} :
    ∀ (xs : List α) (j : Nat), xs.drop j = [] → xs.length ≤ j
  | [], _, _ => Nat.zero_le _
  | _ :: xs, 0, h => by cases h
  | _ :: xs, j + 1, h =>
      Nat.succ_le_succ (list_drop_nil_length_le xs j h)

private theorem initLocals_rel_aux (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (σ : List OpenMirTy) (ob : OpenBody) (erasedOb : Body)
    (hObEq : OpenBody.toDay1? (OpenBody.subst prog.traitRegistry normFuel σ ob) =
      some erasedOb)
    (args : List Val) (hLenArgs : args.length = erasedOb.argumentCount) :
    ∀ (j : Nat) (tys : List OpenMirTy) (vs : List Val)
      (osLocs : List LocalSlot),
      vs = args.drop j →
      checkArgsMatch vs ((tys.map (erasedTy prog σ)).take vs.length) = true →
      initOpenLocalsBuild prog ob (j + 1) tys vs = some osLocs →
      LocalsRel prog σ tys
        (initLocalsLoop erasedOb args (j + 1) (tys.map (erasedTy prog σ)))
        osLocs := by
  intro j tys
  induction tys generalizing j with
  | nil =>
      intro vs osLocs _ _ hInit
      cases vs with
      | nil => cases hInit; exact True.intro
      | cons _ _ => cases hInit
  | cons ty restTys ih =>
      intro vs osLocs hDrop hChk hInit
      cases vs with
      | nil =>
          have hLe : erasedOb.argumentCount ≤ j := by
            rw [← hLenArgs]
            exact list_drop_nil_length_le args j hDrop.symm
          have hNotLe : Nat.ble (j + 1) erasedOb.argumentCount = false :=
            nat_ble_false (Nat.lt_succ_of_le hLe)
          dsimp only [initOpenLocalsBuild] at hInit
          revert hInit
          cases hRest : initOpenLocalsBuild prog ob (j + 2) restTys [] with
          | none => intro hInit; cases hInit
          | some osRest =>
              intro hInit; cases hInit
              dsimp only [List.map, initLocalsLoop]
              rw [ite_cond_false (nat_beq_succ_zero j), ite_cond_false hNotLe,
                hasStorageAnnotation_eq_open prog σ ob erasedOb hObEq (j + 1)]
              have hDrop' := hDrop.symm
              have hAll : args.drop (j + 1) = [] := by
                have hLen : args.length ≤ j + 1 :=
                  Nat.le_trans (list_drop_nil_length_le args j hDrop')
                    (Nat.le_succ j)
                exact list_drop_of_le args (j + 1) hLen
              have hTail := ih (j + 1) [] osRest hAll.symm rfl hRest
              cases openHasStorageAnnotation ob (j + 1) with
              | true =>
                  rw [ite_cond_true (rfl : (true : Bool) = true)]
                  exact ⟨.inl ⟨rfl, rfl⟩, hTail⟩
              | false =>
                  rw [ite_cond_false (rfl : (false : Bool) = false),
                    ite_cond_false (rfl : (false : Bool) = false)]
                  dsimp only [LocalsRel]
                  constructor
                  · exact openLiveUninitSlot_slotRel prog hRegWf σ ty
                  · exact hTail
      | cons v vs' =>
          have hStep := list_drop_cons_getElem? args j v vs' hDrop.symm
          have hJlt : j < args.length := by
            have hAux : ∀ {xs : List Val} {k : Nat} {w : Val},
                Trusted.MirSemantics.getElem? xs k = some w → k < xs.length := by
              intro xs
              induction xs with
              | nil => intro k w hg; cases hg
              | cons _ _ ihx =>
                  intro k w hg
                  cases k with
                  | zero => exact Nat.succ_pos _
                  | succ m => exact Nat.succ_lt_succ (ihx hg)
            exact hAux hStep.1
          have hBle : Nat.ble (j + 1) erasedOb.argumentCount = true :=
            nat_ble_true (by rw [← hLenArgs]; exact hJlt)
          dsimp only [initOpenLocalsBuild] at hInit
          revert hInit
          cases hRest : initOpenLocalsBuild prog ob (j + 2) restTys vs' with
          | none => intro hInit; cases hInit
          | some osRest =>
              intro hInit; cases hInit
              dsimp only [List.map, List.take, checkArgsMatch] at hChk
              have hChkV := bool_and_left hChk
              have hChkVs := bool_and_right hChk
              dsimp only [List.map, initLocalsLoop]
              rw [ite_cond_false (nat_beq_succ_zero j), ite_cond_true hBle]
              rw [show j + 1 - 1 = j from rfl, hStep.1]
              refine ⟨.inr (.inr (.inl ⟨v, v, rfl, rfl, hChkV, .inl rfl⟩)), ?_⟩
              exact ih (j + 1) vs' osRest hStep.2.symm hChkVs hRest

private theorem openLiveUninitSlot_eq_of_traitRegistry (p1 p2 : OpenProgram)
    (hReg : p1.traitRegistry = p2.traitRegistry) (ty : OpenMirTy) :
    openLiveUninitSlot p1 ty = openLiveUninitSlot p2 ty := by
  unfold openLiveUninitSlot
  simp only [hReg]

private theorem openLiveUninitSlot_entryOpenProgForBody (prog : OpenProgram)
    (defId : DefId) (ty : OpenMirTy) :
    openLiveUninitSlot (entryOpenProgForBody prog defId) ty =
      openLiveUninitSlot prog ty :=
  openLiveUninitSlot_eq_of_traitRegistry (entryOpenProgForBody prog defId) prog
    rfl ty

private theorem checkOpenVal_eq_of_traitRegistry (p1 p2 : OpenProgram)
    (hReg : p1.traitRegistry = p2.traitRegistry) (env : OpenExecEnv)
    (v : Val) (ty : OpenMirTy) :
    checkOpenVal p1 env v ty = checkOpenVal p2 env v ty := by
  unfold checkOpenVal; rw [hReg]

private theorem checkOpenArgsMatch_eq_of_traitRegistry (p1 p2 : OpenProgram)
    (hReg : p1.traitRegistry = p2.traitRegistry) (env : OpenExecEnv) :
    ∀ vs tys, checkOpenArgsMatch p1 env vs tys = checkOpenArgsMatch p2 env vs tys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: _, _ :: _ => by
      dsimp only [checkOpenArgsMatch]
      rw [checkOpenVal_eq_of_traitRegistry p1 p2 hReg,
        checkOpenArgsMatch_eq_of_traitRegistry p1 p2 hReg]

private theorem initOpenLocalsBuild_eq_of_traitRegistry (p1 p2 : OpenProgram)
    (hReg : p1.traitRegistry = p2.traitRegistry) (ob : OpenBody) :
    ∀ (idx : Nat) (tys : List OpenMirTy) (vs : List Val),
      initOpenLocalsBuild p1 ob idx tys vs =
        initOpenLocalsBuild p2 ob idx tys vs
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | 0, ty :: restTys, vs => by
      dsimp only [initOpenLocalsBuild]
      rw [openLiveUninitSlot_eq_of_traitRegistry p1 p2 hReg,
        initOpenLocalsBuild_eq_of_traitRegistry p1 p2 hReg ob 1 restTys vs]
  | idx + 1, _ :: restTys, _ :: vs => by
      dsimp only [initOpenLocalsBuild]
      rw [initOpenLocalsBuild_eq_of_traitRegistry p1 p2 hReg ob (idx + 2)
        restTys vs]
  | idx + 1, ty :: restTys, [] => by
      dsimp only [initOpenLocalsBuild]
      rw [openLiveUninitSlot_eq_of_traitRegistry p1 p2 hReg,
        initOpenLocalsBuild_eq_of_traitRegistry p1 p2 hReg ob (idx + 2)
        restTys []]

private theorem init_sim (prog : OpenProgram) (env' : OpenExecEnv)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (σ : List OpenMirTy) (defId : DefId) (ob : OpenBody) (erasedOb : Body)
    (hGetOpen : openListGet? prog.bodies defId = some ob)
    (hGetErased : Trusted.MirSemantics.getElem?
      (eraseOpenProgram σ prog).bodies defId = some erasedOb)
    (_hErasedDef : erasedOb = eraseOpenBody prog.traitRegistry σ ob)
    (hObEq : OpenBody.toDay1? (OpenBody.subst prog.traitRegistry normFuel σ ob) =
      some erasedOb)
    (hDay1Adm : BodyStaticAdmitted (eraseOpenProgram σ prog) erasedOb = true)
    (hNone : OpenProgram.toDay1? (entryOpenProgForBody prog defId) = none)
    (args : List Val) (hValid : ValidEntryArgs erasedOb args)
    (os₀ : OpenState)
    (hOInit : openInitState (entryOpenProgForBody prog defId) env'
      { args := args } = .ok os₀) :
    ∃ ds₀ : State,
      initState (entryProgForBody (eraseOpenProgram σ prog) defId)
        { args := args } = .ok ds₀ ∧
      StateRel prog σ defId ob ds₀ os₀ := by
  have hParts := erasedOb_locals_eq_map prog σ ob erasedOb hObEq
  unfold BodyStaticAdmitted singleBodyStaticAdmitted at hDay1Adm
  have hAllCall := bool_and_right hDay1Adm
  have h0 := bool_and_left hDay1Adm
  have hCallsAdm := bool_and_right h0
  have hS0 := bool_and_left h0
  have hSupp := bool_and_right hS0
  have hA0 := bool_and_left hS0
  have hAct := bool_and_right hA0
  have h1 := bool_and_left hA0
  have hCast := bool_and_right h1
  have h2 := bool_and_left h1
  have hDiscr := bool_and_right h2
  have h3 := bool_and_left h2
  have hSto := bool_and_right h3
  have h4 := bool_and_left h3
  have hArgLt := bool_and_right h4
  have h5 := bool_and_left h4
  have hBbsNE := bool_and_right h5
  have h6 := bool_and_left h5
  have hIdNE := bool_and_right h6
  have h7 := bool_and_left h6
  have hVer := bool_and_right h7
  have hPtr := bool_and_left h7
  have hErasedP : Trusted.MirSemantics.getElem?
      (entryProgForBody (eraseOpenProgram σ prog) defId).bodies defId =
      some erasedOb := hGetErased
  have hP64 : (entryProgForBody (eraseOpenProgram σ prog) defId).pointerWidthBits =
      (eraseOpenProgram σ prog).pointerWidthBits := rfl
  have hPV1 : (entryProgForBody (eraseOpenProgram σ prog) defId).mirProfileVersion =
      (eraseOpenProgram σ prog).mirProfileVersion := rfl
  have hChkArgs : checkArgsMatch args
      ((erasedOb.locals.drop 1).take erasedOb.argumentCount) = true := hValid
  have hInitDs :
      initState (entryProgForBody (eraseOpenProgram σ prog) defId)
        { args := args } =
      .ok
        { frames :=
            [{ defId := defId
             , blockIdx := 0
             , stmtIdx := 0
             , locals := initLocalsLoop erasedOb args 0 erasedOb.locals }]
        , callerMem := ⟨[]⟩
        , mem := entryMemory } := by
    let dp := entryProgForBody (eraseOpenProgram σ prog) defId
    have hHdrD : (!Nat.beq dp.pointerWidthBits 64 ||
        !Nat.beq dp.mirProfileVersion 1) = false := by
      dsimp only [dp]
      rw [hP64, hPV1, bang_true_eq_false hPtr, bang_true_eq_false hVer]
      rfl
    have hCmD : (!({ args := args } : Query).callerMem.allocations.isEmpty) =
        false := rfl
    have hE : erasedOb.basicBlocks.isEmpty = false := not_bool_eq_true hBbsNE
    have hEntryD :
        (entryProgForBody (eraseOpenProgram σ prog) defId).entryDefId =
          defId := rfl
    have hCallsAdmE : callsAdmitted
        (entryProgForBody (eraseOpenProgram σ prog) defId) erasedOb = true :=
      hCallsAdm
    have hAllCallE : allCallBodiesStaticAdmitted
        (entryProgForBody (eraseOpenProgram σ prog) defId) erasedOb = true :=
      hAllCall
    unfold initState
    rw [ite_cond_false hHdrD, ite_cond_false hCmD, hEntryD, hErasedP]
    dsimp only
    rw [ite_cond_false hE, ite_not_true hArgLt, ite_not_true hSto,
      ite_not_true hDiscr, ite_not_true hCast, ite_not_true hAct,
      ite_not_true hSupp, ite_not_true hCallsAdmE, ite_not_true hAllCallE,
      ite_not_true hChkArgs]
  unfold openInitState openInitStateAux at hOInit
  rw [hNone] at hOInit
  dsimp only at hOInit
  have hCmO : (!({ args := args } : Query).callerMem.allocations.isEmpty) =
      false := rfl
  rw [ite_cond_false hCmO] at hOInit
  have hGetEP : openListGet? (entryOpenProgForBody prog defId).bodies
      (entryOpenProgForBody prog defId).entryDefId = some ob := hGetOpen
  rw [hGetEP] at hOInit
  dsimp only at hOInit
  cases hHdr : (!Nat.beq (entryOpenProgForBody prog defId).pointerWidthBits 64 ||
      !Nat.beq (entryOpenProgForBody prog defId).mirProfileVersion 1 ||
      ob.basicBlocks.isEmpty ||
      !Nat.blt ob.argumentCount ob.locals.length) with
  | true => rw [ite_cond_true hHdr] at hOInit; cases hOInit
  | false =>
      rw [ite_cond_false hHdr] at hOInit
      revert hOInit
      cases hLocInit : initOpenLocals (entryOpenProgForBody prog defId) env'
          ob args with
      | none => intro hOInit; cases hOInit
      | some osLocs =>
          intro hOInit
          cases hOInit
          dsimp only [initOpenLocals] at hLocInit
          rw [checkOpenArgsMatch_eq_of_traitRegistry
              (entryOpenProgForBody prog defId) prog rfl,
            initOpenLocalsBuild_eq_of_traitRegistry
              (entryOpenProgForBody prog defId) prog rfl] at hLocInit
          cases hGuards : (!Nat.beq args.length ob.argumentCount ||
              !Nat.beq ((ob.locals.drop 1).take ob.argumentCount).length
                ob.argumentCount ||
              !Nat.blt ob.argumentCount ob.locals.length ||
              !checkOpenArgsMatch prog env' args
                ((ob.locals.drop 1).take ob.argumentCount)) with
          | true => rw [ite_cond_true hGuards] at hLocInit; cases hLocInit
          | false =>
              rw [ite_cond_false hGuards] at hLocInit
              have hLenArgs : args.length = erasedOb.argumentCount := by
                have hg1 := bool_or_eq_false_left
                  (bool_or_eq_false_left (bool_or_eq_false_left hGuards))
                rw [hParts.2.1]
                exact nat_beq_eq (not_bool_eq_false hg1)
              revert hLocInit
              cases hObs : ob.locals with
              | nil =>
                  intro hLocInit; rw [hParts.1, hParts.2.1, hObs] at hArgLt
                  cases hArgLt
              | cons ty0 restTys =>
                  intro hLocInit
                  dsimp only [initOpenLocalsBuild] at hLocInit
                  revert hLocInit
                  cases hRestOs : initOpenLocalsBuild prog ob 1 restTys args with
                  | none => intro hLocInit; cases hLocInit
                  | some restOs =>
                      intro hLocInit; cases hLocInit
                      have hDropTake :
                          ((erasedOb.locals.drop 1).take erasedOb.argumentCount)
                            =
                          (restTys.map (erasedTy prog σ)).take args.length := by
                        rw [hParts.1, map_substAndNormalize_eq_erasedTy, hObs,
                          hLenArgs]
                        rfl
                      rw [hDropTake] at hChkArgs
                      have hTailRel := initLocals_rel_aux prog hRegWf σ ob
                        erasedOb hObEq args hLenArgs 0 restTys args restOs
                        rfl hChkArgs hRestOs
                      have hZeroRel := openLiveUninitSlot_slotRel prog hRegWf σ
                        ty0
                      have hLocalsEq :
                          initLocalsLoop erasedOb args 0 erasedOb.locals =
                            liveUninitSlot (erasedTy prog σ ty0) ::
                              initLocalsLoop erasedOb args 1
                                (restTys.map (erasedTy prog σ)) := by
                        rw [hParts.1, map_substAndNormalize_eq_erasedTy, hObs]
                        dsimp only [List.map, initLocalsLoop]
                        rw [ite_cond_true (rfl : Nat.beq 0 0 = true)]
                      refine ⟨_, hInitDs, ?_⟩
                      refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                        rfl, rfl, ?_⟩
                      rw [hLocalsEq, hObs]
                      exact ⟨hZeroRel, hTailRel⟩

private theorem valRel_prim_eq {mty : MirTy} {vd vo : Val}
    (hP : isPrimitiveReadableTy mty = true) (hR : ValRel mty vd vo) :
    vd = vo := by
  cases hR.2 with
  | inl hEq => exact hEq
  | inr hRest =>
      cases hRest with
      | inl hU =>
          let ⟨hU1, _, _⟩ := hU
          subst hU1; cases hP
      | inr hE => let ⟨_, hEq, _, _, _⟩ := hE; subst hEq; cases hP

private theorem isIntLikeTy_to_prim {mty : MirTy}
    (hI : isIntLikeTy mty = true) : isPrimitiveReadableTy mty = true := by
  cases mty <;> cases hI <;> rfl

private theorem valRel_zeroSized_const (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (hLenEq : paramSpecs.length = σ.length)
    (hMap : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        OpenMirTy.isClosed ty = true)
    (dstTy : OpenMirTy) (dstMty : MirTy) (sp : TypeLayoutSpec)
    (hCl : OpenMirTy.toClosedMirTy?
      (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ dstTy) =
      some dstMty)
    (hSupp : isSupportedScalarOrUnitTy dstMty = true)
    (hEval : evalOpenTySpec prog.traitRegistry normFuel
      (substTypeSpecEnv env.typeSpecs paramSpecs
        (List.replicate paramSpecs.length (fun _ => True))
        (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) dstTy = some sp)
    (hInhab : sp.inhabited = true)
    (hSz : ((sp.sizeForMeta .none).getD 1) = 0) :
    ∃ vd : Val,
      evalConstLit dstMty .zeroSized = .ok vd ∧
      ValRel dstMty vd (.bytes []) := by
  let paramInvs := List.replicate paramSpecs.length (fun _ : List AllocByte => True)
  let baseClosed : TypeSpecEnv :=
    { env.typeSpecs with paramSpecs := [], paramInvs := [] }
  have hSubEval :
      evalOpenTySpec prog.traitRegistry normFuel baseClosed
        (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ dstTy) =
        some sp :=
    evalOpenTySpec_subst_param_some prog hRegWf env σ paramSpecs paramInvs
      hLenEq hMap dstTy sp hEval
  have hSubClosed : OpenMirTy.isClosed
      (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ dstTy) = true :=
    toClosedMirTy?_isClosed hCl
  have hNormEval :
      evalNormOpenTySpec baseClosed
        (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ dstTy) =
        some sp := by
    unfold evalOpenTySpec at hSubEval
    rw [normalizeOpenTy_isClosed prog.traitRegistry
      normFuel _ hSubClosed] at hSubEval
    exact hSubEval
  cases hSub : OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ dstTy
      with
  | unit =>
      rw [hSub] at hCl
      cases hCl
      exact ⟨.unit, rfl, ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩⟩
  | enum ety =>
      rw [hSub] at hCl hNormEval
      cases hCl
      dsimp only [evalNormOpenTySpec] at hNormEval
      unfold enumTypeLayoutSpec at hNormEval
      revert hNormEval
      cases hAdm : enumAdmitted ety with
      | false => intro hNormEval; cases hNormEval
      | true =>
          intro hNormEval
          revert hNormEval
          cases hTag : ety.tagRepr with
          | zeroSized =>
              intro hNormEval
              cases hNormEval
              have hZst : isZstEnumTy ety = true := by
                unfold isZstEnumTy; rw [hTag]; exact hAdm
              have hNE : (!ety.discriminants.isEmpty) = true := by
                unfold enumAdmitted at hAdm
                exact bool_and_left (bool_and_left (bool_and_left
                  (bool_and_left hAdm)))
              have hChk : checkVal (.enumVal ety 0) (.enum ety) = true := by
                dsimp only [checkVal, Val.ty?]
                rw [hAdm, nat_list_nonempty_zero_lt ety.discriminants hNE]
                exact enumTy_beq_self ety
              refine ⟨.enumVal ety 0, ?_,
                ⟨hChk, .inr (.inr ⟨ety, rfl, hZst, rfl, rfl⟩)⟩⟩
              dsimp only [evalConstLit]
              rw [ite_cond_true hZst]
          | scalar tagW tagS =>
              intro hNormEval
              cases hNormEval
              cases tagW <;> cases hSz
  | bool =>
      rw [hSub] at hNormEval; cases hNormEval; cases hSz
  | int w _ =>
      rw [hSub] at hNormEval; cases hNormEval
      cases w <;> cases hSz
  | char =>
      rw [hSub] at hNormEval; cases hNormEval; cases hSz
  | ordering =>
      rw [hSub] at hNormEval; cases hNormEval; cases hSz
  | never =>
      rw [hSub] at hNormEval; cases hNormEval
      cases hInhab
  | slice _ | array _ _ | adt _ _ | param _ | assocProj _ _ _ _
  | unsupported =>
      rw [hSub] at hCl; cases hCl
  | ref _ p =>
      rw [hSub] at hCl
      dsimp only [OpenMirTy.toClosedMirTy?] at hCl
      revert hCl
      cases hp : OpenMirTy.toClosedMirTy? p with
      | none => intro hCl; cases hCl
      | some _ => intro hCl; cases hCl; cases hSupp
  | rawPtr _ p =>
      rw [hSub] at hCl
      dsimp only [OpenMirTy.toClosedMirTy?] at hCl
      revert hCl
      cases hp : OpenMirTy.toClosedMirTy? p with
      | none => intro hCl; cases hCl
      | some _ => intro hCl; cases hCl; cases hSupp
  | tuple fs =>
      rw [hSub] at hCl
      dsimp only [OpenMirTy.toClosedMirTy?] at hCl
      revert hCl
      cases hFs : OpenMirTy.toClosedMirTyList? fs with
      | none => intro hCl; cases hCl
      | some cs =>
          intro hCl; cases hCl
          cases fs with
          | nil => cases hFs; cases hSupp
          | cons a rest =>
              cases rest with
              | nil =>
                  dsimp only [OpenMirTy.toClosedMirTyList?] at hFs
                  revert hFs
                  cases ha : OpenMirTy.toClosedMirTy? a with
                  | none => intro hFs; cases hFs
                  | some _ =>
                      intro hFs; cases hFs
                      simp only [isSupportedScalarOrUnitTy,
                        isOverflowPairTy] at hSupp
                      cases hSupp
              | cons b tl =>
                  cases tl with
                  | cons c ds =>
                      dsimp only [OpenMirTy.toClosedMirTyList?] at hFs
                      revert hFs
                      cases ha : OpenMirTy.toClosedMirTy? a with
                      | none => intro hFs; cases hFs
                      | some _ =>
                          intro hFs
                          revert hFs
                          cases hb : OpenMirTy.toClosedMirTy? b with
                          | none => intro hFs; cases hFs
                          | some _ =>
                              intro hFs
                              revert hFs
                              cases hc : OpenMirTy.toClosedMirTy? c with
                              | none => intro hFs; cases hFs
                              | some _ =>
                                  intro hFs
                                  revert hFs
                                  cases hds : OpenMirTy.toClosedMirTyList? ds
                                      with
                                  | none => intro hFs; cases hFs
                                  | some _ =>
                                      intro hFs; cases hFs
                                      simp only [isSupportedScalarOrUnitTy,
                                        isOverflowPairTy] at hSupp
                                      cases hSupp
                  | nil =>
                      dsimp only [OpenMirTy.toClosedMirTyList?] at hFs
                      revert hFs
                      cases ha : OpenMirTy.toClosedMirTy? a with
                      | none => intro hFs; cases hFs
                      | some ca =>
                          intro hFs
                          revert hFs
                          cases hb : OpenMirTy.toClosedMirTy? b with
                          | none => intro hFs; cases hFs
                          | some cb =>
                              intro hFs; cases hFs
                              have hPair : ∃ w s, ca = .int w s ∧ cb = .bool := by
                                cases ca <;> cases cb <;>
                                  first
                                  | exact ⟨_, _, rfl, rfl⟩
                                  | (unfold isSupportedScalarOrUnitTy
                                        isOverflowPairTy at hSupp;
                                      cases hSupp)
                              let ⟨w, s, hCa, hCb⟩ := hPair
                              subst hCa; subst hCb
                              have haEq := toClosedMirTy?_eq_int ha
                              have hbEq := toClosedMirTy?_eq_bool hb
                              subst haEq; subst hbEq
                              rw [hSub] at hNormEval
                              cases hNormEval
                              cases w <;> cases hSz

private theorem list_isEmpty_eq_nil {α : Type} :
    ∀ {xs : List α}, xs.isEmpty = true → xs = []
  | [], _ => rfl
  | _ :: _, h => by cases h

private theorem evalOpenOperand_sim (prog : OpenProgram) (env : OpenExecEnv)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (σ : List OpenMirTy) (ob : OpenBody) (dfLocs : List LocalSlot)
    (of_ : OpenFrameState) (tyOk : MirTy → Bool)
    (hRel : LocalsRel prog σ ob.locals dfLocs of_.locals)
    (op : OpenOperand) (vo : Val) (srcTy : OpenMirTy) (of₁ : OpenFrameState)
    (hEval : evalOpenOperand prog env ob of_ op = .ok (vo, srcTy, of₁)) :
    of₁.defId = of_.defId ∧
    of₁.blockIdx = of_.blockIdx ∧
    of₁.stmtIdx = of_.stmtIdx ∧
    of₁.retDst = of_.retDst ∧
    match op with
    | .copy p | .move p =>
        p.projection = [] ∧
        openListGet? ob.locals p.localId = some srcTy ∧
        ∃ (vd : Val) (dfLocs' : List LocalSlot),
          evalOperandToSlot (ob.locals.map (erasedTy prog σ)) dfLocs entryMemory
            tyOk (eraseOpenOperand (OpenOperand.subst prog.traitRegistry normFuel σ op)) =
            .ok (erasedTy prog σ srcTy, some vd, dfLocs', entryMemory) ∧
          ValRel (erasedTy prog σ srcTy) vd vo ∧
          LocalsRel prog σ ob.locals dfLocs' of₁.locals
    | .constant c =>
        srcTy = c.ty ∧
        of₁ = of_ ∧
        ((∃ mc : MirTy,
            OpenMirTy.toClosedMirTy? c.ty = some mc ∧
            erasedTy prog σ c.ty = mc ∧
            evalConstLit mc c.lit = .ok vo ∧
            evalOperandToSlot (ob.locals.map (erasedTy prog σ)) dfLocs
              entryMemory tyOk
              (eraseOpenOperand
                (OpenOperand.subst prog.traitRegistry normFuel σ op)) =
              .ok (mc, some vo, dfLocs, entryMemory) ∧
            ValRel mc vo vo) ∨
         (OpenMirTy.toClosedMirTy? c.ty = none ∧
          c.lit = .zeroSized ∧
          vo = .bytes [] ∧
          ∃ sp : TypeLayoutSpec,
            evalOpenTySpec prog.traitRegistry normFuel env.typeSpecs c.ty =
              some sp ∧
            sp.inhabited = true ∧
            ((sp.sizeForMeta .none).getD 1) = 0)) := by
  cases op with
  | copy p =>
      dsimp only [evalOpenOperand] at hEval
      cases hL : openListGet? ob.locals p.localId with
      | none => rw [hL] at hEval; cases hEval
      | some ty =>
          rw [hL] at hEval
          revert hEval
          cases hF : Trusted.MirSemantics.getElem? of_.locals p.localId with
          | none => intro hEval; cases hEval
          | some so =>
              intro hEval
              cases so with
              | dead | partialTuple _ | indirect _ => cases hEval
              | immediate optVal =>
                  cases hEmp : p.projection.isEmpty with
                  | false => simp only [hEmp] at hEval; cases hEval
                  | true =>
                      simp only [hEmp] at hEval
                      cases optVal with
                      | none => cases hEval
                      | some vo' =>
                          cases hEval
                          have hProjNil : p.projection = [] :=
                            list_isEmpty_eq_nil hEmp
                          cases localsRel_getElem? prog σ p.localId hRel with
                          | inl hNone =>
                              let ⟨hN1, _, _⟩ := hNone
                              rw [hL] at hN1; cases hN1
                          | inr hSome =>
                              let ⟨ty', sd, so', hG1, hG2, hG3, hSlot⟩ := hSome
                              have hTyEq : ty' = srcTy :=
                                Option.some.inj (hG1.symm.trans hL)
                              subst hTyEq
                              rw [hF] at hG3; cases hG3
                              cases hSlot with
                              | inl hC => cases hC.2
                              | inr hS1 =>
                                  cases hS1 with
                                  | inl hC => cases hC.2
                                  | inr hS2 =>
                                      cases hS2 with
                                      | inr hC => cases hC.2.2
                                      | inl hImm =>
                                          let ⟨vd, vo'', hSd, hSo, hVRel⟩ := hImm
                                          cases hSo
                                          refine ⟨rfl, rfl, rfl, rfl, hProjNil, hL,
                                            vd, dfLocs, ?_, hVRel, hRel⟩
                                          dsimp only [OpenOperand.subst,
                                            eraseOpenOperand, OpenPlace.subst,
                                            eraseOpenPlace, List.map,
                                            evalOperandToSlot]
                                          rw [hProjNil]
                                          dsimp only [List.map, List.isEmpty]
                                          rw [mirGetElem?_map,
                                            getElem?_eq_openListGet?, hL]
                                          dsimp only [Option.map]
                                          rw [hG2, hSd]
                                          dsimp only
                                          rw [ite_cond_false
                                            (rfl : (!true) = false)]
  | move p =>
      dsimp only [evalOpenOperand] at hEval
      cases hL : openListGet? ob.locals p.localId with
      | none => rw [hL] at hEval; cases hEval
      | some ty =>
          rw [hL] at hEval
          revert hEval
          cases hF : Trusted.MirSemantics.getElem? of_.locals p.localId with
          | none => intro hEval; cases hEval
          | some so =>
              intro hEval
              cases so with
              | dead | partialTuple _ | indirect _ => cases hEval
              | immediate optVal =>
                  cases hEmp : p.projection.isEmpty with
                  | false => simp only [hEmp] at hEval; cases hEval
                  | true =>
                      simp only [hEmp] at hEval
                      cases optVal with
                      | none => cases hEval
                      | some vo' =>
                          revert hEval
                          cases hSetO : setElem? of_.locals p.localId
                              (openLiveUninitSlot prog ty) with
                          | none => intro hEval; cases hEval
                          | some ls' =>
                              intro hEval
                              cases hEval
                              have hProjNil : p.projection = [] :=
                                list_isEmpty_eq_nil hEmp
                              cases localsRel_getElem? prog σ p.localId hRel with
                              | inl hNone =>
                                  let ⟨hN1, _, _⟩ := hNone
                                  rw [hL] at hN1; cases hN1
                              | inr hSome =>
                                  let ⟨ty', sd, so', hG1, hG2, hG3, hSlot⟩ := hSome
                                  have hTyEq : ty' = srcTy :=
                                    Option.some.inj (hG1.symm.trans hL)
                                  subst hTyEq
                                  rw [hF] at hG3; cases hG3
                                  cases hSlot with
                                  | inl hC => cases hC.2
                                  | inr hS1 =>
                                      cases hS1 with
                                      | inl hC => cases hC.2
                                      | inr hS2 =>
                                          cases hS2 with
                                          | inr hC => cases hC.2.2
                                          | inl hImm =>
                                              let ⟨vd, vo'', hSd, hSo, hVRel⟩ :=
                                                hImm
                                              cases hSo
                                              let ⟨dfLocs', ofLocs', hSetD,
                                                hSetO', hRel'⟩ :=
                                                localsRel_setElem? prog σ p.localId
                                                  hRel hL
                                                  (openLiveUninitSlot_slotRel
                                                    prog hRegWf σ ty')
                                              rw [hSetO] at hSetO'; cases hSetO'
                                              refine ⟨rfl, rfl, rfl, rfl, hProjNil,
                                                hL, vd, dfLocs', ?_, hVRel, hRel'⟩
                                              dsimp only [OpenOperand.subst,
                                                eraseOpenOperand, OpenPlace.subst,
                                                eraseOpenPlace, List.map,
                                                evalOperandToSlot]
                                              rw [hProjNil]
                                              dsimp only [List.map, List.isEmpty]
                                              rw [mirGetElem?_map,
                                                getElem?_eq_openListGet?, hL]
                                              dsimp only [Option.map]
                                              rw [hG2, hSd]
                                              dsimp only
                                              rw [ite_cond_false
                                                (rfl : (!true) = false)]
                                              rw [hSetD]
  | constant c =>
      dsimp only [evalOpenOperand] at hEval
      cases hCl : OpenMirTy.toClosedMirTy? c.ty with
      | some mc =>
          rw [hCl] at hEval
          dsimp only at hEval
          revert hEval
          cases hLit : evalConstLit mc c.lit with
          | error k => intro hEval; cases hEval
          | ok v =>
              intro hEval; cases hEval
              have hEr : erasedTy prog σ c.ty = mc :=
                toClosedMirTy?_erase_subst prog.traitRegistry σ hCl
              have hChk := evalConstLit_checkVal mc c.lit vo hLit
              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨mc, hCl, hEr, hLit,
                ?_, hChk, .inl rfl⟩⟩
              dsimp only [OpenOperand.subst, eraseOpenOperand, evalOperandToSlot]
              rw [erasedTy_def, hEr, hLit]
      | none =>
          rw [hCl] at hEval
          revert hEval
          cases hLit : c.lit with
          | scalar _ | rodataBytes _ | rodataRef _ _ _ _ =>
              intro hEval; cases hEval
          | zeroSized =>
              intro hEval
              revert hEval
              cases hEv : evalOpenTySpec prog.traitRegistry normFuel
                  env.typeSpecs c.ty with
              | none => intro hEval; cases hEval
              | some sp =>
                  intro hEval
                  dsimp only at hEval
                  have hF : ∀ a : Bool, (a && false) = false := fun a => by
                    cases a <;> rfl
                  have hT : ∀ a : Bool, (a && true) = a := fun a => by
                    cases a <;> rfl
                  cases hRoles : sp.rolesForMeta .none with
                  | none =>
                      rw [hRoles] at hEval; dsimp only at hEval
                      rw [hF] at hEval
                      rw [ite_cond_false (rfl : (false : Bool) = false)] at hEval
                      cases hEval
                  | some rs =>
                      cases rs with
                      | cons _ _ =>
                          rw [hRoles] at hEval; dsimp only at hEval
                          rw [hF] at hEval
                          rw [ite_cond_false (rfl : (false : Bool) = false)]
                            at hEval
                          cases hEval
                      | nil =>
                          rw [hRoles] at hEval; dsimp only at hEval
                          rw [hT] at hEval
                          revert hEval
                          cases hSz : sp.isSized with
                          | false =>
                              intro hEval
                              rw [show (false && sp.inhabited &&
                                  Nat.beq ((sp.sizeForMeta .none).getD 1) 0) =
                                  false from rfl] at hEval
                              rw [ite_cond_false (rfl : (false : Bool) = false)]
                                at hEval
                              cases hEval
                          | true =>
                              intro hEval
                              revert hEval
                              cases hIn : sp.inhabited with
                              | false =>
                                  intro hEval
                                  rw [show (true && false &&
                                      Nat.beq ((sp.sizeForMeta .none).getD 1)
                                        0) = false from rfl] at hEval
                                  rw [ite_cond_false
                                    (rfl : (false : Bool) = false)] at hEval
                                  cases hEval
                              | true =>
                                  intro hEval
                                  revert hEval
                                  cases hZ : Nat.beq
                                      ((sp.sizeForMeta .none).getD 1) 0 with
                                  | false =>
                                      intro hEval
                                      rw [show (true && true && false) = false
                                        from rfl] at hEval
                                      rw [ite_cond_false
                                        (rfl : (false : Bool) = false)] at hEval
                                      cases hEval
                                  | true =>
                                      intro hEval
                                      rw [show (true && true && true) = true
                                        from rfl] at hEval
                                      rw [ite_cond_true
                                        (rfl : (true : Bool) = true)] at hEval
                                      cases hEval
                                      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
                                        .inr ⟨hCl, hLit, rfl, sp, hEv, hIn,
                                          nat_beq_eq hZ⟩⟩

private theorem evalOpenOperand_prim_sim (prog : OpenProgram)
    (env : OpenExecEnv) (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (σ : List OpenMirTy) (ob : OpenBody) (dfLocs : List LocalSlot)
    (of_ : OpenFrameState) (hRel : LocalsRel prog σ ob.locals dfLocs of_.locals)
    (op : OpenOperand) (vo : Val) (srcTy : OpenMirTy) (of₁ : OpenFrameState)
    (mty : MirTy) (tyOk : MirTy → Bool)
    (hEval : evalOpenOperand prog env ob of_ op = .ok (vo, srcTy, of₁))
    (hCl : OpenMirTy.toClosedMirTy? srcTy = some mty)
    (hPrim : isPrimitiveReadableTy mty = true) :
    of₁.defId = of_.defId ∧
    of₁.blockIdx = of_.blockIdx ∧
    of₁.stmtIdx = of_.stmtIdx ∧
    of₁.retDst = of_.retDst ∧
    ∃ dfLocs' : List LocalSlot,
      evalOperandToSlot (ob.locals.map (erasedTy prog σ)) dfLocs entryMemory
        tyOk (eraseOpenOperand (OpenOperand.subst prog.traitRegistry normFuel σ op)) =
        .ok (mty, some vo, dfLocs', entryMemory) ∧
      LocalsRel prog σ ob.locals dfLocs' of₁.locals := by
  have hSim := evalOpenOperand_sim prog env hRegWf σ ob dfLocs of_ tyOk hRel
    op vo srcTy of₁ hEval
  cases op with
  | copy p | move p =>
      let ⟨_, _, vd, dfLocs', hSlot, hVRel, hRel'⟩ := hSim.2.2.2.2
      have hEr : erasedTy prog σ srcTy = mty :=
        toClosedMirTy?_erase_subst prog.traitRegistry σ hCl
      rw [hEr] at hSlot hVRel
      have hEq := valRel_prim_eq hPrim hVRel
      subst hEq
      exact ⟨hSim.1, hSim.2.1, hSim.2.2.1, hSim.2.2.2.1, dfLocs', hSlot, hRel'⟩
  | constant c =>
      let ⟨hSrc, hOf1, hBranch⟩ := hSim.2.2.2.2
      subst hSrc; subst hOf1
      cases hBranch with
      | inl hBr =>
          let ⟨mc, hCl', hEr, _, hSlot, _⟩ := hBr
          rw [hCl] at hCl'; cases hCl'
          exact ⟨hSim.1, hSim.2.1, hSim.2.2.1, hSim.2.2.2.1, dfLocs, hSlot, hRel⟩
      | inr hBr =>
          let ⟨hBr1, _⟩ := hBr
          rw [hCl] at hBr1; cases hBr1

private theorem writePlace_sim (prog : OpenProgram) (env : OpenExecEnv)
    (σ : List OpenMirTy) (ob : OpenBody) (dfLocs : List LocalSlot)
    (of_ : OpenFrameState) (dst : OpenPlace) (dstTy : OpenMirTy)
    (vd vo : Val) (of' : OpenFrameState)
    (hRel : LocalsRel prog σ ob.locals dfLocs of_.locals)
    (hL : openListGet? ob.locals dst.localId = some dstTy)
    (hW : writeOpenPlace prog env ob of_ dst vo = .ok of')
    (hVRel : ValRel (erasedTy prog σ dstTy) vd vo) :
    of'.defId = of_.defId ∧
    of'.blockIdx = of_.blockIdx ∧
    of'.stmtIdx = of_.stmtIdx ∧
    of'.retDst = of_.retDst ∧
    ∃ dfLocs' : List LocalSlot,
      writePlace dfLocs entryMemory dst.localId (erasedTy prog σ dstTy) vd =
        .ok (dfLocs', entryMemory) ∧
      LocalsRel prog σ ob.locals dfLocs' of'.locals := by
  unfold writeOpenPlace at hW
  cases hEmp : dst.projection.isEmpty with
  | false => simp only [hEmp] at hW; cases hW
  | true =>
      simp only [hEmp] at hW
      rw [hL] at hW
      cases hChkO : checkOpenVal prog env vo dstTy with
      | false => simp only [hChkO] at hW; cases hW
      | true =>
          simp only [hChkO] at hW
          revert hW
          cases hF : Trusted.MirSemantics.getElem? of_.locals dst.localId with
          | none => intro hW; cases hW
          | some so =>
              intro hW
              cases so with
              | dead | partialTuple _ | indirect _ => cases hW
              | immediate _ =>
                  revert hW
                  cases hSetO : setElem? of_.locals dst.localId
                      (.immediate (some vo)) with
                  | none => intro hW; cases hW
                  | some ls' =>
                      intro hW; cases hW
                      cases localsRel_getElem? prog σ dst.localId hRel with
                      | inl hNone =>
                          let ⟨hN1, _, _⟩ := hNone
                          rw [hL] at hN1; cases hN1
                      | inr hSome =>
                          let ⟨ty', sd, so', hG1, hG2, hG3, hSlot⟩ := hSome
                          rw [hL] at hG1; cases hG1
                          rw [hF] at hG3; cases hG3
                          have hNotDead : ∃ optD, sd = .immediate optD := by
                            cases hSlot with
                            | inl hC => cases hC.2
                            | inr hS1 =>
                                cases hS1 with
                                | inl hS => exact ⟨none, hS.1⟩
                                | inr hS2 =>
                                    cases hS2 with
                                    | inl hImm =>
                                        let ⟨vd', _, hSd', _⟩ := hImm
                                        exact ⟨some vd', hSd'⟩
                                    | inr hZst =>
                                        cases hZst.2.1 with
                                        | inl hU =>
                                            exact ⟨some .unit, by
                                              rw [hU] at hZst; exact hZst.1⟩
                                        | inr hE =>
                                            let ⟨ety, hE', hZ'⟩ := hE
                                            refine ⟨some (.enumVal ety 0), ?_⟩
                                            have hS := hZst.1
                                            rw [hE'] at hS
                                            dsimp only [liveUninitSlot] at hS
                                            rw [hZ'] at hS
                                            exact hS
                          let ⟨optD, hSdImm⟩ := hNotDead
                          let ⟨dfLocs', ofLocs', hSetD, hSetO', hRel'⟩ :=
                            localsRel_setElem? prog σ dst.localId hRel hL
                              (.inr (.inr (.inl ⟨vd, vo, rfl, rfl, hVRel⟩)))
                          rw [hSetO] at hSetO'; cases hSetO'
                          refine ⟨rfl, rfl, rfl, rfl, dfLocs', ?_, hRel'⟩
                          unfold writePlace
                          rw [ite_not_true hVRel.1, hG2, hSdImm]
                          dsimp only
                          rw [hSetD]

private theorem evalOpenOperand_entryOpenProgForBody (prog : OpenProgram)
    (defId : DefId) (env : OpenExecEnv) (ob : OpenBody)
    (frame : OpenFrameState) (op : OpenOperand) :
    evalOpenOperand (entryOpenProgForBody prog defId) env ob frame op =
      evalOpenOperand prog env ob frame op := by
  cases op with
  | copy _ | constant _ => unfold evalOpenOperand entryOpenProgForBody; rfl
  | move _ =>
      unfold evalOpenOperand
      simp only [openLiveUninitSlot_entryOpenProgForBody]

private theorem writeOpenPlace_entryOpenProgForBody (prog : OpenProgram)
    (defId : DefId) (env : OpenExecEnv) (ob : OpenBody)
    (frame : OpenFrameState) (dst : OpenPlace) (v : Val) :
    writeOpenPlace (entryOpenProgForBody prog defId) env ob frame dst v =
      writeOpenPlace prog env ob frame dst v := by
  unfold writeOpenPlace
  simp only [checkOpenVal_eq_of_traitRegistry (entryOpenProgForBody prog defId)
    prog rfl]

private theorem openStep_eq_det_none (prog : OpenProgram) (env : OpenExecEnv)
    (wcs : List WhereClause) (defId : DefId) (ob : OpenBody)
    (hNone : OpenProgram.toDay1? (entryOpenProgForBody prog defId) = none)
    (hGet : openListGet? prog.bodies defId = some ob)
    (hErasable : openBodyIsDay1Erasable ob = true)
    (os : OpenState) (of_ : OpenFrameState) (bb : OpenBasicBlock)
    (hFr : os.frames = [of_]) (hDef : of_.defId = defId)
    (hBb : openListGet? ob.basicBlocks of_.blockIdx = some bb) :
    ∀ res, OpenStep (entryOpenProgForBody prog defId) env wcs os res ↔
      res = openEvalDetStep (entryOpenProgForBody prog defId) env os := by
  intro res
  have _ := hNone
  unfold OpenStep OpenStepOnFrames
  rw [hFr]
  dsimp only [OpenStepOnBodyOpt, entryOpenProgForBody]
  rw [hDef, hGet]
  dsimp only [OpenStepOnBlockOpt]
  rw [hBb]
  dsimp only [OpenStepOnStmtEnd]
  cases Nat.beq of_.stmtIdx bb.statements.length with
  | false => rfl
  | true =>
      have hTermPure : openTermIsDay1Pure bb.terminator = true := by
        unfold openBodyIsDay1Erasable at hErasable
        rw [← getElem?_eq_openListGet?] at hBb
        exact all_getElem?_eq_true
          (p := fun b => openTermIsDay1Pure b.terminator) hErasable hBb
      revert hTermPure
      cases hTm : bb.terminator with
      | traitCall _ _ _ _ _ _ _ _ | call _ _ _ _ _ _
      | assert _ _ _ _ _ | unwindResume =>
          intro hTermPure; cases hTermPure
      | goto _ | switchInt _ _ | return_ | unreachable
      | unsupported => intro hTermPure; dsimp only; rfl

private theorem deallocateLocal_empty {mem : MemoryState} {slot : LocalSlot}
    (hNotInd : ∀ mp, slot ≠ .indirect mp) :
    deallocateLocal mem slot = .ok mem := by
  cases slot with
  | dead | partialTuple _ | immediate _ => rfl
  | indirect mp => exact False.elim (hNotInd mp rfl)

private theorem slotRel_not_indirect {mty : MirTy} {sd so : LocalSlot}
    (h : SlotRel mty sd so) :
    (∀ mp, sd ≠ .indirect mp) ∧ (∀ mp, so ≠ .indirect mp) := by
  constructor <;> intro mp hEq
  · subst hEq
    cases h with
    | inl hC => cases hC.1
    | inr hS1 =>
        cases hS1 with
        | inl hC => cases hC.1
        | inr hS2 =>
            cases hS2 with
            | inl hImm => let ⟨_, _, hEq1, _⟩ := hImm; cases hEq1
            | inr hZst =>
                cases hZst.2.1 with
                | inl hU =>
                    have hC := hZst.1
                    rw [hU] at hC; cases hC
                | inr hE =>
                    let ⟨_, hE', hZ'⟩ := hE
                    have hC := hZst.1
                    rw [hE'] at hC
                    dsimp only [liveUninitSlot] at hC
                    rw [hZ'] at hC
                    cases hC
  · subst hEq
    cases h with
    | inl hC => cases hC.2
    | inr hS1 =>
        cases hS1 with
        | inl hC => cases hC.2
        | inr hS2 =>
            cases hS2 with
            | inl hImm => let ⟨_, _, _, hEq2, _⟩ := hImm; cases hEq2
            | inr hZst => cases hZst.2.2

private theorem openStep_term_sim (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (defId : DefId) (ob : OpenBody)
    (erasedOb : Body) (hObEq : OpenBody.toDay1?
      (OpenBody.subst prog.traitRegistry normFuel σ ob) = some erasedOb)
    (hGet : openListGet? prog.bodies defId = some ob)
    (hErasable : openBodyIsDay1Erasable ob = true)
    (hNone : OpenProgram.toDay1? (entryOpenProgForBody prog defId) = none)
    (hArgLt : Nat.blt ob.argumentCount ob.locals.length = true)
    (ds : State) (os : OpenState) (df : FrameState) (of_ : OpenFrameState)
    (bb : OpenBasicBlock)
    (_hDF : ds.frames = [df]) (hOF : os.frames = [of_])
    (hDDef : df.defId = defId) (hODef : of_.defId = defId)
    (_hBlk : df.blockIdx = of_.blockIdx) (_hStmtIdx : df.stmtIdx = of_.stmtIdx)
    (hRet : of_.retDst = none) (_hDCM : ds.callerMem = ⟨[]⟩)
    (hOCM : os.callerMem = ⟨[]⟩) (_hDMem : ds.mem = entryMemory)
    (hOMem : os.mem = MemoryState.empty)
    (hLRel : LocalsRel prog σ ob.locals df.locals of_.locals)
    (hBb : openListGet? ob.basicBlocks of_.blockIdx = some bb)
    (hAtEnd : Nat.beq of_.stmtIdx bb.statements.length = true)
    (hNoFault : ∀ k, openEvalDetStep (entryOpenProgForBody prog defId) env os ≠
      .fault k) :
    (∀ k, evalTerminator erasedOb
        (eraseOpenBasicBlock (OpenBasicBlock.subst prog.traitRegistry normFuel σ bb))
        df entryMemory ⟨[]⟩ ≠ .fault k) ∧
    (∀ ds', evalTerminator erasedOb
        (eraseOpenBasicBlock (OpenBasicBlock.subst prog.traitRegistry normFuel σ bb))
        df entryMemory ⟨[]⟩ = .step ds' →
      ∃ os',
        openEvalDetStep (entryOpenProgForBody prog defId) env os = .step os' ∧
        StateRel prog σ defId ob ds' os') := by
  have hParts := erasedOb_locals_eq_map prog σ ob erasedOb hObEq
  have hDet : openEvalDetStep (entryOpenProgForBody prog defId) env os =
      match bb.terminator with
      | .goto tgt =>
          .step { os with frames := [{ of_ with blockIdx := tgt, stmtIdx := 0 }] }
      | .return_ =>
          if bb.cleanup then .fault .unsupported
          else match Trusted.MirSemantics.getElem? of_.locals 0 with
            | some (.immediate (some retV)) => .done (.returned ⟨retV, os.callerMem⟩)
            | some (.immediate none) | some .dead => .fault .undefined
            | _ => .fault .unsupported
      | .unreachable => .fault .undefined
      | .switchInt discr tgts =>
          match evalOpenOperand (entryOpenProgForBody prog defId) env ob of_
              discr with
          | .error k => .fault k
          | .ok (v, discrTy, f₁) =>
              match OpenMirTy.toClosedMirTy? discrTy with
              | none => .fault .unsupported
              | some mTy =>
                  if !isPrimitiveReadableTy mTy then .fault .unsupported
                  else
                    let tgtRes : Except FaultKind BasicBlockId :=
                      match v with
                      | .scalar sv =>
                          evalSwitchBranches sv.width sv.bits tgts.otherwise
                            tgts.branches
                      | .bool b =>
                          evalBoolSwitchBranches b tgts.otherwise tgts.branches
                      | .char c =>
                          evalCharSwitchBranches c tgts.otherwise tgts.branches
                      | _ =>
                          match tgts.branches with
                          | [] => .ok tgts.otherwise
                          | _ :: _ => .error .unsupported
                    match tgtRes with
                    | .error k => .fault k
                    | .ok tgt =>
                        .step { os with frames :=
                          [{ f₁ with blockIdx := tgt, stmtIdx := 0 }] }
      | .unwindResume =>
          if !bb.cleanup then .fault .unsupported
          else .done (.unwound os.callerMem)
      | .assert cond exp _ tgt uw =>
          match evalOpenOperand (entryOpenProgForBody prog defId) env ob of_
              cond with
          | .error k => .fault k
          | .ok (v, _, f₁) =>
              match v with
              | .bool b =>
                  if b == exp then
                    .step { os with frames :=
                      [{ f₁ with blockIdx := tgt, stmtIdx := 0 }] }
                  else openUnwindWith os os.callerMem [] uw (some f₁)
              | _ => .fault .unsupported
      | .call _ _ _ _ _ _ | .traitCall _ _ _ _ _ _ _ _
      | .unsupported => .fault .unsupported := by
    unfold openEvalDetStep openEvalDetStepAux
    rw [hNone, hOF]
    dsimp only [entryOpenProgForBody]
    rw [hODef, hGet]
    dsimp only
    rw [hBb]
    dsimp only
    have hNoneStmt : openListGet? bb.statements of_.stmtIdx = none := by
      have hEqIdx := nat_beq_eq hAtEnd
      have hAux : ∀ {α : Type} (xs : List α), openListGet? xs xs.length = none := by
        intro α xs
        induction xs with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [hEqIdx]
      exact hAux bb.statements
    rw [hNoneStmt]
    dsimp only
    rw [ite_not_true hAtEnd]
    cases bb.terminator with
    | switchInt discr tgts =>
        dsimp only
        cases hOp' : evalOpenOperand (entryOpenProgForBody prog defId) env ob
            of_ discr with
        | error _ =>
            have hOp'' := hOp'
            dsimp only [entryOpenProgForBody] at hOp''
            rw [hOp'']
        | ok res =>
            have hOp'' := hOp'
            dsimp only [entryOpenProgForBody] at hOp''
            rw [hOp'']
            cases res with
            | mk v res' =>
                cases res' with
                | mk discrTy _ =>
            dsimp only
            cases hCl' : OpenMirTy.toClosedMirTy? discrTy with
            | none => rfl
            | some mTy => rfl
    | _ => rfl
  rw [hDet] at hNoFault
  have hTermPure : openTermIsDay1Pure bb.terminator = true := by
    unfold openBodyIsDay1Erasable at hErasable
    rw [← getElem?_eq_openListGet?] at hBb
    exact all_getElem?_eq_true
      (p := fun b => openTermIsDay1Pure b.terminator) hErasable hBb
  cases hTm : bb.terminator with
  | traitCall _ _ _ _ _ _ _ _ | call _ _ _ _ _ _ | assert _ _ _ _ _
  | unwindResume =>
      rw [hTm] at hTermPure; cases hTermPure
  | unsupported =>
      rw [hTm] at hNoFault
      exact False.elim (hNoFault .unsupported rfl)
  | unreachable =>
      rw [hTm] at hNoFault
      exact False.elim (hNoFault .undefined rfl)
  | goto tgt =>
      rw [hTm] at hDet
      dsimp only [OpenBasicBlock.subst, OpenTerminatorKind.subst,
        eraseOpenBasicBlock, eraseOpenTerminatorKind, evalTerminator, jumpToBlock]
      rw [hTm]
      dsimp only
      constructor
      · intro k hF; cases hF
      · intro ds' hS
        cases hS
        refine ⟨{ os with frames := [{ of_ with blockIdx := tgt, stmtIdx := 0 }] },
          ?_, ?_⟩
        · rw [hDet]
        · exact ⟨{ df with blockIdx := tgt, stmtIdx := 0 },
            { of_ with blockIdx := tgt, stmtIdx := 0 }, rfl, rfl, hDDef, hODef,
            rfl, rfl, hRet, rfl, hOCM, rfl, hOMem, hLRel⟩
  | return_ =>
      rw [hTm] at hNoFault
      cases hCln : bb.cleanup with
      | true =>
          dsimp only at hNoFault
          rw [ite_cond_true hCln] at hNoFault
          exact False.elim (hNoFault .unsupported rfl)
      | false =>
          dsimp only at hNoFault
          rw [ite_cond_false hCln] at hNoFault
          cases localsRel_getElem? prog σ 0 hLRel with
          | inl hNone =>
              cases hObs : ob.locals with
              | nil => rw [hObs] at hArgLt; cases hArgLt
              | cons _ _ => rw [hObs] at hNone; cases hNone.1
          | inr hSome =>
              let ⟨ty0, sd0, so0, hG0, hSD0, hSO0, hSlot0⟩ := hSome
              rw [hSO0] at hNoFault
              cases so0 with
              | dead => exact False.elim (hNoFault .undefined rfl)
              | partialTuple _ =>
                  cases hSlot0 with
                  | inl hC => cases hC.2
                  | inr hS1 =>
                      cases hS1 with
                      | inl hC => cases hC.2
                      | inr hS2 =>
                          cases hS2 with
                          | inl hImm =>
                              let ⟨_, _, _, hSo, _⟩ := hImm; cases hSo
                          | inr hZst => cases hZst.2.2
              | indirect mp =>
                  exact False.elim ((slotRel_not_indirect hSlot0).2 mp rfl)
              | immediate optVo =>
                  cases optVo with
                  | none => exact False.elim (hNoFault .undefined rfl)
                  | some retVo =>
                      cases hSlot0 with
                      | inl hC => cases hC.2
                      | inr hS1 =>
                          cases hS1 with
                          | inl hC => cases hC.2
                          | inr hS2 =>
                              cases hS2 with
                              | inr hC => cases hC.2.2
                              | inl hImm =>
                                  let ⟨retVd, _, hSD, _, _⟩ := hImm
                                  rw [hSD] at hSD0
                                  dsimp only [OpenBasicBlock.subst,
                                    OpenTerminatorKind.subst, eraseOpenBasicBlock,
                                    eraseOpenTerminatorKind, evalTerminator]
                                  rw [hTm]
                                  dsimp only
                                  rw [ite_cond_false hCln, hSD0]
                                  exact ⟨(fun k hF => by cases hF),
                                    fun ds' hS => by cases hS⟩
  | switchInt discr tgts =>
      rw [hTm] at hDet hNoFault
      dsimp only at hNoFault
      cases hOp : evalOpenOperand (entryOpenProgForBody prog defId) env ob of_
          discr with
      | error k =>
          rw [hOp] at hNoFault
          exact False.elim (hNoFault k rfl)
      | ok resOp =>
          cases resOp with
          | mk v resOp' =>
              cases resOp' with
              | mk discrTy f₁ =>
          rw [hOp] at hNoFault
          dsimp only at hNoFault
          revert hNoFault
          cases hCl : OpenMirTy.toClosedMirTy? discrTy with
          | none =>
              intro hNoFault
              exact False.elim (hNoFault .unsupported rfl)
          | some mTy =>
              intro hNoFault
              dsimp only at hNoFault
              cases hPrim : isPrimitiveReadableTy mTy with
              | false =>
                  rw [ite_not_false hPrim] at hNoFault
                  exact False.elim (hNoFault .unsupported rfl)
              | true =>
                  rw [ite_not_true hPrim] at hNoFault
                  have hOp' : evalOpenOperand prog env ob of_ discr =
                      .ok (v, discrTy, f₁) := by
                    rw [← evalOpenOperand_entryOpenProgForBody prog defId]
                    exact hOp
                  have hOpSim := evalOpenOperand_prim_sim
                    prog env hRegWf σ ob df.locals
                    of_ hLRel discr v discrTy f₁ mTy isPrimitiveReadableTy hOp'
                    hCl hPrim
                  let ⟨h1, h2, h3, h4, dfLocs₁, hSlotSim, hRel₁⟩ := hOpSim
                  have hPrimEv :
                      evalPrimitiveOperand erasedOb.locals df.locals entryMemory
                        (eraseOpenOperand
                          (OpenOperand.subst prog.traitRegistry normFuel σ
                            discr)) =
                        .ok (v, dfLocs₁, entryMemory) := by
                    unfold evalPrimitiveOperand
                    rw [hParts.1, map_substAndNormalize_eq_erasedTy]
                    change (match evalOperandToSlot
                        (ob.locals.map (erasedTy prog σ)) df.locals entryMemory
                        isPrimitiveReadableTy
                        (eraseOpenOperand
                          (OpenOperand.subst prog.traitRegistry normFuel σ
                            discr)) with
                      | .error k => .error k
                      | .ok (ty, optVal, locals', mem') =>
                        if !isPrimitiveReadableTy ty then .error .unsupported
                        else match optVal with
                          | some v' => .ok (v', locals', mem')
                          | none => .error .undefined) =
                      Except.ok (v, dfLocs₁, entryMemory)
                    rw [hSlotSim]
                    dsimp only
                    rw [ite_not_true hPrim]
                  have finishSwitch :
                      ∀ (tgtRes : Except FaultKind BasicBlockId),
                        let openRes : StepResult OpenState TerminalOut :=
                          match tgtRes with
                          | .error k => .fault k
                          | .ok tgt => .step { os with frames :=
                              [{ f₁ with blockIdx := tgt, stmtIdx := 0 }] }
                        let closedRes : StepResult State TerminalOut :=
                          match tgtRes with
                          | .error k => .fault k
                          | .ok target => .step {
                              frames := [{
                                df with
                                locals := dfLocs₁,
                                blockIdx := target,
                                stmtIdx := 0 }],
                              mem := entryMemory }
                        openRes =
                          openEvalDetStep (entryOpenProgForBody prog defId)
                            env os →
                        (∀ k, openRes ≠ StepResult.fault k) →
                        (∀ k, closedRes ≠ StepResult.fault k) ∧
                        (∀ ds', closedRes = StepResult.step ds' →
                           ∃ os', openEvalDetStep
                             (entryOpenProgForBody prog defId) env os =
                             StepResult.step os' ∧
                             StateRel prog σ defId ob ds' os') := by
                    intro tgtRes openRes closedRes hDetT hNoFT
                    cases tgtRes with
                    | error k =>
                        dsimp only [openRes] at hNoFT
                        exact False.elim (hNoFT k rfl)
                    | ok tgt =>
                        dsimp only [closedRes]
                        refine ⟨(fun k hk => by cases hk), fun ds' hS => ?_⟩
                        cases hS
                        exact ⟨_, hDetT.symm, ⟨{
                            df with
                            locals := dfLocs₁,
                            blockIdx := tgt,
                            stmtIdx := 0 },
                          { f₁ with blockIdx := tgt, stmtIdx := 0 }, rfl, rfl,
                          hDDef, h1.trans hODef, rfl, rfl, h4.trans hRet,
                          rfl, hOCM, rfl, hOMem, hRel₁⟩⟩
                  dsimp only at hDet
                  rw [hOp] at hDet
                  dsimp only at hDet
                  rw [hCl] at hDet
                  dsimp only at hDet
                  rw [ite_not_true hPrim] at hDet
                  dsimp only [OpenBasicBlock.subst, OpenTerminatorKind.subst,
                    eraseOpenBasicBlock, eraseOpenTerminatorKind,
                    evalTerminator, jumpToBlock]
                  rw [hTm]
                  dsimp only
                  rw [hPrimEv]
                  dsimp only
                  cases v <;>
                    exact finishSwitch _
                      (by rw [hDet] <;> first | rfl | (dsimp only; rfl))
                      hNoFault

private theorem mutability_beq_self :
    ∀ m : Mutability, Mutability.beq m m = true
  | .shared | .mut => rfl

mutual
  private theorem mirTy_beq_self : ∀ m : MirTy, MirTy.beq m m = true
    | .bool | .unit | .never | .char | .ordering | .str | .unsupported => rfl
    | .int w s => by
        dsimp only [MirTy.beq]
        rw [intWidth_beq_self w, beq_self_eq_true s]
        rfl
    | .enum ety => enumTy_beq_self ety
    | .tuple fs => mirTyList_beq_self fs
    | .ref m p | .rawPtr m p => by
        dsimp only [MirTy.beq]
        rw [mutability_beq_self m, mirTy_beq_self p]
        rfl
    | .slice e | .rangeTo e | .rangeFrom e | .range e | .option e | .vec e
    | .box e =>
        mirTy_beq_self e
    | .array e n => by
        dsimp only [MirTy.beq]
        rw [nat_beq_self n, mirTy_beq_self e]
        rfl
    | .struct_ l fs => by
        dsimp only [MirTy.beq]
        rw [structLayout_beq_self l, mirTyList_beq_self fs]
        rfl
    | .recAdt i d => by
        dsimp only [MirTy.beq]
        rw [nat_beq_self i, mirTy_beq_self d]
        rfl
    | .recSelf i => nat_beq_self i

  private theorem mirTyList_beq_self :
      ∀ fs : List MirTy, MirTy.beqList fs fs = true
    | [] => rfl
    | x :: xs => by
        dsimp only [MirTy.beqList]
        rw [mirTy_beq_self x, mirTyList_beq_self xs]
        rfl
end

private theorem erasedTy_of_normClosed (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (σ : List OpenMirTy) {ty : OpenMirTy} {m : MirTy}
    (hCl : OpenMirTy.toClosedMirTy? (normalizeOpenTy prog.traitRegistry normFuel ty) =
      some m) :
    erasedTy prog σ ty = m := by
  unfold erasedTy
  rw [← substAndNormalize_normalize_eq prog.traitRegistry hRegWf σ ty]
  exact toClosedMirTy?_erase_subst prog.traitRegistry σ hCl

private theorem openStep_assign_sim (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (hLenEq : paramSpecs.length = σ.length)
    (hMap : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        OpenMirTy.isClosed ty = true)
    (defId : DefId) (ob : OpenBody) (erasedOb : Body)
    (hObEq : OpenBody.toDay1? (OpenBody.subst prog.traitRegistry normFuel σ ob) =
      some erasedOb)
    (hAdm : openLocalsAdmitted prog
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          (List.replicate paramSpecs.length (fun _ => True))
          (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) } ob.locals)
    (hSupp : erasedOb.locals.all isSupportedScalarOrUnitTy = true)
    (hGet : openListGet? prog.bodies defId = some ob)
    (hNone : OpenProgram.toDay1? (entryOpenProgForBody prog defId) = none)
    (ds : State) (os : OpenState) (df : FrameState) (of_ : OpenFrameState)
    (bb : OpenBasicBlock) (dst : OpenPlace) (rv : OpenRvalue)
    (_hDF : ds.frames = [df]) (hOF : os.frames = [of_])
    (hDDef : df.defId = defId) (hODef : of_.defId = defId)
    (hBlk : df.blockIdx = of_.blockIdx) (hStmtIdx : df.stmtIdx = of_.stmtIdx)
    (hRet : of_.retDst = none) (_hDCM : ds.callerMem = ⟨[]⟩)
    (hOCM : os.callerMem = ⟨[]⟩) (_hDMem : ds.mem = entryMemory)
    (hOMem : os.mem = MemoryState.empty)
    (hLRel : LocalsRel prog σ ob.locals df.locals of_.locals)
    (hBb : openListGet? ob.basicBlocks of_.blockIdx = some bb)
    (hStmt : openListGet? bb.statements of_.stmtIdx = some (.assign dst rv))
    (hNoFault : ∀ k, openEvalDetStep (entryOpenProgForBody prog defId)
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          (List.replicate paramSpecs.length (fun _ => True))
          (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) } os ≠ .fault k) :
    let env' : OpenExecEnv :=
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          (List.replicate paramSpecs.length (fun _ => True))
          (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) }
    (∀ k, evalStatement erasedOb df entryMemory ⟨[]⟩
        (eraseOpenStatementKind
          (OpenStatementKind.subst prog.traitRegistry normFuel σ
            (.assign dst rv))) ≠ .fault k) ∧
    (∀ ds', evalStatement erasedOb df entryMemory ⟨[]⟩
        (eraseOpenStatementKind
          (OpenStatementKind.subst prog.traitRegistry normFuel σ
            (.assign dst rv))) = .step ds' →
      ∃ os',
        openEvalDetStep (entryOpenProgForBody prog defId) env' os = .step os' ∧
        StateRel prog σ defId ob ds' os') := by
  intro env'
  have hParts := erasedOb_locals_eq_map prog σ ob erasedOb hObEq
  have hDet : openEvalDetStep (entryOpenProgForBody prog defId) env' os =
      if !dst.projection.isEmpty then .fault .unsupported
      else match openListGet? ob.locals dst.localId with
      | none => .fault .unsupported
      | some dstTy =>
          let dstN := normalizeOpenTy prog.traitRegistry normFuel dstTy
          (fun rv' : OpenRvalue =>
          match rv' with
          | .use op =>
              match evalOpenOperand (entryOpenProgForBody prog defId) env' ob of_
                  op with
              | .error k => .fault k
              | .ok (v, srcTy, f₁) =>
                  let srcN := normalizeOpenTy prog.traitRegistry normFuel srcTy
                  if !OpenMirTy.beq srcN dstN then .fault .unsupported
                  else match writeOpenPlace (entryOpenProgForBody prog defId)
                      env' ob f₁ dst v with
                    | .error k => .fault k
                    | .ok f₂ =>
                        .step { os with frames :=
                          { f₂ with stmtIdx := of_.stmtIdx + 1 } :: [] }
          | .binaryOp op lhs rhs =>
              match evalOpenOperand (entryOpenProgForBody prog defId) env' ob of_
                  lhs with
              | .error k => .fault k
              | .ok (vl, srcL, f₁) =>
                  match evalOpenOperand (entryOpenProgForBody prog defId) env' ob
                      f₁ rhs with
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
                          else match writeOpenPlace
                              (entryOpenProgForBody prog defId) env' ob f₂ dst
                              resV with
                            | .error k => .fault k
                            | .ok f₃ =>
                                .step { os with frames :=
                                  { f₃ with stmtIdx := of_.stmtIdx + 1 } :: [] }
                      | _, _, _, .error k => .fault k
                      | _, _, _, _ => .fault .unsupported
          | .unaryOp op opnd =>
              match evalOpenOperand (entryOpenProgForBody prog defId) env' ob of_
                  opnd with
              | .error k => .fault k
              | .ok (v, srcTy, f₁) =>
                  match OpenMirTy.toClosedMirTy? srcTy,
                        OpenMirTy.toClosedMirTy? dstN, evalUnOp op v with
                  | some mSrc, some mDst, .ok resV =>
                      if !isPrimitiveReadableTy mSrc || !checkVal resV mDst
                      then .fault .unsupported
                      else match writeOpenPlace
                          (entryOpenProgForBody prog defId) env' ob f₁ dst resV
                          with
                        | .error k => .fault k
                        | .ok f₂ =>
                            .step { os with frames :=
                              { f₂ with stmtIdx := of_.stmtIdx + 1 } :: [] }
                  | _, _, .error k => .fault k
                  | _, _, _ => .fault .unsupported
          | .cast .intToInt opnd castTy =>
              let castN := normalizeOpenTy prog.traitRegistry normFuel castTy
              if !OpenMirTy.beq castN dstN then .fault .unsupported
              else match evalOpenOperand (entryOpenProgForBody prog defId) env'
                      ob of_ opnd, OpenMirTy.toClosedMirTy? castN with
                | .ok (v, srcTy, f₁), some mCast =>
                    match OpenMirTy.toClosedMirTy? srcTy with
                    | some mSrc =>
                        if !isIntLikeTy mSrc then .fault .unsupported
                        else match evalIntToIntCast v mCast with
                          | .error k => .fault k
                          | .ok resV =>
                              match writeOpenPlace
                                  (entryOpenProgForBody prog defId) env' ob f₁
                                  dst resV with
                              | .error k => .fault k
                              | .ok f₂ =>
                                  .step { os with frames :=
                                    { f₂ with stmtIdx := of_.stmtIdx + 1 } :: [] }
                    | none => .fault .unsupported
                | .error k, _ => .fault k
                | _, none => .fault .unsupported
          | _ => .fault .unsupported) rv := by
    unfold openEvalDetStep openEvalDetStepAux
    rw [hNone, hOF]
    dsimp only [entryOpenProgForBody]
    rw [hODef, hGet]
    dsimp only
    rw [hBb]
    dsimp only
    rw [hStmt]
    rfl
  rw [hDet] at hNoFault
  dsimp only at hNoFault
  cases hEmp : dst.projection.isEmpty with
  | false =>
      rw [ite_not_false hEmp] at hNoFault
      exact False.elim (hNoFault .unsupported rfl)
  | true =>
      have hProjNil : dst.projection = [] := list_isEmpty_eq_nil hEmp
      rw [ite_not_true hEmp] at hNoFault
      revert hNoFault
      cases hDst : openListGet? ob.locals dst.localId with
      | none =>
          intro hNoFault
          exact False.elim (hNoFault .unsupported rfl)
      | some dstTy =>
          intro hNoFault
          dsimp only at hNoFault
          have hDstD : Trusted.MirSemantics.getElem? erasedOb.locals dst.localId =
              some (erasedTy prog σ dstTy) := by
            rw [hParts.1, mirGetElem?_map, getElem?_eq_openListGet?, hDst]
            rfl
          cases rv with
          | discriminant _ | ref _ _ | addressOf _ _ | aggregateTuple _
          | unsupported =>
              exact False.elim (hNoFault .unsupported rfl)
          | use op =>
              dsimp only at hNoFault
              cases hOp : evalOpenOperand (entryOpenProgForBody prog defId) env'
                  ob of_ op with
              | error k => rw [hOp] at hNoFault; exact False.elim (hNoFault k rfl)
              | ok resOp =>
                  cases resOp with
                  | mk vo resOp' =>
                      cases resOp' with
                      | mk srcTy f₁ =>
                  rw [hOp] at hNoFault
                  dsimp only at hNoFault
                  cases hBeq : OpenMirTy.beq
                      (normalizeOpenTy prog.traitRegistry normFuel srcTy)
                      (normalizeOpenTy prog.traitRegistry normFuel dstTy) with
                  | false =>
                      rw [ite_not_false hBeq] at hNoFault
                      exact False.elim (hNoFault .unsupported rfl)
                  | true =>
                      rw [ite_not_true hBeq] at hNoFault
                      have hNormEq := openMirTy_beq_eq hBeq
                      have hErEq : erasedTy prog σ srcTy =
                          erasedTy prog σ dstTy := by
                        unfold erasedTy
                        rw [← substAndNormalize_normalize_eq prog.traitRegistry
                            hRegWf σ srcTy,
                          ← substAndNormalize_normalize_eq prog.traitRegistry
                            hRegWf σ dstTy, hNormEq]
                      revert hNoFault
                      cases hW : writeOpenPlace (entryOpenProgForBody prog defId)
                          env' ob f₁ dst vo with
                      | error k =>
                          intro hNoFault
                          exact False.elim (hNoFault k rfl)
                      | ok f₂ =>
                          intro hNoFault
                          have hOp' : evalOpenOperand prog env' ob of_ op =
                              .ok (vo, srcTy, f₁) := by
                            rw [← evalOpenOperand_entryOpenProgForBody prog defId]
                            exact hOp
                          have hOpSim := evalOpenOperand_sim
                            prog env' hRegWf σ ob
                            df.locals of_ (fun s => MirTy.beq s
                              (erasedTy prog σ dstTy)) hLRel op vo srcTy f₁ hOp'
                          let ⟨hf1, hf2, hf3, hf4, hOpBody⟩ := hOpSim
                          cases op with
                          | copy p =>
                              let ⟨_, _, vd, dfLocs₁, hSlotSim, hVRel, hRel₁⟩ :=
                                hOpBody
                              rw [hErEq] at hSlotSim hVRel
                              have hW' : writeOpenPlace prog env' ob f₁ dst vo =
                                  .ok f₂ := by
                                rw [← writeOpenPlace_entryOpenProgForBody prog defId]
                                exact hW
                              have hWSim := writePlace_sim
                                prog env' σ ob
                                dfLocs₁ f₁ dst dstTy vd vo f₂ hRel₁ hDst hW' hVRel
                              let ⟨hw1, hw2, hw3, hw4, dfLocs₂, hWPlace, hRel₂⟩ :=
                                hWSim
                              have hStmtD : evalStatement erasedOb df entryMemory
                                  ⟨[]⟩ (eraseOpenStatementKind
                                    (OpenStatementKind.subst prog.traitRegistry
                                      normFuel σ (.assign dst (.use (.copy p))))) =
                                  .step {
                                    frames := [{ df with
                                      stmtIdx := df.stmtIdx + 1,
                                      locals := dfLocs₂ }]
                                    callerMem := ⟨[]⟩
                                    mem := entryMemory } := by
                                dsimp only [OpenStatementKind.subst,
                                  eraseOpenStatementKind, OpenPlace.subst,
                                  eraseOpenPlace, OpenRvalue.subst,
                                  eraseOpenRvalue, evalStatement]
                                rw [hProjNil]
                                dsimp only [List.map, List.isEmpty]
                                rw [ite_cond_false (rfl : (!true) = false), hDstD]
                                dsimp only [evalRvalue]
                                rw [hParts.1, map_substAndNormalize_eq_erasedTy,
                                  hSlotSim]
                                dsimp only
                                rw [ite_not_true (mirTy_beq_self _)]
                                dsimp only
                                rw [hWPlace]
                              rw [hStmtD]
                              refine ⟨(fun k hk => by cases hk), fun ds' hS => ?_⟩
                              cases hS
                              refine ⟨{ os with frames :=
                                [{ f₂ with stmtIdx := of_.stmtIdx + 1 }] }, ?_, ?_⟩
                              · rw [hDet, ite_not_true hEmp, hDst]
                                dsimp only
                                rw [hOp]
                                dsimp only
                                rw [ite_not_true hBeq, hW]
                              · exact ⟨{ df with
                                      stmtIdx := df.stmtIdx + 1,
                                      locals := dfLocs₂ },
                                  { f₂ with stmtIdx := of_.stmtIdx + 1 },
                                  rfl, rfl, hDDef, hw1.trans (hf1.trans hODef),
                                  by dsimp only; rw [hBlk, hw2, hf2],
                                  by dsimp only; rw [hStmtIdx],
                                  hw4.trans (hf4.trans hRet), rfl, hOCM, rfl,
                                  hOMem, hRel₂⟩
                          | move p =>
                              let ⟨_, _, vd, dfLocs₁, hSlotSim, hVRel, hRel₁⟩ :=
                                hOpBody
                              rw [hErEq] at hSlotSim hVRel
                              have hW' : writeOpenPlace prog env' ob f₁ dst vo =
                                  .ok f₂ := by
                                rw [← writeOpenPlace_entryOpenProgForBody prog defId]
                                exact hW
                              have hWSim := writePlace_sim
                                prog env' σ ob
                                dfLocs₁ f₁ dst dstTy vd vo f₂ hRel₁ hDst hW' hVRel
                              let ⟨hw1, hw2, hw3, hw4, dfLocs₂, hWPlace, hRel₂⟩ :=
                                hWSim
                              have hStmtD : evalStatement erasedOb df entryMemory
                                  ⟨[]⟩ (eraseOpenStatementKind
                                    (OpenStatementKind.subst prog.traitRegistry
                                      normFuel σ (.assign dst (.use (.move p))))) =
                                  .step {
                                    frames := [{ df with
                                      stmtIdx := df.stmtIdx + 1,
                                      locals := dfLocs₂ }]
                                    callerMem := ⟨[]⟩
                                    mem := entryMemory } := by
                                dsimp only [OpenStatementKind.subst,
                                  eraseOpenStatementKind, OpenPlace.subst,
                                  eraseOpenPlace, OpenRvalue.subst,
                                  eraseOpenRvalue, evalStatement]
                                rw [hProjNil]
                                dsimp only [List.map, List.isEmpty]
                                rw [ite_cond_false (rfl : (!true) = false), hDstD]
                                dsimp only [evalRvalue]
                                rw [hParts.1, map_substAndNormalize_eq_erasedTy,
                                  hSlotSim]
                                dsimp only
                                rw [ite_not_true (mirTy_beq_self _)]
                                dsimp only
                                rw [hWPlace]
                              rw [hStmtD]
                              refine ⟨(fun k hk => by cases hk), fun ds' hS => ?_⟩
                              cases hS
                              refine ⟨{ os with frames :=
                                [{ f₂ with stmtIdx := of_.stmtIdx + 1 }] }, ?_, ?_⟩
                              · rw [hDet, ite_not_true hEmp, hDst]
                                dsimp only
                                rw [hOp]
                                dsimp only
                                rw [ite_not_true hBeq, hW]
                              · exact ⟨{ df with
                                      stmtIdx := df.stmtIdx + 1,
                                      locals := dfLocs₂ },
                                  { f₂ with stmtIdx := of_.stmtIdx + 1 },
                                  rfl, rfl, hDDef, hw1.trans (hf1.trans hODef),
                                  by dsimp only; rw [hBlk, hw2, hf2],
                                  by dsimp only; rw [hStmtIdx],
                                  hw4.trans (hf4.trans hRet), rfl, hOCM, rfl,
                                  hOMem, hRel₂⟩
                          | constant c =>
                              let ⟨hSrcC, hF1Eq, hBr⟩ := hOpBody
                              subst hSrcC; subst hF1Eq
                              cases hBr with
                              | inl hBrL =>
                                let ⟨mc, hCl, hErC, hLit, hSlotSim, hVRel⟩ := hBrL
                                have hDstMc : erasedTy prog σ dstTy = mc :=
                                  hErEq.symm.trans hErC
                                rw [← hDstMc] at hSlotSim hVRel
                                have hW' : writeOpenPlace prog env' ob f₁ dst
                                    vo = .ok f₂ := by
                                  rw [← writeOpenPlace_entryOpenProgForBody prog defId]
                                  exact hW
                                have hWSim := writePlace_sim
                                  prog env' σ ob
                                  df.locals f₁ dst dstTy vo vo f₂ hLRel hDst hW'
                                  hVRel
                                let ⟨hw1, hw2, hw3, hw4, dfLocs₂, hWPlace, hRel₂⟩ :=
                                  hWSim
                                have hStmtD : evalStatement erasedOb df entryMemory
                                    ⟨[]⟩ (eraseOpenStatementKind
                                      (OpenStatementKind.subst prog.traitRegistry
                                        normFuel σ
                                        (.assign dst (.use (.constant c))))) =
                                    .step {
                                      frames := [{ df with
                                        stmtIdx := df.stmtIdx + 1,
                                        locals := dfLocs₂ }]
                                      callerMem := ⟨[]⟩
                                      mem := entryMemory } := by
                                  dsimp only [OpenStatementKind.subst,
                                    eraseOpenStatementKind, OpenPlace.subst,
                                    eraseOpenPlace, OpenRvalue.subst,
                                    eraseOpenRvalue, evalStatement]
                                  rw [hProjNil]
                                  dsimp only [List.map, List.isEmpty]
                                  rw [ite_cond_false (rfl : (!true) = false),
                                    hDstD]
                                  dsimp only [evalRvalue]
                                  rw [hParts.1,
                                    map_substAndNormalize_eq_erasedTy, hSlotSim]
                                  dsimp only
                                  rw [ite_not_true (mirTy_beq_self _)]
                                  dsimp only
                                  rw [hWPlace]
                                rw [hStmtD]
                                refine ⟨(fun k hk => by cases hk),
                                  fun ds' hS => ?_⟩
                                cases hS
                                refine ⟨{ os with frames :=
                                  [{ f₂ with stmtIdx := f₁.stmtIdx + 1 }] }, ?_, ?_⟩
                                · rw [hDet, ite_not_true hEmp, hDst]
                                  dsimp only
                                  rw [hOp]
                                  dsimp only
                                  rw [ite_not_true hBeq, hW]
                                · exact ⟨{ df with
                                        stmtIdx := df.stmtIdx + 1,
                                        locals := dfLocs₂ },
                                    { f₂ with stmtIdx := f₁.stmtIdx + 1 },
                                    rfl, rfl, hDDef, hw1.trans hODef,
                                    by dsimp only; rw [hBlk, hw2],
                                    by dsimp only; rw [hStmtIdx],
                                    hw4.trans hRet, rfl, hOCM, rfl, hOMem, hRel₂⟩
                              | inr hBrR =>
                                let ⟨hClNone, hLitZ, hVoBytes, sp, hEvC, hInhab,
                                  hSz⟩ := hBrR
                                subst hVoBytes
                                let ⟨dstMty, sp', hClDst, _, hSuppDst, hEvDst, _, _⟩ :=
                                  erasedTy_local_props prog env' σ ob erasedOb
                                    hObEq hAdm hSupp dst.localId dstTy hDst
                                have hSpEq : sp' = sp := by
                                  have hEvCN : evalOpenTySpec prog.traitRegistry
                                      normFuel env'.typeSpecs c.ty =
                                      evalOpenTySpec prog.traitRegistry normFuel
                                        env'.typeSpecs dstTy := by
                                    unfold evalOpenTySpec
                                    rw [hNormEq]
                                  rw [hEvCN, hEvDst] at hEvC
                                  cases hEvC; rfl
                                subst hSpEq
                                have hDstMtyEq : erasedTy prog σ dstTy = dstMty :=
                                  toClosedMirTy?_eraseOpenTy hClDst
                                let ⟨vd, hConstZ, hVRelZ⟩ :=
                                  valRel_zeroSized_const prog hRegWf env σ
                                    paramSpecs hLenEq hMap dstTy dstMty sp'
                                    hClDst hSuppDst hEvDst hInhab hSz
                                rw [← hDstMtyEq] at hVRelZ hConstZ
                                have hW' : writeOpenPlace prog env' ob f₁ dst
                                    (.bytes []) = .ok f₂ := by
                                  rw [← writeOpenPlace_entryOpenProgForBody prog defId]
                                  exact hW
                                have hWSim := writePlace_sim
                                  prog env' σ ob
                                  df.locals f₁ dst dstTy vd (.bytes []) f₂ hLRel
                                  hDst hW' hVRelZ
                                let ⟨hw1, hw2, hw3, hw4, dfLocs₂, hWPlace, hRel₂⟩ :=
                                  hWSim
                                have hStmtD : evalStatement erasedOb df entryMemory
                                    ⟨[]⟩ (eraseOpenStatementKind
                                      (OpenStatementKind.subst prog.traitRegistry
                                        normFuel σ
                                        (.assign dst (.use (.constant c))))) =
                                    .step {
                                      frames := [{ df with
                                        stmtIdx := df.stmtIdx + 1,
                                        locals := dfLocs₂ }]
                                      callerMem := ⟨[]⟩
                                      mem := entryMemory } := by
                                  dsimp only [OpenStatementKind.subst,
                                    eraseOpenStatementKind, OpenPlace.subst,
                                    eraseOpenPlace, OpenRvalue.subst,
                                    eraseOpenRvalue, OpenOperand.subst,
                                    eraseOpenOperand, evalStatement]
                                  rw [hProjNil]
                                  dsimp only [List.map, List.isEmpty]
                                  rw [ite_cond_false (rfl : (!true) = false), hDstD]
                                  dsimp only [evalRvalue, evalOperandToSlot]
                                  rw [erasedTy_def, hLitZ, hErEq, hConstZ]
                                  dsimp only
                                  rw [ite_not_true (mirTy_beq_self _)]
                                  dsimp only
                                  rw [hWPlace]
                                rw [hStmtD]
                                refine ⟨(fun k hk => by cases hk),
                                  fun ds' hS => ?_⟩
                                cases hS
                                refine ⟨{ os with frames :=
                                  [{ f₂ with stmtIdx := f₁.stmtIdx + 1 }] }, ?_, ?_⟩
                                · rw [hDet, ite_not_true hEmp, hDst]
                                  dsimp only
                                  rw [hOp]
                                  dsimp only
                                  rw [ite_not_true hBeq, hW]
                                · exact ⟨{ df with
                                        stmtIdx := df.stmtIdx + 1,
                                        locals := dfLocs₂ },
                                    { f₂ with stmtIdx := f₁.stmtIdx + 1 },
                                    rfl, rfl, hDDef, hw1.trans hODef,
                                    by dsimp only; rw [hBlk, hw2],
                                    by dsimp only; rw [hStmtIdx],
                                    hw4.trans hRet, rfl, hOCM, rfl, hOMem, hRel₂⟩
          | binaryOp op lhs rhs =>
              dsimp only at hNoFault
              cases hLhs : evalOpenOperand (entryOpenProgForBody prog defId) env'
                  ob of_ lhs with
              | error k => rw [hLhs] at hNoFault; exact False.elim (hNoFault k rfl)
              | ok resL =>
                  cases resL with
                  | mk vl resL' =>
                      cases resL' with
                      | mk srcL f₁ =>
                  rw [hLhs] at hNoFault
                  dsimp only at hNoFault
                  cases hRhs : evalOpenOperand
                      (entryOpenProgForBody prog defId) env' ob f₁ rhs
                      with
                  | error k =>
                      rw [hRhs] at hNoFault
                      exact False.elim (hNoFault k rfl)
                  | ok resR =>
                      cases resR with
                      | mk vr resR' =>
                          cases resR' with
                          | mk srcR f₂ =>
                      rw [hRhs] at hNoFault
                      dsimp only at hNoFault
                      revert hNoFault
                      cases hBin : evalBinOp op vl vr with
                      | error k =>
                          intro hNoFault
                          cases hClL : OpenMirTy.toClosedMirTy? srcL <;>
                          cases hClR : OpenMirTy.toClosedMirTy? srcR <;>
                          cases hClD : OpenMirTy.toClosedMirTy?
                              (normalizeOpenTy prog.traitRegistry normFuel
                                dstTy) <;>
                          exact False.elim (by
                            rw [hClL, hClR, hClD] at hNoFault
                            exact hNoFault k rfl)
                      | ok resV =>
                          intro hNoFault
                          revert hNoFault
                          cases hClL : OpenMirTy.toClosedMirTy? srcL with
                          | none =>
                              intro hNoFault
                              exact False.elim (hNoFault .unsupported rfl)
                          | some ml =>
                              intro hNoFault
                              revert hNoFault
                              cases hClR : OpenMirTy.toClosedMirTy? srcR with
                              | none =>
                                  intro hNoFault
                                  exact False.elim (hNoFault .unsupported rfl)
                              | some mr =>
                                  intro hNoFault
                                  revert hNoFault
                                  cases hClD : OpenMirTy.toClosedMirTy?
                                      (normalizeOpenTy prog.traitRegistry normFuel
                                        dstTy) with
                                  | none =>
                                      intro hNoFault
                                      exact False.elim
                                        (hNoFault .unsupported rfl)
                                  | some mDst =>
                                      intro hNoFault
                                      dsimp only at hNoFault
                                      cases hBad : (!isPrimitiveReadableTy ml ||
                                          !isPrimitiveReadableTy mr ||
                                          !checkVal resV mDst) with
                                      | true =>
                                          rw [ite_cond_true hBad] at hNoFault
                                          exact False.elim
                                            (hNoFault .unsupported rfl)
                                      | false =>
                                          rw [ite_cond_false hBad] at hNoFault
                                          have hPrimL : isPrimitiveReadableTy ml =
                                              true :=
                                            not_bool_eq_false (bool_or_eq_false_left
                                              (bool_or_eq_false_left hBad))
                                          have hPrimR : isPrimitiveReadableTy mr =
                                              true :=
                                            not_bool_eq_false
                                              (bool_or_eq_false_right
                                                (bool_or_eq_false_left hBad))
                                          have hChkRes : checkVal resV mDst =
                                              true :=
                                            not_bool_eq_false
                                              (bool_or_eq_false_right hBad)
                                          revert hNoFault
                                          cases hW : writeOpenPlace
                                              (entryOpenProgForBody prog defId)
                                              env' ob f₂ dst resV with
                                          | error k =>
                                              intro hNoFault
                                              exact False.elim (hNoFault k rfl)
                                          | ok f₃ =>
                                              intro hNoFault
                                              have hLhs' : evalOpenOperand prog env' ob
                                                  of_ lhs =
                                                  .ok (vl, srcL, f₁) := by
                                                rw [← evalOpenOperand_entryOpenProgForBody prog defId]
                                                exact hLhs
                                              have hRhs' : evalOpenOperand prog env' ob
                                                  f₁ rhs =
                                                  .ok (vr, srcR, f₂) := by
                                                rw [← evalOpenOperand_entryOpenProgForBody prog defId]
                                                exact hRhs
                                              have hW' : writeOpenPlace prog env' ob
                                                  f₂ dst resV = .ok f₃ := by
                                                rw [← writeOpenPlace_entryOpenProgForBody prog defId]
                                                exact hW
                                              have hLSim := evalOpenOperand_prim_sim
                                                prog
                                                env' hRegWf σ ob df.locals of_
                                                hLRel lhs vl srcL f₁ ml
                                                isPrimitiveReadableTy hLhs' hClL
                                                hPrimL
                                              let ⟨hl1, hl2, _, hl4, dfLocs₁,
                                                hSlotL, hRel₁⟩ := hLSim
                                              have hRSim := evalOpenOperand_prim_sim
                                                prog
                                                env' hRegWf σ ob dfLocs₁ f₁
                                                hRel₁ rhs vr srcR f₂ mr
                                                isPrimitiveReadableTy hRhs' hClR
                                                hPrimR
                                              let ⟨hr1, hr2, _, hr4, dfLocs₂,
                                                hSlotR, hRel₂⟩ := hRSim
                                              have hErD : erasedTy prog σ dstTy =
                                                  mDst :=
                                                erasedTy_of_normClosed prog hRegWf
                                                  σ hClD
                                              have hVRes : ValRel
                                                  (erasedTy prog σ dstTy) resV
                                                  resV := by
                                                rw [hErD]; exact ⟨hChkRes, .inl rfl⟩
                                              have hWSim := writePlace_sim
                                                prog
                                                env' σ ob dfLocs₂ f₂ dst dstTy
                                                resV resV f₃ hRel₂ hDst hW' hVRes
                                              let ⟨hw1, hw2, _, hw4, dfLocs₃,
                                                hWPlace, hRel₃⟩ := hWSim
                                              have hStmtD : evalStatement erasedOb
                                                  df entryMemory ⟨[]⟩
                                                  (eraseOpenStatementKind
                                                    (OpenStatementKind.subst
                                                      prog.traitRegistry normFuel σ
                                                      (.assign dst
                                                        (.binaryOp op lhs rhs)))) =
                                                  .step {
                                                    frames := [{ df with
                                                      stmtIdx := df.stmtIdx + 1
                                                      locals := dfLocs₃ }]
                                                    callerMem := ⟨[]⟩
                                                    mem := entryMemory } := by
                                                dsimp only [OpenStatementKind.subst,
                                                  eraseOpenStatementKind,
                                                  OpenPlace.subst, eraseOpenPlace,
                                                  OpenRvalue.subst,
                                                  eraseOpenRvalue, evalStatement]
                                                rw [hProjNil]
                                                dsimp only [List.map, List.isEmpty]
                                                rw [ite_cond_false
                                                  (rfl : (!true) = false), hDstD]
                                                dsimp only [evalRvalue,
                                                  evalPrimitiveOperand]
                                                rw [hParts.1,
                                                  map_substAndNormalize_eq_erasedTy,
                                                  hSlotL]
                                                dsimp only
                                                rw [ite_not_true hPrimL]
                                                dsimp only
                                                rw [hSlotR]
                                                dsimp only
                                                rw [ite_not_true hPrimR]
                                                dsimp only
                                                rw [hBin]
                                                dsimp only
                                                rw [hWPlace]
                                              rw [hStmtD]
                                              refine ⟨(fun k hk => by cases hk),
                                                fun ds' hS => ?_⟩
                                              cases hS
                                              refine ⟨{ os with frames := [{ f₃ with
                                                  stmtIdx := of_.stmtIdx + 1 }] },
                                                ?_, ?_⟩
                                              · rw [hDet, ite_not_true hEmp, hDst]
                                                dsimp only
                                                rw [hLhs]
                                                dsimp only
                                                rw [hRhs]
                                                dsimp only
                                                rw [hClL, hClR, hClD, hBin]
                                                dsimp only
                                                rw [ite_cond_false hBad]
                                                rw [hW]
                                              · exact ⟨{ df with
                                                    stmtIdx := df.stmtIdx + 1,
                                                    locals := dfLocs₃ },
                                                  { f₃ with
                                                    stmtIdx := of_.stmtIdx + 1 },
                                                  rfl, rfl, hDDef,
                                                  hw1.trans (hr1.trans
                                                    (hl1.trans hODef)),
                                                  by dsimp only; rw [hBlk, hw2, hr2, hl2],
                                                  by dsimp only; rw [hStmtIdx],
                                                  hw4.trans (hr4.trans
                                                    (hl4.trans hRet)),
                                                  rfl, hOCM, rfl, hOMem, hRel₃⟩
          | unaryOp op opnd =>
              dsimp only at hNoFault
              cases hOpnd : evalOpenOperand (entryOpenProgForBody prog defId) env'
                  ob of_ opnd with
              | error k => rw [hOpnd] at hNoFault; exact False.elim (hNoFault k rfl)
              | ok resOp =>
                  cases resOp with
                  | mk v resOp' =>
                      cases resOp' with
                      | mk srcTy f₁ =>
                  rw [hOpnd] at hNoFault
                  dsimp only at hNoFault
                  revert hNoFault
                  cases hUn : evalUnOp op v with
                  | error k =>
                      intro hNoFault
                      cases hClS : OpenMirTy.toClosedMirTy? srcTy <;>
                      cases hClD : OpenMirTy.toClosedMirTy?
                          (normalizeOpenTy prog.traitRegistry normFuel dstTy) <;>
                      exact False.elim (by
                        rw [hClS, hClD] at hNoFault
                        exact hNoFault k rfl)
                  | ok resV =>
                      intro hNoFault
                      revert hNoFault
                      cases hClS : OpenMirTy.toClosedMirTy? srcTy with
                      | none =>
                          intro hNoFault
                          exact False.elim (hNoFault .unsupported rfl)
                      | some mSrc =>
                          intro hNoFault
                          revert hNoFault
                          cases hClD : OpenMirTy.toClosedMirTy?
                              (normalizeOpenTy prog.traitRegistry normFuel dstTy) with
                          | none =>
                              intro hNoFault
                              exact False.elim (hNoFault .unsupported rfl)
                          | some mDst =>
                              intro hNoFault
                              dsimp only at hNoFault
                              cases hBad : (!isPrimitiveReadableTy mSrc ||
                                  !checkVal resV mDst) with
                              | true =>
                                  rw [ite_cond_true hBad] at hNoFault
                                  exact False.elim (hNoFault .unsupported rfl)
                              | false =>
                                  rw [ite_cond_false hBad] at hNoFault
                                  have hPrimS : isPrimitiveReadableTy mSrc = true :=
                                    not_bool_eq_false (bool_or_eq_false_left hBad)
                                  have hChkRes : checkVal resV mDst = true :=
                                    not_bool_eq_false (bool_or_eq_false_right hBad)
                                  revert hNoFault
                                  cases hW : writeOpenPlace
                                      (entryOpenProgForBody prog defId) env' ob f₁
                                      dst resV with
                                  | error k =>
                                      intro hNoFault
                                      exact False.elim (hNoFault k rfl)
                                  | ok f₂ =>
                                      intro hNoFault
                                      have hOpnd' : evalOpenOperand prog env' ob
                                          of_ opnd = .ok (v, srcTy, f₁) := by
                                        rw [← evalOpenOperand_entryOpenProgForBody prog defId]
                                        exact hOpnd
                                      have hW' : writeOpenPlace prog env' ob f₁
                                          dst resV = .ok f₂ := by
                                        rw [← writeOpenPlace_entryOpenProgForBody prog defId]
                                        exact hW
                                      have hSim := evalOpenOperand_prim_sim
                                        prog env'
                                        hRegWf σ ob df.locals of_ hLRel opnd v
                                        srcTy f₁ mSrc isPrimitiveReadableTy hOpnd'
                                        hClS hPrimS
                                      let ⟨hs1, hs2, _, hs4, dfLocs₁, hSlotS,
                                        hRel₁⟩ := hSim
                                      have hErD : erasedTy prog σ dstTy = mDst :=
                                        erasedTy_of_normClosed prog hRegWf σ hClD
                                      have hVRes : ValRel
                                          (erasedTy prog σ dstTy) resV resV := by
                                        rw [hErD]; exact ⟨hChkRes, .inl rfl⟩
                                      have hWSim := writePlace_sim
                                        prog env' σ
                                        ob dfLocs₁ f₁ dst dstTy resV resV f₂ hRel₁
                                        hDst hW' hVRes
                                      let ⟨hw1, hw2, _, hw4, dfLocs₂, hWPlace,
                                        hRel₂⟩ := hWSim
                                      have hStmtD : evalStatement erasedOb df
                                          entryMemory ⟨[]⟩
                                          (eraseOpenStatementKind
                                            (OpenStatementKind.subst
                                              prog.traitRegistry normFuel σ
                                              (.assign dst
                                                (.unaryOp op opnd)))) =
                                          .step {
                                            frames := [{ df with
                                              stmtIdx := df.stmtIdx + 1
                                              locals := dfLocs₂ }]
                                            callerMem := ⟨[]⟩
                                            mem := entryMemory } := by
                                        dsimp only [OpenStatementKind.subst,
                                          eraseOpenStatementKind, OpenPlace.subst,
                                          eraseOpenPlace, OpenRvalue.subst,
                                          eraseOpenRvalue, evalStatement]
                                        rw [hProjNil]
                                        dsimp only [List.map, List.isEmpty]
                                        rw [ite_cond_false
                                          (rfl : (!true) = false), hDstD]
                                        dsimp only [evalRvalue,
                                          evalPrimitiveOperand]
                                        rw [hParts.1,
                                          map_substAndNormalize_eq_erasedTy,
                                          hSlotS]
                                        dsimp only
                                        rw [ite_not_true hPrimS]
                                        dsimp only
                                        rw [hUn]
                                        dsimp only
                                        rw [hWPlace]
                                      rw [hStmtD]
                                      refine ⟨(fun k hk => by cases hk),
                                        fun ds' hS => ?_⟩
                                      cases hS
                                      refine ⟨{ os with frames := [{ f₂ with
                                          stmtIdx := of_.stmtIdx + 1 }] }, ?_, ?_⟩
                                      · rw [hDet, ite_not_true hEmp, hDst]
                                        dsimp only
                                        rw [hOpnd]
                                        dsimp only
                                        rw [hClS, hClD, hUn]
                                        dsimp only
                                        rw [ite_cond_false hBad]
                                        rw [hW]
                                      · exact ⟨{ df with
                                            stmtIdx := df.stmtIdx + 1,
                                            locals := dfLocs₂ },
                                          { f₂ with stmtIdx := of_.stmtIdx + 1 },
                                          rfl, rfl, hDDef,
                                          hw1.trans (hs1.trans hODef),
                                          by dsimp only; rw [hBlk, hw2, hs2],
                                          by dsimp only; rw [hStmtIdx],
                                          hw4.trans (hs4.trans hRet), rfl, hOCM,
                                          rfl, hOMem, hRel₂⟩
          | cast kind opnd castTy =>
              cases kind with
              | unsupported | ptrToPtr | intToPtr | unsize | boxAsRef =>
                  exact False.elim (hNoFault .unsupported rfl)
              | intToInt =>
                  dsimp only at hNoFault
                  cases hBeq : OpenMirTy.beq
                      (normalizeOpenTy prog.traitRegistry normFuel castTy)
                      (normalizeOpenTy prog.traitRegistry normFuel dstTy) with
                  | false =>
                      rw [ite_not_false hBeq] at hNoFault
                      exact False.elim (hNoFault .unsupported rfl)
                  | true =>
                      rw [ite_not_true hBeq] at hNoFault
                      have hCastEq := openMirTy_beq_eq hBeq
                      cases hOpnd : evalOpenOperand
                          (entryOpenProgForBody prog defId) env' ob of_ opnd
                          with
                      | error k =>
                          rw [hOpnd] at hNoFault
                          exact False.elim (hNoFault k rfl)
                      | ok resOp =>
                          cases resOp with
                          | mk v resOp' =>
                              cases resOp' with
                              | mk srcTy f₁ =>
                          rw [hOpnd] at hNoFault
                          revert hNoFault
                          cases hClC : OpenMirTy.toClosedMirTy?
                              (normalizeOpenTy prog.traitRegistry normFuel castTy)
                              with
                          | none =>
                              intro hNoFault
                              exact False.elim (hNoFault .unsupported rfl)
                          | some mCast =>
                              intro hNoFault
                              dsimp only at hNoFault
                              revert hNoFault
                              cases hClS : OpenMirTy.toClosedMirTy? srcTy with
                              | none =>
                                  intro hNoFault
                                  exact False.elim (hNoFault .unsupported rfl)
                              | some mSrc =>
                                  intro hNoFault
                                  dsimp only at hNoFault
                                  cases hInt : isIntLikeTy mSrc with
                                  | false =>
                                      rw [ite_not_false hInt] at hNoFault
                                      exact False.elim
                                        (hNoFault .unsupported rfl)
                                  | true =>
                                      rw [ite_not_true hInt] at hNoFault
                                      revert hNoFault
                                      cases hCast : evalIntToIntCast v mCast with
                                      | error k =>
                                          intro hNoFault
                                          exact False.elim (hNoFault k rfl)
                                      | ok resV =>
                                          intro hNoFault
                                          dsimp only at hNoFault
                                          revert hNoFault
                                          cases hW : writeOpenPlace
                                              (entryOpenProgForBody prog defId)
                                              env' ob f₁ dst resV with
                                          | error k =>
                                              intro hNoFault
                                              exact False.elim (hNoFault k rfl)
                                          | ok f₂ =>
                                              intro hNoFault
                                              have hOpnd' : evalOpenOperand prog
                                                  env' ob of_ opnd =
                                                  .ok (v, srcTy, f₁) := by
                                                rw [← evalOpenOperand_entryOpenProgForBody prog defId]
                                                exact hOpnd
                                              have hW' : writeOpenPlace prog env'
                                                  ob f₁ dst resV = .ok f₂ := by
                                                rw [← writeOpenPlace_entryOpenProgForBody prog defId]
                                                exact hW
                                              have hSim := evalOpenOperand_prim_sim
                                                prog
                                                env' hRegWf σ ob df.locals of_
                                                hLRel opnd v srcTy f₁ mSrc
                                                isIntLikeTy hOpnd' hClS
                                                (isIntLikeTy_to_prim hInt)
                                              let ⟨hs1, hs2, _, hs4, dfLocs₁,
                                                hSlotS, hRel₁⟩ := hSim
                                              have hErC : erasedTy prog σ castTy =
                                                  mCast :=
                                                erasedTy_of_normClosed prog hRegWf
                                                  σ hClC
                                              have hClD : OpenMirTy.toClosedMirTy?
                                                  (normalizeOpenTy prog.traitRegistry
                                                    normFuel dstTy) =
                                                  some mCast := by
                                                rw [← hCastEq]; exact hClC
                                              have hErD : erasedTy prog σ dstTy =
                                                  mCast :=
                                                erasedTy_of_normClosed prog hRegWf
                                                  σ hClD
                                              have hChkRes :=
                                                evalIntToIntCast_checkVal v mCast
                                                  resV hCast
                                              have hVRes : ValRel
                                                  (erasedTy prog σ dstTy) resV
                                                  resV := by
                                                rw [hErD]; exact ⟨hChkRes, .inl rfl⟩
                                              have hWSim := writePlace_sim
                                                prog
                                                env' σ ob dfLocs₁ f₁ dst dstTy
                                                resV resV f₂ hRel₁ hDst hW' hVRes
                                              let ⟨hw1, hw2, _, hw4, dfLocs₂,
                                                hWPlace, hRel₂⟩ := hWSim
                                              have hStmtD : evalStatement erasedOb
                                                  df entryMemory ⟨[]⟩
                                                  (eraseOpenStatementKind
                                                    (OpenStatementKind.subst
                                                      prog.traitRegistry normFuel σ
                                                      (.assign dst
                                                        (.cast .intToInt opnd
                                                          castTy)))) =
                                                  .step {
                                                    frames := [{ df with
                                                      stmtIdx := df.stmtIdx + 1
                                                      locals := dfLocs₂ }]
                                                    callerMem := ⟨[]⟩
                                                    mem := entryMemory } := by
                                                dsimp only [OpenStatementKind.subst,
                                                  eraseOpenStatementKind,
                                                  OpenPlace.subst, eraseOpenPlace,
                                                  OpenRvalue.subst,
                                                  eraseOpenRvalue, evalStatement]
                                                rw [hProjNil]
                                                dsimp only [List.map, List.isEmpty]
                                                rw [ite_cond_false
                                                  (rfl : (!true) = false), hDstD]
                                                dsimp only [evalRvalue]
                                                rw [hParts.1,
                                                  map_substAndNormalize_eq_erasedTy,
                                                  hSlotS]
                                                dsimp only
                                                rw [ite_not_true hInt]
                                                unfold erasedTy at hErC
                                                rw [hErC, hCast]
                                                dsimp only
                                                rw [hWPlace]
                                              rw [hStmtD]
                                              refine ⟨(fun k hk => by cases hk),
                                                fun ds' hS => ?_⟩
                                              cases hS
                                              refine ⟨{ os with frames := [{ f₂ with
                                                  stmtIdx := of_.stmtIdx + 1 }] },
                                                ?_, ?_⟩
                                              · rw [hDet, ite_not_true hEmp, hDst]
                                                dsimp only
                                                rw [ite_not_true hBeq]
                                                rw [hOpnd, hClC]
                                                dsimp only
                                                rw [hClS]
                                                dsimp only
                                                rw [ite_not_true hInt]
                                                rw [hCast]
                                                dsimp only
                                                rw [hW]
                                              · exact ⟨{ df with
                                                    stmtIdx := df.stmtIdx + 1,
                                                    locals := dfLocs₂ },
                                                  { f₂ with
                                                    stmtIdx := of_.stmtIdx + 1 },
                                                  rfl, rfl, hDDef,
                                                  hw1.trans (hs1.trans hODef),
                                                  by dsimp only; rw [hBlk, hw2, hs2],
                                                  by dsimp only; rw [hStmtIdx],
                                                  hw4.trans (hs4.trans hRet), rfl,
                                                  hOCM, rfl, hOMem, hRel₂⟩

private theorem openStep_sim (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (hLenEq : paramSpecs.length = σ.length)
    (hMap : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        OpenMirTy.isClosed ty = true)
    (defId : DefId) (ob : OpenBody) (erasedOb : Body)
    (hObEq : OpenBody.toDay1? (OpenBody.subst prog.traitRegistry normFuel σ ob) =
      some erasedOb)
    (hAdm : openLocalsAdmitted prog
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          (List.replicate paramSpecs.length (fun _ => True))
          (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) } ob.locals)
    (hSupp : erasedOb.locals.all isSupportedScalarOrUnitTy = true)
    (hGet : openListGet? prog.bodies defId = some ob)
    (hGetErased : Trusted.MirSemantics.getElem?
      (eraseOpenProgram σ prog).bodies defId = some erasedOb)
    (hErasable : openBodyIsDay1Erasable ob = true)
    (hArgLt : Nat.blt ob.argumentCount ob.locals.length = true)
    (hNone : OpenProgram.toDay1? (entryOpenProgForBody prog defId) = none)
    (ds : State) (os : OpenState)
    (hRel : StateRel prog σ defId ob ds os)
    (hNoFault : ∀ k, ¬ OpenStep (entryOpenProgForBody prog defId)
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          (List.replicate paramSpecs.length (fun _ => True))
          (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) }
      ob.sig.whereClauses os (.fault k))
    (hDSys : ∃ f : FrameState, ds.frames = [f] ∧ f.sysrootOp? = none) :
    (∀ k, evalStep (entryProgForBody (eraseOpenProgram σ prog) defId) 0 ds ≠
      .fault k) ∧
    (∀ ds', evalStep (entryProgForBody (eraseOpenProgram σ prog) defId) 0 ds =
      .step ds' →
      ∃ os',
        OpenStep (entryOpenProgForBody prog defId)
          { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
              (List.replicate paramSpecs.length (fun _ => True))
              (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) }
          ob.sig.whereClauses os (.step os') ∧
        StateRel prog σ defId ob ds' os') := by
  let env' : OpenExecEnv :=
    { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
        (List.replicate paramSpecs.length (fun _ => True))
        (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) }
  let ⟨df, of_, hDF, hOF, hDDef, hODef, hBlk, hStmtIdx, hRet,
    hDCM, hOCM, hDMem, hOMem, hLRel⟩ := hRel
  have hDfSys : df.sysrootOp? = none := by
    let ⟨f0, hF0, hS0⟩ := hDSys
    rw [hDF] at hF0
    injection hF0 with hEq _
    rw [hEq]
    exact hS0
  have hParts := erasedOb_locals_eq_map prog σ ob erasedOb hObEq
  cases hBb : openListGet? ob.basicBlocks of_.blockIdx with
  | none =>
      have hOFault : OpenStep (entryOpenProgForBody prog defId) env'
          ob.sig.whereClauses os (.fault .unsupported) := by
        unfold OpenStep OpenStepOnFrames
        rw [hOF]
        dsimp only [OpenStepOnBodyOpt, entryOpenProgForBody]
        rw [hODef, hGet]
        dsimp only [OpenStepOnBlockOpt]
        rw [hBb]
      exact False.elim (hNoFault .unsupported hOFault)
  | some bb =>
      have hStepIff := openStep_eq_det_none prog env' ob.sig.whereClauses defId
        ob hNone hGet hErasable os of_ bb hOF hODef hBb
      have hNoFaultDet : ∀ k, openEvalDetStep (entryOpenProgForBody prog defId)
          env' os ≠ .fault k := by
        intro k hk
        exact hNoFault k ((hStepIff (.fault k)).mpr hk.symm)
      have hBbD : Trusted.MirSemantics.getElem? erasedOb.basicBlocks df.blockIdx =
          some (eraseOpenBasicBlock
            (OpenBasicBlock.subst prog.traitRegistry normFuel σ bb)) := by
        rw [hParts.2.2, mirGetElem?_map, mirGetElem?_map,
          getElem?_eq_openListGet?, hBlk, hBb]
        rfl
      have hStmtsLen : (eraseOpenBasicBlock
          (OpenBasicBlock.subst prog.traitRegistry normFuel σ bb)).statements.length
          = bb.statements.length := by
        dsimp only [eraseOpenBasicBlock, OpenBasicBlock.subst]
        rw [length_map_eq, length_map_eq]
      cases hStmt : openListGet? bb.statements of_.stmtIdx with
      | none =>
          cases hAtEnd : Nat.beq of_.stmtIdx bb.statements.length with
          | false =>
              have hDetF : openEvalDetStep (entryOpenProgForBody prog defId)
                  env' os = .fault .unsupported := by
                unfold openEvalDetStep openEvalDetStepAux
                rw [hNone, hOF]
                dsimp only
                rw [hODef]
                dsimp only [entryOpenProgForBody]
                rw [hGet]
                dsimp only
                rw [hBb]
                dsimp only
                rw [hStmt]
                dsimp only
                rw [ite_not_false hAtEnd]
              exact False.elim (hNoFaultDet .unsupported hDetF)
          | true =>
              have hTermSim := openStep_term_sim prog hRegWf env' σ defId ob
                erasedOb hObEq hGet hErasable hNone hArgLt ds os df of_ bb hDF
                hOF hDDef hODef hBlk hStmtIdx hRet hDCM hOCM hDMem hOMem hLRel
                hBb hAtEnd hNoFaultDet
              have hStmtD : Trusted.MirSemantics.getElem?
                  (eraseOpenBasicBlock
                    (OpenBasicBlock.subst prog.traitRegistry normFuel σ bb)).statements
                  df.stmtIdx = none := by
                dsimp only [eraseOpenBasicBlock, OpenBasicBlock.subst]
                rw [mirGetElem?_map, mirGetElem?_map, getElem?_eq_openListGet?,
                  hStmtIdx, hStmt]
                rfl
              have hEvStep : evalStep
                  (entryProgForBody (eraseOpenProgram σ prog) defId) 0 ds =
                  evalTerminator erasedOb
                    (eraseOpenBasicBlock
                      (OpenBasicBlock.subst prog.traitRegistry normFuel σ bb))
                    df entryMemory ⟨[]⟩ := by
                unfold evalStep
                rw [hDF]
                dsimp only [activeFrameBody]
                rw [hDfSys]
                dsimp only
                rw [hDDef]
                dsimp only [entryProgForBody]
                rw [hGetErased]
                dsimp only
                rw [hBbD]
                dsimp only
                rw [hStmtD, hStmtsLen, hStmtIdx, ite_cond_true hAtEnd, hDMem,
                  hDCM]
                have hNoT := basicBlocks_noCall_term
                  (openBody_toDay1_noCall _ erasedOb hObEq) hBbD
                cases hTm : (eraseOpenBasicBlock (OpenBasicBlock.subst
                    prog.traitRegistry normFuel σ bb)).terminator <;>
                  first
                  | rfl
                  | (rw [hTm] at hNoT; cases hNoT)
              rw [hEvStep]
              refine ⟨hTermSim.1, fun ds' hS => ?_⟩
              let ⟨os', hDetS, hRel'⟩ := hTermSim.2 ds' hS
              exact ⟨os', (hStepIff (.step os')).mpr hDetS.symm, hRel'⟩
      | some stmt =>
          have hStmtD : Trusted.MirSemantics.getElem?
              (eraseOpenBasicBlock
                (OpenBasicBlock.subst prog.traitRegistry normFuel σ bb)).statements
              df.stmtIdx = some (eraseOpenStatementKind
                (OpenStatementKind.subst prog.traitRegistry normFuel σ stmt)) := by
            dsimp only [eraseOpenBasicBlock, OpenBasicBlock.subst]
            rw [mirGetElem?_map, mirGetElem?_map, getElem?_eq_openListGet?,
              hStmtIdx, hStmt]
            rfl
          have hEvStep : evalStep
              (entryProgForBody (eraseOpenProgram σ prog) defId) 0 ds =
              evalStatement erasedOb df entryMemory ⟨[]⟩
                (eraseOpenStatementKind
                  (OpenStatementKind.subst prog.traitRegistry normFuel σ stmt)) := by
            unfold evalStep
            rw [hDF]
            dsimp only [activeFrameBody]
            rw [hDfSys]
            dsimp only
            rw [hDDef]
            dsimp only [entryProgForBody]
            rw [hGetErased]
            dsimp only
            rw [hBbD]
            dsimp only
            rw [hStmtD, hDMem, hDCM]
            rfl
          rw [hEvStep]
          cases stmt with
          | nop =>
              have hDetNop : openEvalDetStep (entryOpenProgForBody prog defId)
                  env' os = .step { os with frames :=
                    [{ of_ with stmtIdx := of_.stmtIdx + 1 }] } := by
                unfold openEvalDetStep openEvalDetStepAux
                rw [hNone, hOF]
                dsimp only
                rw [hODef]
                dsimp only [entryOpenProgForBody]
                rw [hGet]
                dsimp only
                rw [hBb]
                dsimp only
                rw [hStmt]
              dsimp only [OpenStatementKind.subst, eraseOpenStatementKind,
                evalStatement]
              refine ⟨(fun k hk => by cases hk), fun ds' hS => ?_⟩
              cases hS
              exact ⟨_, (hStepIff (.step _)).mpr hDetNop.symm,
                ⟨{ df with stmtIdx := df.stmtIdx + 1 },
                  { of_ with stmtIdx := of_.stmtIdx + 1 }, rfl, rfl, hDDef, hODef,
                  hBlk, by dsimp only; rw [hStmtIdx], hRet, rfl, hOCM, rfl, hOMem,
                  hLRel⟩⟩
          | unsupported =>
              have hDetU : openEvalDetStep (entryOpenProgForBody prog defId)
                  env' os = .fault .unsupported := by
                unfold openEvalDetStep openEvalDetStepAux
                rw [hNone, hOF]
                dsimp only
                rw [hODef]
                dsimp only [entryOpenProgForBody]
                rw [hGet]
                dsimp only
                rw [hBb]
                dsimp only
                rw [hStmt]
              exact False.elim (hNoFaultDet .unsupported hDetU)
          | storageLive lid =>
              have hGetEP :
                  openListGet? (entryOpenProgForBody prog defId).bodies
                    of_.defId = some ob := hODef.symm ▸ hGet
              have hDetSL : openEvalDetStep (entryOpenProgForBody prog defId)
                  env' os =
                  match openListGet? ob.locals lid,
                        Trusted.MirSemantics.getElem? of_.locals lid with
                  | some ty, some old =>
                      match setElem? of_.locals lid
                              (openLiveUninitSlot prog ty) with
                      | some ls' =>
                          match deallocateLocal os.mem old with
                          | .error k => .fault k
                          | .ok mem' =>
                              .step { os with
                                frames := [{ of_ with
                                  stmtIdx := of_.stmtIdx + 1, locals := ls' }]
                                mem := mem' }
                      | none => .fault .unsupported
                  | _, _ => .fault .unsupported := by
                unfold openEvalDetStep openEvalDetStepAux
                rw [hNone, hOF]
                dsimp only
                rw [hGetEP]
                dsimp only
                rw [hBb]
                dsimp only
                rw [hStmt]
                dsimp only
                simp only [openLiveUninitSlot_entryOpenProgForBody]
                cases openListGet? ob.locals lid with
                | none => rfl
                | some ty =>
                    cases Trusted.MirSemantics.getElem? of_.locals lid with
                    | none => rfl
                    | some old =>
                        cases setElem? of_.locals lid
                            (openLiveUninitSlot prog ty) with
                        | none => rfl
                        | some ls' =>
                            cases deallocateLocal os.mem old <;> rfl
              rw [hDetSL] at hNoFaultDet
              cases localsRel_getElem? prog σ lid hLRel with
              | inl hNone =>
                  rw [hNone.1] at hNoFaultDet
                  exact False.elim (hNoFaultDet .unsupported rfl)
              | inr hSome =>
                  let ⟨ty, sd, so, hG1, hG2, hG3, hSlot⟩ := hSome
                  let ⟨dfLocs', ofLocs', hSetD, hSetO, hRel'⟩ :=
                    localsRel_setElem? prog σ lid hLRel hG1
                      (openLiveUninitSlot_slotRel prog hRegWf σ ty)
                  have hDeallocD : deallocateLocal entryMemory sd =
                      .ok entryMemory :=
                    deallocateLocal_empty (slotRel_not_indirect hSlot).1
                  have hDeallocO : deallocateLocal os.mem so = .ok os.mem :=
                    deallocateLocal_empty (slotRel_not_indirect hSlot).2
                  have hDetStep : openEvalDetStep (entryOpenProgForBody prog defId)
                      env' os = .step { os with
                        frames := [{ of_ with
                          stmtIdx := of_.stmtIdx + 1, locals := ofLocs' }] } := by
                    rw [hDetSL, hG1, hG3]
                    dsimp only
                    rw [hSetO]
                    dsimp only
                    rw [hDeallocO]
                  have hGD : Trusted.MirSemantics.getElem? erasedOb.locals lid =
                      some (erasedTy prog σ ty) := by
                    rw [hParts.1, mirGetElem?_map, getElem?_eq_openListGet?, hG1]
                    rfl
                  dsimp only [OpenStatementKind.subst, eraseOpenStatementKind,
                    evalStatement]
                  rw [hGD, hG2]
                  dsimp only
                  rw [hSetD]
                  dsimp only
                  rw [hDeallocD]
                  refine ⟨(fun k hk => by cases hk), fun ds' hS => ?_⟩
                  cases hS
                  exact ⟨_, (hStepIff (.step _)).mpr hDetStep.symm,
                    ⟨{ df with stmtIdx := df.stmtIdx + 1, locals := dfLocs' },
                      { of_ with stmtIdx := of_.stmtIdx + 1, locals := ofLocs' },
                      rfl, rfl, hDDef, hODef, hBlk, by dsimp only; rw [hStmtIdx],
                      hRet, rfl, hOCM, rfl, hOMem, hRel'⟩⟩
          | storageDead lid =>
              have hGetEP :
                  openListGet? (entryOpenProgForBody prog defId).bodies
                    of_.defId = some ob := hODef.symm ▸ hGet
              have hDetSD : openEvalDetStep (entryOpenProgForBody prog defId)
                  env' os =
                  if Nat.beq lid 0 then .fault .unsupported
                  else match Trusted.MirSemantics.getElem? of_.locals lid with
                    | none => .fault .unsupported
                    | some old =>
                        match setElem? of_.locals lid .dead with
                        | some ls' =>
                            match deallocateLocal os.mem old with
                            | .error k => .fault k
                            | .ok mem' =>
                                .step { os with
                                  frames := [{ of_ with
                                    stmtIdx := of_.stmtIdx + 1, locals := ls' }]
                                  mem := mem' }
                        | none => .fault .unsupported := by
                unfold openEvalDetStep openEvalDetStepAux
                rw [hNone, hOF]
                dsimp only
                rw [hGetEP]
                dsimp only
                rw [hBb]
                dsimp only
                rw [hStmt]
                dsimp only
                cases Nat.beq lid 0 with
                | true => rfl
                | false =>
                    cases Trusted.MirSemantics.getElem? of_.locals lid with
                    | none => rfl
                    | some old =>
                        cases setElem? of_.locals lid .dead with
                        | none => rfl
                        | some ls' =>
                            cases deallocateLocal os.mem old <;> rfl
              rw [hDetSD] at hNoFaultDet
              cases hZero : Nat.beq lid 0 with
              | true =>
                  rw [ite_cond_true hZero] at hNoFaultDet
                  exact False.elim (hNoFaultDet .unsupported rfl)
              | false =>
                  rw [ite_cond_false hZero] at hNoFaultDet
                  cases localsRel_getElem? prog σ lid hLRel with
                  | inl hNone =>
                      rw [hNone.2.2] at hNoFaultDet
                      exact False.elim (hNoFaultDet .unsupported rfl)
                  | inr hSome =>
                      let ⟨ty, sd, so, hG1, hG2, hG3, hSlot⟩ := hSome
                      let ⟨dfLocs', ofLocs', hSetD, hSetO, hRel'⟩ :=
                        localsRel_setElem? prog σ lid hLRel hG1 (.inl ⟨rfl, rfl⟩)
                      have hDeallocD : deallocateLocal entryMemory sd =
                          .ok entryMemory :=
                        deallocateLocal_empty (slotRel_not_indirect hSlot).1
                      have hDeallocO : deallocateLocal os.mem so = .ok os.mem :=
                        deallocateLocal_empty (slotRel_not_indirect hSlot).2
                      have hDetStep :
                          openEvalDetStep (entryOpenProgForBody prog defId) env'
                            os = .step { os with
                              frames := [{ of_ with
                                stmtIdx := of_.stmtIdx + 1, locals := ofLocs' }] } := by
                        rw [hDetSD, ite_cond_false hZero, hG3]
                        dsimp only
                        rw [hSetO]
                        dsimp only
                        rw [hDeallocO]
                      dsimp only [OpenStatementKind.subst, eraseOpenStatementKind,
                        evalStatement]
                      rw [ite_cond_false hZero, hG2]
                      dsimp only
                      rw [hSetD]
                      dsimp only
                      rw [hDeallocD]
                      refine ⟨(fun k hk => by cases hk), fun ds' hS => ?_⟩
                      cases hS
                      exact ⟨_, (hStepIff (.step _)).mpr hDetStep.symm,
                        ⟨{ df with stmtIdx := df.stmtIdx + 1, locals := dfLocs' },
                          { of_ with stmtIdx := of_.stmtIdx + 1, locals := ofLocs' },
                          rfl, rfl, hDDef, hODef, hBlk, by dsimp only; rw [hStmtIdx],
                          hRet, rfl, hOCM, rfl, hOMem, hRel'⟩⟩
          | assign dst rv =>
              have hAs := openStep_assign_sim prog hRegWf env σ paramSpecs
                hLenEq hMap defId ob erasedOb hObEq hAdm hSupp hGet hNone ds os
                df of_ bb dst rv hDF hOF hDDef hODef hBlk hStmtIdx hRet hDCM hOCM
                hDMem hOMem hLRel hBb hStmt hNoFaultDet
              refine ⟨hAs.1, fun ds' hS => ?_⟩
              let ⟨os', hDetS, hRel'⟩ := hAs.2 ds' hS
              exact ⟨os', (hStepIff (.step os')).mpr hDetS.symm, hRel'⟩

/-- Day-1 `initState` builds one entry frame at `p.entryDefId` with no pinned
`sysrootOp?`. -/
private theorem initState_singleFrame (p : Program) (q : Query) (s : State)
    (h : initState p q = .ok s) :
    ∃ f : FrameState, s.frames = [f] ∧ f.defId = p.entryDefId ∧
      f.sysrootOp? = none := by
  unfold initState at h
  have h := (ite_err_ok h).2
  have h := (ite_err_ok h).2
  revert h
  cases hB : Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none =>
      intro h
      dsimp only at h
      cases h
  | some body =>
      intro h
      dsimp only at h
      have h := (ite_err_ok h).2
      have h := (ite_err_ok h).2
      have h := (ite_err_ok h).2
      have h := (ite_err_ok h).2
      have h := (ite_err_ok h).2
      have h := (ite_err_ok h).2
      have h := (ite_err_ok h).2
      have h := (ite_err_ok h).2
      have h := (ite_err_ok h).2
      have h := (ite_err_ok h).2
      cases h
      exact ⟨_, rfl, rfl, rfl⟩

/-- Day-1 executions of a call-free entry body stay in one frame at `defId`
with no pinned `sysrootOp?`. -/
private theorem reaches_singleFrame_noSysroot (p : Program) (defId : DefId)
    (body : Body)
    (hGet : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hNo : bodyHasAnyCall body = false) {s₀ s : State}
    (h0 : ∃ f : FrameState, s₀.frames = [f] ∧ f.defId = defId ∧
      f.sysrootOp? = none)
    (hR : Reaches p s₀ s) :
    ∃ f : FrameState, s.frames = [f] ∧ f.defId = defId ∧
      f.sysrootOp? = none := by
  induction hR with
  | refl => exact h0
  | tail _ hStep ih =>
      let ⟨f, hFs, hD, hS⟩ := ih
      let ⟨_, _, hEv⟩ := hStep
      have hNoCall : ∀ b, activeFrameBody p f = some b →
          bodyHasAnyCall b = false := by
        intro b hb
        unfold activeFrameBody at hb
        rw [hS] at hb
        dsimp only at hb
        rw [hD, hGet] at hb
        injection hb with hb
        subst hb
        exact hNo
      have key : ∀ (m s' : State), m.frames = [f] →
          evalStep p 0 m = .step s' →
          ∃ f' : FrameState, s'.frames = [f'] ∧ f'.defId = defId ∧
            f'.sysrootOp? = none := by
        intro m s' hF hE
        cases m with
        | mk fr cm mem =>
            dsimp only at hF
            subst hF
            let ⟨f', hN, hD', hS'⟩ :=
              evalStep_single_preserves_defId p f mem cm s' hNoCall hE
            exact ⟨f', hN, hD'.trans hD, hS'.trans hS⟩
      exact key _ _ hFs hEv

/-- End-to-end closed-instantiation erasure soundness: proving
`OpenInstantiationErasureClaim eraseOpenBody eraseOpenProgram` via genuine
Day-1 `evalStep` <-> `OpenStep` lockstep simulation with zero trust-bypassing
axioms or caller-supplied `wellFormedTransfer` hypotheses. -/
theorem ClosedInstantiationTransfer :
    OpenInstantiationErasureClaim eraseOpenBody eraseOpenProgram := by
  intro prog env defId ob σ safetyPre concretePre hParam hLen hWfSubst
    hWhereDisch hBounded hObEq hObErasable hGetErased hDay1Adm hPre
  let ⟨paramSpecs', hPsLen, hPsWf', hEvSubst, hMap⟩ :=
    substSpecs_of_allSubstTypesWellFormed prog env σ hWfSubst
  let hMap' : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs' i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        OpenMirTy.isClosed ty = true :=
    fun i ty hG =>
      let ⟨sp, hs, he, _, hc⟩ := hMap i ty hG
      ⟨sp, hs, he, hc⟩
  let erasedOb := eraseOpenBody prog.traitRegistry σ ob
  refine ⟨hGetErased, hDay1Adm, fun args hValidEntry hConcretePre => ?_⟩
  let assocSpecFn := instAssocSpecs prog.traitRegistry env.typeSpecs σ
  let env' : OpenExecEnv := instOpenExecEnv prog env σ paramSpecs'
  have hRegWf : TraitRegistryWf prog.traitRegistry = true := hParam.2.1
  have hAdm' : OpenBodyStaticAdmitted prog env' ob :=
    (hParam.2.2.2 paramSpecs'
      (List.replicate paramSpecs'.length (fun _ => True))
      assocSpecFn (Eq.trans hPsLen hLen) hPsWf'
      (replicate_true_paramInvsWf paramSpecs' hPsWf')
      (allWhereParamsSem_of_discharged prog hRegWf env σ paramSpecs' hPsLen
        hMap ob.sig.whereClauses hBounded hWhereDisch)).1
  have hWfs' :=
    (hParam.2.2.2 paramSpecs'
      (List.replicate paramSpecs'.length (fun _ => True))
      assocSpecFn (Eq.trans hPsLen hLen) hPsWf'
      (replicate_true_paramInvsWf paramSpecs' hPsWf')
      (allWhereParamsSem_of_discharged prog hRegWf env σ paramSpecs' hPsLen
        hMap ob.sig.whereClauses hBounded hWhereDisch)).2
  have hSupp : erasedOb.locals.all isSupportedScalarOrUnitTy = true := by
    unfold BodyStaticAdmitted singleBodyStaticAdmitted at hDay1Adm
    exact bool_and_right (bool_and_left (bool_and_left hDay1Adm))
  have hValidOpen : ValidOpenEntryArgs prog env' ob args :=
    validEntryArgs_to_validOpenEntryArgs prog hRegWf env σ paramSpecs' hPsLen
      hMap' ob erasedOb hObEq hAdm'.2.2.2.2.2.2.2.2.2 hSupp args hValidEntry
  have hOWf : OpenWellFormed (entryOpenProgForBody prog defId) env'
      ob.sig.whereClauses { args := args } :=
    hWfs' args hValidOpen (fun hUnsafe =>
      hPre hUnsafe args paramSpecs' hEvSubst hValidEntry (hConcretePre hUnsafe))
  cases hDay1 : OpenProgram.toDay1? (entryOpenProgForBody prog defId) with
  | some day1P =>
      have hDay1Eq := day1OfProgSome_eq prog σ defId hDay1
      rw [← hDay1Eq]
      exact openWellFormed_day1Some_to_wellFormed (entryOpenProgForBody prog defId)
        env' ob.sig.whereClauses { args := args } day1P hDay1 hOWf
  | none =>
      let ⟨os₀, hOInit, hOProg⟩ := hOWf.1
      let ⟨ds₀, hDInit, hInitRel⟩ := init_sim prog env' hRegWf σ defId ob
        erasedOb hParam.1 hGetErased rfl hObEq hDay1Adm hDay1 args hValidEntry
        os₀ hOInit
      have hErasedNoCall : bodyHasAnyCall erasedOb = false :=
        openBody_toDay1_noCall _ erasedOb hObEq
      have hSingleAt : ∀ s : State,
          Reaches (entryProgForBody (eraseOpenProgram σ prog) defId) ds₀ s →
          ∃ f : FrameState, s.frames = [f] ∧ f.sysrootOp? = none := by
        intro s hR
        let ⟨f, hFs, _, hS⟩ := reaches_singleFrame_noSysroot
          (entryProgForBody (eraseOpenProgram σ prog) defId) defId erasedOb
          hGetErased hErasedNoCall (initState_singleFrame _ _ ds₀ hDInit) hR
        exact ⟨f, hFs, hS⟩
      have hReachRel : ∀ s : State,
          Reaches (entryProgForBody (eraseOpenProgram σ prog) defId) ds₀ s →
          ∃ os : OpenState,
            OpenReaches (entryOpenProgForBody prog defId) env'
              ob.sig.whereClauses os₀ os ∧
            StateRel prog σ defId ob s os := by
        intro s hReach
        induction hReach with
        | refl => exact ⟨os₀, .refl os₀, hInitRel⟩
        | tail hR1 hStep ih =>
            let ⟨os1, hOReach1, hRel1⟩ := ih
            let ⟨_, _, hEv⟩ := hStep
            have hSys1 := hSingleAt _ hR1
            have hNoFault1 : ∀ k, ¬ OpenStep (entryOpenProgForBody prog defId)
                env' ob.sig.whereClauses os1 (.fault k) :=
              fun k => hOWf.2 os₀ hOInit os1 k hOReach1
            have hArgLt : Nat.blt ob.argumentCount ob.locals.length = true := by
              have hParts := erasedOb_locals_eq_map prog σ ob erasedOb hObEq
              unfold BodyStaticAdmitted singleBodyStaticAdmitted at hDay1Adm
              have hAL := bool_and_right (bool_and_left (bool_and_left
                (bool_and_left (bool_and_left (bool_and_left
                  (bool_and_left (bool_and_left hDay1Adm)))))))
              rw [hParts.1, hParts.2.1, length_map_eq] at hAL
              exact hAL
            have hStepSim := openStep_sim prog hRegWf env σ paramSpecs' hPsLen
              hMap' defId ob erasedOb hObEq hAdm'.2.2.2.2.2.2.2.2.2 hSupp
              hParam.1 hGetErased hObErasable hArgLt hDay1 _ os1 hRel1 hNoFault1
              hSys1
            let ⟨os2, hOStep, hRel2⟩ := hStepSim.2 _ hEv
            exact ⟨os2, openReaches_snoc (entryOpenProgForBody prog defId) env'
              ob.sig.whereClauses hOReach1 hOStep, hRel2⟩
      constructor
      · exact ⟨ds₀, hDInit, fun _ _ => ⟨0, rfl⟩⟩
      · intro k hFault
        unfold ReachesResult at hFault
        rw [hDInit] at hFault
        let ⟨s, hReach, _, _, hEv⟩ := hFault
        let ⟨os, hOReach, hRelS⟩ := hReachRel s hReach
        have hNoFaultS : ∀ k', ¬ OpenStep (entryOpenProgForBody prog defId)
            env' ob.sig.whereClauses os (.fault k') :=
          fun k' => hOWf.2 os₀ hOInit os k' hOReach
        have hArgLt : Nat.blt ob.argumentCount ob.locals.length = true := by
          have hParts := erasedOb_locals_eq_map prog σ ob erasedOb hObEq
          unfold BodyStaticAdmitted singleBodyStaticAdmitted at hDay1Adm
          have hAL := bool_and_right (bool_and_left (bool_and_left
            (bool_and_left (bool_and_left (bool_and_left
              (bool_and_left (bool_and_left hDay1Adm)))))))
          rw [hParts.1, hParts.2.1, length_map_eq] at hAL
          exact hAL
        have hStepSim := openStep_sim prog hRegWf env σ paramSpecs' hPsLen hMap'
          defId ob erasedOb hObEq hAdm'.2.2.2.2.2.2.2.2.2 hSupp hParam.1
          hGetErased hObErasable hArgLt hDay1 s os hRelS hNoFaultS
          (hSingleAt s hReach)
        exact hStepSim.1 k hEv

end Anneal.Generic

end
