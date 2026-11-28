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
public import Init.Data.Fin.Basic
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Data.ByteArray.Bootstrap
public import Init.Data.String.Bootstrap
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp

public section

namespace Anneal.MirWp.MarkerCrate

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-!
# Sealing-Marker & Zero-Arg Unit-Body Verification Library (`MarkerCrate`)

Pass-1 (`prelude` + locked `Init.*` + `Trusted.*` + `Anneal.{InitLemmas,MirWp}`,
`0` `sorry`, `0` `._unsafe_rec`, axioms `⊆ [propext]`) combinators for zero-arg
`()`-returning MIR bodies: string/index helpers, total-correctness single-body
combinators, and reflective batch discharge via `allCanonicalZeroArgBodies` /
`allCanonicalUnitMarkers`.
-/

/-! ## Part 1: String, ByteArray, and Indexed-Identity Helpers -/

theorem string_mk_eq :
    ∀ {b1 b2 : ByteArray} {h1 : ByteArray.IsValidUTF8 b1}
      {h2 : ByteArray.IsValidUTF8 b2},
      b1 = b2 → (⟨b1, h1⟩ : String) = ⟨b2, h2⟩
  | _, _, _, _, rfl => rfl

theorem stringAppend_ofList (a b : List Char) :
    stringAppend (String.ofList a) (String.ofList b) =
      String.ofList (a ++ b) := by
  refine string_mk_eq ?_
  change (List.toByteArray (a.flatMap String.utf8EncodeChar)).append
      (List.toByteArray (b.flatMap String.utf8EncodeChar)) =
    List.toByteArray ((a ++ b).flatMap String.utf8EncodeChar)
  rw [@List.flatMap_append _ _ a b String.utf8EncodeChar]
  exact Eq.symm (@List.toByteArray_append'
    (a.flatMap String.utf8EncodeChar) (b.flatMap String.utf8EncodeChar))

theorem eq_of_stringBeq {a b : String} (h : stringBeq a b = true) : a = b := by
  cases a with | ofByteArray ba ha => cases b with | ofByteArray bb hb =>
    refine string_mk_eq ?_
    cases ba with | mk da => cases bb with | mk db =>
      cases da with | mk la => cases db with | mk lb =>
        exact congrArg (fun l => ByteArray.mk (Array.mk l))
          (Anneal.InitLemmas.list_eq_of_beq h)

/-- Total 0-based lookup into an identity list (`List.foldr`, zero
`._unsafe_rec`), returning `""` out of bounds. -/
@[expose] def idAt (n : Nat) (ids : List String) : String :=
  ids.foldr (fun s ih k => match k with | 0 => s | k' + 1 => ih k') (fun _ => "") n
@[simp] theorem idAt_nil (n : Nat) : idAt n [] = "" := rfl
@[simp] theorem idAt_zero (s : String) (rest : List String) : idAt 0 (s :: rest) = s := rfl
@[simp] theorem idAt_succ (n : Nat) (s : String) (rest : List String) :
    idAt (n + 1) (s :: rest) = idAt n rest := rfl

/-! ## Part 2: Total-Correctness & Single-Body Marker Combinators -/

@[expose] noncomputable def ReturnsTotal (program : Program) (defId : DefId)
    (args : List Val) (ret : Val) : Prop :=
  let entry := entryProgForBody program defId
  let call : Query := { args := args }
  let expected := TerminalOut.returned ⟨ret, ⟨[]⟩⟩
  SatisfiesPost entry call (fun outcome => outcome = expected) ∧
    ¬ Diverges entry call ∧ Behavior entry call expected

@[expose] noncomputable def ZeroArgUnitStepMemPreserving (program : Program)
    (defId : DefId) : Prop :=
  ∀ mem : MemoryState, ∃ s₁ : State,
    Step program
      { frames := [⟨defId, 0, 0, [.immediate none], none, none, none⟩],
        callerMem := ⟨[]⟩, mem := mem } (.step s₁) ∧
    s₁.mem = mem ∧ Step program s₁ (.done (.returned ⟨.unit, ⟨[]⟩⟩))

@[expose] noncomputable def UnitMarkerAt (program : Program) (defId : DefId)
    (identity : String) : Prop :=
  ∃ b : Body, Trusted.MirSemantics.getElem? program.bodies defId = some b ∧
    b.identity = identity ∧ b.isUnsafe = false ∧ b.argumentCount = 0 ∧
    ReturnsTotal program defId [] .unit

@[expose] noncomputable def ZeroArgUnitBodyAt (program : Program)
    (defId : DefId) (identity : String) (expectedUnsafe : Bool) : Prop :=
  ∃ b : Body, Trusted.MirSemantics.getElem? program.bodies defId = some b ∧
    b.identity = identity ∧ b.isUnsafe = expectedUnsafe ∧ b.argumentCount = 0 ∧
    ReturnsTotal program defId [] .unit ∧ ZeroArgUnitStepMemPreserving program defId

abbrev UnitMarkerMemAt (program : Program) (defId : DefId) (identity : String) : Prop :=
  ZeroArgUnitBodyAt program defId identity false

@[expose] noncomputable def UnitMarkerSpec (program : Program) (identity : String) : Prop :=
  ∃ d b, Trusted.MirSemantics.getElem? program.bodies d = some b ∧
    b.identity = identity ∧ b.isUnsafe = false ∧ b.argumentCount = 0 ∧
    ReturnsTotal program d [] .unit

theorem total_of_executes {p : Program} {defId : DefId} {body : Body}
    {args : List Val} {ret : Val}
    (h_body : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (h_adm : BodyStaticAdmitted p body = true) (h_args : ValidEntryArgs body args)
    (h_exec : Executes body (mkState 0 0 (initLocalsLoop body args 0 body.locals)) ret)
    (h_nocall : bodyHasAnyCall body = false := by rfl)
    (h_ps : p.panicStrategy = .unwind := by rfl) : ReturnsTotal p defId args ret := by
  let ⟨fuel, h_execState⟩ := executes_iff_wpState.mp h_exec
  have h_execProg : execProg (entryProgForBody p defId) fuel { args := args }
      (fun outcome => outcome = .returned ⟨ret, ⟨[]⟩⟩) := by
    unfold execProg; rw [initState_entryProgForBody h_body h_adm h_args]
    exact (execOutcomeState_entryProg_iff h_body
      (isSingleFrame0_mkState 0 0 _) h_nocall h_ps).mpr h_execState
  have h_all := spec_and_behavior_of_wp_eq (wpProg_of_execProg h_execProg)
  exact ⟨h_all.2.2.2 _ rfl, h_all.2.2.1, h_all.2.1⟩

theorem total_of_runs {p : Program} {defId : DefId} {body : Body}
    {fuel : Nat} {args : List Val} {ret : Val}
    (h_body : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (h_adm : BodyStaticAdmitted p body = true)
    (h_args : ValidEntryArgs body args) (h_runs : Runs body fuel args ret)
    (h_nocall : bodyHasAnyCall body = false := by rfl)
    (h_ps : p.panicStrategy = .unwind := by rfl) : ReturnsTotal p defId args ret :=
  total_of_executes h_body h_adm h_args (run_executes h_runs) h_nocall h_ps

theorem unit0_safe_verified {p : Program} {defId : DefId} {body : Body}
    {safetyPre : List Val → Prop} {fuel : Nat}
    (h_body : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (h_adm : BodyStaticAdmitted p body = true)
    (h_tys : (body.locals.drop 1).take body.argumentCount = [])
    (h_runs : Runs body fuel [] .unit)
    (h_nocall : bodyHasAnyCall body = false := by rfl) :
    BodyVerified p defId body safetyPre := by
  refine bodyVerified_of_safe h_body h_adm (fun args valid _ => ?_) h_nocall
  have hMatch : checkArgsMatch args [] = true := by
    unfold ValidEntryArgs at valid; rw [h_tys] at valid; exact valid
  have hNil : args = [] := checkArgsMatch_nil_iff.mp hMatch
  subst hNil; exact (run_initial_success h_runs).1

theorem marker_safe_and_at {p : Program} {defId : DefId} {body : Body}
    {identity : String} {safetyPre : List Val → Prop}
    (h_body : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (h_adm : BodyStaticAdmitted p body = true)
    (h_id : body.identity = identity) (h_safe : body.isUnsafe = false)
    (h_argc : body.argumentCount = 0)
    (h_tys : (body.locals.drop 1).take body.argumentCount = [])
    (h_args : ValidEntryArgs body []) (h_runs : Runs body 2 [] .unit)
    (h_nocall : bodyHasAnyCall body = false := by rfl)
    (h_ps : p.panicStrategy = .unwind := by rfl) :
    BodyVerified p defId body safetyPre ∧ UnitMarkerAt p defId identity :=
  ⟨unit0_safe_verified h_body h_adm h_tys h_runs h_nocall,
   ⟨body, h_body, h_id, h_safe, h_argc,
    total_of_runs h_body h_adm h_args h_runs h_nocall h_ps⟩⟩

@[expose] def AllAt {α : Type} (P : Nat → α → Prop) (startIdx : Nat) (xs : List α) : Prop :=
  xs.foldr (fun x ih curIdx => P curIdx x ∧ ih (curIdx + 1)) (fun _ => True) startIdx

theorem allAt_getElem {α : Type} {P : Nat → α → Prop} :
    ∀ {idx : Nat} {xs : List α}, AllAt P idx xs →
      ∀ (k : Nat) (x : α), Trusted.MirSemantics.getElem? xs k = some x → P (idx + k) x
  | _, [], _, _, _, hGet => by cases hGet
  | idx, _ :: _, hXs, 0, _, hGet => by
    injection hGet with hEq; subst hEq; rw [Nat.add_zero]; exact hXs.1
  | idx, _ :: _, hXs, k + 1, x, hGet => by
    have hSub := allAt_getElem hXs.2 k x hGet
    have hIdx : idx + 1 + k = idx + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
    rw [← hIdx]; exact hSub

/-! ## Part 3: Reflective Batch Discharge for Canonical Sealing Markers -/

@[expose] def canonicalUnitMarkerStmt : StatementKind :=
  .assign ⟨0, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))

@[expose] def canonicalUnitMarkerBlock : BasicBlock :=
  { statements := [canonicalUnitMarkerStmt],
    terminator := .return_, cleanup := false }

@[expose] def canonicalUnitMarkerBody (identity : String)
    (isUnsafe : Bool := false) : Body :=
  { argumentCount := 0, isUnsafe := isUnsafe, locals := [.unit],
    basicBlocks := [canonicalUnitMarkerBlock], identity := identity }

@[expose] def isSingleton {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  match xs with
  | [] => false
  | x :: rest => match rest with | [] => p x | _ :: _ => false

@[expose] def isUnitTy (ty : MirTy) : Bool :=
  MirTy.casesOn ty false (fun _ _ => false) true false false false
    (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ => false) false (fun _ _ => false) (fun _ => false) (fun _ => false)
    (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
    (fun _ _ => false) (fun _ _ => false) (fun _ => false) false

@[expose] def isZeroSizedLit (lit : ConstLit) : Bool :=
  ConstLit.casesOn lit (fun _ => false) true (fun _ => false)
    (fun _ _ _ _ => false)

@[expose] def isZeroSizedUnitOp : Operand → Bool
  | .copy _ => false | .move _ => false
  | .constant c => isUnitTy c.ty && isZeroSizedLit c.lit

@[expose] def isZeroSizedUnitRval (rv : Rvalue) : Bool :=
  Rvalue.casesOn (motive := fun _ => Bool) rv isZeroSizedUnitOp
    (fun _ _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ => false)
    (fun _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ => false)
    (fun _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ => false) (fun _ => false) false

@[expose] def isReturnTerminator (t : TerminatorKind) : Bool :=
  TerminatorKind.casesOn t (fun _ => false) (fun _ _ => false) true false false
    (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false) false

@[expose] def isCanonicalUnitMarkerStmt (st : StatementKind) : Bool :=
  StatementKind.casesOn st
    (fun dst rv => Nat.beq dst.localId 0 &&
      (match dst.projection with | [] => true | _ :: _ => false) &&
      isZeroSizedUnitRval rv)
    (fun _ => false) (fun _ => false) false false

@[expose] def isCanonicalUnitMarkerBlock (bb : BasicBlock) : Bool :=
  isSingleton isCanonicalUnitMarkerStmt bb.statements &&
  isReturnTerminator bb.terminator && (!bb.cleanup)

@[expose] noncomputable def isCanonicalUnitMarkerBody (body : Body)
    (identity : String) (expectedUnsafe : Bool := false) : Bool :=
  Nat.beq body.argumentCount 0 && (body.isUnsafe == expectedUnsafe) &&
  (!stringIsEmpty identity) && stringBeq body.identity identity &&
  isSingleton isUnitTy body.locals &&
  isSingleton isCanonicalUnitMarkerBlock body.basicBlocks

private theorem bool_and_split {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true :=
  ⟨Anneal.InitLemmas.bool_and_left h, Anneal.InitLemmas.bool_and_right h⟩

private theorem eq_singleton_of_isSingleton {α : Type} {p : α → Bool} {a : α}
    {xs : List α} (hp : ∀ x, p x = true → x = a) (h : isSingleton p xs = true) :
    xs = [a] := by
  cases xs with
  | nil => nomatch h
  | cons x rest => cases rest with
    | cons _ _ => nomatch h
    | nil => exact congrArg (fun v => [v]) (hp x h)

private theorem eq_unit_of_isUnitTy {ty : MirTy} (h : isUnitTy ty = true) :
    ty = .unit := by cases ty <;> first | rfl | nomatch h

private theorem eq_zeroSized_of_isZeroSizedLit {lit : ConstLit}
    (h : isZeroSizedLit lit = true) : lit = .zeroSized := by
  cases lit <;> first | rfl | nomatch h

private theorem eq_return_of_isReturnTerminator {term : TerminatorKind}
    (h : isReturnTerminator term = true) : term = .return_ := by
  cases term <;> first | rfl | nomatch h

private theorem eq_zeroSizedUnitOp {op : Operand}
    (h : isZeroSizedUnitOp op = true) : op = .constant ⟨.unit, .zeroSized⟩ := by
  cases op with
  | copy _ => nomatch h
  | move _ => nomatch h
  | constant co => cases co with | mk ty lit =>
    unfold isZeroSizedUnitOp at h; dsimp only at h
    have ⟨hTy, hLit⟩ := bool_and_split h
    rw [eq_unit_of_isUnitTy hTy, eq_zeroSized_of_isZeroSizedLit hLit]

private theorem eq_zeroSizedUnitRval {rv : Rvalue}
    (h : isZeroSizedUnitRval rv = true) :
    rv = .use (.constant ⟨.unit, .zeroSized⟩) := by
  cases rv <;> first | exact congrArg Rvalue.use (eq_zeroSizedUnitOp h) | nomatch h

private theorem eq_canonicalUnitMarkerStmt {st : StatementKind}
    (h : isCanonicalUnitMarkerStmt st = true) : st = canonicalUnitMarkerStmt := by
  cases st with
  | assign pl rv =>
    unfold isCanonicalUnitMarkerStmt at h
    have ⟨hPl, hRv⟩ := bool_and_split h
    have ⟨hLid, hProj⟩ := bool_and_split hPl
    cases pl with | mk lid proj =>
      dsimp only at hLid hProj
      have hLidEq := Nat.eq_of_beq_eq_true hLid
      have hProjEq : proj = [] := by cases proj <;> first | rfl | nomatch hProj
      subst hLidEq; subst hProjEq; rw [eq_zeroSizedUnitRval hRv]; rfl
  | storageLive _ => nomatch h
  | storageDead _ => nomatch h
  | nop => nomatch h
  | unsupported => nomatch h

private theorem eq_canonicalUnitMarkerBlock {bb : BasicBlock}
    (h : isCanonicalUnitMarkerBlock bb = true) : bb = canonicalUnitMarkerBlock := by
  unfold isCanonicalUnitMarkerBlock at h
  have ⟨h1, hClean⟩ := bool_and_split h
  have ⟨hStmts, hTerm⟩ := bool_and_split h1
  cases bb with | mk stmts term clean =>
    dsimp only at hStmts hTerm hClean
    rw [Anneal.InitLemmas.bool_not_true_eq_false hClean,
      eq_return_of_isReturnTerminator hTerm,
      eq_singleton_of_isSingleton (fun _ => eq_canonicalUnitMarkerStmt) hStmts]; rfl

theorem eq_canonicalUnitMarkerBody_of_check {body : Body} {identity : String}
    {expectedUnsafe : Bool}
    (h : isCanonicalUnitMarkerBody body identity expectedUnsafe = true) :
    body = canonicalUnitMarkerBody identity expectedUnsafe ∧
    (!stringIsEmpty identity) = true := by
  unfold isCanonicalUnitMarkerBody at h
  have ⟨h1, hBB⟩ := bool_and_split h
  have ⟨h2, hLoc⟩ := bool_and_split h1
  have ⟨h3, hIdBeq⟩ := bool_and_split h2
  have ⟨h4, hNonEmpty⟩ := bool_and_split h3
  have ⟨hArgc, hUns⟩ := bool_and_split h4
  cases body with | mk argCount locals bbs isUns idStr =>
    dsimp only at hArgc hUns hIdBeq hLoc hBB
    rw [Nat.eq_of_beq_eq_true hArgc, eq_of_beq hUns, eq_of_stringBeq hIdBeq,
      eq_singleton_of_isSingleton (fun _ => eq_unit_of_isUnitTy) hLoc,
      eq_singleton_of_isSingleton (fun _ => eq_canonicalUnitMarkerBlock) hBB]
    exact ⟨rfl, hNonEmpty⟩

theorem canonical_body_verified_and_at {p : Program} {defId : DefId} {body : Body}
    {identity : String} {expectedUnsafe : Bool} {safetyPre : List Val → Prop}
    (hPtr : Nat.beq p.pointerWidthBits 64 = true)
    (hProf : Nat.beq p.mirProfileVersion 1 = true) (hPs : p.panicStrategy = .unwind)
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hCanon : body = canonicalUnitMarkerBody identity expectedUnsafe)
    (hNonEmpty : (!stringIsEmpty identity) = true) :
    BodyVerified p defId body safetyPre ∧ ZeroArgUnitBodyAt p defId identity expectedUnsafe := by
  subst hCanon
  have hAdm : BodyStaticAdmitted p (canonicalUnitMarkerBody identity expectedUnsafe) = true := by
    unfold BodyStaticAdmitted singleBodyStaticAdmitted allCallBodiesStaticAdmitted
      canonicalUnitMarkerBody canonicalUnitMarkerBlock canonicalUnitMarkerStmt
    dsimp only; rw [hPtr, hProf, hNonEmpty]; rfl
  refine ⟨unit0_safe_verified hBody hAdm rfl (fuel := 2) rfl rfl,
    ⟨canonicalUnitMarkerBody identity expectedUnsafe, hBody, rfl, rfl, rfl,
     total_of_runs hBody hAdm rfl (fuel := 2) rfl rfl hPs, fun mem =>
      ⟨{ frames := [⟨defId, 0, 1, [.immediate (some .unit)], none, none, none⟩],
         callerMem := ⟨[]⟩, mem := mem },
       ⟨0, rfl, by unfold evalStep activeFrameBody; dsimp only; rw [hBody]; rfl⟩, rfl,
       ⟨0, rfl, by unfold evalStep activeFrameBody; dsimp only; rw [hBody]; rfl⟩⟩⟩⟩

@[expose] noncomputable def allCanonicalZeroArgBodies
    (bodies : List Body) (expected : List (String × Bool)) : Bool :=
  bodies.foldr (fun b ih specs => match specs with
      | [] => false | (id, isUns) :: rest => isCanonicalUnitMarkerBody b id isUns && ih rest)
    (fun specs => match specs with | [] => true | _ :: _ => false) expected

theorem allCanonicalZeroArgBodies_append :
    ∀ {bs₁ bs₂ : List Body} {es₁ es₂ : List (String × Bool)},
      allCanonicalZeroArgBodies bs₁ es₁ = true → allCanonicalZeroArgBodies bs₂ es₂ = true →
      allCanonicalZeroArgBodies (bs₁ ++ bs₂) (es₁ ++ es₂) = true
  | [], _, [], _, _, h2 => h2
  | [], _, _ :: _, _, h1, _ => by nomatch h1
  | _ :: _, _, [], _, h1, _ => by nomatch h1
  | b :: bs₁, bs₂, (id, isUns) :: es₁, es₂, h1, h2 => by
    have ⟨hb, hRest⟩ := bool_and_split h1
    change (isCanonicalUnitMarkerBody b id isUns &&
      allCanonicalZeroArgBodies (bs₁ ++ bs₂) (es₁ ++ es₂)) = true
    rw [hb, allCanonicalZeroArgBodies_append (bs₁ := bs₁) (es₁ := es₁) hRest h2]; rfl

theorem length_eq_of_allCanonicalZeroArgBodies :
    ∀ {bs : List Body} {es : List (String × Bool)},
      allCanonicalZeroArgBodies bs es = true → bs.length = es.length
  | [], [], _ => rfl
  | [], _ :: _, h => by nomatch h
  | _ :: _, [], h => by nomatch h
  | _ :: bs, (_, _) :: es, h => congrArg Nat.succ
    (length_eq_of_allCanonicalZeroArgBodies (bs := bs) (es := es) (bool_and_split h).2)

private theorem getElem?_pair_of_allCanonicalZeroArgBodies :
    ∀ {bs : List Body} {es : List (String × Bool)} {k : Nat} {b : Body},
      allCanonicalZeroArgBodies bs es = true → Trusted.MirSemantics.getElem? bs k = some b →
      ∃ e : String × Bool, Trusted.MirSemantics.getElem? es k = some e ∧
        isCanonicalUnitMarkerBody b e.1 e.2 = true
  | [], _, _, _, _, hGet => by cases hGet
  | _ :: _, [], _, _, hAll, _ => by nomatch hAll
  | _ :: _, (id, isUns) :: _, 0, _, hAll, hGet => by
    injection hGet with hEq; subst hEq; exact ⟨(id, isUns), rfl, (bool_and_split hAll).1⟩
  | _ :: bs, (_, _) :: es, _ + 1, _, hAll, hGet =>
    getElem?_pair_of_allCanonicalZeroArgBodies (bs := bs) (es := es) (bool_and_split hAll).2 hGet

private theorem getElem?_body_of_allCanonicalZeroArgBodies :
    ∀ {bs : List Body} {es : List (String × Bool)} {k : Nat} {e : String × Bool},
      allCanonicalZeroArgBodies bs es = true → Trusted.MirSemantics.getElem? es k = some e →
      ∃ b : Body, Trusted.MirSemantics.getElem? bs k = some b ∧
        isCanonicalUnitMarkerBody b e.1 e.2 = true
  | _, [], _, _, _, hGet => by cases hGet
  | [], _ :: _, _, _, hAll, _ => by nomatch hAll
  | b₀ :: _, (_, _) :: _, 0, _, hAll, hGet => by
    injection hGet with hEq; subst hEq; exact ⟨b₀, rfl, (bool_and_split hAll).1⟩
  | _ :: bs, (_, _) :: es, _ + 1, _, hAll, hGet =>
    getElem?_body_of_allCanonicalZeroArgBodies (bs := bs) (es := es) (bool_and_split hAll).2 hGet

theorem bodiesVerified_of_allCanonicalZeroArgBodies {p : Program} {specs : Specs}
    {es : List (String × Bool)} (hPtr : Nat.beq p.pointerWidthBits 64 = true)
    (hProf : Nat.beq p.mirProfileVersion 1 = true) (hPs : p.panicStrategy = .unwind)
    (hAll : allCanonicalZeroArgBodies p.bodies es = true) :
    ∀ (defId : DefId) (body : Body), Trusted.MirSemantics.getElem? p.bodies defId = some body →
      BodyVerified p defId body (specs.safety body.identity) := by
  intro defId body hBody
  let ⟨⟨_, _⟩, _, hChk⟩ := getElem?_pair_of_allCanonicalZeroArgBodies hAll hBody
  have ⟨hCanon, hNonEmpty⟩ := eq_canonicalUnitMarkerBody_of_check hChk
  exact (canonical_body_verified_and_at hPtr hProf hPs hBody hCanon hNonEmpty).1

theorem zeroArgUnitBodyAt_of_allCanonicalZeroArgBodies {p : Program} {es : List (String × Bool)}
    (hPtr : Nat.beq p.pointerWidthBits 64 = true)
    (hProf : Nat.beq p.mirProfileVersion 1 = true) (hPs : p.panicStrategy = .unwind)
    (hAll : allCanonicalZeroArgBodies p.bodies es = true) :
    ∀ (defId : DefId) (e : String × Bool), Trusted.MirSemantics.getElem? es defId = some e →
      ZeroArgUnitBodyAt p defId e.1 e.2 := by
  intro defId e hGet
  let ⟨_, hBody, hChk⟩ := getElem?_body_of_allCanonicalZeroArgBodies hAll hGet
  have ⟨hCanon, hNonEmpty⟩ := eq_canonicalUnitMarkerBody_of_check hChk
  exact (canonical_body_verified_and_at (safetyPre := fun _ => True)
    hPtr hProf hPs hBody hCanon hNonEmpty).2

noncomputable abbrev allCanonicalUnitMarkers (bodies : List Body) (identities : List String) :
    Bool := allCanonicalZeroArgBodies bodies (identities.map (fun s => (s, false)))

theorem allCanonicalUnitMarkers_append :
    ∀ {bs₁ bs₂ : List Body} {ids₁ ids₂ : List String},
      allCanonicalUnitMarkers bs₁ ids₁ = true → allCanonicalUnitMarkers bs₂ ids₂ = true →
      allCanonicalUnitMarkers (bs₁ ++ bs₂) (ids₁ ++ ids₂) = true
  | [], _, [], _, _, h2 => h2
  | [], _, _ :: _, _, h1, _ => by nomatch h1
  | _ :: _, _, [], _, h1, _ => by nomatch h1
  | b :: bs₁, bs₂, id :: ids₁, ids₂, h1, h2 => by
    have ⟨hb, hR⟩ := bool_and_split h1
    change (isCanonicalUnitMarkerBody b id false &&
      allCanonicalUnitMarkers (bs₁ ++ bs₂) (ids₁ ++ ids₂)) = true
    rw [hb, allCanonicalUnitMarkers_append (bs₁ := bs₁) (ids₁ := ids₁) hR h2]; rfl

theorem length_eq_of_allCanonicalUnitMarkers :
    ∀ {bs : List Body} {ids : List String},
      allCanonicalUnitMarkers bs ids = true → bs.length = ids.length
  | [], [], _ => rfl
  | [], _ :: _, h => by nomatch h
  | _ :: _, [], h => by nomatch h
  | _ :: bs, _ :: ids, h => congrArg Nat.succ
    (length_eq_of_allCanonicalUnitMarkers (bs := bs) (ids := ids) (bool_and_split h).2)

private theorem getElem?_pair_false :
    ∀ {xs : List String} {k : Nat} {x : String},
      Trusted.MirSemantics.getElem? xs k = some x →
      Trusted.MirSemantics.getElem? (xs.map (fun s => (s, false))) k = some (x, false)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by injection h with hEq; subst hEq; rfl
  | _ :: rest, _ + 1, _, h => getElem?_pair_false (xs := rest) h

theorem bodiesVerified_of_allCanonicalUnitMarkers {p : Program} {specs : Specs}
    {ids : List String} (hPtr : Nat.beq p.pointerWidthBits 64 = true)
    (hProf : Nat.beq p.mirProfileVersion 1 = true) (hPs : p.panicStrategy = .unwind)
    (hAll : allCanonicalUnitMarkers p.bodies ids = true) :
    ∀ (defId : DefId) (body : Body),
      Trusted.MirSemantics.getElem? p.bodies defId = some body →
      BodyVerified p defId body (specs.safety body.identity) :=
  bodiesVerified_of_allCanonicalZeroArgBodies hPtr hProf hPs hAll

theorem unitMarkerMemAt_of_allCanonicalUnitMarkers {p : Program} {ids : List String}
    (hPtr : Nat.beq p.pointerWidthBits 64 = true)
    (hProf : Nat.beq p.mirProfileVersion 1 = true) (hPs : p.panicStrategy = .unwind)
    (hAll : allCanonicalUnitMarkers p.bodies ids = true) :
    ∀ (defId : DefId) (identity : String),
      Trusted.MirSemantics.getElem? ids defId = some identity →
      UnitMarkerMemAt p defId identity := fun defId identity hGet =>
  zeroArgUnitBodyAt_of_allCanonicalZeroArgBodies hPtr hProf hPs hAll
    defId (identity, false) (getElem?_pair_false hGet)

theorem unitMarkerAt_of_allCanonicalUnitMarkers {p : Program} {ids : List String}
    (hPtr : Nat.beq p.pointerWidthBits 64 = true)
    (hProf : Nat.beq p.mirProfileVersion 1 = true) (hPs : p.panicStrategy = .unwind)
    (hAll : allCanonicalUnitMarkers p.bodies ids = true) :
    ∀ (defId : DefId) (identity : String),
      Trusted.MirSemantics.getElem? ids defId = some identity →
      UnitMarkerAt p defId identity := by
  intro defId identity hGet
  let ⟨b, hBody, hId, hSafe, hArgc, hTot, _⟩ :=
    unitMarkerMemAt_of_allCanonicalUnitMarkers hPtr hProf hPs hAll defId identity hGet
  exact ⟨b, hBody, hId, hSafe, hArgc, hTot⟩

end Anneal.MirWp.MarkerCrate

end
