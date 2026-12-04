-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.SimpLemmas
import Init.Data.List.Basic
import Init.RCases
import Expected
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2

private theorem forall_getElem?_cons {α : Type} {P : Nat → α → Prop}
    {x : α} {xs : List α}
    (hHead : P 0 x)
    (hTail : ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? xs n = some y → P (n + 1) y) :
    ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? (x :: xs) n = some y → P n y
  | 0, y, h => by cases h; exact hHead
  | n + 1, y, h => hTail n y h

private theorem forall_getElem?_nil {α : Type} {P : Nat → α → Prop} :
    ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? ([] : List α) n = some y → P n y
  | _, _, h => by cases h

private theorem returnsExactly_of_exec {defId : DefId} {q : Query}
    {fuel : Nat} {out : TerminalOut}
    (hExec : execProgV2 (entryProgForBody Captured.program defId) fuel q
      (fun o => o = out)) :
    WellFormedV2 (entryProgForBody Captured.program defId) q ∧
    Spec.returnsExactly Captured.program defId q out := by
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2 _ rfl⟩

private theorem single_arg_of_valid {body : Body} {q : Query} {t : MirTy}
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ v : Val, q.args = [v] := by
  have hMatch : checkArgsMatchV2 q.args [t] = true := by
    have h := hValid.2.1; rw [hParams] at h; exact h
  let ⟨v, hArgs, _⟩ := checkArgsMatchV2_singleton_inv hMatch
  exact ⟨v, hArgs⟩

private theorem extractCallerMemory_forArgs (cm : CallerMemory)
    (paramTys : List MirTy) (args : List Val)
    (hValid : validCallerMemory cm = true) :
    extractCallerMemory cm (entryMemoryForArgsV2 cm paramTys args) = cm := by
  cases cm with
  | mk allocs =>
    unfold extractCallerMemory
    have hAllocs :
        (entryMemoryForArgsV2 ⟨allocs⟩ paramTys args).allocations = allocs :=
      entryMemoryForArgsV2_allocations_eq ⟨allocs⟩ paramTys args
    have hEq := extractCallerAllocations_suffix
      (entryMemoryForArgsV2 ⟨allocs⟩ paramTys args) [] allocs hAllocs
      (by
        rw [hAllocs]
        exact findAllocation_in_allocIdsValid [] allocs []
          (fun _ hz => by cases hz) (fun _ hz => by cases hz) hValid)
    rw [hEq]

private theorem natNotElem_false_of_mem {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : natNotElem x xs = false := by
  induction h with
  | head _ => unfold natNotElem; rw [Nat.beq_refl]; rfl
  | tail _ _ ih => unfold natNotElem; rw [ih, Bool.and_false]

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
    rw [natNotElem_false_of_mem (h a (.head _)), Bool.and_false, Bool.false_and]
    exact calleeLive_nil_of_sub (fun b hb => h b (.tail _ hb))

private theorem extractReturnMemoryV2_forArgs (cm : CallerMemory)
    (paramTys : List MirTy) (args : List Val) (locals : List LocalSlot)
    (hValid : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryForArgsV2 cm paramTys args) locals = cm := by
  unfold extractReturnMemoryV2
  rw [calleeLive_nil_of_sub (fun a ha => by
      rw [entryMemoryForArgsV2_allocations_eq] at ha
      exact mem_allocIdsOf ha),
    List.append_nil, extractCallerMemory_forArgs cm paramTys args hValid]

private theorem bool_and_left' {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> first | rfl | nomatch h

private theorem bool_and_right' {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | nomatch h

private theorem ite_bool_false' {α : Type} {c : Bool} {a b : α} (h : c = false) :
    (if c then a else b) = b := by rw [h]; rfl

private theorem checkValV2_tuple2_inv {v : Val} {t0 t1 : MirTy}
    (h : checkValV2 v (.tuple [t0, t1]) = true) :
    ∃ a b : Val, v = .tuple [a, b] ∧
      checkValV2 a t0 = true ∧ checkValV2 b t1 = true := by
  let ⟨vs, hv, hL⟩ := checkValV2_tuple_iff.mp h
  let ⟨a, r1, h1, ha, hL1⟩ := checkValV2List_cons_iff.mp hL
  let ⟨b, r2, h2, hb, hL2⟩ := checkValV2List_cons_iff.mp hL1
  have hNil : r2 = [] := checkValV2List_nil_iff.mp hL2
  subst h1 h2 hNil
  exact ⟨a, b, hv, ha, hb⟩

private theorem checkValV2_tuple2_mk {t0 t1 : MirTy} {a b : Val}
    (ha : checkValV2 a t0 = true) (hb : checkValV2 b t1 = true) :
    checkValV2 (.tuple [a, b]) (.tuple [t0, t1]) = true :=
  checkValV2_tuple_iff.mpr ⟨[a, b], rfl,
    checkValV2List_cons_iff.mpr ⟨a, [b], rfl, ha,
      checkValV2List_cons_iff.mpr ⟨b, [], rfl, hb,
        checkValV2List_nil_iff.mpr rfl⟩⟩⟩

private theorem refsValid_tuple2_swap {m : MemoryState} {t0 t1 : MirTy} {a b : Val}
    (h : refsValidInMem m (.tuple [t0, t1]) (.tuple [a, b]) = true) :
    refsValidInMem m t0 a = true ∧ refsValidInMem m t1 b = true ∧
    refsValidInMem m (.tuple [t1, t0]) (.tuple [b, a]) = true := by
  change (refsValidInMem m t0 a && (refsValidInMem m t1 b && true)) = true at h
  have ha := bool_and_left' h
  have hb := bool_and_left' (bool_and_right' h)
  refine ⟨ha, hb, ?_⟩
  change (refsValidInMem m t1 b && (refsValidInMem m t0 a && true)) = true
  rw [hb, ha]; rfl

private theorem bool_or_comm (a b : Bool) : (a || b) = (b || a) := by
  cases a <;> cases b <;> rfl

private theorem bool_and_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem nat_beq_symm (x y : Nat) : Nat.beq x y = Nat.beq y x := by
  cases h : Nat.beq x y with
  | true => rw [Nat.eq_of_beq_eq_true h, Nat.beq_refl]
  | false =>
    cases h2 : Nat.beq y x with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true h2, Nat.beq_refl] at h; cases h

private theorem spanDisjoint_symm (a b : Bool × AllocId × Nat × Nat) :
    spanDisjoint a b = spanDisjoint b a := by
  rcases a with ⟨m1, id1, s1, n1⟩
  rcases b with ⟨m2, id2, s2, n2⟩
  unfold spanDisjoint
  dsimp only
  rw [bool_or_comm m1 m2, nat_beq_symm id1 id2]
  have hC : (!(m2 || m1) || Nat.beq n1 0 || Nat.beq n2 0 || !Nat.beq id2 id1) =
            (!(m2 || m1) || Nat.beq n2 0 || Nat.beq n1 0 || !Nat.beq id2 id1) := by
    cases (m2 || m1) <;> cases Nat.beq n1 0 <;> cases Nat.beq n2 0 <;> cases Nat.beq id2 id1 <;> rfl
  rw [hC]
  cases (!(m2 || m1) || Nat.beq n2 0 || Nat.beq n1 0 || !Nat.beq id2 id1) with
  | true => rfl
  | false => exact bool_or_comm _ _

private theorem spanDisjointWith_append (x : Bool × AllocId × Nat × Nat) :
    ∀ l1 l2, spanDisjointWith x (l1 ++ l2) = (spanDisjointWith x l1 && spanDisjointWith x l2)
  | [], _ => rfl
  | y :: ys, l2 => by
    change (spanDisjoint x y && spanDisjointWith x (ys ++ l2)) =
      ((spanDisjoint x y && spanDisjointWith x ys) && spanDisjointWith x l2)
    rw [spanDisjointWith_append x ys l2, bool_and_assoc]

private noncomputable def allDisjointWith :
    List (Bool × AllocId × Nat × Nat) → List (Bool × AllocId × Nat × Nat) → Bool
  | [], _ => true
  | x :: xs, ys => spanDisjointWith x ys && allDisjointWith xs ys

private theorem allDisjointWith_nil_right :
    ∀ xs, allDisjointWith xs [] = true
  | [] => rfl
  | _ :: xs => by
    change (true && allDisjointWith xs []) = true
    exact allDisjointWith_nil_right xs

private theorem allDisjointWith_cons_right (y : Bool × AllocId × Nat × Nat)
    (ys : List (Bool × AllocId × Nat × Nat)) :
    ∀ xs, allDisjointWith xs (y :: ys) =
      (spanDisjointWith y xs && allDisjointWith xs ys)
  | [] => rfl
  | x :: xs => by
    change ((spanDisjoint x y && spanDisjointWith x ys) && allDisjointWith xs (y :: ys)) =
      ((spanDisjoint y x && spanDisjointWith y xs) && (spanDisjointWith x ys && allDisjointWith xs ys))
    rw [allDisjointWith_cons_right y ys xs, spanDisjoint_symm x y]
    cases spanDisjoint y x <;> cases spanDisjointWith x ys <;>
      cases spanDisjointWith y xs <;> cases allDisjointWith xs ys <;> rfl

private theorem allDisjointWith_symm :
    ∀ l1 l2, allDisjointWith l1 l2 = allDisjointWith l2 l1
  | [], l2 => (allDisjointWith_nil_right l2).symm
  | x :: xs, l2 => by
    change (spanDisjointWith x l2 && allDisjointWith xs l2) = allDisjointWith l2 (x :: xs)
    rw [allDisjointWith_cons_right x xs l2, allDisjointWith_symm xs l2]

private theorem spansPairwiseDisjoint_append :
    ∀ l1 l2, spansPairwiseDisjoint (l1 ++ l2) =
      (spansPairwiseDisjoint l1 && spansPairwiseDisjoint l2 && allDisjointWith l1 l2)
  | [], l2 => by
    change spansPairwiseDisjoint l2 = (true && spansPairwiseDisjoint l2 && true)
    cases spansPairwiseDisjoint l2 <;> rfl
  | x :: xs, l2 => by
    change (spanDisjointWith x (xs ++ l2) && spansPairwiseDisjoint (xs ++ l2)) =
      ((spanDisjointWith x xs && spansPairwiseDisjoint xs) && spansPairwiseDisjoint l2 &&
       (spanDisjointWith x l2 && allDisjointWith xs l2))
    rw [spanDisjointWith_append x xs l2, spansPairwiseDisjoint_append xs l2]
    cases spanDisjointWith x xs <;> cases spanDisjointWith x l2 <;>
      cases spansPairwiseDisjoint xs <;> cases spansPairwiseDisjoint l2 <;>
      cases allDisjointWith xs l2 <;> rfl

private theorem spansPairwiseDisjoint_append_comm (l1 l2 : List (Bool × AllocId × Nat × Nat))
    (h : spansPairwiseDisjoint (l1 ++ l2) = true) :
    spansPairwiseDisjoint (l2 ++ l1) = true := by
  rw [spansPairwiseDisjoint_append] at h ⊢
  rw [allDisjointWith_symm l2 l1]
  have h1 := bool_and_left' h
  have hAll := bool_and_right' h
  have hL1 := bool_and_left' h1
  have hL2 := bool_and_right' h1
  rw [hL2, hL1, hAll]; rfl

private theorem hasEscapingRodataPtr_false_of_alloc_eq {cm : CallerMemory}
    {mem : MemoryState} (hEq : mem.allocations = cm.allocations)
    (ty : MirTy) (v : Val) :
    hasEscapingRodataPtr cm mem ty v = false := by
  have hIso : ∀ aid : AllocId, isRodataAllocId cm mem aid = false := by
    intro aid; unfold isRodataAllocId; rw [hEq]
    cases findAllocation aid cm.allocations <;> rfl
  have hAny : ∀ ids : List AllocId, anyRodataAllocId cm mem ids = false := by
    intro ids
    induction ids with
    | nil => rfl
    | cons a rest ih =>
      unfold anyRodataAllocId; rw [hIso a, ih]; rfl
  unfold hasEscapingRodataPtr; exact hAny _

private theorem mustUse_verified {defId : DefId} {body : Body} {t : MirTy}
    {identity : String} {obs : List SymObligationV2}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hArgCnt : body.argumentCount = 1)
    (hNoRaw : tyListHasRawPtrV2 [t] = false)
    (hExec : symExecTreeV2 body SymCutConfigV2.empty 6 (initSymFrameV2 defId body) [] =
      .ok (.ret t (.arg 0) obs))
    (hObsForm : obs = [.checkVal (.arg 0) t] ∨
      obs = [.refsValid (.arg 0) t, .checkVal (.arg 0) t]) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
    Spec.identityBodyPost Captured.program defId identity := by
  let ⟨hVer, hPost⟩ :=
    symExecV2_identity_verified hBody hAdm hParams hArgCnt hNoRaw hExec hObsForm
  refine ⟨hVer, ?_⟩
  unfold Spec.identityBodyPost; rw [hBody]
  exact ⟨hId, hSafe, fun q hValid =>
    let ⟨v, hArgs, hBeh, hSat⟩ := hPost q hValid
    ⟨v, hArgs, hBeh, hSat⟩⟩

private theorem refAllocIds_rawPtr (mu : Mutability) (pt : MirTy) (v : Val) :
    refAllocIds (.rawPtr mu pt) v = [] := by
  cases v <;> rfl

private theorem refsStayInCallerMem_rawPtr (cm : CallerMemory) (mu : Mutability) (pt : MirTy) (v : Val) :
    refsStayInCallerMem cm (.rawPtr mu pt) v = true := by
  unfold refsStayInCallerMem; rw [refAllocIds_rawPtr]; rfl

private theorem refsStayInCallerMem_tuple2_rawPtr (cm : CallerMemory)
    (mu1 mu0 : Mutability) (pt1 pt0 : MirTy) (b a : Val) :
    refsStayInCallerMem cm (.tuple [.rawPtr mu1 pt1, .rawPtr mu0 pt0]) (.tuple [b, a]) = true := by
  unfold refsStayInCallerMem refAllocIds refAllocIdsList
  rw [refAllocIds_rawPtr]; unfold refAllocIdsList; rw [refAllocIds_rawPtr]; rfl

private theorem refAccessSpans_rawPtr (mu : Mutability) (pt : MirTy) (v : Val) :
    refAccessSpans (.rawPtr mu pt) v = [] := by
  cases v <;> rfl

private theorem refsValidInMem_rawPtr (m : MemoryState) (mu : Mutability) (pt : MirTy) (v : Val) :
    refsValidInMem m (.rawPtr mu pt) v = true := by
  cases v <;> rfl

private theorem refsValidInMem_tuple2_rawPtr (m : MemoryState)
    (mu1 mu0 : Mutability) (pt1 pt0 : MirTy) (b a : Val) :
    refsValidInMem m (.tuple [.rawPtr mu1 pt1, .rawPtr mu0 pt0]) (.tuple [b, a]) = true := by
  unfold refsValidInMem refsValidInMemList
  rw [refsValidInMem_rawPtr]; unfold refsValidInMemList
  rw [refsValidInMem_rawPtr]; rfl

private theorem spansPairwiseDisjoint_rawPtr (m : MemoryState) (mu : Mutability) (pt : MirTy) (v : Val) :
    spansPairwiseDisjoint (valueAccessSpans m (.rawPtr mu pt) v) = true := by
  unfold valueAccessSpans
  dsimp only [tyHasNestedHeapHandleV2]
  rw [refAccessSpans_rawPtr]; rfl

private theorem spansPairwiseDisjoint_tuple2_rawPtr (m : MemoryState)
    (mu1 mu0 : Mutability) (pt1 pt0 : MirTy) (b a : Val) :
    spansPairwiseDisjoint
      (valueAccessSpans m (.tuple [.rawPtr mu1 pt1, .rawPtr mu0 pt0]) (.tuple [b, a])) = true := by
  unfold valueAccessSpans
  dsimp only [tyHasNestedHeapHandleV2, tyListHasNestedHeapHandleV2]
  change spansPairwiseDisjoint
    (refAccessSpans (.rawPtr mu1 pt1) b ++ (refAccessSpans (.rawPtr mu0 pt0) a ++ [])) = true
  rw [refAccessSpans_rawPtr, refAccessSpans_rawPtr]; rfl

private theorem mustUse_raw_verified {defId : DefId} {body : Body}
    {identity : String} {t : MirTy}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (_hArgc : body.argumentCount = 1)
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hInit : ∀ v : Val, initLocalsLoop body [v] 0 body.locals =
      [.immediate none, .immediate (some v)])
    (hStep1 : ∀ (v : Val) (cm : CallerMemory) (m : MemoryState),
      checkValV2 v t = true →
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0 [.immediate none, .immediate (some v)]) cm m) =
      .step (stateV2 (frameV2 defId 0 1 [.immediate (some v), .immediate none]) cm m))
    (hStep2 : ∀ (v : Val) (cm : CallerMemory) (m : MemoryState),
      m.allocations = cm.allocations →
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 1 [.immediate (some v), .immediate none]) cm m) =
      .done (.returned ⟨v,
        extractReturnMemoryV2 cm m [.immediate (some v), .immediate none]⟩)) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
    Spec.identityBodyPost Captured.program defId identity := by
  have hCore : ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ v : Val, q.args = [v] ∧
        WellFormedV2 (entryProgForBody Captured.program defId) q ∧
        Spec.returnsExactly Captured.program defId q (.returned ⟨v, q.callerMem⟩) := by
    intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    have hMatch : checkArgsMatchV2 q.args [t] = true := by
      have h := hValid.2.1; rw [hParams] at h; exact h
    let ⟨v, hArgs, hCheckV⟩ := checkArgsMatchV2_singleton_inv hMatch
    let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
    have hInitState :
        initStateV2 (entryProgForBody Captured.program defId) q =
        .ok (stateV2 (frameV2 defId 0 0 [.immediate none, .immediate (some v)])
          q.callerMem (entryMemoryForArgsV2 q.callerMem [t] [v])) := by
      have h := ctx.initStateV2_ok_frameV2_forArgs hBody hAdm hValid
      rw [hArgs, hParams, hInit] at h
      exact h
    have hAlloc : (entryMemoryForArgsV2 q.callerMem [t] [v]).allocations =
        q.callerMem.allocations :=
      entryMemoryForArgsV2_allocations_eq q.callerMem [t] [v]
    have hExec : execProgV2 (entryProgForBody Captured.program defId) 2 q
        (fun o => o = .returned ⟨v, q.callerMem⟩) := by
      unfold execProgV2; rw [hInitState]
      apply execOutcomeStateV2_step (hStep1 v _ _ hCheckV)
      exact execOutcomeStateV2_done (hStep2 v _ _ hAlloc)
        (by rw [extractReturnMemoryV2_forArgs q.callerMem [t] [v] _ hCM])
    have hRes := returnsExactly_of_exec hExec
    exact ⟨v, hArgs, hRes.1, hRes.2⟩
  refine ⟨⟨hBody, hAdm, fun q hValid _ =>
    let ⟨_, _, hWf, _⟩ := hCore q hValid; hWf⟩, ?_⟩
  unfold Spec.identityBodyPost; rw [hBody]
  exact ⟨hId, hSafe, fun q hValid =>
    let ⟨v, hArgs, _, hRet⟩ := hCore q hValid
    ⟨v, hArgs, hRet⟩⟩

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0 (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.identityBodyPost Captured.program 0 "rust-path-v1::util::macro_util::must_use::<&[error::AllocError]>" :=
  mustUse_verified (t := (Captured.body_0.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1 (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.identityBodyPost Captured.program 1 "rust-path-v1::util::macro_util::must_use::<&byteorder::Order>" :=
  mustUse_verified (t := (Captured.body_1.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2 (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.identityBodyPost Captured.program 2 "rust-path-v1::util::macro_util::must_use::<&core::cmp::Ordering>" :=
  mustUse_verified (t := (Captured.body_2.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body3_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3 (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.identityBodyPost Captured.program 3 "rust-path-v1::util::macro_util::must_use::<&mut [byteorder::Order]>" :=
  mustUse_verified (t := (Captured.body_3.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body4_verified :
    BodyVerifiedV2 Captured.program 4 Captured.body_4 (Spec.specs.safety Captured.body_4.identity) ∧
    Spec.identityBodyPost Captured.program 4 "rust-path-v1::util::macro_util::must_use::<&mut [pointer::cast::IdCast]>" :=
  mustUse_verified (t := (Captured.body_4.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body5_verified :
    BodyVerifiedV2 Captured.program 5 Captured.body_5 (Spec.specs.safety Captured.body_5.identity) ∧
    Spec.identityBodyPost Captured.program 5 "rust-path-v1::util::macro_util::must_use::<&mut layout::CastType>" :=
  mustUse_verified (t := (Captured.body_5.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body6_verified :
    BodyVerifiedV2 Captured.program 6 Captured.body_6 (Spec.specs.safety Captured.body_6.identity) ∧
    Spec.identityBodyPost Captured.program 6 "rust-path-v1::util::macro_util::must_use::<(&u8, &[u16], error::AllocError)>" :=
  mustUse_verified (t := (Captured.body_6.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body7_verified :
    BodyVerifiedV2 Captured.program 7 Captured.body_7 (Spec.specs.safety Captured.body_7.identity) ∧
    Spec.identityBodyPost Captured.program 7 "rust-path-v1::util::macro_util::must_use::<([u8; 2], bool, char)>" :=
  mustUse_verified (t := (Captured.body_7.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body8_verified :
    BodyVerifiedV2 Captured.program 8 Captured.body_8 (Spec.specs.safety Captured.body_8.identity) ∧
    Spec.identityBodyPost Captured.program 8 "rust-path-v1::util::macro_util::must_use::<*const ()>" :=
  mustUse_raw_verified (t := (Captured.body_8.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun v _cm _m hCk =>
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_move_ok rfl rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hCk rfl rfl))
    (fun v cm m hAlloc =>
      evalStepV2_return_ok_of_noRodata rfl rfl rfl rfl rfl rfl rfl rfl
        (hasEscapingRodataPtr_false_of_alloc_eq hAlloc _ _)
        (refsStayInCallerMem_rawPtr _ _ _ _) (refsValidInMem_rawPtr _ _ _ _) (spansPairwiseDisjoint_rawPtr _ _ _ _))

private theorem body9_verified :
    BodyVerifiedV2 Captured.program 9 Captured.body_9 (Spec.specs.safety Captured.body_9.identity) ∧
    Spec.identityBodyPost Captured.program 9 "rust-path-v1::util::macro_util::must_use::<*const [u8]>" :=
  mustUse_raw_verified (t := (Captured.body_9.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun v _cm _m hCk =>
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_move_ok rfl rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hCk rfl rfl))
    (fun v cm m hAlloc =>
      evalStepV2_return_ok_of_noRodata rfl rfl rfl rfl rfl rfl rfl rfl
        (hasEscapingRodataPtr_false_of_alloc_eq hAlloc _ _)
        (refsStayInCallerMem_rawPtr _ _ _ _) (refsValidInMem_rawPtr _ _ _ _) (spansPairwiseDisjoint_rawPtr _ _ _ _))

private theorem body10_verified :
    BodyVerifiedV2 Captured.program 10 Captured.body_10 (Spec.specs.safety Captured.body_10.identity) ∧
    Spec.identityBodyPost Captured.program 10 "rust-path-v1::util::macro_util::must_use::<*const u8>" :=
  mustUse_raw_verified (t := (Captured.body_10.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun v _cm _m hCk =>
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_move_ok rfl rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hCk rfl rfl))
    (fun v cm m hAlloc =>
      evalStepV2_return_ok_of_noRodata rfl rfl rfl rfl rfl rfl rfl rfl
        (hasEscapingRodataPtr_false_of_alloc_eq hAlloc _ _)
        (refsStayInCallerMem_rawPtr _ _ _ _) (refsValidInMem_rawPtr _ _ _ _) (spansPairwiseDisjoint_rawPtr _ _ _ _))

private theorem body11_verified :
    BodyVerifiedV2 Captured.program 11 Captured.body_11 (Spec.specs.safety Captured.body_11.identity) ∧
    Spec.identityBodyPost Captured.program 11 "rust-path-v1::util::macro_util::must_use::<*mut [byteorder::Order]>" :=
  mustUse_raw_verified (t := (Captured.body_11.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun v _cm _m hCk =>
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_move_ok rfl rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hCk rfl rfl))
    (fun v cm m hAlloc =>
      evalStepV2_return_ok_of_noRodata rfl rfl rfl rfl rfl rfl rfl rfl
        (hasEscapingRodataPtr_false_of_alloc_eq hAlloc _ _)
        (refsStayInCallerMem_rawPtr _ _ _ _) (refsValidInMem_rawPtr _ _ _ _) (spansPairwiseDisjoint_rawPtr _ _ _ _))

private theorem body12_verified :
    BodyVerifiedV2 Captured.program 12 Captured.body_12 (Spec.specs.safety Captured.body_12.identity) ∧
    Spec.identityBodyPost Captured.program 12 "rust-path-v1::util::macro_util::must_use::<*mut [u32]>" :=
  mustUse_raw_verified (t := (Captured.body_12.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun v _cm _m hCk =>
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_move_ok rfl rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hCk rfl rfl))
    (fun v cm m hAlloc =>
      evalStepV2_return_ok_of_noRodata rfl rfl rfl rfl rfl rfl rfl rfl
        (hasEscapingRodataPtr_false_of_alloc_eq hAlloc _ _)
        (refsStayInCallerMem_rawPtr _ _ _ _) (refsValidInMem_rawPtr _ _ _ _) (spansPairwiseDisjoint_rawPtr _ _ _ _))

private theorem body13_verified :
    BodyVerifiedV2 Captured.program 13 Captured.body_13 (Spec.specs.safety Captured.body_13.identity) ∧
    Spec.identityBodyPost Captured.program 13 "rust-path-v1::util::macro_util::must_use::<*mut u8>" :=
  mustUse_raw_verified (t := (Captured.body_13.locals.drop 1).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl (fun _ => rfl)
    (fun v _cm _m hCk =>
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_move_ok rfl rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hCk rfl rfl))
    (fun v cm m hAlloc =>
      evalStepV2_return_ok_of_noRodata rfl rfl rfl rfl rfl rfl rfl rfl
        (hasEscapingRodataPtr_false_of_alloc_eq hAlloc _ _)
        (refsStayInCallerMem_rawPtr _ _ _ _) (refsValidInMem_rawPtr _ _ _ _) (spansPairwiseDisjoint_rawPtr _ _ _ _))

private theorem body14_verified :
    BodyVerifiedV2 Captured.program 14 Captured.body_14 (Spec.specs.safety Captured.body_14.identity) ∧
    Spec.identityBodyPost Captured.program 14 "rust-path-v1::util::macro_util::must_use::<[byteorder::Order; 2]>" :=
  mustUse_verified (t := (Captured.body_14.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body15_verified :
    BodyVerifiedV2 Captured.program 15 Captured.body_15 (Spec.specs.safety Captured.body_15.identity) ∧
    Spec.identityBodyPost Captured.program 15 "rust-path-v1::util::macro_util::must_use::<[error::AllocError; 4]>" :=
  mustUse_verified (t := (Captured.body_15.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body16_verified :
    BodyVerifiedV2 Captured.program 16 Captured.body_16 (Spec.specs.safety Captured.body_16.identity) ∧
    Spec.identityBodyPost Captured.program 16 "rust-path-v1::util::macro_util::must_use::<[layout::CastType; 3]>" :=
  mustUse_verified (t := (Captured.body_16.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body17_verified :
    BodyVerifiedV2 Captured.program 17 Captured.body_17 (Spec.specs.safety Captured.body_17.identity) ∧
    Spec.identityBodyPost Captured.program 17 "rust-path-v1::util::macro_util::must_use::<[pointer::cast::IdCast; 3]>" :=
  mustUse_verified (t := (Captured.body_17.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body18_verified :
    BodyVerifiedV2 Captured.program 18 Captured.body_18 (Spec.specs.safety Captured.body_18.identity) ∧
    Spec.identityBodyPost Captured.program 18 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&[u8]>>" :=
  mustUse_verified (t := (Captured.body_18.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body19_verified :
    BodyVerifiedV2 Captured.program 19 Captured.body_19 (Spec.specs.safety Captured.body_19.identity) ∧
    Spec.identityBodyPost Captured.program 19 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&mut u8>>" :=
  mustUse_verified (t := (Captured.body_19.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body20_verified :
    BodyVerifiedV2 Captured.program 20 Captured.body_20 (Spec.specs.safety Captured.body_20.identity) ∧
    Spec.identityBodyPost Captured.program 20 "rust-path-v1::util::macro_util::must_use::<core::option::Option<&str>>" :=
  mustUse_verified (t := (Captured.body_20.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body21_verified :
    BodyVerifiedV2 Captured.program 21 Captured.body_21 (Spec.specs.safety Captured.body_21.identity) ∧
    Spec.identityBodyPost Captured.program 21 "rust-path-v1::util::macro_util::must_use::<core::option::Option<core::cmp::Ordering>>" :=
  mustUse_verified (t := (Captured.body_21.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body22_verified :
    BodyVerifiedV2 Captured.program 22 Captured.body_22 (Spec.specs.safety Captured.body_22.identity) ∧
    Spec.identityBodyPost Captured.program 22 "rust-path-v1::util::macro_util::must_use::<core::option::Option<error::AllocError>>" :=
  mustUse_verified (t := (Captured.body_22.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body23_verified :
    BodyVerifiedV2 Captured.program 23 Captured.body_23 (Spec.specs.safety Captured.body_23.identity) ∧
    Spec.identityBodyPost Captured.program 23 "rust-path-v1::util::macro_util::must_use::<core::option::Option<i128>>" :=
  mustUse_verified (t := (Captured.body_23.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body24_verified :
    BodyVerifiedV2 Captured.program 24 Captured.body_24 (Spec.specs.safety Captured.body_24.identity) ∧
    Spec.identityBodyPost Captured.program 24 "rust-path-v1::util::macro_util::must_use::<core::option::Option<i16>>" :=
  mustUse_verified (t := (Captured.body_24.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body25_verified :
    BodyVerifiedV2 Captured.program 25 Captured.body_25 (Spec.specs.safety Captured.body_25.identity) ∧
    Spec.identityBodyPost Captured.program 25 "rust-path-v1::util::macro_util::must_use::<core::option::Option<i64>>" :=
  mustUse_verified (t := (Captured.body_25.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body26_verified :
    BodyVerifiedV2 Captured.program 26 Captured.body_26 (Spec.specs.safety Captured.body_26.identity) ∧
    Spec.identityBodyPost Captured.program 26 "rust-path-v1::util::macro_util::must_use::<core::option::Option<i8>>" :=
  mustUse_verified (t := (Captured.body_26.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body27_verified :
    BodyVerifiedV2 Captured.program 27 Captured.body_27 (Spec.specs.safety Captured.body_27.identity) ∧
    Spec.identityBodyPost Captured.program 27 "rust-path-v1::util::macro_util::must_use::<core::option::Option<isize>>" :=
  mustUse_verified (t := (Captured.body_27.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body28_verified :
    BodyVerifiedV2 Captured.program 28 Captured.body_28 (Spec.specs.safety Captured.body_28.identity) ∧
    Spec.identityBodyPost Captured.program 28 "rust-path-v1::util::macro_util::must_use::<core::option::Option<pointer::cast::IdCast>>" :=
  mustUse_verified (t := (Captured.body_28.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

private theorem body29_verified :
    BodyVerifiedV2 Captured.program 29 Captured.body_29 (Spec.specs.safety Captured.body_29.identity) ∧
    Spec.identityBodyPost Captured.program 29 "rust-path-v1::util::macro_util::must_use::<core::option::Option<u128>>" :=
  mustUse_verified (t := (Captured.body_29.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl)

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · exact
      forall_getElem?_cons body0_verified.1 (
      forall_getElem?_cons body1_verified.1 (
      forall_getElem?_cons body2_verified.1 (
      forall_getElem?_cons body3_verified.1 (
      forall_getElem?_cons body4_verified.1 (
      forall_getElem?_cons body5_verified.1 (
      forall_getElem?_cons body6_verified.1 (
      forall_getElem?_cons body7_verified.1 (
      forall_getElem?_cons body8_verified.1 (
      forall_getElem?_cons body9_verified.1 (
      forall_getElem?_cons body10_verified.1 (
      forall_getElem?_cons body11_verified.1 (
      forall_getElem?_cons body12_verified.1 (
      forall_getElem?_cons body13_verified.1 (
      forall_getElem?_cons body14_verified.1 (
      forall_getElem?_cons body15_verified.1 (
      forall_getElem?_cons body16_verified.1 (
      forall_getElem?_cons body17_verified.1 (
      forall_getElem?_cons body18_verified.1 (
      forall_getElem?_cons body19_verified.1 (
      forall_getElem?_cons body20_verified.1 (
      forall_getElem?_cons body21_verified.1 (
      forall_getElem?_cons body22_verified.1 (
      forall_getElem?_cons body23_verified.1 (
      forall_getElem?_cons body24_verified.1 (
      forall_getElem?_cons body25_verified.1 (
      forall_getElem?_cons body26_verified.1 (
      forall_getElem?_cons body27_verified.1 (
      forall_getElem?_cons body28_verified.1 (
      forall_getElem?_cons body29_verified.1 (
      forall_getElem?_nil))))))))))))))))))))))))))))))
  · exact ⟨body0_verified.2, body1_verified.2, body2_verified.2, body3_verified.2, body4_verified.2, body5_verified.2, body6_verified.2, body7_verified.2, body8_verified.2, body9_verified.2, body10_verified.2, body11_verified.2, body12_verified.2, body13_verified.2, body14_verified.2, body15_verified.2, body16_verified.2, body17_verified.2, body18_verified.2, body19_verified.2, body20_verified.2, body21_verified.2, body22_verified.2, body23_verified.2, body24_verified.2, body25_verified.2, body26_verified.2, body27_verified.2, body28_verified.2, body29_verified.2⟩

end Proof
