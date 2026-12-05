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

private inductive SwapObs (t0 t1 : MirTy) : SymObligationV2 → Prop where
  | chkArg : SwapObs t0 t1 (.checkVal (.arg 0) (.tuple [t0, t1]))
  | chk0 : SwapObs t0 t1 (.checkVal (.projField 0 (.arg 0)) t0)
  | chk1 : SwapObs t0 t1 (.checkVal (.projField 1 (.arg 0)) t1)
  | chkRet : SwapObs t0 t1 (.checkVal (.tuple [.projField 1 (.arg 0), .projField 0 (.arg 0)]) (.tuple [t1, t0]))
  | ref0 : SwapObs t0 t1 (.refsValid (.projField 0 (.arg 0)) t0)
  | ref1 : SwapObs t0 t1 (.refsValid (.projField 1 (.arg 0)) t1)

private inductive SwapObsList (t0 t1 : MirTy) : List SymObligationV2 → Prop where
  | nil : SwapObsList t0 t1 []
  | cons {o os} : SwapObs t0 t1 o → SwapObsList t0 t1 os → SwapObsList t0 t1 (o :: os)
  | app {a b} : SwapObsList t0 t1 a → SwapObsList t0 t1 b → SwapObsList t0 t1 (appendObs a b)

private theorem symObs_append {args : List Val} {m : MemoryState} :
    ∀ {a b : List SymObligationV2},
      symObligationsHoldV2 args m a → symObligationsHoldV2 args m b →
      symObligationsHoldV2 args m (a ++ b)
  | [], _, _, hb => hb
  | .checkVal _ _ :: _, _, ⟨h1, h2⟩, hb => ⟨h1, symObs_append h2 hb⟩
  | .refsValid _ _ :: _, _, ⟨h1, h2⟩, hb => ⟨h1, symObs_append h2 hb⟩
  | .reborrowValid _ _ _ :: _, _, ⟨h1, h2⟩, hb => ⟨h1, symObs_append h2 hb⟩

private theorem symObs_appendObs {args : List Val} {m : MemoryState}
    {a b : List SymObligationV2}
    (ha : symObligationsHoldV2 args m a) (hb : symObligationsHoldV2 args m b) :
    symObligationsHoldV2 args m (appendObs a b) := by
  cases b with
  | nil => exact ha
  | cons _ _ => exact symObs_append ha hb

private theorem swapObs_holds {t0 t1 : MirTy} {a b : Val} {m : MemoryState}
    (hCA : checkValV2 a t0 = true) (hCB : checkValV2 b t1 = true)
    (hRVA : refsValidInMem m t0 a = true) (hRVB : refsValidInMem m t1 b = true) :
    ∀ {obs : List SymObligationV2}, SwapObsList t0 t1 obs →
      symObligationsHoldV2 [.tuple [a, b]] m obs
  | _, .nil => trivial
  | _, .app hA hB =>
    symObs_appendObs
      (swapObs_holds hCA hCB hRVA hRVB hA) (swapObs_holds hCA hCB hRVA hRVB hB)
  | _, .cons hO hRest =>
    match hO with
    | .chkArg => ⟨⟨.tuple [a, b], rfl, checkValV2_tuple2_mk hCA hCB⟩,
        swapObs_holds hCA hCB hRVA hRVB hRest⟩
    | .chk0 => ⟨⟨a, rfl, hCA⟩, swapObs_holds hCA hCB hRVA hRVB hRest⟩
    | .chk1 => ⟨⟨b, rfl, hCB⟩, swapObs_holds hCA hCB hRVA hRVB hRest⟩
    | .chkRet => ⟨⟨.tuple [b, a], rfl, checkValV2_tuple2_mk hCB hCA⟩,
        swapObs_holds hCA hCB hRVA hRVB hRest⟩
    | .ref0 => ⟨⟨a, rfl, hRVA⟩, swapObs_holds hCA hCB hRVA hRVB hRest⟩
    | .ref1 => ⟨⟨b, rfl, hRVB⟩, swapObs_holds hCA hCB hRVA hRVB hRest⟩

private theorem swap_body_verified {defId : DefId} {body : Body}
    {identity : String} {t0 t1 : MirTy} {obs : List SymObligationV2}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hArgc : body.argumentCount = 1)
    (hParams : (body.locals.drop 1).take body.argumentCount = [.tuple [t0, t1]])
    (hNoRaw : tyListHasRawPtrV2 [.tuple [t0, t1]] = false)
    (hNoHeapIn : tyListHasNestedHeapHandleV2 [.tuple [t0, t1]] = false)
    (hNoHeapOut : tyHasNestedHeapHandleV2 (.tuple [t1, t0]) = false)
    (hExec : symExecTreeV2 body SymCutConfigV2.empty 18 (initSymFrameV2 defId body) [] =
      .ok (.ret (.tuple [t1, t0])
        (.tuple [.projField 1 (.arg 0), .projField 0 (.arg 0)]) obs))
    (hObs : SwapObsList t0 t1 obs) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
    Spec.swapBodyPost Captured.program defId identity := by
  have hCore : ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ a b : Val, q.args = [.tuple [a, b]] ∧
        WellFormedV2 (entryProgForBody Captured.program defId) q ∧
        Spec.returnsExactly Captured.program defId q (.returned ⟨.tuple [b, a], q.callerMem⟩) := by
    intro q hValid
    have hMatch : checkArgsMatchV2 q.args [.tuple [t0, t1]] = true := by
      have h := hValid.2.1; rw [hParams] at h; exact h
    let ⟨v, hArgs, hCheckV⟩ := checkArgsMatchV2_singleton_inv hMatch
    let ⟨a, b, hvEq, hCheckA, hCheckB⟩ := checkValV2_tuple2_inv hCheckV
    have hArgs' : q.args = [.tuple [a, b]] := by rw [hArgs, hvEq]
    have hRefsAll : refsValidInMemList (entryMemoryWithCaller q.callerMem)
        [.tuple [t0, t1]] [.tuple [a, b]] = true := by
      have h := hValid.2.2.1; rw [hParams, hArgs'] at h; exact h
    have hRVIn : refsValidInMem (entryMemoryWithCaller q.callerMem)
        (.tuple [t0, t1]) (.tuple [a, b]) = true := by
      unfold refsValidInMemList at hRefsAll
      exact bool_and_left' hRefsAll
    let ⟨hRVA, hRVB, hRVOut⟩ := refsValid_tuple2_swap hRVIn
    have hDisjIn : spansPairwiseDisjoint
        (refAccessSpans t0 a ++ refAccessSpans t1 b) = true := by
      have h := hValid.2.2.2
      rw [hParams, hArgs'] at h
      unfold valueAccessSpansList at h
      rw [hNoHeapIn] at h
      change spansPairwiseDisjoint
        ((refAccessSpans t0 a ++ (refAccessSpans t1 b ++ [])) ++ []) = true at h
      rw [List.append_nil, List.append_nil] at h
      exact h
    have hDisjOut : spansPairwiseDisjoint
        (valueAccessSpans (entryMemoryWithCaller q.callerMem)
          (.tuple [t1, t0]) (.tuple [b, a])) = true := by
      unfold valueAccessSpans
      rw [hNoHeapOut]
      change spansPairwiseDisjoint
        (refAccessSpans t1 b ++ (refAccessSpans t0 a ++ [])) = true
      rw [List.append_nil]
      exact spansPairwiseDisjoint_append_comm _ _ hDisjIn
    have hNoRaw' : tyListHasRawPtrV2
        ((body.locals.drop 1).take body.argumentCount) = false := by
      rw [hParams]; exact hNoRaw
    have hArgLen : ∀ k, k < body.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      rw [hArgc] at hk
      cases k with
      | zero => rw [hArgs']; exact ⟨.tuple [a, b], rfl⟩
      | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
    have hObsHold : symObligationsHoldV2 q.args (entryMemoryWithCaller q.callerMem) obs := by
      rw [hArgs']
      exact swapObs_holds hCheckA hCheckB hRVA hRVB hObs
    have hEvalRet : (SymValV2.tuple [.projField 1 (.arg 0), .projField 0 (.arg 0)]).eval q.args =
        some (.tuple [b, a]) := by
      rw [hArgs']; rfl
    have hRes := symExecV2_exact_of_tree
      (onCutBlock := fun _ _ => False) (onCutCall := fun _ _ _ _ _ => False)
      hBody hAdm hValid hNoRaw' hArgLen hExec
      (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
      ⟨hObsHold, .tuple [b, a], hEvalRet, hRVOut, hDisjOut, rfl⟩
    exact ⟨a, b, hArgs', hRes.1, hRes.2.1, hRes.2.2⟩
  refine ⟨⟨hBody, hAdm, fun q hValid _ =>
    let ⟨_, _, _, hWf, _⟩ := hCore q hValid; hWf⟩, ?_⟩
  unfold Spec.swapBodyPost; rw [hBody]
  exact ⟨hId, hSafe, hArgc, fun q hValid =>
    let ⟨a, b, hA, _, hRet⟩ := hCore q hValid
    ⟨a, b, hA, hRet⟩⟩

private theorem evalRvalueV2_move_field0_tuple2 {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem : MemoryState}
    {t0 t1 : MirTy} {a b : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 = some (.tuple [t0, t1]))
    (hSlot : Trusted.MirSemantics.getElem? locals 1 = some (.immediate (some (.tuple [a, b]))))
    (hEq : MirTy.beq t0 t0 = true)
    (hLive : liveUninitSlot t0 = .immediate none)
    (hSet : Trusted.MirSemantics.setElem? locals 1 (.partialTuple [none, some b]) = some locals1) :
    evalRvalueV2 bodyLocals locals mem t0 (.use (.move ⟨1, [.field 0 t0]⟩)) =
      .ok (a, locals1, mem) := by
  have hFs : Trusted.MirSemantics.setElem? [some a, some b] 0 (none : Option Val) =
      some [none, some b] := rfl
  have hAllNone : ([none, some b].all Option.isNone) = false := rfl
  dsimp only [evalRvalueV2, evalOperandToSlotV2]
  unfold readPlaceV2
  rw [hTy, hSlot]
  dsimp only
  rw [ite_eq_left rfl]
  dsimp only [List.isEmpty, Bool.not_false]
  rw [ite_eq_right (by decide)]
  dsimp only [tupleSlotFields?, List.map, Trusted.MirSemantics.getElem?]
  rw [hEq, ite_eq_right (by decide), hLive]
  dsimp only
  rw [hFs]
  dsimp only
  rw [hAllNone, ite_eq_right (by decide)]
  rw [hSet]
  dsimp only
  rw [hEq, ite_eq_right (by decide)]

private theorem evalRvalueV2_move_field1_tuple2 {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem : MemoryState}
    {t0 t1 : MirTy} {b : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 = some (.tuple [t0, t1]))
    (hSlot : Trusted.MirSemantics.getElem? locals 1 = some (.partialTuple [none, some b]))
    (hEq : MirTy.beq t1 t1 = true)
    (hLive : liveUninitSlot t1 = .immediate none)
    (hSet : Trusted.MirSemantics.setElem? locals 1 (.immediate none) = some locals1) :
    evalRvalueV2 bodyLocals locals mem t1 (.use (.move ⟨1, [.field 1 t1]⟩)) =
      .ok (b, locals1, mem) := by
  have hFs : Trusted.MirSemantics.setElem? [none, some b] 1 (none : Option Val) =
      some [none, none] := rfl
  have hAllNone : ([(none : Option Val), none].all Option.isNone) = true := rfl
  dsimp only [evalRvalueV2, evalOperandToSlotV2]
  unfold readPlaceV2
  rw [hTy, hSlot]
  dsimp only
  rw [ite_eq_left rfl]
  dsimp only [List.isEmpty, Bool.not_false]
  rw [ite_eq_right (by decide)]
  dsimp only [tupleSlotFields?, List.map, Trusted.MirSemantics.getElem?]
  rw [hEq, ite_eq_right (by decide), hLive]
  dsimp only
  rw [hFs]
  dsimp only
  rw [hAllNone, ite_eq_left rfl]
  rw [hSet]
  dsimp only
  rw [hEq, ite_eq_right (by decide)]

private theorem evalRvalueV2_aggTuple2_move45 {bodyLocals : List MirTy}
    {locals locals1 locals2 : List LocalSlot} {mem : MemoryState}
    {t0 t1 : MirTy} {a b : Val}
    (hEv4 : evalOperandToSlotV2 bodyLocals locals mem (.move ⟨4, []⟩) =
      .ok (t1, some b, locals1, mem))
    (hEv5 : evalOperandToSlotV2 bodyLocals locals1 mem (.move ⟨5, []⟩) =
      .ok (t0, some a, locals2, mem))
    (hCkB : checkValV2 b t1 = true)
    (hCkA : checkValV2 a t0 = true) :
    evalRvalueV2 bodyLocals locals mem (.tuple [t1, t0])
        (.aggregateTuple [.move ⟨4, []⟩, .move ⟨5, []⟩]) =
      .ok (.tuple [b, a], locals2, mem) := by
  have hAV : argValues [(t1, b), (t0, a)] = [b, a] := by
    unfold argValues; unfold argValues; unfold argValues; rfl
  have hAll : checkValV2List [b, a] [t1, t0] = true := by
    unfold checkValV2List; rw [hCkB]; unfold checkValV2List; rw [hCkA]; rfl
  dsimp only [evalRvalueV2, evalArgOperandsV2]
  rw [hEv4]; dsimp only
  rw [hEv5]; dsimp only
  rw [hAV, hAll, ite_eq_right (by decide)]

private theorem swap_raw_verified {defId : DefId} {body : Body}
    {identity : String} {t0 t1 : MirTy}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hArgc : body.argumentCount = 1)
    (hParams : (body.locals.drop 1).take body.argumentCount = [.tuple [t0, t1]])
    (hInit : ∀ a b : Val, initLocalsLoop body [.tuple [a, b]] 0 body.locals =
      [.immediate none, .immediate (some (.tuple [a, b])), .dead, .dead, .dead, .dead])
    (hSteps : ∀ (a b : Val) (cm : CallerMemory) (m : MemoryState),
      checkValV2 a t0 = true → checkValV2 b t1 = true → m.allocations = cm.allocations →
      execOutcomeStateV2 (entryProgForBody Captured.program defId)
        (fun o => o = TerminalOut.returned ⟨Val.tuple [b, a], extractReturnMemoryV2 cm m
          [.immediate (some (.tuple [b, a])), .immediate none, .dead, .dead, .dead, .dead]⟩)
        (fun _ => False) 14
        (stateV2 (frameV2 defId 0 0
          [.immediate none, .immediate (some (.tuple [a, b])), .dead, .dead, .dead, .dead]) cm m)) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
    Spec.swapBodyPost Captured.program defId identity := by
  have hCore : ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ a b : Val, q.args = [.tuple [a, b]] ∧
        WellFormedV2 (entryProgForBody Captured.program defId) q ∧
        Spec.returnsExactly Captured.program defId q (.returned ⟨.tuple [b, a], q.callerMem⟩) := by
    intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    have hMatch : checkArgsMatchV2 q.args [.tuple [t0, t1]] = true := by
      have h := hValid.2.1; rw [hParams] at h; exact h
    let ⟨v, hArgs, hCheckV⟩ := checkArgsMatchV2_singleton_inv hMatch
    let ⟨a, b, hvEq, hCkA, hCkB⟩ := checkValV2_tuple2_inv hCheckV
    have hArgs' : q.args = [.tuple [a, b]] := by rw [hArgs, hvEq]
    let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
    have hInitState :
        initStateV2 (entryProgForBody Captured.program defId) q =
        .ok (stateV2 (frameV2 defId 0 0
          [.immediate none, .immediate (some (.tuple [a, b])), .dead, .dead, .dead, .dead])
          q.callerMem (entryMemoryForArgsV2 q.callerMem [.tuple [t0, t1]] [.tuple [a, b]])) := by
      have h := ctx.initStateV2_ok_frameV2_forArgs hBody hAdm hValid
      rw [hArgs', hParams, hInit] at h
      exact h
    have hAlloc : (entryMemoryForArgsV2 q.callerMem [.tuple [t0, t1]] [.tuple [a, b]]).allocations =
        q.callerMem.allocations :=
      entryMemoryForArgsV2_allocations_eq q.callerMem _ _
    have hExec : execProgV2 (entryProgForBody Captured.program defId) 14 q
        (fun o => o = .returned ⟨.tuple [b, a], q.callerMem⟩) := by
      unfold execProgV2; rw [hInitState]
      have hS := hSteps a b q.callerMem _ hCkA hCkB hAlloc
      rw [extractReturnMemoryV2_forArgs q.callerMem [.tuple [t0, t1]] [.tuple [a, b]] _ hCM] at hS
      exact hS
    have hRes := returnsExactly_of_exec hExec
    exact ⟨a, b, hArgs', hRes.1, hRes.2⟩
  refine ⟨⟨hBody, hAdm, fun q hValid _ =>
    let ⟨_, _, _, hWf, _⟩ := hCore q hValid; hWf⟩, ?_⟩
  unfold Spec.swapBodyPost; rw [hBody]
  exact ⟨hId, hSafe, hArgc, fun q hValid =>
    let ⟨a, b, hA, _, hRet⟩ := hCore q hValid
    ⟨a, b, hA, hRet⟩⟩
private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0 (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.swapBodyPost Captured.program 0 "rust-path-v1::swap::<&mut [u32], &mut [u16]>" := by
  refine swap_body_verified
    (t0 := (Captured.body_0.locals.drop 2).headD .unit)
    (t1 := (Captured.body_0.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1 (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.swapBodyPost Captured.program 1 "rust-path-v1::swap::<(&byteorder::Order, &[error::AllocError]), (usize, bool)>" := by
  refine swap_body_verified
    (t0 := (Captured.body_1.locals.drop 2).headD .unit)
    (t1 := (Captured.body_1.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2 (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.swapBodyPost Captured.program 2 "rust-path-v1::swap::<(u8, u16), [u8; 4]>" := by
  refine swap_body_verified
    (t0 := (Captured.body_2.locals.drop 2).headD .unit)
    (t1 := (Captured.body_2.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body3_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3 (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.swapBodyPost Captured.program 3 "rust-path-v1::swap::<[[u8; 2]; 2], core::ops::range::Range<usize>>" := by
  refine swap_body_verified
    (t0 := (Captured.body_3.locals.drop 2).headD .unit)
    (t1 := (Captured.body_3.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body4_verified :
    BodyVerifiedV2 Captured.program 4 Captured.body_4 (Spec.specs.safety Captured.body_4.identity) ∧
    Spec.swapBodyPost Captured.program 4 "rust-path-v1::swap::<[u16; 2], (usize, u8)>" := by
  refine swap_body_verified
    (t0 := (Captured.body_4.locals.drop 2).headD .unit)
    (t1 := (Captured.body_4.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body5_verified :
    BodyVerifiedV2 Captured.program 5 Captured.body_5 (Spec.specs.safety Captured.body_5.identity) ∧
    Spec.swapBodyPost Captured.program 5 "rust-path-v1::swap::<byteorder::Order, (u8, u16)>" := by
  refine swap_body_verified
    (t0 := (Captured.body_5.locals.drop 2).headD .unit)
    (t1 := (Captured.body_5.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body6_verified :
    BodyVerifiedV2 Captured.program 6 Captured.body_6 (Spec.specs.safety Captured.body_6.identity) ∧
    Spec.swapBodyPost Captured.program 6 "rust-path-v1::swap::<core::cmp::Ordering, core::ops::range::RangeTo<usize>>" := by
  refine swap_body_verified
    (t0 := (Captured.body_6.locals.drop 2).headD .unit)
    (t1 := (Captured.body_6.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body7_verified :
    BodyVerifiedV2 Captured.program 7 Captured.body_7 (Spec.specs.safety Captured.body_7.identity) ∧
    Spec.swapBodyPost Captured.program 7 "rust-path-v1::swap::<core::ops::range::Range<usize>, byteorder::Order>" := by
  refine swap_body_verified
    (t0 := (Captured.body_7.locals.drop 2).headD .unit)
    (t1 := (Captured.body_7.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body8_verified :
    BodyVerifiedV2 Captured.program 8 Captured.body_8 (Spec.specs.safety Captured.body_8.identity) ∧
    Spec.swapBodyPost Captured.program 8 "rust-path-v1::swap::<core::ops::range::RangeFrom<usize>, core::ops::range::RangeTo<usize>>" := by
  refine swap_body_verified
    (t0 := (Captured.body_8.locals.drop 2).headD .unit)
    (t1 := (Captured.body_8.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body9_verified :
    BodyVerifiedV2 Captured.program 9 Captured.body_9 (Spec.specs.safety Captured.body_9.identity) ∧
    Spec.swapBodyPost Captured.program 9 "rust-path-v1::swap::<core::option::Option<byteorder::Order>, core::ops::range::RangeTo<usize>>" := by
  refine swap_body_verified
    (t0 := (Captured.body_9.locals.drop 2).headD .unit)
    (t1 := (Captured.body_9.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body10_verified :
    BodyVerifiedV2 Captured.program 10 Captured.body_10 (Spec.specs.safety Captured.body_10.identity) ∧
    Spec.swapBodyPost Captured.program 10 "rust-path-v1::swap::<core::option::Option<error::AllocError>, core::option::Option<&[u8]>>" := by
  refine swap_body_verified
    (t0 := (Captured.body_10.locals.drop 2).headD .unit)
    (t1 := (Captured.body_10.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body11_verified :
    BodyVerifiedV2 Captured.program 11 Captured.body_11 (Spec.specs.safety Captured.body_11.identity) ∧
    Spec.swapBodyPost Captured.program 11 "rust-path-v1::swap::<core::option::Option<u16>, core::option::Option<isize>>" := by
  refine swap_body_verified
    (t0 := (Captured.body_11.locals.drop 2).headD .unit)
    (t1 := (Captured.body_11.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body12_verified :
    BodyVerifiedV2 Captured.program 12 Captured.body_12 (Spec.specs.safety Captured.body_12.identity) ∧
    Spec.swapBodyPost Captured.program 12 "rust-path-v1::swap::<error::AllocError, core::ops::range::RangeTo<usize>>" := by
  refine swap_body_verified
    (t0 := (Captured.body_12.locals.drop 2).headD .unit)
    (t1 := (Captured.body_12.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body13_verified :
    BodyVerifiedV2 Captured.program 13 Captured.body_13 (Spec.specs.safety Captured.body_13.identity) ∧
    Spec.swapBodyPost Captured.program 13 "rust-path-v1::swap::<layout::CastType, core::ops::range::Range<usize>>" := by
  refine swap_body_verified
    (t0 := (Captured.body_13.locals.drop 2).headD .unit)
    (t1 := (Captured.body_13.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

private theorem body14_verified :
    BodyVerifiedV2 Captured.program 14 Captured.body_14 (Spec.specs.safety Captured.body_14.identity) ∧
    Spec.swapBodyPost Captured.program 14 "rust-path-v1::swap::<pointer::cast::IdCast, core::ops::range::RangeFrom<usize>>" := by
  refine swap_body_verified
    (t0 := (Captured.body_14.locals.drop 2).headD .unit)
    (t1 := (Captured.body_14.locals.drop 3).headD .unit)
    rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl ?_
  repeat first
    | apply SwapObsList.app
    | (apply SwapObsList.cons; first | exact .chkArg | exact .chk0 | exact .chk1 | exact .chkRet | exact .ref0 | exact .ref1)
    | exact SwapObsList.nil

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
      forall_getElem?_nil)))))))))))))))
  · exact ⟨body0_verified.2, body1_verified.2, body2_verified.2, body3_verified.2, body4_verified.2, body5_verified.2, body6_verified.2, body7_verified.2, body8_verified.2, body9_verified.2, body10_verified.2, body11_verified.2, body12_verified.2, body13_verified.2, body14_verified.2⟩

end Proof
