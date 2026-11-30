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
import Anneal.Framework

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.MirWp Anneal.Framework

/-! ## Shared Boolean and List Helpers -/

private theorem bool_and_left' {a b : Bool} (h : (a && b) = true) :
    a = true := by
  cases a <;> first | rfl | nomatch h

private theorem bool_and_right' {a b : Bool} (h : (a && b) = true) :
    b = true := by
  cases a <;> cases b <;> first | rfl | nomatch h

private theorem bool_or_false_elim {a b : Bool} (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | nomatch h

private theorem lt_two_cases {i : Nat} (hi : i < 2) : i = 0 ∨ i = 1 := by
  cases i with
  | zero => exact .inl rfl
  | succ k =>
    cases k with
    | zero => exact .inr rfl
    | succ k => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))

private theorem blt_two_cases {i : Nat} (hi : Nat.blt i 2 = true) :
    i = 0 ∨ i = 1 := by
  cases i with
  | zero => exact .inl rfl
  | succ k =>
    cases k with
    | zero => exact .inr rfl
    | succ _ => nomatch hi

/-! ## Specification Model Laws (`O-5`: Multi, Singleton, Empty) -/

private def orderEnumTy : EnumTy :=
  { id := 3703498689, discrWidth := .isize, discrSigned := true,
    tagRepr := .scalar .i8 false, discriminants := [0, 1] }

private def castTypeEnumTy : EnumTy :=
  { id := 939859399, discrWidth := .isize, discrSigned := true,
    tagRepr := .scalar .i8 false, discriminants := [0, 1] }

private theorem natListBeq_pair_len {ds : List Nat} {a b : Nat}
    (h : natListBeq ds [a, b] = true) : ds.length = 2 := by
  cases ds with
  | nil => nomatch h
  | cons x xs =>
    dsimp only [natListBeq] at h
    have h1 := bool_and_right' h
    cases xs with
    | nil => nomatch h1
    | cons y ys =>
      dsimp only [natListBeq] at h1
      have h2 := bool_and_right' h1
      cases ys with
      | nil => rfl
      | cons _ _ => nomatch h2

private theorem checkValV2_two_var_enum {target : EnumTy} {v : Val}
    (hDiscr : target.discriminants = [0, 1])
    (h : checkValV2 v (.enum target) = true) :
    ∃ ety : EnumTy, v = .enumVal ety 0 ∨ v = .enumVal ety 1 := by
  cases v
  case enumVal ety idx =>
    unfold checkValV2 checkVal Val.ty? at h
    dsimp only at h
    cases hG : (enumAdmitted ety && Nat.blt idx ety.discriminants.length) with
    | false =>
      rw [hG, ite_bool_false rfl] at h
      nomatch h
    | true =>
      rw [hG, ite_bool_true rfl] at h
      dsimp only [MirTy.beq, EnumTy.beq] at h
      have hList : natListBeq ety.discriminants target.discriminants = true :=
        bool_and_right' h
      rw [hDiscr] at hList
      have hLen := natListBeq_pair_len hList
      have hBlt : Nat.blt idx ety.discriminants.length = true :=
        bool_and_right' hG
      rw [hLen] at hBlt
      rcases blt_two_cases hBlt with rfl | rfl
      · exact ⟨ety, .inl rfl⟩
      · exact ⟨ety, .inr rfl⟩
  case optionVal ov =>
    cases ov <;> (unfold checkValV2 at h; nomatch h)
  case boxPtr _ bl =>
    cases bl <;> (unfold checkValV2 at h; nomatch h)
  all_goals
    unfold checkValV2 at h
    nomatch h

private theorem law_bigEndian : Spec.law_model_byteorder_C_BigEndian := by
  refine ⟨fun v _ h => ?_, fun m => nomatch m⟩
  have h1 := h.1
  cases v
  case enumVal ety idx =>
    unfold checkValV2 checkVal Val.ty? at h1
    dsimp only at h1
    cases (enumAdmitted ety && Nat.blt idx ety.discriminants.length) <;>
      nomatch h1
  case optionVal ov =>
    cases ov <;> (unfold checkValV2 at h1; nomatch h1)
  case boxPtr _ bl =>
    cases bl <;> (unfold checkValV2 at h1; nomatch h1)
  all_goals
    unfold checkValV2 at h1
    nomatch h1

private theorem law_allocError : Spec.law_model_error_C_AllocError := by
  refine ⟨⟨⟨[]⟩, .unit, (), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, trivial⟩,
    ?_, ?_⟩
  · intro _ _ m1 _ _ m2 _ _ _ _ _ _
    cases m1
    cases m2
    exact ⟨rfl, Or.inl ⟨⟨0, 0⟩, rfl, rfl⟩⟩
  · intro _ v _ h
    have h1 := h.1
    cases v
    case unit => exact ⟨(), rfl⟩
    case optionVal ov =>
      cases ov <;> (unfold checkValV2 at h1; nomatch h1)
    case boxPtr _ bl =>
      cases bl <;> (unfold checkValV2 at h1; nomatch h1)
    all_goals
      unfold checkValV2 at h1
      nomatch h1

private theorem law_order : Spec.law_model_byteorder_C_Order := by
  refine ⟨⟨⟨[]⟩, .enumVal orderEnumTy 0, .BigEndian,
      .enumVal orderEnumTy 1, .LittleEndian,
      ⟨by decide, rfl, rfl, rfl, rfl⟩,
      by
        unfold ModelView.decodeAt
        rw [show checkValV2 (.enumVal orderEnumTy 0)
          Spec.view_byteorder_C_Order.ty = true by decide]
        rfl,
      trivial,
      ⟨by decide, rfl, rfl, rfl, rfl⟩,
      by
        unfold ModelView.decodeAt
        rw [show checkValV2 (.enumVal orderEnumTy 1)
          Spec.view_byteorder_C_Order.ty = true by decide]
        rfl,
      trivial,
      fun h => by nomatch h⟩, ?_, ?_⟩
  · intro _ _ _ _
    rfl
  · intro _ v cm h
    rcases checkValV2_two_var_enum rfl h.1 with ⟨ety, hV | hV⟩ <;> subst hV
    · refine ⟨.BigEndian, ?_⟩
      unfold ModelView.decodeAt
      rw [h.1]
      rfl
    · refine ⟨.LittleEndian, ?_⟩
      unfold ModelView.decodeAt
      rw [h.1]
      rfl

private theorem law_castType : Spec.law_model_layout_C_CastType := by
  refine ⟨⟨⟨[]⟩, .enumVal castTypeEnumTy 0, .Prefix,
      .enumVal castTypeEnumTy 1, .Suffix,
      ⟨by decide, rfl, rfl, rfl, rfl⟩,
      by
        unfold ModelView.decodeAt
        rw [show checkValV2 (.enumVal castTypeEnumTy 0)
          Spec.view_layout_C_CastType.ty = true by decide]
        rfl,
      trivial,
      ⟨by decide, rfl, rfl, rfl, rfl⟩,
      by
        unfold ModelView.decodeAt
        rw [show checkValV2 (.enumVal castTypeEnumTy 1)
          Spec.view_layout_C_CastType.ty = true by decide]
        rfl,
      trivial,
      fun h => by nomatch h⟩, ?_, ?_⟩
  · intro _ _ _ _
    rfl
  · intro _ v cm h
    rcases checkValV2_two_var_enum rfl h.1 with ⟨ety, hV | hV⟩ <;> subst hV
    · refine ⟨.Prefix, ?_⟩
      unfold ModelView.decodeAt
      rw [h.1]
      rfl
    · refine ⟨.Suffix, ?_⟩
      unfold ModelView.decodeAt
      rw [h.1]
      rfl

/-! ## Fieldless-Enum Reference Loading & Stepping Plumbing -/

private theorem single_arg_of_valid {body : Body} {q : Query} {t : MirTy}
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ v : Val, q.args = [v] := by
  have hMatch : checkArgsMatchV2 q.args [t] = true := by
    have h : checkArgsMatchV2 q.args
        ((body.locals.drop 1).take body.argumentCount) = true := hValid.2.1
    rw [hParams] at h
    exact h
  let ⟨v, hArgs, _⟩ := checkArgsMatchV2_singleton_inv hMatch
  exact ⟨v, hArgs⟩

private theorem enum_ref_load {m : MemoryState} {ety : EnumTy} {v : Val}
    (hLay : layoutOfTyV2 (.enum ety) = some ⟨1, 0⟩)
    (hRef : refValidInMem m .shared (.enum ety) v = .ok ()) :
    ∃ (aid : AllocId) (off : UInt64) (w : IntWidth) (v0 : Val),
      v = .ptr ⟨some aid, off, w⟩ ∧
      loadIndirectV2 m (.enum ety) ⟨aid, off.toNat⟩ = .ok (some v0) := by
  cases v
  case ptr p =>
    cases p with
    | mk pAid off w =>
      unfold refValidInMem at hRef
      dsimp only at hRef
      have hGuardF :
          (!isSupportedV2PointeeTy (.enum ety) &&
            !isHeapHandleTyV2 (.enum ety)) = false := by
        cases hSup : isSupportedV2PointeeTy (.enum ety) with
        | true => rfl
        | false =>
          have hTr : (!isSupportedV2PointeeTy (.enum ety) &&
              !isHeapHandleTyV2 (.enum ety)) = true := by
            rw [hSup]; rfl
          rw [ite_bool_true hTr] at hRef
          nomatch hRef
      rw [ite_bool_false hGuardF, hLay] at hRef
      cases pAid with
      | none =>
        dsimp only at hRef
        rw [show (Nat.beq off.toNat 0 || Nat.blt 0 1) = true by
          cases Nat.beq off.toNat 0 <;> rfl] at hRef
        nomatch hRef
      | some aid =>
        dsimp only at hRef
        cases hFind : findAllocation aid m.allocations with
        | none =>
          rw [hFind] at hRef
          nomatch hRef
        | some a =>
          rw [hFind] at hRef
          dsimp only at hRef
          cases hG : (!a.live || !isInBounds a off.toNat 1 ||
              !isAligned a off.toNat 0) with
          | true =>
            rw [hG] at hRef
            nomatch hRef
          | false =>
            rw [hG, ite_bool_false rfl,
              show (Mutability.beq Mutability.shared Mutability.mut &&
                !Mutability.beq a.mutability Mutability.mut) = false from rfl,
              ite_bool_false rfl] at hRef
            cases hD : decodeValV2 profileV2TargetEndian (.enum ety)
                ((a.bytes.drop off.toNat).take 1) with
            | error _ =>
              rw [hD] at hRef
              nomatch hRef
            | ok r =>
              cases r with
              | none =>
                rw [hD] at hRef
                nomatch hRef
              | some v0 =>
                refine ⟨aid, off, w, v0, rfl, ?_⟩
                have hG1 := bool_or_false_elim hG
                have hG2 := bool_or_false_elim hG1.1
                have hLive : a.live = true := by
                  cases hl : a.live with
                  | true => rfl
                  | false => rw [hl] at hG2; nomatch hG2.1
                have hBnd : isInBounds a off.toNat 1 = true := by
                  cases hb : isInBounds a off.toNat 1 with
                  | true => rfl
                  | false => rw [hb] at hG2; nomatch hG2.2
                unfold loadIndirectV2
                rw [hLay]
                dsimp only
                rw [readBytes_ok_of_alloc hFind hLive hBnd (isAligned_zero a _)]
                exact hD
  all_goals (unfold refValidInMem at hRef; nomatch hRef)

private theorem findDiscrVariantAux_lt :
    ∀ (ds : List Nat) (idx : Nat) (bits : BitVec 128) (v : Nat),
      findDiscrVariantAux idx bits ds = some v → v < idx + ds.length
  | [], _, _, _, h => by nomatch h
  | d :: ds, idx, bits, v, h => by
    unfold findDiscrVariantAux at h
    cases hEq : (BitVec.ofNat 128 d == bits) with
    | true =>
      rw [hEq] at h
      injection h with hV
      rw [← hV]
      have hPos : 0 < ds.length + 1 := Nat.zero_lt_succ ds.length
      have hAdd := Nat.add_lt_add_left hPos idx
      rw [Nat.add_zero] at hAdd
      exact hAdd
    | false =>
      rw [hEq] at h
      have hLt := findDiscrVariantAux_lt ds (idx + 1) bits v h
      have hAssoc : idx + 1 + ds.length = idx + (ds.length + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 ds.length]
      rw [hAssoc] at hLt
      exact hLt

private theorem enum_load_shape {m : MemoryState} {place : MemPlace}
    {ety : EnumTy} {v0 : Val}
    (hLay : layoutOfTyV2 (.enum ety) = some ⟨1, 0⟩)
    (hLay1 : layoutOfTy (.enum ety) = some ⟨1, 0⟩)
    (hTag : ety.tagRepr = .scalar .i8 false)
    (hLoad : loadIndirectV2 m (.enum ety) place = .ok (some v0)) :
    ∃ i : Nat, v0 = .enumVal ety i ∧ i < ety.discriminants.length := by
  unfold loadIndirectV2 at hLoad
  rw [hLay] at hLoad
  dsimp only at hLoad
  cases hRB : readBytes m place 1 0 with
  | error _ =>
    rw [hRB] at hLoad
    nomatch hLoad
  | ok bytes =>
    rw [hRB] at hLoad
    dsimp only at hLoad
    rw [show decodeValV2 profileV2TargetEndian (.enum ety) bytes =
      decodeVal profileV2TargetEndian (.enum ety) bytes from rfl] at hLoad
    unfold decodeVal at hLoad
    rw [hLay1] at hLoad
    dsimp only at hLoad
    cases hLen : (!Nat.beq bytes.length 1) with
    | true =>
      rw [hLen, ite_bool_true rfl] at hLoad
      nomatch hLoad
    | false =>
      rw [hLen, ite_bool_false rfl,
        show Nat.beq 1 0 = false from rfl, ite_bool_false rfl] at hLoad
      cases hInit : initBytes? bytes with
      | none =>
        rw [hInit] at hLoad
        nomatch hLoad
      | some raw =>
        rw [hInit] at hLoad
        dsimp only at hLoad
        cases hC : evalConstLit (.enum ety)
            (.scalar (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)))
          with
        | error _ =>
          rw [hC] at hLoad
          nomatch hLoad
        | ok v =>
          rw [hC] at hLoad
          injection hLoad with hSome
          injection hSome with hV
          subst hV
          unfold evalConstLit at hC
          dsimp only at hC
          rw [hTag] at hC
          dsimp only at hC
          cases hBad : (!enumAdmitted ety || truncateBits .i8
              (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
              BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
          | true =>
            rw [hBad, ite_bool_true rfl] at hC
            nomatch hC
          | false =>
            rw [hBad, ite_bool_false rfl] at hC
            cases hF : findDiscrVariant? (tagBitsToDiscrBits .i8 false
                ety.discrWidth
                (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)))
                ety.discriminants with
            | none =>
              rw [hF] at hC
              nomatch hC
            | some i =>
              rw [hF] at hC
              injection hC with hV
              refine ⟨i, hV.symm, ?_⟩
              have hLt := findDiscrVariantAux_lt ety.discriminants 0 _ i hF
              rw [Nat.zero_add] at hLt
              exact hLt

private theorem readPlaceV2_deref_enum {bodyLocals : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {lid : LocalId} {ety : EnumTy}
    {aid : AllocId} {off : UInt64} {w : IntWidth} {v0 : Val}
    (hLay : layoutOfTyV2 (.enum ety) = some ⟨1, 0⟩)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (.ref .shared (.enum ety)))
    (hSlot : Trusted.MirSemantics.getElem? l lid =
      some (.immediate (some (.ptr ⟨some aid, off, w⟩))))
    (hLoad : loadIndirectV2 m (.enum ety) ⟨aid, off.toNat⟩ = .ok (some v0)) :
    readPlaceV2 bodyLocals l m false ⟨lid, [.deref]⟩ =
      .ok (.enum ety, some v0, l, m) := by
  unfold readPlaceV2
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false rfl,
    ite_bool_false (b := !([] : List ProjectionElem).isEmpty) rfl,
    ite_bool_false (b := isUnsizedTy (.enum ety)) rfl, hLay]
  dsimp only
  rw [hLoad]

private theorem evalRvalueV2_use_copy_of_read {bodyLocals : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {place : Place}
    {v0 : Val}
    (hRead : readPlaceV2 bodyLocals l m false place = .ok (ty, some v0, l, m))
    (hBeq : MirTy.beq ty ty = true) :
    evalRvalueV2 bodyLocals l m ty (.use (.copy place)) = .ok (v0, l, m) := by
  unfold evalRvalueV2
  dsimp only
  rw [show evalOperandToSlotV2 bodyLocals l m (.copy place) =
    readPlaceV2 bodyLocals l m false place from rfl, hRead]
  dsimp only
  rw [hBeq, ite_bool_false (b := !true) rfl]

private theorem refValid_of_single {m : MemoryState} {pt : MirTy} {v : Val}
    (h : refsValidInMemList m [.ref .shared pt] [v] = true) :
    refValidInMem m .shared pt v = .ok () := by
  dsimp only [refsValidInMemList] at h
  unfold refsValidInMem at h
  cases hR : refValidInMem m .shared pt v with
  | error _ =>
    rw [hR] at h
    nomatch h
  | ok u =>
    cases u
    rfl

private theorem refValid_of_pair {m : MemoryState} {pt : MirTy} {a b : Val}
    (h : refsValidInMemList m [.ref .shared pt, .ref .shared pt] [a, b] =
      true) :
    refValidInMem m .shared pt a = .ok () ∧
    refValidInMem m .shared pt b = .ok () := by
  dsimp only [refsValidInMemList] at h
  have hA := bool_and_left' h
  have hB := bool_and_left' (bool_and_right' h)
  unfold refsValidInMem at hA hB
  constructor
  · cases hR : refValidInMem m .shared pt a with
    | error _ => rw [hR] at hA; nomatch hA
    | ok u => cases u; rfl
  · cases hR : refValidInMem m .shared pt b with
    | error _ => rw [hR] at hB; nomatch hB
    | ok u => cases u; rfl

private theorem specDerefV2_of_load {cm : CallerMemory} {ety : EnumTy}
    {aid : AllocId} {off : UInt64} (w : IntWidth) {v0 : Val}
    (hLoad : loadIndirectV2 (entryMemoryWithCaller cm) (.enum ety)
      ⟨aid, off.toNat⟩ = .ok (some v0)) :
    Spec.specDerefV2 cm (.enum ety) (.ptr ⟨some aid, off, w⟩) = some v0 := by
  unfold Spec.specDerefV2
  dsimp only
  rw [hLoad]

/-! ## Generic `BodySatisfiesEntry MirProfileV2` Wrapper -/

private theorem satisfies_of_execV2 {defId : DefId} {body : Body}
    {e : MirVerifiedEntry} {fuel : Nat}
    (hExt : MirProfileV2.bodyIsExternal body = false)
    (hId : body.identity = e.identity)
    (hSig : bodyMatchesMirSignature body e.sig = true)
    (hGaps : ∀ g, g ∈ mirProfileV2RequiredGaps body → g ∈ Spec.specs.gaps)
    (hRun : ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ ret : Val,
        ValidMirReturnValV2 body ret q.callerMem ∧
        execProgV2 (entryProgForBody Captured.program defId) fuel q
          (fun o => o = .returned ⟨ret, q.callerMem⟩) ∧
        e.contract.postReturn q ret q.callerMem)
    (hNonVac : NonVacuousEntry MirProfileV2 body
      (e.contract.effectiveBehaviorPre body.isUnsafe))
    (hReq : e.requireInhabited = true) :
    BodySatisfiesEntry MirProfileV2 Captured.program defId Spec.specs.gaps
      body e := by
  refine ⟨hExt, hId, hSig, hGaps, ?_, ?_, Or.inl ⟨hReq, hNonVac⟩⟩
  · intro q hDom _
    let ⟨_, _, hExec, _⟩ := hRun q hDom
    exact (spec_and_behaviorV2_of_exec_eq hExec).1
  · intro q hDom _
    let ⟨ret, hRetVal, hExec, hPost⟩ := hRun q hDom
    have hSpec := spec_and_behaviorV2_of_exec_eq hExec
    refine ⟨fun _ => hSpec.2.2.1, ?_, ?_, ?_⟩
    · intro r m ⟨out, hBehOut, hMap⟩
      have hEq := (hSpec.2.2.2 _ rfl).2 out hBehOut
      subst hEq
      injection hMap with hR hM
      subst hR hM
      exact ⟨hRetVal, hPost⟩
    · intro m ⟨out, hBehOut, hMap⟩
      have hEq := (hSpec.2.2.2 _ rfl).2 out hBehOut
      subst hEq
      cases hMap
    · intro m ⟨out, hBehOut, hMap⟩
      have hEq := (hSpec.2.2.2 _ rfl).2 out hBehOut
      subst hEq
      cases hMap

/-! ## Non-Vacuity Witnesses -/

private def sampleAlloc0 : Allocation :=
  { allocId := 1, alignLog2 := 0, mutability := .shared, bytes := [.init 0],
    live := true }

private def sampleAlloc1 : Allocation :=
  { allocId := 2, alignLog2 := 0, mutability := .shared, bytes := [.init 0],
    live := true }

private def sampleQuery1 : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩], callerMem := ⟨[sampleAlloc0]⟩ }

private def sampleQuery2 : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩, .ptr ⟨some 2, 0, .isize⟩],
    callerMem := ⟨[sampleAlloc0, sampleAlloc1]⟩ }

/-! ## Body 0 (`Order::clone`) and Body 3 (`CastType::clone`) -/

private theorem order_check (i : Nat) (hi : i < 2) :
    checkValV2 (.enumVal orderEnumTy i) (.enum orderEnumTy) = true :=
  match i, hi with
  | 0, _ => by decide
  | 1, _ => by decide
  | n + 2, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 n))

private theorem castType_check (i : Nat) (hi : i < 2) :
    checkValV2 (.enumVal castTypeEnumTy i) (.enum castTypeEnumTy) = true :=
  match i, hi with
  | 0, _ => by decide
  | 1, _ => by decide
  | n + 2, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 n))

private theorem clone_exec {defId : DefId} {body : Body} {ety : EnumTy}
    (hBody :
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hParams : (body.locals.drop 1).take body.argumentCount =
      [.ref .shared (.enum ety)])
    (hLay : layoutOfTyV2 (.enum ety) = some ⟨1, 0⟩)
    (hLay1 : layoutOfTy (.enum ety) = some ⟨1, 0⟩)
    (hTag : ety.tagRepr = .scalar .i8 false)
    (hInit : ∀ v : Val, initLocalsLoop body [v] 0 body.locals =
      [.immediate none, .immediate (some v)])
    (hStep1 : ∀ (aid : AllocId) (off : UInt64) (w : IntWidth) (i : Nat)
      (cm : CallerMemory) (m : MemoryState),
      loadIndirectV2 m (.enum ety) ⟨aid, off.toNat⟩ =
        .ok (some (.enumVal ety i)) →
      i < ety.discriminants.length →
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0
          [.immediate none, .immediate (some (.ptr ⟨some aid, off, w⟩))])
          cm m) =
      .step (stateV2 (frameV2 defId 0 1
        [.immediate (some (.enumVal ety i)),
         .immediate (some (.ptr ⟨some aid, off, w⟩))]) cm m))
    (hStep2 : ∀ (aid : AllocId) (off : UInt64) (w : IntWidth) (i : Nat)
      (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 1
          [.immediate (some (.enumVal ety i)),
           .immediate (some (.ptr ⟨some aid, off, w⟩))]) cm m) =
      .done (.returned ⟨.enumVal ety i,
        extractReturnMemoryV2 cm m
          [.immediate (some (.enumVal ety i)),
           .immediate (some (.ptr ⟨some aid, off, w⟩))]⟩))
    (q : Query) (hValid : ValidEntryArgsV2 body q) :
    ∃ (aid : AllocId) (off : UInt64) (w : IntWidth) (i : Nat),
      q.args = [.ptr ⟨some aid, off, w⟩] ∧
      i < ety.discriminants.length ∧
      loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.enum ety)
        ⟨aid, off.toNat⟩ = .ok (some (.enumVal ety i)) ∧
      execProgV2 (entryProgForBody Captured.program defId) 2 q
        (fun o => o = .returned ⟨.enumVal ety i, q.callerMem⟩) := by
  let ⟨self, hArgs⟩ := single_arg_of_valid hParams hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hRefs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [.ref .shared (.enum ety)] [self] = true := by
    have h : refsValidInMemList (entryMemoryWithCaller q.callerMem)
        ((body.locals.drop 1).take body.argumentCount) q.args = true :=
      hValid.2.2.1
    rw [hParams, hArgs] at h
    exact h
  let ⟨aid, off, w, v0, hSelf, hLoad⟩ := enum_ref_load hLay
    (refValid_of_single hRefs)
  let ⟨i, hV0, hi⟩ := enum_load_shape hLay hLay1 hTag hLoad
  subst hV0
  subst hSelf
  refine ⟨aid, off, w, i, hArgs, hi, hLoad, ?_⟩
  let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
  have hInitState :
      initStateV2 (entryProgForBody Captured.program defId) q =
      .ok (stateV2 (frameV2 defId 0 0
        [.immediate none, .immediate (some (.ptr ⟨some aid, off, w⟩))])
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    have hNoRaw : tyListHasRawPtrV2
        ((body.locals.drop 1).take body.argumentCount) = false := by
      rw [hParams]
      rfl
    have h := ctx.initStateV2_ok_frameV2 hBody hAdm hValid hNoRaw
    rw [hArgs, hInit] at h
    exact h
  unfold execProgV2
  rw [hInitState]
  apply execOutcomeStateV2_step (hStep1 aid off w i _ _ hLoad hi)
  exact execOutcomeStateV2_done (hStep2 aid off w i _ _)
    (by rw [extractReturnMemoryV2_entryMemory,
      extractCallerMemory_entry q.callerMem hCM])

private theorem body0_entry :
    BodySatisfiesEntry MirProfileV2 Captured.program 0 Spec.specs.gaps
      Captured.body_0
      { identity := Spec.fn0_id, sig := Spec.fn0_sig,
        contract := Spec.fn0_contract } := by
  refine satisfies_of_execV2 (fuel := 2) rfl (by decide) (by decide) ?_ ?_ ?_
    rfl
  · intro g hg
    rw [show mirProfileV2RequiredGaps Captured.body_0 =
      [.callerMemoryThreadIsolation "mir_profile_v2"] from rfl] at hg
    cases hg with
    | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | tail _ hNil => cases hNil
  · intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    let ⟨aid, off, w, i, hArgs, hi, hLoad, hExec⟩ :=
      clone_exec (defId := 0) (body := Captured.body_0) (ety := orderEnumTy)
        rfl (by decide) rfl rfl rfl rfl (fun _ => rfl)
        (fun _ _ _ i' _ _ hL hi' => evalStepV2_assign_local rfl rfl rfl rfl
          (evalRvalueV2_use_copy_of_read
            (readPlaceV2_deref_enum rfl rfl rfl hL) (by decide))
          (writePlaceDestV2_immediate_ok (order_check i' hi') rfl rfl))
        (fun _ _ _ _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl)
        q hValid
    refine ⟨.enumVal orderEnumTy i, ?_, hExec, ?_⟩
    · dsimp only [ValidMirReturnValV2, Captured.body_0,
        Trusted.MirSemantics.getElem?]
      exact ⟨order_check i hi, hCM, rfl, rfl, rfl⟩
    · unfold Spec.fn0_contract Spec.fn0_post Spec.specArg
      dsimp only
      rw [hArgs]
      dsimp only [Trusted.MirSemantics.getElem?]
      have hDeref := specDerefV2_of_load w hLoad
      rcases lt_two_cases hi with rfl | rfl
      · refine ⟨.BigEndian, ?_, .enumVal orderEnumTy 0, hDeref,
          .BigEndian, ?_, rfl⟩
        · unfold ModelView.decodeAt
          rw [show checkValV2 (.enumVal orderEnumTy 0)
            Spec.view_byteorder_C_Order.ty = true by decide]
          rfl
        · unfold ModelView.decodeAt
          rw [show checkValV2 (.enumVal orderEnumTy 0)
            Spec.view_byteorder_C_Order.ty = true by decide]
          rfl
      · refine ⟨.LittleEndian, ?_, .enumVal orderEnumTy 1, hDeref,
          .LittleEndian, ?_, rfl⟩
        · unfold ModelView.decodeAt
          rw [show checkValV2 (.enumVal orderEnumTy 1)
            Spec.view_byteorder_C_Order.ty = true by decide]
          rfl
        · unfold ModelView.decodeAt
          rw [show checkValV2 (.enumVal orderEnumTy 1)
            Spec.view_byteorder_C_Order.ty = true by decide]
          rfl
  · refine Or.inl ⟨sampleQuery1, ⟨by decide, by decide, by decide, by decide⟩,
      ⟨fun h => Bool.noConfusion h, trivial⟩⟩

private theorem body3_entry :
    BodySatisfiesEntry MirProfileV2 Captured.program 3 Spec.specs.gaps
      Captured.body_3
      { identity := Spec.fn3_id, sig := Spec.fn3_sig,
        contract := Spec.fn3_contract } := by
  refine satisfies_of_execV2 (fuel := 2) rfl (by decide) (by decide) ?_ ?_ ?_
    rfl
  · intro g hg
    rw [show mirProfileV2RequiredGaps Captured.body_3 =
      [.callerMemoryThreadIsolation "mir_profile_v2"] from rfl] at hg
    cases hg with
    | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | tail _ hNil => cases hNil
  · intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    let ⟨aid, off, w, i, hArgs, hi, hLoad, hExec⟩ :=
      clone_exec (defId := 3) (body := Captured.body_3) (ety := castTypeEnumTy)
        rfl (by decide) rfl rfl rfl rfl (fun _ => rfl)
        (fun _ _ _ i' _ _ hL hi' => evalStepV2_assign_local rfl rfl rfl rfl
          (evalRvalueV2_use_copy_of_read
            (readPlaceV2_deref_enum rfl rfl rfl hL) (by decide))
          (writePlaceDestV2_immediate_ok (castType_check i' hi') rfl rfl))
        (fun _ _ _ _ _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl)
        q hValid
    refine ⟨.enumVal castTypeEnumTy i, ?_, hExec, ?_⟩
    · dsimp only [ValidMirReturnValV2, Captured.body_3,
        Trusted.MirSemantics.getElem?]
      exact ⟨castType_check i hi, hCM, rfl, rfl, rfl⟩
    · unfold Spec.fn3_contract Spec.fn3_post Spec.specArg
      dsimp only
      rw [hArgs]
      dsimp only [Trusted.MirSemantics.getElem?]
      have hDeref := specDerefV2_of_load w hLoad
      rcases lt_two_cases hi with rfl | rfl
      · refine ⟨.Prefix, ?_, .enumVal castTypeEnumTy 0, hDeref,
          .Prefix, ?_, rfl⟩
        · unfold ModelView.decodeAt
          rw [show checkValV2 (.enumVal castTypeEnumTy 0)
            Spec.view_layout_C_CastType.ty = true by decide]
          rfl
        · unfold ModelView.decodeAt
          rw [show checkValV2 (.enumVal castTypeEnumTy 0)
            Spec.view_layout_C_CastType.ty = true by decide]
          rfl
      · refine ⟨.Suffix, ?_, .enumVal castTypeEnumTy 1, hDeref,
          .Suffix, ?_, rfl⟩
        · unfold ModelView.decodeAt
          rw [show checkValV2 (.enumVal castTypeEnumTy 1)
            Spec.view_layout_C_CastType.ty = true by decide]
          rfl
        · unfold ModelView.decodeAt
          rw [show checkValV2 (.enumVal castTypeEnumTy 1)
            Spec.view_layout_C_CastType.ty = true by decide]
          rfl
  · refine Or.inl ⟨sampleQuery1, ⟨by decide, by decide, by decide, by decide⟩,
      ⟨fun h => Bool.noConfusion h, trivial⟩⟩

/-! ## Body 1 (`Order::assert_fields_are_eq`) -/

private theorem body1_entry :
    BodySatisfiesEntry MirProfileV2 Captured.program 1 Spec.specs.gaps
      Captured.body_1
      { identity := Spec.fn1_id, sig := Spec.fn1_sig,
        contract := Spec.fn1_contract } := by
  refine satisfies_of_execV2 (fuel := 2) rfl (by decide) (by decide) ?_ ?_ ?_
    rfl
  · intro g hg
    rw [show mirProfileV2RequiredGaps Captured.body_1 =
      [.callerMemoryThreadIsolation "mir_profile_v2"] from rfl] at hg
    cases hg with
    | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | tail _ hNil => cases hNil
  · intro q hValid
    let ⟨v, hArgs⟩ := single_arg_of_valid
      (t := .ref .shared (.enum orderEnumTy)) rfl hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    refine ⟨.unit, ⟨rfl, hCM, rfl, rfl, rfl⟩, ?_, trivial⟩
    let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
    have hInitState :
        initStateV2 (entryProgForBody Captured.program 1) q =
        .ok (stateV2 (frameV2 1 0 0
          [.immediate (some .unit), .immediate (some v)])
          q.callerMem (entryMemoryWithCaller q.callerMem)) := by
      have h := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid
      rw [hArgs] at h
      exact h
    unfold execProgV2
    rw [hInitState]
    apply execOutcomeStateV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok rfl rfl rfl))
    exact execOutcomeStateV2_done
      (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (by rw [extractReturnMemoryV2_entryMemory,
        extractCallerMemory_entry q.callerMem hCM])
  · refine Or.inl ⟨sampleQuery1, ⟨by decide, by decide, by decide, by decide⟩,
      ⟨fun h => Bool.noConfusion h, trivial⟩⟩

/-! ## Body 2 (`Order::eq`) -/

private theorem evalRvalueV2_discr_deref_order {bodyLocals : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {lid : LocalId} {aid : AllocId}
    {off : UInt64} {w : IntWidth} {i : Nat}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (.ref .shared (.enum orderEnumTy)))
    (hSlot : Trusted.MirSemantics.getElem? l lid =
      some (.immediate (some (.ptr ⟨some aid, off, w⟩))))
    (hLoad : loadIndirectV2 m (.enum orderEnumTy) ⟨aid, off.toNat⟩ =
      .ok (some (.enumVal orderEnumTy i)))
    (hi : i < 2) :
    evalRvalueV2 bodyLocals l m (.int .isize true)
      (.discriminant ⟨lid, [.deref]⟩) =
      .ok (.scalar ⟨.isize, true, truncateBits .isize (BitVec.ofNat 128 i)⟩,
        l, m) := by
  unfold evalRvalueV2
  dsimp only
  rw [ite_bool_true (b := !([.deref] : List ProjectionElem).isEmpty) rfl,
    readPlaceV2_deref_enum rfl hTy hSlot hLoad]
  dsimp only
  rw [ite_bool_false (b := !MirTy.beq (.int .isize true)
    (.int orderEnumTy.discrWidth orderEnumTy.discrSigned)) rfl]
  cases i with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))

private theorem discr_check {i : Nat} (hi : i < 2) :
    checkValV2
      (.scalar ⟨.isize, true, truncateBits .isize (BitVec.ofNat 128 i)⟩)
      (.int .isize true) = true := by
  cases i with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 2 k))

private theorem evalRvalueV2_eq_discr {m : MemoryState} {pa pb : Val}
    {s4 s6 : LocalSlot} {i j : Nat} (hi : i < 2) (hj : j < 2) :
    evalRvalueV2 Captured.body_2.locals
      [.immediate none, .immediate (some pa), .immediate (some pb),
       .immediate (some (.scalar ⟨.isize, true,
         truncateBits .isize (BitVec.ofNat 128 i)⟩)),
       s4,
       .immediate (some (.scalar ⟨.isize, true,
         truncateBits .isize (BitVec.ofNat 128 j)⟩)),
       s6,
       .immediate (some (.scalar ⟨.isize, true,
         truncateBits .isize (BitVec.ofNat 128 i)⟩)),
       .immediate (some (.scalar ⟨.isize, true,
         truncateBits .isize (BitVec.ofNat 128 j)⟩))]
      m .bool (.binaryOp .eq (.move ⟨7, []⟩) (.move ⟨8, []⟩)) =
    .ok (.bool (Nat.beq i j),
      [.immediate none, .immediate (some pa), .immediate (some pb),
       .immediate (some (.scalar ⟨.isize, true,
         truncateBits .isize (BitVec.ofNat 128 i)⟩)),
       s4,
       .immediate (some (.scalar ⟨.isize, true,
         truncateBits .isize (BitVec.ofNat 128 j)⟩)),
       s6, .immediate none, .immediate none], m) := by
  rcases lt_two_cases hi with rfl | rfl <;>
    rcases lt_two_cases hj with rfl | rfl <;> rfl

private theorem body2_exec (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    ∃ (aid1 : AllocId) (off1 : UInt64) (w1 : IntWidth)
      (aid2 : AllocId) (off2 : UInt64) (w2 : IntWidth) (i j : Nat),
      q.args = [.ptr ⟨some aid1, off1, w1⟩, .ptr ⟨some aid2, off2, w2⟩] ∧
      i < 2 ∧ j < 2 ∧
      loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.enum orderEnumTy)
        ⟨aid1, off1.toNat⟩ = .ok (some (.enumVal orderEnumTy i)) ∧
      loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.enum orderEnumTy)
        ⟨aid2, off2.toNat⟩ = .ok (some (.enumVal orderEnumTy j)) ∧
      execProgV2 (entryProgForBody Captured.program 2) 24 q
        (fun o => o = .returned ⟨.bool (Nat.beq i j), q.callerMem⟩) := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hMatch : checkArgsMatchV2 q.args
      [.ref .shared (.enum orderEnumTy),
       .ref .shared (.enum orderEnumTy)] = true := hValid.2.1
  let ⟨a, b, hArgs, hCa, hCb⟩ := checkArgsMatchV2_pair_inv hMatch
  have hRefs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [.ref .shared (.enum orderEnumTy),
       .ref .shared (.enum orderEnumTy)] [a, b] = true := by
    have h : refsValidInMemList (entryMemoryWithCaller q.callerMem)
        ((Captured.body_2.locals.drop 1).take Captured.body_2.argumentCount)
        q.args = true := hValid.2.2.1
    rw [hArgs] at h
    exact h
  let ⟨hRa, hRb⟩ := refValid_of_pair hRefs
  let ⟨aid1, off1, w1, v1, hA, hLoad1⟩ := enum_ref_load rfl hRa
  let ⟨aid2, off2, w2, v2, hB, hLoad2⟩ := enum_ref_load rfl hRb
  let ⟨i, hV1, hi⟩ := enum_load_shape rfl rfl rfl hLoad1
  let ⟨j, hV2, hj⟩ := enum_load_shape rfl rfl rfl hLoad2
  subst hV1; subst hV2; subst hA; subst hB
  refine ⟨aid1, off1, w1, aid2, off2, w2, i, j, hArgs, hi, hj, hLoad1,
    hLoad2, ?_⟩
  have hInit :
      initStateV2 (entryProgForBody Captured.program 2) q =
      .ok (stateV2 (frameV2 2 0 0
        [.immediate none, .immediate (some (.ptr ⟨some aid1, off1, w1⟩)),
         .immediate (some (.ptr ⟨some aid2, off2, w2⟩)),
         .dead, .dead, .dead, .dead, .dead, .dead])
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    have h := (⟨Captured.program, 2, Captured.body_2⟩ : BodyCtx)
      |>.initStateV2_ok_frameV2 rfl (by decide) hValid
    rw [hArgs] at h
    exact h
  unfold execProgV2
  rw [hInit]
  have hStepsTo : ∀ i' j' : Nat, i' < 2 → j' < 2 →
      loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.enum orderEnumTy)
        ⟨aid1, off1.toNat⟩ = .ok (some (.enumVal orderEnumTy i')) →
      loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.enum orderEnumTy)
        ⟨aid2, off2.toNat⟩ = .ok (some (.enumVal orderEnumTy j')) →
      execOutcomeStateV2 (entryProgForBody Captured.program 2)
        (fun o => o = .returned ⟨.bool (Nat.beq i' j'), q.callerMem⟩)
        (fun _ => False) 24
        (stateV2 (frameV2 2 0 0
          [.immediate none, .immediate (some (.ptr ⟨some aid1, off1, w1⟩)),
           .immediate (some (.ptr ⟨some aid2, off2, w2⟩)),
           .dead, .dead, .dead, .dead, .dead, .dead])
          q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    intro i' j' hi' hj' hL1 hL2
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hRa)
      (writePlaceDestV2_immediate_ok hCa rfl rfl)); try dsimp only
    apply execOutcomeStateV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_discr_deref_order rfl rfl hL1 hi')
      (writePlaceDestV2_immediate_ok (discr_check hi') rfl rfl)); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hRb)
      (writePlaceDestV2_immediate_ok hCb rfl rfl)); try dsimp only
    apply execOutcomeStateV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_discr_deref_order rfl rfl hL2 hj')
      (writePlaceDestV2_immediate_ok (discr_check hj') rfl rfl)); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (discr_check hi') rfl rfl)); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (discr_check hj') rfl rfl)); try dsimp only
    apply execOutcomeStateV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_eq_discr hi' hj')
      (writePlaceDestV2_immediate_ok rfl rfl rfl)); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    apply execOutcomeStateV2_step (by rfl); try dsimp only
    exact execOutcomeStateV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl)
      (by rw [extractReturnMemoryV2_entryMemory,
        extractCallerMemory_entry q.callerMem hCM])
  exact hStepsTo i j hi hj hLoad1 hLoad2

private theorem order_decode_zero (cm : CallerMemory) :
    ModelView.decodeAt Spec.view_byteorder_C_Order (.enumVal orderEnumTy 0)
      cm = some .BigEndian := by
  unfold ModelView.decodeAt
  rw [show checkValV2 (.enumVal orderEnumTy 0)
    Spec.view_byteorder_C_Order.ty = true by decide]
  rfl

private theorem order_decode_one (cm : CallerMemory) :
    ModelView.decodeAt Spec.view_byteorder_C_Order (.enumVal orderEnumTy 1)
      cm = some .LittleEndian := by
  unfold ModelView.decodeAt
  rw [show checkValV2 (.enumVal orderEnumTy 1)
    Spec.view_byteorder_C_Order.ty = true by decide]
  rfl

private theorem body2_entry :
    BodySatisfiesEntry MirProfileV2 Captured.program 2 Spec.specs.gaps
      Captured.body_2
      { identity := Spec.fn2_id, sig := Spec.fn2_sig,
        contract := Spec.fn2_contract } := by
  refine satisfies_of_execV2 (fuel := 24) rfl (by decide) (by decide) ?_ ?_ ?_
    rfl
  · intro g hg
    rw [show mirProfileV2RequiredGaps Captured.body_2 =
      [.callerMemoryThreadIsolation "mir_profile_v2"] from rfl] at hg
    cases hg with
    | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | tail _ hNil => cases hNil
  · intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    let ⟨aid1, off1, w1, aid2, off2, w2, i, j, hArgs, hi, hj, hL1, hL2,
      hExec⟩ := body2_exec q hValid
    refine ⟨.bool (Nat.beq i j), ?_, hExec, ?_⟩
    · dsimp only [ValidMirReturnValV2, Captured.body_2,
        Trusted.MirSemantics.getElem?]
      exact ⟨rfl, hCM, rfl, rfl, rfl⟩
    · unfold Spec.fn2_contract Spec.fn2_post Spec.specArg Spec.specBool
      dsimp only
      rw [hArgs]
      dsimp only [Trusted.MirSemantics.getElem?]
      have hD1 := specDerefV2_of_load w1 hL1
      have hD2 := specDerefV2_of_load w2 hL2
      rcases lt_two_cases hi with rfl | rfl <;>
        rcases lt_two_cases hj with rfl | rfl
      · exact ⟨fun _ => ⟨_, hD1, .BigEndian, order_decode_zero _,
          _, hD2, .BigEndian, order_decode_zero _, rfl⟩, fun _ => rfl⟩
      · exact ⟨fun h => Bool.noConfusion h, fun hAll =>
          Spec.Model_byteorder_C_Order.noConfusion
            (hAll _ hD1 _ (order_decode_zero _) _ hD2 _ (order_decode_one _))⟩
      · exact ⟨fun h => Bool.noConfusion h, fun hAll =>
          Spec.Model_byteorder_C_Order.noConfusion
            (hAll _ hD1 _ (order_decode_one _) _ hD2 _ (order_decode_zero _))⟩
      · exact ⟨fun _ => ⟨_, hD1, .LittleEndian, order_decode_one _,
          _, hD2, .LittleEndian, order_decode_one _, rfl⟩, fun _ => rfl⟩
  · refine Or.inl ⟨sampleQuery2, ⟨by decide, by decide, by decide, by decide⟩,
      ⟨fun h => Bool.noConfusion h, trivial⟩⟩

/-! ## Top-Level Envelope Claim (`UnitMirEnvelopeTheorem`) -/

private theorem gaps_sub_downstream :
    ∀ g, g ∈ defaultMirDownstreamGaps → g ∈ Spec.specs.gaps := by
  intro g hMem
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hMem))

theorem verify : Expected.claim := by
  have hMod : mirEnvelopeModel Captured.program = MirProfileV2 := rfl
  dsimp only [Expected.claim, UnitMirEnvelopeTheorem, MirEnvelopeHolds]
  rw [hMod]
  dsimp only [EnvelopeTheorem, mkEnvelope, AllSpecLaws,
    NoDupStrings, List.map, List.append, Spec.specs]
  refine ⟨rfl, (fun _ => List.Mem.head _),
    ⟨⟨nonEmpty_profile_v2_id, by decide, ?_, by decide,
        (fun _ => List.Mem.head _),
        ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩,
        ?_, gaps_sub_downstream⟩,
      ?_, ?_, ?_, (fun _ h => by cases h),
      (fun _ h => by cases h), ?_⟩,
    ⟨law_bigEndian, law_order, law_allocError, law_castType, trivial⟩,
    trivial⟩
  · intro defId b hGet
    match defId, hGet with
    | 0, h => cases (h : some Captured.body_0 = some b); decide
    | 1, h => cases (h : some Captured.body_1 = some b); decide
    | 2, h => cases (h : some Captured.body_2 = some b); decide
    | 3, h => cases (h : some Captured.body_3 = some b); decide
    | _ + 4, h => nomatch (h : (none : Option Body) = some b)
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, absurd_mem_nil⟩
      | tail _ hNil => cases hNil
  · intro _ _
    exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
  · refine ⟨by decide, ?_, ⟨by decide, ?_, ⟨by decide, ?_,
      ⟨by decide, absurd_mem_nil, trivial⟩⟩⟩⟩
    · intro t hMem
      cases hMem with
      | head => decide
      | tail _ h1 =>
        cases h1 with
        | head => decide
        | tail _ h2 =>
          cases h2 with
          | head => decide
          | tail _ hNil => cases hNil
    · intro t hMem
      cases hMem with
      | head => decide
      | tail _ h1 =>
        cases h1 with
        | head => decide
        | tail _ hNil => cases hNil
    · intro t hMem
      cases hMem with
      | head => decide
      | tail _ hNil => cases hNil
  · intro e hMem
    cases hMem with
    | head => exact ⟨0, Captured.body_0, rfl, body0_entry⟩
    | tail _ h1 =>
      cases h1 with
      | head => exact ⟨1, Captured.body_1, rfl, body1_entry⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨2, Captured.body_2, rfl, body2_entry⟩
        | tail _ h3 =>
          cases h3 with
          | head => exact ⟨3, Captured.body_3, rfl, body3_entry⟩
          | tail _ hNil => cases hNil
  · intro defId b hGet
    match defId, hGet with
    | 0, h =>
      cases (h : some Captured.body_0 = some b)
      exact List.Mem.head _
    | 1, h =>
      cases (h : some Captured.body_1 = some b)
      exact List.Mem.tail _ (List.Mem.head _)
    | 2, h =>
      cases (h : some Captured.body_2 = some b)
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | 3, h =>
      cases (h : some Captured.body_3 = some b)
      exact List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    | _ + 4, h => nomatch (h : (none : Option Body) = some b)

end Proof
