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
import Expected
import Anneal.MirWp.V2StepShield
import Anneal.Framework

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.MirWp Anneal.Framework

/-! ## Shared `[u8]` Slice Decoder & Mutable Frame Helpers -/

private noncomputable def u8AllocByteInt : AllocByte → Int
  | .init b _ =>
    decodeScalar
      { width := .i8, signed := false, bits := BitVec.ofNat 128 b.toNat }
  | .uninit => 0

private theorem list_drop_eq_cons_of_lt {α : Type} :
    ∀ (off : Nat) (bs : List α),
      off < bs.length →
      ∃ hd, bs.drop off = hd :: bs.drop (off + 1)
  | 0, [], h => absurd h (Nat.not_lt_zero _)
  | 0, x :: _, _ => ⟨x, rfl⟩
  | _ + 1, [], h => absurd h (Nat.not_lt_zero _)
  | o + 1, _ :: xs, h =>
    list_drop_eq_cons_of_lt o xs (Nat.lt_of_succ_lt_succ h)

private theorem nat_mod_one (x : Nat) : Nat.mod x 1 = 0 :=
  Nat.mod_one x

private theorem loadIndirectV2_u8_ok {cm : CallerMemory} {aid : AllocId}
    {a : Allocation} {off : Nat} {b : UInt8} {prov : Option AllocId}
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLive : a.live = true)
    (hLt : off < a.bytes.length)
    (hDrop : a.bytes.drop off = .init b prov :: a.bytes.drop (off + 1)) :
    loadIndirectV2 (entryMemoryWithCaller cm) (.int .i8 false)
      { allocId := aid, offset := off } =
      .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) := by
  let pl : MemPlace := { allocId := aid, offset := off }
  have hRead : readBytes (entryMemoryWithCaller cm) pl 1 0 =
      .ok [AllocByte.init b prov] := by
    have hRB := readBytes_ok_of_alloc (place := pl) (size := 1) (alignLog2 := 0)
      hFind hLive (Nat.ble_eq_true_of_le hLt) (isAligned_zero a pl.offset)
    dsimp only [pl] at hRB
    rw [hDrop] at hRB
    exact hRB
  have hConst : evalConstLit (.int .i8 false)
      (.scalar (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian [b]))) =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) := by
    have hDecU : decodeUInt profileV2TargetEndian [b] = b.toNat := by
      change b.toNat + 256 * 0 = b.toNat
      rw [Nat.mul_zero, Nat.add_zero]
    have hTr : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
        BitVec.ofNat 128 b.toNat :=
      truncateBits_ofNat_of_lt .i8 b.toBitVec.isLt
    have hBne :
        (truncateBits .i8 (BitVec.ofNat 128 b.toNat) !=
          BitVec.ofNat 128 b.toNat) = false := by
      rw [hTr, bne_self_eq_false]
    rw [hDecU]
    unfold evalConstLit
    dsimp only
    rw [ite_bool_false hBne, hTr]
  have hDecV : decodeValV2 profileV2TargetEndian (.int .i8 false)
      [AllocByte.init b prov] =
      .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) := by
    change (match evalConstLit (.int .i8 false)
        (.scalar (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian [b]))) with
      | .ok v => Except.ok (some v)
      | .error k => Except.error k) = _
    exact congrArg
      (fun (r : Except FaultKind Val) =>
        match r with
        | .ok v => Except.ok (some v)
        | .error k => Except.error k)
      hConst
  change (match readBytes (entryMemoryWithCaller cm) pl 1 0 with
    | .error k => Except.error k
    | .ok bytes => decodeValV2 profileV2TargetEndian (.int .i8 false) bytes) = _
  exact (congrArg
    (fun (r : Except FaultKind (List AllocByte)) =>
      match r with
      | .error k => Except.error k
      | .ok bytes => decodeValV2 profileV2TargetEndian (.int .i8 false) bytes)
    hRead).trans hDecV

private theorem specDecodeInt_u8_ok (b : UInt8) (prov : Option AllocId)
    (cm : CallerMemory) :
    Spec.specDecodeInt .i8 false
      (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) cm =
      some (u8AllocByteInt (.init b prov)) := by
  unfold Spec.specDecodeInt checkValV2
  have hTr : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
      BitVec.ofNat 128 b.toNat :=
    truncateBits_ofNat_of_lt .i8 b.toBitVec.isLt
  have hCv : checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
      (.int .i8 false) = true := by
    rw [← hTr]
    exact checkVal_scalar_truncateBits .i8 false _
  rw [hCv, ite_bool_true rfl]
  rfl

private theorem nat_rec_u8_slice {cm : CallerMemory} {aid : AllocId}
    {a : Allocation}
    (step : Nat → (Nat → Option (List Int)) → Nat → Option (List Int))
    (hStep : ∀ (m : Nat) (ih : Nat → Option (List Int)) (curOff : Nat)
        (b : UInt8) (prov : Option AllocId),
      loadIndirectV2 (entryMemoryWithCaller cm) (.int .i8 false)
        { allocId := aid, offset := curOff } =
        .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) →
      step m ih curOff =
        match ih (curOff + 1) with
        | some xs => some (u8AllocByteInt (.init b prov) :: xs)
        | none => none)
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLive : a.live = true) :
    ∀ (n curOff : Nat),
      curOff + n ≤ a.bytes.length →
      isSliceAllInit ((a.bytes.drop curOff).take n) = true →
      @Nat.rec (fun _ => Nat → Option (List Int)) (fun _ => some []) step
        n curOff =
        some (((a.bytes.drop curOff).take n).map u8AllocByteInt) := by
  intro n
  induction n with
  | zero =>
    intro curOff _ _
    rfl
  | succ k ih =>
    intro curOff hBnd hInit
    have hLt : curOff < a.bytes.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) hBnd
    have hBndNext : (curOff + 1) + k ≤ a.bytes.length := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
      exact hBnd
    let ⟨hd, hDrop⟩ := list_drop_eq_cons_of_lt curOff a.bytes hLt
    rw [hDrop] at hInit ⊢
    dsimp only [List.take] at hInit ⊢
    cases hd with
    | uninit => cases hInit
    | init b prov =>
      dsimp only [isSliceAllInit] at hInit
      have hLoad := loadIndirectV2_u8_ok hFind hLive hLt hDrop
      have hIH := ih (curOff + 1) hBndNext hInit
      change step k
        (@Nat.rec (fun _ => Nat → Option (List Int)) (fun _ => some []) step k)
        curOff = _
      rw [hStep _ _ _ b prov hLoad, hIH]
      rfl

private theorem if_bool_true {α : Type} {c : Bool} {t e : α}
    (hc : c = true) : (if c = true then t else e) = t := by
  subst hc; rfl

private theorem if_bool_false {α : Type} {c : Bool} {t e : α}
    (hc : c = false) : (if c = true then t else e) = e := by
  subst hc; rfl

private theorem specDecodeSlice_u8_exists {cm : CallerMemory} {isMut : Bool}
    {ptr : PtrVal} {len : UInt64}
    (hCheck : sliceFromRawPartsCheck (entryMemoryWithCaller cm) isMut 1 0
      ptr len = .ok (.slicePtr ptr len)) :
    ∃ bs : List Int,
      Spec.specDecodeSlice (.int .i8 false)
        (Spec.specDecodeInt .i8 false)
        (.slicePtr ptr len) cm = some bs := by
  have hLay : layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ := rfl
  cases ptr with
  | mk ptrAid ptrOff ptrW =>
    cases ptrAid with
    | none =>
      have ⟨hNz, hLen0⟩ := (sliceFromRawPartsCheck_u8_inv hCheck).2.2.1 rfl
      refine ⟨[], ?_⟩
      unfold Spec.specDecodeSlice
      cases hL0 : layoutOfTyV2 (.int .i8 false) with
      | none => rw [hL0] at hLay; nomatch hLay
      | some ly =>
        injection (hLay.symm.trans hL0) with hLy
        subst hLy
        dsimp only
        have hBeqOff : Nat.beq ptrOff.toNat 0 = false := by
          cases hB : Nat.beq ptrOff.toNat 0 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true hB) hNz
        have hOuter :
            (!Nat.beq ptrOff.toNat 0 &&
              Nat.beq (Nat.mod ptrOff.toNat 1) 0) = true := by
          rw [hBeqOff, nat_mod_one]
          rfl
        have hInner : Nat.beq len.toNat 0 = true := by
          rw [hLen0]
          rfl
        exact (if_bool_true hOuter).trans (if_bool_true hInner)
    | some aid =>
      let ⟨a, hFind, hLive, hBnd, _, hInit⟩ :=
        (sliceFromRawPartsCheck_u8_inv hCheck).2.2.2 aid rfl
      refine ⟨((a.bytes.drop ptrOff.toNat).take len.toNat).map u8AllocByteInt,
        ?_⟩
      dsimp only at hBnd hInit
      unfold Spec.specDecodeSlice
      cases hL0 : layoutOfTyV2 (.int .i8 false) with
      | none => rw [hL0] at hLay; nomatch hLay
      | some ly =>
        injection (hLay.symm.trans hL0) with hLy
        subst hLy
        dsimp only
        generalize len.toNat = n at hBnd hInit ⊢
        cases n with
        | zero =>
          have hNotAl : (!isAligned a ptrOff.toNat 0) = false := by
            unfold isAligned
            change (!(Nat.ble 0 a.alignLog2 &&
              (Nat.mod ptrOff.toNat 1).beq 0)) = false
            rw [Nat.ble_eq_true_of_le (Nat.zero_le _), nat_mod_one]
            rfl
          have hRB0 : readBytes (entryMemoryWithCaller cm)
              { allocId := aid, offset := ptrOff.toNat } 0 0 = .ok [] := by
            unfold readBytes
            cases hF :
                findAllocation aid (entryMemoryWithCaller cm).allocations with
            | none => rw [hF] at hFind; nomatch hFind
            | some a' =>
              injection (hFind.symm.trans hF) with hEq
              subst hEq
              dsimp only
              exact if_bool_false hNotAl
          refine (if_bool_true rfl).trans ?_
          cases hR : readBytes (entryMemoryWithCaller cm)
              { allocId := aid, offset := ptrOff.toNat } 0 0 with
          | error e => rw [hR] at hRB0; nomatch hRB0
          | ok _ => rfl
        | succ k =>
          refine (if_bool_false rfl).trans ?_
          generalize k + 1 = m at hBnd hInit ⊢
          refine nat_rec_u8_slice _ ?_ hFind hLive m ptrOff.toNat hBnd hInit
          intro _ ih curOff b prov hLoad
          cases hL :
              loadIndirectV2 (entryMemoryWithCaller cm) (.int .i8 false)
                { allocId := aid, offset := curOff } with
          | error e => rw [hL] at hLoad; nomatch hLoad
          | ok opt =>
            injection (hLoad.symm.trans hL) with hOpt
            subst hOpt
            dsimp only
            cases hD : Spec.specDecodeInt .i8 false
                (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) cm with
            | none =>
              rw [specDecodeInt_u8_ok b prov cm] at hD
              nomatch hD
            | some x =>
              injection (hD.symm.trans (specDecodeInt_u8_ok b prov cm)) with hX
              subst hX
              cases ih (curOff + 1) <;> rfl

private theorem specSpansContained_refl :
    ∀ (s : List Spec.SpecByteSpan), Spec.specSpansContained s s
  | [] => fun _ _ _ hMem => by cases hMem
  | (sa, so, sl) :: rest => by
    intro aid off len hMem k hk
    cases hMem with
    | head =>
      unfold Spec.specByteInSpans
      dsimp only
      rw [Nat.beq_refl,
        Nat.ble_eq_true_of_le (Nat.le_add_right so k),
        blt_true_of_lt (Nat.add_lt_add_left hk so)]
      rfl
    | tail _ hTail =>
      have hIH := specSpansContained_refl rest aid off len hTail k hk
      change ((((Nat.beq sa aid && Nat.ble so (off + k)) &&
        Nat.blt (off + k) (so + sl)) ||
        Spec.specByteInSpans rest aid (off + k)) = true)
      rw [hIH]
      cases ((Nat.beq sa aid && Nat.ble so (off + k)) &&
        Nat.blt (off + k) (so + sl)) <;> rfl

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

/-! ## Per-Body Execution Correctness -/

private def sampleEmptySliceQuery : Query :=
  { args :=
      [.slicePtr { allocId := none, offsetBytes := 1, width := .isize } 0],
    callerMem := ⟨[]⟩ }

private theorem body0_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ ptrAid ptrOff len,
      let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
      q.args = [.slicePtr ptr len] ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared
        (.slice (.int .i8 false)) (.slicePtr ptr len) = .ok () ∧
      execProgV2 (entryProgForBody Captured.program 0) 8 q
        (fun o => o = .returned ⟨.slicePtr ptr len, q.callerMem⟩) := by
  let ⟨ptrAid, ptrOff, len, hArgs, hCM, hRef⟩ :=
    validEntryArgsV2_slice_u8_inv (reqMut := .shared) rfl hValid
  let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
  let m : MemoryState := entryMemoryWithCaller q.callerMem
  refine ⟨ptrAid, ptrOff, len, hArgs, hRef, ?_⟩
  have hQ : q = ⟨[.slicePtr ptr len], q.callerMem⟩ := by
    cases q; dsimp only at hArgs; rw [hArgs]
  have hRV := refsValidInMem_of_refValid hRef
  have hStay : refsStayInCallerMem q.callerMem
      (.ref .shared (.slice (.int .i8 false))) (.slicePtr ptr len) = true :=
    refsStayInCallerMem_of_refValid hRef
  have hExt : extractCallerMemory q.callerMem m = q.callerMem :=
    extractCallerMemory_entry q.callerMem hCM
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  have hInit :
      initStateV2 (entryProgForBody Captured.program 0)
        ⟨[.slicePtr ptr len], q.callerMem⟩ =
      .ok (stateV2 (frameV2 0 0 0
        [.immediate none, .immediate (some (.slicePtr ptr len))])
        q.callerMem m) :=
    ctx.initStateV2_ok_frameV2 rfl (by decide) (by rw [← hQ]; exact hValid)
  rw [hQ]
  unfold execProgV2
  rw [hInit]
  apply execOutcomeStateV2_step (evalStepV2_assign_local (by rfl) (by rfl)
    (by rfl) (by rfl)
    (evalRvalueV2_useRetag_copy_ok (by rfl) (by rfl) (by rfl) hRV)
    (writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)))
  exact execOutcomeStateV2_done (evalStepV2_return_ok (by rfl) (by rfl)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hStay hRV
    spansDisjoint_single) (by rw [extractReturnMemoryV2_entryMemory, hExt])

private theorem body1_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    ∃ ptrAid ptrOff len,
      let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
      q.args = [.slicePtr ptr len] ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared
        (.slice (.int .i8 false)) (.slicePtr ptr len) = .ok () ∧
      execProgV2 (entryProgForBody Captured.program 1) 8 q
        (fun o => o = .returned ⟨.slicePtr ptr len, q.callerMem⟩) := by
  let ⟨ptrAid, ptrOff, len, hArgs, hCM, hRefMut⟩ :=
    validEntryArgsV2_slice_u8_inv (reqMut := .mut) rfl hValid
  let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
  let m : MemoryState := entryMemoryWithCaller q.callerMem
  have hRef := refValid_shared_of_mut hRefMut
  refine ⟨ptrAid, ptrOff, len, hArgs, hRef, ?_⟩
  have hQ : q = ⟨[.slicePtr ptr len], q.callerMem⟩ := by
    cases q; dsimp only at hArgs; rw [hArgs]
  have hRV := refsValidInMem_of_refValid hRef
  have hStay : refsStayInCallerMem q.callerMem
      (.ref .shared (.slice (.int .i8 false))) (.slicePtr ptr len) = true :=
    refsStayInCallerMem_of_refValid hRef
  have hExt : extractCallerMemory q.callerMem m = q.callerMem :=
    extractCallerMemory_entry q.callerMem hCM
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  have hInit :
      initStateV2 (entryProgForBody Captured.program 1)
        ⟨[.slicePtr ptr len], q.callerMem⟩ =
      .ok (stateV2 (frameV2 1 0 0
        [.immediate none, .immediate (some (.slicePtr ptr len))])
        q.callerMem m) :=
    ctx.initStateV2_ok_frameV2 rfl (by decide) (by rw [← hQ]; exact hValid)
  rw [hQ]
  unfold execProgV2
  rw [hInit]
  apply execOutcomeStateV2_step (evalStepV2_assign_local (by rfl) (by rfl)
    (by rfl) (by rfl)
    (evalRvalueV2_ref_deref_ok (by rfl) (by rfl) (by rfl) hRef)
    (writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)))
  exact execOutcomeStateV2_done (evalStepV2_return_ok (by rfl) (by rfl)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hStay hRV
    spansDisjoint_single) (by rw [extractReturnMemoryV2_entryMemory, hExt])

private theorem body2_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    ∃ ptrAid ptrOff len,
      let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
      q.args = [.slicePtr ptr len] ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .mut
        (.slice (.int .i8 false)) (.slicePtr ptr len) = .ok () ∧
      execProgV2 (entryProgForBody Captured.program 2) 8 q
        (fun o => o = .returned ⟨.slicePtr ptr len, q.callerMem⟩) := by
  let ⟨ptrAid, ptrOff, len, hArgs, hCM, hRef⟩ :=
    validEntryArgsV2_slice_u8_inv (reqMut := .mut) rfl hValid
  let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
  let m : MemoryState := entryMemoryWithCaller q.callerMem
  refine ⟨ptrAid, ptrOff, len, hArgs, hRef, ?_⟩
  have hQ : q = ⟨[.slicePtr ptr len], q.callerMem⟩ := by
    cases q; dsimp only at hArgs; rw [hArgs]
  have hRV := refsValidInMem_of_refValid hRef
  have hStay : refsStayInCallerMem q.callerMem
      (.ref .mut (.slice (.int .i8 false))) (.slicePtr ptr len) = true :=
    refsStayInCallerMem_of_refValid hRef
  have hExt : extractCallerMemory q.callerMem m = q.callerMem :=
    extractCallerMemory_entry q.callerMem hCM
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  have hInit :
      initStateV2 (entryProgForBody Captured.program 2)
        ⟨[.slicePtr ptr len], q.callerMem⟩ =
      .ok (stateV2 (frameV2 2 0 0
        [.immediate none, .immediate (some (.slicePtr ptr len)), .dead])
        q.callerMem m) :=
    ctx.initStateV2_ok_frameV2 rfl (by decide) (by rw [← hQ]; exact hValid)
  rw [hQ]
  unfold execProgV2
  rw [hInit]
  apply execOutcomeStateV2_step (by rfl)
  apply execOutcomeStateV2_step (evalStepV2_assign_local (by rfl) (by rfl)
    (by rfl) (by rfl)
    (evalRvalueV2_ref_deref_ok (by rfl) (by rfl) (by rfl) hRef)
    (writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)))
  apply execOutcomeStateV2_step (evalStepV2_assign_local (by rfl) (by rfl)
    (by rfl) (by rfl)
    (evalRvalueV2_ref_deref_ok (by rfl) (by rfl) (by rfl) hRef)
    (writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)))
  apply execOutcomeStateV2_step (by rfl)
  exact execOutcomeStateV2_done (evalStepV2_return_ok (by rfl) (by rfl)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hStay hRV
    spansDisjoint_single) (by rw [extractReturnMemoryV2_entryMemory, hExt])

/-! ## Entry Contracts & Envelope Theorem -/

private theorem body0_entry :
    BodySatisfiesEntry MirProfileV2 Captured.program 0 Spec.specs.gaps
      Captured.body_0
      { identity := Spec.fn0_id, sig := Spec.fn0_sig,
        contract := Spec.fn0_contract } := by
  refine satisfies_of_execV2 (fuel := 8) rfl (by decide) (by decide) ?_ ?_ ?_
    rfl
  · intro g hg
    rw [show mirProfileV2RequiredGaps Captured.body_0 =
      [.callerMemoryThreadIsolation "mir_profile_v2"] from rfl] at hg
    cases hg with
    | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | tail _ hNil => cases hNil
  · intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    let ⟨ptrAid, ptrOff, len, hArgs, hRef, hExec⟩ := body0_correct q hValid
    let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
    have hStay := refsStayInCallerMem_of_refValid hRef
    have hRV := refsValidInMem_of_refValid hRef
    refine ⟨.slicePtr ptr len, ?_, hExec, ?_⟩
    · dsimp only [ValidMirReturnValV2, Captured.body_0,
        Trusted.MirSemantics.getElem?]
      exact ⟨rfl, hCM, hStay, hRV, spansDisjoint_single⟩
    · unfold Spec.fn0_contract Spec.fn0_post Spec.specArg
      dsimp only
      rw [hArgs]
      dsimp only [Trusted.MirSemantics.getElem?]
      let ⟨bs, hDec⟩ :=
        specDecodeSlice_u8_exists (sliceCheck_of_refValidInMem hRef)
      exact ⟨⟨⟨⟨bs, hDec, bs, hDec, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · exact Or.inl ⟨sampleEmptySliceQuery, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨fun h => Bool.noConfusion h, trivial⟩⟩

private theorem body1_entry :
    BodySatisfiesEntry MirProfileV2 Captured.program 1 Spec.specs.gaps
      Captured.body_1
      { identity := Spec.fn1_id, sig := Spec.fn1_sig,
        contract := Spec.fn1_contract } := by
  refine satisfies_of_execV2 (fuel := 8) rfl (by decide) (by decide) ?_ ?_ ?_
    rfl
  · intro g hg
    rw [show mirProfileV2RequiredGaps Captured.body_1 =
      [.callerMemoryThreadIsolation "mir_profile_v2"] from rfl] at hg
    cases hg with
    | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | tail _ hNil => cases hNil
  · intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    let ⟨ptrAid, ptrOff, len, hArgs, hRef, hExec⟩ := body1_correct q hValid
    let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
    have hStay := refsStayInCallerMem_of_refValid hRef
    have hRV := refsValidInMem_of_refValid hRef
    refine ⟨.slicePtr ptr len, ?_, hExec, ?_⟩
    · dsimp only [ValidMirReturnValV2, Captured.body_1,
        Trusted.MirSemantics.getElem?]
      exact ⟨rfl, hCM, hStay, hRV, spansDisjoint_single⟩
    · unfold Spec.fn1_contract Spec.fn1_post Spec.specArg
      dsimp only
      rw [hArgs]
      dsimp only [Trusted.MirSemantics.getElem?]
      let ⟨bs, hDec⟩ :=
        specDecodeSlice_u8_exists (sliceCheck_of_refValidInMem hRef)
      exact ⟨⟨⟨⟨bs, hDec, fun m1 h1 => Option.some.inj (hDec.symm.trans h1)⟩,
        rfl⟩, rfl⟩, rfl⟩
  · exact Or.inl ⟨sampleEmptySliceQuery, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨fun h => Bool.noConfusion h, trivial⟩⟩

private theorem body2_entry :
    BodySatisfiesEntry MirProfileV2 Captured.program 2 Spec.specs.gaps
      Captured.body_2
      { identity := Spec.fn2_id, sig := Spec.fn2_sig,
        contract := Spec.fn2_contract } := by
  refine satisfies_of_execV2 (fuel := 8) rfl (by decide) (by decide) ?_ ?_ ?_
    rfl
  · intro g hg
    rw [show mirProfileV2RequiredGaps Captured.body_2 =
      [.callerMemoryThreadIsolation "mir_profile_v2"] from rfl] at hg
    cases hg with
    | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | tail _ hNil => cases hNil
  · intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    let ⟨ptrAid, ptrOff, len, hArgs, hRef, hExec⟩ := body2_correct q hValid
    let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
    have hStay := refsStayInCallerMem_of_refValid hRef
    have hRV := refsValidInMem_of_refValid hRef
    refine ⟨.slicePtr ptr len, ?_, hExec, ?_⟩
    · dsimp only [ValidMirReturnValV2, Captured.body_2,
        Trusted.MirSemantics.getElem?]
      exact ⟨rfl, hCM, hStay, hRV, spansDisjoint_single⟩
    · unfold Spec.fn2_contract Spec.fn2_post Spec.specArg
      dsimp only
      rw [hArgs]
      dsimp only [Trusted.MirSemantics.getElem?]
      let ⟨bs, hDec⟩ :=
        specDecodeSlice_u8_exists (sliceCheck_of_refValidInMem hRef)
      refine ⟨fun _ _ _ => rfl,
        ⟨⟨⟨⟨bs, hDec, fun m1 h1 => Option.some.inj (hDec.symm.trans h1)⟩,
          rfl⟩, rfl⟩, rfl⟩,
        specSpansContained_refl _, ?_⟩
      intro cmAfter _ _ hRefsAfter
      dsimp only [refsValidInMem] at hRefsAfter
      cases hRA : refValidInMem (entryMemoryWithCaller cmAfter) .mut
          (.slice (.int .i8 false)) (.slicePtr ptr len) with
      | error _ => rw [hRA] at hRefsAfter; cases hRefsAfter
      | ok u =>
        cases u
        let ⟨bsAfter, hDecAfter⟩ :=
          specDecodeSlice_u8_exists (sliceCheck_of_refValidInMem hRA)
        exact ⟨bsAfter, hDecAfter, bsAfter, hDecAfter, rfl⟩
  · exact Or.inl ⟨sampleEmptySliceQuery, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨fun h => Bool.noConfusion h, trivial⟩⟩

private theorem gaps_sub_downstream :
    ∀ g, g ∈ defaultMirDownstreamGaps → g ∈ Spec.specs.gaps := by
  intro g hMem
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ hMem)))

theorem verify : Expected.claim := by
  have hMod : mirEnvelopeModel Captured.program = MirProfileV2 := rfl
  dsimp only [Expected.claim, UnitMirEnvelopeTheorem, MirEnvelopeHolds]
  rw [hMod]
  dsimp only [EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings, List.map,
    List.append, Spec.specs]
  refine ⟨rfl, (fun _ => List.Mem.head _),
    ⟨⟨nonEmpty_profile_v2_id, by decide, ?_, by decide,
        (fun _ => List.Mem.head _),
        ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩,
        ?_, gaps_sub_downstream⟩,
      ?_, ?_, ?_, (fun _ h => by cases h),
      (fun _ h => by cases h), ?_⟩,
    trivial, trivial⟩
  · intro defId b hGet
    match defId, hGet with
    | 0, h => cases (h : some Captured.body_0 = some b); decide
    | 1, h => cases (h : some Captured.body_1 = some b); decide
    | 2, h => cases (h : some Captured.body_2 = some b); decide
    | _ + 3, h => nomatch (h : (none : Option Body) = some b)
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, absurd_mem_nil⟩
      | tail _ hNil => cases hNil
  · intro _ _
    exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
  · refine ⟨by decide, ?_,
      ⟨by decide, ?_, ⟨by decide, absurd_mem_nil, trivial⟩⟩⟩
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
    | _ + 3, h => nomatch (h : (none : Option Body) = some b)

end Proof
