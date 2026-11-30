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

/-! ## Shared `[u8]` Slice Decoder & Subslice Lemmas -/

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

private theorem list_take_nil' {α : Type} :
    ∀ (n : Nat), ([] : List α).take n = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem list_drop_nil' {α : Type} :
    ∀ (n : Nat), ([] : List α).drop n = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem list_take_take_le {α : Type} :
    ∀ (a b : Nat) (xs : List α), a ≤ b → (xs.take b).take a = xs.take a
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, _ + 1, [], _ => rfl
  | a + 1, b + 1, x :: xs, h =>
    congrArg (x :: ·) (list_take_take_le a b xs (Nat.le_of_succ_le_succ h))

private theorem list_take_drop {α : Type} :
    ∀ (o l : Nat) (xs : List α), (xs.take l).drop o = (xs.drop o).take (l - o)
  | 0, _, _ => by dsimp only [List.drop]; rw [Nat.sub_zero]
  | _ + 1, 0, _ => by
    rw [Nat.zero_sub]
    exact list_drop_nil' _
  | _ + 1, _ + 1, [] => by
    change ([].drop _ : List α) = [].take _
    rw [list_drop_nil', list_take_nil']
  | o + 1, l + 1, _ :: xs => by
    dsimp only [List.take, List.drop]
    rw [Nat.succ_sub_succ_eq_sub]
    exact list_take_drop o l xs

private theorem list_drop_drop {α : Type} :
    ∀ (a b : Nat) (xs : List α), (xs.drop a).drop b = xs.drop (a + b)
  | 0, _, _ => by dsimp only [List.drop]; rw [Nat.zero_add]
  | _ + 1, _, [] => by rw [list_drop_nil', list_drop_nil', list_drop_nil']
  | a + 1, b, _ :: xs => by
    dsimp only [List.drop]
    rw [Nat.succ_add]
    exact list_drop_drop a b xs

private theorem list_map_take {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (xs.map f).take n = (xs.take n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (f x :: ·) (list_map_take f n xs)

private theorem list_map_drop {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (xs.map f).drop n = (xs.drop n).map f
  | 0, _ => rfl
  | _ + 1, [] => by rw [List.map, list_drop_nil', list_drop_nil', List.map]
  | n + 1, _ :: xs => list_map_drop f n xs

private theorem list_map_len {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (list_map_len f xs)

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

private noncomputable def u8SliceBytes (cm : CallerMemory) (ptr : PtrVal)
    (len : UInt64) : List Int :=
  match ptr.allocId with
  | none => []
  | some aid =>
    match findAllocation aid (entryMemoryWithCaller cm).allocations with
    | none => []
    | some a =>
      ((a.bytes.drop ptr.offsetBytes.toNat).take len.toNat).map u8AllocByteInt

private theorem if_bool_true {α : Type} {c : Bool} {t e : α}
    (hc : c = true) : (if c = true then t else e) = t := by
  subst hc; rfl

private theorem if_bool_false {α : Type} {c : Bool} {t e : α}
    (hc : c = false) : (if c = true then t else e) = e := by
  subst hc; rfl

private theorem specDecodeSlice_u8_eq {cm : CallerMemory} {ptr : PtrVal}
    {len : UInt64}
    (hCheck : sliceFromRawPartsCheck (entryMemoryWithCaller cm) false 1 0
      ptr len = .ok (.slicePtr ptr len)) :
    Spec.specDecodeSlice (.int .i8 false)
      (Spec.specDecodeInt .i8 false)
      (.slicePtr ptr len) cm = some (u8SliceBytes cm ptr len) ∧
    (u8SliceBytes cm ptr len).length = len.toNat := by
  have hLay : layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ := rfl
  cases ptr with
  | mk ptrAid ptrOff ptrW =>
    cases ptrAid with
    | none =>
      have ⟨hNz, hLen0⟩ := (sliceFromRawPartsCheck_u8_inv hCheck).2.2.1 rfl
      refine ⟨?_, hLen0.symm⟩
      unfold Spec.specDecodeSlice u8SliceBytes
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
      refine ⟨?_, ?_⟩
      · dsimp only at hBnd hInit
        unfold Spec.specDecodeSlice u8SliceBytes
        cases hL0 : layoutOfTyV2 (.int .i8 false) with
        | none => rw [hL0] at hLay; nomatch hLay
        | some ly =>
          injection (hLay.symm.trans hL0) with hLy
          subst hLy
          dsimp only
          cases hF :
              findAllocation aid (entryMemoryWithCaller cm).allocations with
          | none => rw [hF] at hFind; nomatch hFind
          | some a' =>
            injection (hFind.symm.trans hF) with hEq
            subst hEq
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
                dsimp only
                rw [hF]
                dsimp only
                exact if_bool_false hNotAl
              dsimp only [List.take, List.map]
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
                  injection (hD.symm.trans (specDecodeInt_u8_ok b prov cm))
                    with hX
                  subst hX
                  cases ih (curOff + 1) <;> rfl
      · unfold u8SliceBytes
        dsimp only
        cases hF :
            findAllocation aid (entryMemoryWithCaller cm).allocations with
        | none => rw [hF] at hFind; nomatch hFind
        | some a' =>
          injection (hFind.symm.trans hF) with hEq
          subst hEq
          dsimp only
          rw [list_map_len, list_drop_take_len _ _ _ hBnd]

private theorem int_ofNat_sub_ofNat (m n : Nat) :
    Int.ofNat m - Int.ofNat n = Int.subNatNat m n := by
  cases n with
  | zero =>
    change Int.ofNat m = Int.subNatNat m 0
    unfold Int.subNatNat
    rw [Nat.zero_sub, Nat.sub_zero]
  | succ _ => rfl

private theorem int_ofNat_le_mp {m n : Nat} (h : Int.ofNat m ≤ Int.ofNat n) :
    m ≤ n := by
  change Int.NonNeg (Int.ofNat n - Int.ofNat m) at h
  rw [int_ofNat_sub_ofNat] at h
  unfold Int.subNatNat at h
  cases hSub : m - n with
  | zero => exact Nat.le_of_sub_eq_zero hSub
  | succ _ => rw [hSub] at h; nomatch h

private theorem int_ofNat_le_mpr {m n : Nat} (h : m ≤ n) :
    Int.ofNat m ≤ Int.ofNat n := by
  change Int.NonNeg (Int.ofNat n - Int.ofNat m)
  rw [int_ofNat_sub_ofNat]
  unfold Int.subNatNat
  rw [Nat.sub_eq_zero_of_le h]
  exact Int.NonNeg.mk (n - m)

/-! ## Execution of `<&[u8] as SplitByteSlice>::split_at_unchecked` -/

private theorem initLocalsLoop_body0 (ptrAid : Option AllocId)
    (ptrOff : UInt64) (len : UInt64) (midBits : BitVec 128) :
    initLocalsLoop Captured.body_0
      [.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len, .scalar ⟨.isize, false, midBits⟩]
      0 Captured.body_0.locals =
    [.immediate none,
     .immediate (some (.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len)),
     .immediate (some (.scalar ⟨.isize, false, midBits⟩)),
     .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead] :=
  rfl

private theorem execCoreCallOpWithMem_nonAlloc {m : MemoryState}
    {op : CoreCallOp} {args : List (MirTy × Val)} {dstTy : MirTy} {res : Val}
    (hNon : execAllocCoreCall m op args dstTy = none)
    (hRO : execCoreCallWithMem m op args dstTy =
      match execCoreCallOp m op args dstTy with
      | .ok v => .ok (v, m)
      | .error k => .error k)
    (hOp : execCoreCallOp m op args dstTy = .ok res) :
    execCoreCallOpWithMem m op args dstTy = .ok (res, m) := by
  unfold execCoreCallOpWithMem
  rw [hNon]
  dsimp only
  rw [hRO, hOp]

private def sampleSplitQuery : Query :=
  { args := [.slicePtr { allocId := none, offsetBytes := 1, width := .isize } 0,
             .scalar ⟨.isize, false, 0⟩],
    callerMem := ⟨[]⟩ }

private theorem body0_exec (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q)
    (hSafe : Spec.fn0_safety q) :
    ∃ (ptrAid : Option AllocId) (ptrOff len : UInt64) (midBits : BitVec 128),
      let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
      let lenL : UInt64 := UInt64.ofNat midBits.toNat
      let lenR : UInt64 := UInt64.ofNat (len.toNat - midBits.toNat)
      let pR : PtrVal :=
        ⟨ptrAid, UInt64.ofNat (ptrOff.toNat + midBits.toNat), .isize⟩
      q.args = [.slicePtr ptr len, .scalar ⟨.isize, false, midBits⟩] ∧
      truncateBits .isize midBits = midBits ∧
      midBits.toNat ≤ len.toNat ∧
      ptrOff.toNat + midBits.toNat < Nat.pow 2 64 ∧
      lenL.toNat = midBits.toNat ∧
      lenR.toNat = len.toNat - midBits.toNat ∧
      sliceFromRawPartsCheck (entryMemoryWithCaller q.callerMem) false 1 0
        ptr len = .ok (.slicePtr ptr len) ∧
      sliceFromRawPartsCheck (entryMemoryWithCaller q.callerMem) false 1 0
        ptr lenL = .ok (.slicePtr ptr lenL) ∧
      sliceFromRawPartsCheck (entryMemoryWithCaller q.callerMem) false 1 0
        pR lenR = .ok (.slicePtr pR lenR) ∧
      ValidMirReturnValV2 Captured.body_0
        (.tuple [.slicePtr ptr lenL, .slicePtr pR lenR]) q.callerMem ∧
      execProgV2 (entryProgForBody Captured.program 0) 32 q
        (fun o => o = .returned
          ⟨.tuple [.slicePtr ptr lenL, .slicePtr pR lenR], q.callerMem⟩) := by
  let ⟨hCM, hMatch, hRefs, _⟩ := hValid
  let ⟨ptr0, len, midBits, hArgs, hPtrW, hMidWf⟩ :=
    checkArgsMatchV2_slice_u8_isize_inv hMatch
  have hMidTr : truncateBits .isize midBits = midBits := eq_of_beq hMidWf
  unfold Spec.fn0_safety Spec.specArg Spec.specInt Spec.specSliceLen at hSafe
  rw [hArgs] at hSafe
  dsimp only [Trusted.MirSemantics.getElem?, scalarAsInt, decodeScalar] at hSafe
  rw [ite_bool_false rfl, hMidTr] at hSafe
  have hMidLe : midBits.toNat ≤ len.toNat := int_ofNat_le_mp hSafe
  cases ptr0 with
  | mk ptrAid ptrOff ptrW =>
    dsimp only at hPtrW
    subst hPtrW
    have hLenLt64 : len.toNat < Nat.pow 2 64 := len.toBitVec.isLt
    have hMidLt64 : midBits.toNat < Nat.pow 2 64 :=
      Nat.lt_of_le_of_lt hMidLe hLenLt64
    have hSubLt64 : len.toNat - midBits.toNat < Nat.pow 2 64 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLenLt64
    have hLenLNat : (UInt64.ofNat midBits.toNat).toNat = midBits.toNat :=
      toNat_uint64_ofNat_lt hMidLt64
    have hLenRNat : (UInt64.ofNat (len.toNat - midBits.toNat)).toNat =
        len.toNat - midBits.toNat :=
      toNat_uint64_ofNat_lt hSubLt64
    let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
    let m : MemoryState := entryMemoryWithCaller q.callerMem
    let lenL := UInt64.ofNat midBits.toNat
    let lenR := UInt64.ofNat (len.toNat - midBits.toNat)
    let pR : PtrVal :=
      ⟨ptrAid, UInt64.ofNat (ptrOff.toNat + midBits.toNat), .isize⟩
    have hQ :
        q = ⟨[.slicePtr ptr len, .scalar ⟨.isize, false, midBits⟩],
          q.callerMem⟩ := by
      cases q; dsimp only at hArgs; rw [hArgs]
    have hRefValid0 :
        refValidInMem m .shared (.slice (.int .i8 false))
          (.slicePtr ptr len) = .ok () := by
      have hRefs' :
          refsValidInMemList m
            [.ref .shared (.slice (.int .i8 false)), .int .isize false]
            [.slicePtr ptr len, .scalar ⟨.isize, false, midBits⟩] = true := by
        rw [← hArgs]; exact hRefs
      dsimp only [refsValidInMemList, refsValidInMem] at hRefs'
      cases hR : refValidInMem m .shared (.slice (.int .i8 false))
          (.slicePtr ptr len) with
      | error _ => rw [hR] at hRefs'; cases hRefs'
      | ok u => cases u; rfl
    have hOrig :
        sliceFromRawPartsCheck m false 1 0 ptr len = .ok (.slicePtr ptr len) :=
      sliceCheck_of_refValidInMem hRefValid0
    have hPtrAdd0 : ptrAddInMem m 1 ptr 0 = .ok ptr := by
      have h := ptrAddInMem_u8_of_sliceCheck 0 hOrig (Nat.zero_le _)
      rw [Nat.add_zero, uint64_ofNat_toNat] at h
      exact h
    have hSliceL :
        sliceFromRawPartsCheck m false 1 0 ptr lenL =
          .ok (.slicePtr ptr lenL) := by
      have hOff0Lt : ptr.offsetBytes.toNat + 0 < Nat.pow 2 64 := by
        rw [Nat.add_zero]; exact ptr.offsetBytes.toBitVec.isLt
      have h := sliceFromRawPartsCheck_u8_to_subslice (outMut := false) 0
        midBits.toNat (fun hm => nomatch hm) hOrig
        (by rw [Nat.zero_add]; exact hMidLe) hOff0Lt
      dsimp only [ptr] at h ⊢
      rw [Nat.add_zero, uint64_ofNat_toNat] at h
      exact h
    have hPOffLt : ptrOff.toNat + midBits.toNat < Nat.pow 2 64 := by
      cases hAid : ptrAid with
      | none =>
        have ⟨_, hLen0⟩ :=
          (sliceFromRawPartsCheck_u8_inv hOrig).2.2.1
            (by dsimp only [ptr]; rw [hAid])
        rw [hLen0] at hMidLe
        rw [Nat.eq_zero_of_le_zero hMidLe, Nat.add_zero]
        exact ptrOff.toBitVec.isLt
      | some aid =>
        have ⟨a, hFind, _, hBnd, _, _⟩ :=
          (sliceFromRawPartsCheck_u8_inv hOrig).2.2.2 aid
            (by dsimp only [ptr]; rw [hAid])
        have hLt64 : a.bytes.length < Nat.pow 2 64 :=
          entryMemoryWithCaller_bytes_lt q.callerMem hCM hFind
        have hBndMid : ptrOff.toNat + midBits.toNat ≤ a.bytes.length :=
          Nat.le_trans (Nat.add_le_add_left hMidLe _) hBnd
        exact Nat.lt_of_le_of_lt hBndMid hLt64
    have hPtrAddR : ptrAddInMem m 1 ptr midBits.toNat = .ok pR :=
      ptrAddInMem_u8_of_sliceCheck midBits.toNat hOrig hMidLe
    have hSliceR :
        sliceFromRawPartsCheck m false 1 0 pR lenR =
          .ok (.slicePtr pR lenR) :=
      sliceFromRawPartsCheck_u8_to_subslice midBits.toNat
        (len.toNat - midBits.toNat) (fun hm => by cases hm) hOrig
        (by rw [Nat.add_sub_of_le hMidLe]; exact Nat.le_refl _) hPOffLt
    have hRefValidL :
        refValidInMem m .shared (.slice (.int .i8 false))
          (.slicePtr ptr lenL) = .ok () :=
      refValidInMem_of_sliceCheck hSliceL
    have hRefValidR :
        refValidInMem m .shared (.slice (.int .i8 false))
          (.slicePtr pR lenR) = .ok () :=
      refValidInMem_of_sliceCheck hSliceR
    have hGetTo :
        sliceGetUncheckedCheck m ptr len.toNat 0 lenL.toNat =
          .ok (.slicePtr ptr lenL) := by
      unfold sliceGetUncheckedCheck
      rw [hLenLNat]
      rw [Nat.ble_eq_true_of_le (Nat.zero_le _), Nat.ble_eq_true_of_le hMidLe]
      change (if false = true then _ else _) = _
      rw [ite_bool_false rfl, hPtrAdd0]
      dsimp only
      rw [Nat.sub_zero]
    have hGetFrom :
        sliceGetUncheckedCheck m ptr len.toNat lenL.toNat len.toNat =
          .ok (.slicePtr pR lenR) := by
      unfold sliceGetUncheckedCheck
      rw [hLenLNat]
      rw [Nat.ble_eq_true_of_le hMidLe, Nat.ble_eq_true_of_le (Nat.le_refl _)]
      change (if false = true then _ else _) = _
      rw [ite_bool_false rfl, hPtrAddR]
    have hStay :
        refsStayInCallerMem q.callerMem
          (.tuple [.ref .shared (.slice (.int .i8 false)),
                   .ref .shared (.slice (.int .i8 false))])
          (.tuple [.slicePtr ptr lenL, .slicePtr pR lenR]) = true := by
      have h1 := refsStayInCallerMem_of_refValid hRefValidL
      unfold refsStayInCallerMem refAllocIds at h1 ⊢
      dsimp only [refAllocIdsList, refAllocIds, ptr, pR] at h1 ⊢
      cases hAid : ptrAid with
      | none => rfl
      | some aid =>
        rw [hAid] at h1
        change ((findAllocation aid q.callerMem.allocations).isSome && true) =
          true at h1
        change ((findAllocation aid q.callerMem.allocations).isSome &&
          ((findAllocation aid q.callerMem.allocations).isSome && true)) = true
        cases hF : (findAllocation aid q.callerMem.allocations).isSome with
        | false => rw [hF] at h1; cases h1
        | true => rfl
    have hDisjOut :
        spansPairwiseDisjoint
          (refAccessSpansList
            [.ref .shared (.slice (.int .i8 false)),
             .ref .shared (.slice (.int .i8 false))]
            [.slicePtr ptr lenL, .slicePtr pR lenR]) = true :=
      spansPairwiseDisjoint_slice_u8_pair (.inl ⟨rfl, rfl⟩)
    have hRVTuple :
        refsValidInMem m
          (.tuple [.ref .shared (.slice (.int .i8 false)),
                   .ref .shared (.slice (.int .i8 false))])
          (.tuple [.slicePtr ptr lenL, .slicePtr pR lenR]) = true := by
      dsimp only [refsValidInMem, refsValidInMemList]
      rw [hRefValidL, hRefValidR]
      rfl
    have hValidRet :
        ValidMirReturnValV2 Captured.body_0
          (.tuple [.slicePtr ptr lenL, .slicePtr pR lenR]) q.callerMem := by
      dsimp only [ValidMirReturnValV2, Captured.body_0,
        Trusted.MirSemantics.getElem?]
      exact ⟨rfl, hCM, hStay, hRVTuple, hDisjOut⟩
    refine ⟨ptrAid, ptrOff, len, midBits, hArgs, hMidTr, hMidLe, hPOffLt,
      hLenLNat, hLenRNat, hOrig, hSliceL, hSliceR, hValidRet, ?_⟩
    have hExt : extractCallerMemory q.callerMem m = q.callerMem :=
      extractCallerMemory_entry q.callerMem hCM
    let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
    have hValid' : ValidEntryArgsV2 Captured.body_0
        ⟨[.slicePtr ptr len, .scalar ⟨.isize, false, midBits⟩], q.callerMem⟩ :=
      by rw [← hQ]; exact hValid
    have hInit :
        initStateV2 (entryProgForBody Captured.program 0)
          ⟨[.slicePtr ptr len, .scalar ⟨.isize, false, midBits⟩],
            q.callerMem⟩ =
        .ok (stateV2 (frameV2 0 0 0
          [.immediate none,
           .immediate (some (.slicePtr ptr len)),
           .immediate (some (.scalar ⟨.isize, false, midBits⟩)),
           .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
           .dead])
          q.callerMem m) := by
      have h0 := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid'
      rw [initLocalsLoop_body0] at h0
      exact h0
    rw [hQ]
    unfold execProgV2
    rw [hInit]
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (evalStepV2_assign_local (by rfl) (by rfl)
      (by rfl) (by rfl)
      (evalRvalueV2_ref_deref_ok (by rfl) (by rfl) (by rfl) hRefValid0)
      (writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)))
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (evalStepV2_assign_local (by rfl) (by rfl)
      (by rfl) (by rfl) (evalRvalueV2_use_copy_ok (by rfl) (by rfl) (by rfl))
      (writePlaceDestV2_immediate_ok
        (by dsimp only [checkValV2, checkVal, Val.ty?]; rw [hMidWf]; rfl)
        (by rfl) (by rfl)))
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
        List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
        evalStatementV2, resolvePlaceDestV2, placeStaticTyV2, evalRvalueV2,
        evalOperandToSlotV2, Trusted.MirSemantics.getElem?]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by rfl) (by rfl)]
      rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
        List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
        evalTerminatorV2, evalArgOperandsV2, evalOperandToSlotV2,
        Trusted.MirSemantics.getElem?]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by rfl) (by rfl)]
      dsimp only
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by rfl) (by rfl)]
      dsimp only
      rw [execCoreCallOpWithMem_nonAlloc rfl rfl
        (execCoreCallOp_sliceGetUncheckedRangeTo_shared_ok hRefValid0 hGetTo)]
      dsimp only
      rw [writePlaceV2_immediate_ok (by rfl) (by rfl) (by rfl)]
      rfl)
    apply execOutcomeStateV2_step (evalStepV2_assign_local (by rfl) (by rfl)
      (by rfl) (by rfl)
      (evalRvalueV2_ref_deref_ok (by rfl) (by rfl) (by rfl) hRefValidL)
      (writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)))
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (evalStepV2_assign_local (by rfl) (by rfl)
      (by rfl) (by rfl)
      (evalRvalueV2_ref_deref_ok (by rfl) (by rfl) (by rfl) hRefValid0)
      (writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)))
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (evalStepV2_assign_local (by rfl) (by rfl)
      (by rfl) (by rfl) (evalRvalueV2_use_copy_ok (by rfl) (by rfl) (by rfl))
      (writePlaceDestV2_immediate_ok
        (by dsimp only [checkValV2, checkVal, Val.ty?]; rw [hMidWf]; rfl)
        (by rfl) (by rfl)))
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
        List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
        evalStatementV2, resolvePlaceDestV2, placeStaticTyV2, evalRvalueV2,
        evalOperandToSlotV2, Trusted.MirSemantics.getElem?]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by rfl) (by rfl)]
      rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
        List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
        evalTerminatorV2, evalArgOperandsV2, evalOperandToSlotV2,
        Trusted.MirSemantics.getElem?]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by rfl) (by rfl)]
      dsimp only
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by rfl) (by rfl)]
      dsimp only
      rw [execCoreCallOpWithMem_nonAlloc rfl rfl
        (execCoreCallOp_sliceGetUncheckedRangeFrom_shared_ok hRefValid0
          hGetFrom)]
      dsimp only
      rw [writePlaceV2_immediate_ok (by rfl) (by rfl) (by rfl)]
      rfl)
    apply execOutcomeStateV2_step (evalStepV2_assign_local (by rfl) (by rfl)
      (by rfl) (by rfl)
      (evalRvalueV2_ref_deref_ok (by rfl) (by rfl) (by rfl) hRefValidR)
      (writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)))
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
        List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
        evalStatementV2, resolvePlaceDestV2, placeStaticTyV2, evalRvalueV2,
        evalArgOperandsV2, evalOperandToSlotV2, Trusted.MirSemantics.getElem?]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by rfl) (by rfl)]
      dsimp only
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by rfl) (by rfl)]
      dsimp only
      rw [ite_bool_false (by rfl)]
      dsimp only
      rw [writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)]
      rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    exact execOutcomeStateV2_done (evalStepV2_return_ok (by rfl) (by rfl)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hStay hRVTuple
      hDisjOut) (by rw [extractReturnMemoryV2_entryMemory, hExt])

private theorem u8SliceBytes_subslice_left (cm : CallerMemory)
    (ptrAid : Option AllocId) (ptrOff len : UInt64) (mid : Nat)
    (hMidLe : mid ≤ len.toNat)
    (hLenL : (UInt64.ofNat mid).toNat = mid) :
    u8SliceBytes cm ⟨ptrAid, ptrOff, .isize⟩ (UInt64.ofNat mid) =
      Spec.specSeqSlice (u8SliceBytes cm ⟨ptrAid, ptrOff, .isize⟩ len) 0 mid :=
  by
  unfold u8SliceBytes Spec.specSeqSlice
  dsimp only [List.drop]
  rw [Nat.sub_zero, hLenL]
  cases ptrAid with
  | none =>
    dsimp only
    rw [list_take_nil']
  | some aid =>
    dsimp only
    cases findAllocation aid (entryMemoryWithCaller cm).allocations with
    | none =>
      dsimp only
      rw [list_take_nil']
    | some a =>
      dsimp only
      rw [list_map_take, list_take_take_le _ _ _ hMidLe]

private theorem u8SliceBytes_subslice_right (cm : CallerMemory)
    (ptrAid : Option AllocId) (ptrOff len : UInt64) (mid : Nat)
    (hPOffLt : ptrOff.toNat + mid < Nat.pow 2 64)
    (hLenR : (UInt64.ofNat (len.toNat - mid)).toNat = len.toNat - mid) :
    u8SliceBytes cm ⟨ptrAid, UInt64.ofNat (ptrOff.toNat + mid), .isize⟩
        (UInt64.ofNat (len.toNat - mid)) =
      Spec.specSeqSlice (u8SliceBytes cm ⟨ptrAid, ptrOff, .isize⟩ len)
        mid len.toNat := by
  unfold u8SliceBytes Spec.specSeqSlice
  dsimp only
  rw [toNat_uint64_ofNat_lt hPOffLt, hLenR]
  cases ptrAid with
  | none =>
    dsimp only
    rw [list_drop_nil', list_take_nil']
  | some aid =>
    dsimp only
    cases findAllocation aid (entryMemoryWithCaller cm).allocations with
    | none =>
      dsimp only
      rw [list_drop_nil', list_take_nil']
    | some a =>
      dsimp only
      rw [list_map_drop, list_map_take, list_take_drop, list_drop_drop,
        list_take_take_le _ _ _ (Nat.le_refl _)]

private theorem satisfies_of_execV2_safety {defId : DefId} {body : Body}
    {e : MirVerifiedEntry} {fuel : Nat}
    (hExt : MirProfileV2.bodyIsExternal body = false)
    (hUnsafe : MirProfileV2.bodyIsUnsafe body = true)
    (hId : body.identity = e.identity)
    (hSig : bodyMatchesMirSignature body e.sig = true)
    (hGaps : ∀ g, g ∈ mirProfileV2RequiredGaps body → g ∈ Spec.specs.gaps)
    (hRun : ∀ q : Query, ValidEntryArgsV2 body q → e.contract.safetyPre q →
      ∃ ret : Val,
        ValidMirReturnValV2 body ret q.callerMem ∧
        execProgV2 (entryProgForBody Captured.program defId) fuel q
          (fun o => o = .returned ⟨ret, q.callerMem⟩) ∧
        e.contract.postReturn q ret q.callerMem)
    (hNonVac : NonVacuousEntry MirProfileV2 body
      (e.contract.effectiveBehaviorPre (MirProfileV2.bodyIsUnsafe body)))
    (hReq : e.requireInhabited = true) :
    BodySatisfiesEntry MirProfileV2 Captured.program defId Spec.specs.gaps
      body e := by
  refine ⟨hExt, hId, hSig, hGaps, ?_, ?_, Or.inl ⟨hReq, hNonVac⟩⟩
  · intro q hDom hEffSafe
    let ⟨_, _, hExec, _⟩ := hRun q hDom (hEffSafe hUnsafe)
    exact (spec_and_behaviorV2_of_exec_eq hExec).1
  · intro q hDom hEffBeh
    let ⟨ret, hRetVal, hExec, hPost⟩ := hRun q hDom (hEffBeh.1 hUnsafe)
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

private theorem body0_entry :
    BodySatisfiesEntry MirProfileV2 Captured.program 0 Spec.specs.gaps
      Captured.body_0
      { identity := Spec.fn0_id, sig := Spec.fn0_sig,
        contract := Spec.fn0_contract } := by
  refine satisfies_of_execV2_safety (fuel := 32) rfl rfl (by decide)
    (by decide) ?_ ?_ ?_ rfl
  · intro g hg
    rw [show mirProfileV2RequiredGaps Captured.body_0 =
      [.callerMemoryThreadIsolation "mir_profile_v2"] from rfl] at hg
    cases hg with
    | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | tail _ hNil => cases hNil
  · intro q hValid hSafe
    let ⟨ptrAid, ptrOff, len, midBits, hArgs, hMidTr, hMidLe, hPOffLt, hLenLNat,
      hLenRNat, hOrig, hSliceL, hSliceR, hValidRet, hExec⟩ :=
      body0_exec q hValid hSafe
    let ptr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
    let lenL : UInt64 := UInt64.ofNat midBits.toNat
    let lenR : UInt64 := UInt64.ofNat (len.toNat - midBits.toNat)
    let pR : PtrVal :=
      ⟨ptrAid, UInt64.ofNat (ptrOff.toNat + midBits.toNat), .isize⟩
    refine ⟨.tuple [.slicePtr ptr lenL, .slicePtr pR lenR], hValidRet, hExec,
      ?_⟩
    unfold Spec.fn0_contract Spec.fn0_post Spec.specArg Spec.specTupleElem
      Spec.specInt Spec.specSliceLen Spec.specPtrOf Spec.specAllocIdOf
      Spec.specOffsetOf
    dsimp only
    rw [hArgs]
    dsimp only [Trusted.MirSemantics.getElem?, scalarAsInt, decodeScalar]
    rw [ite_bool_false rfl, hMidTr]
    dsimp only [Int.toNat]
    have ⟨hDecSelf, hLenSelf⟩ := specDecodeSlice_u8_eq hOrig
    have ⟨hDecL, _⟩ := specDecodeSlice_u8_eq hSliceL
    have ⟨hDecR, _⟩ := specDecodeSlice_u8_eq hSliceR
    have hLeftEq :=
      u8SliceBytes_subslice_left q.callerMem ptrAid ptrOff len midBits.toNat
        hMidLe hLenLNat
    have hRightEq :=
      u8SliceBytes_subslice_right q.callerMem ptrAid ptrOff len midBits.toNat
        hPOffLt hLenRNat
    have hSumLen : lenL.toNat + lenR.toNat = len.toNat := by
      rw [hLenLNat, hLenRNat]
      exact Nat.add_sub_of_le hMidLe
    refine ⟨⟨?_, ?_⟩, ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · intro _ _ m1 h1
      have hEq1 : u8SliceBytes q.callerMem ptr len = m1 :=
        Option.some.inj (hDecSelf.symm.trans h1)
      rw [← hEq1, hLenSelf]
      exact ⟨int_ofNat_le_mpr (Nat.le_refl 0), int_ofNat_le_mpr (Nat.zero_le _),
        int_ofNat_le_mpr hMidLe⟩
    · intro _ _ _ m3 h3
      have hEq3 : u8SliceBytes q.callerMem ptr len = m3 :=
        Option.some.inj (hDecSelf.symm.trans h3)
      rw [← hEq3, hLenSelf]
      exact ⟨int_ofNat_le_mpr (Nat.zero_le _), int_ofNat_le_mpr hMidLe,
        int_ofNat_le_mpr (Nat.le_refl _)⟩
    · exact ⟨_, hDecL, _, hDecSelf, hLeftEq⟩
    · exact ⟨_, hDecR, _, hDecSelf, hRightEq⟩
    · rw [toNat_uint64_ofNat_lt hPOffLt]
      rfl
    · rw [hLenLNat]
    · change Int.ofNat (lenL.toNat + lenR.toNat) = Int.ofNat len.toNat
      rw [hSumLen]
  · exact Or.inl ⟨sampleSplitQuery, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨fun _ => Int.NonNeg.mk 0, trivial⟩⟩

private theorem gaps_sub_downstream :
    ∀ g, g ∈ defaultMirDownstreamGaps → g ∈ Spec.specs.gaps := by
  intro g hMem
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hMem))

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
    | _ + 1, h => nomatch (h : (none : Option Body) = some b)
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, absurd_mem_nil⟩
      | tail _ hNil => cases hNil
  · intro _ _
    exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
  · exact ⟨by decide, absurd_mem_nil, trivial⟩
  · intro e hMem
    cases hMem with
    | head => exact ⟨0, Captured.body_0, rfl, body0_entry⟩
    | tail _ hNil => cases hNil
  · intro defId b hGet
    match defId, hGet with
    | 0, h =>
      cases (h : some Captured.body_0 = some b)
      exact List.Mem.head _
    | _ + 1, h => nomatch (h : (none : Option Body) = some b)

end Proof
