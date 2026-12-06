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

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Shared Plumbing -/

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

private theorem bool_and_left' {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> first | rfl | nomatch h

private theorem bool_and_right' {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | nomatch h

private def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-! ## 64-bit `usize` Arithmetic & `specInt` Helpers -/

private theorem pow64_lt_pow128 : Nat.pow 2 64 < Nat.pow 2 128 := by decide

private theorem usizeMax_add_one :
    (18446744073709551615 : Nat) + 1 = Nat.pow 2 64 := by decide

private theorem trunc_ofNat {n : Nat} (h : n < Nat.pow 2 64) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply truncateBits_of_toNat_lt
  change n % Nat.pow 2 128 < Nat.pow 2 64
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h pow64_lt_pow128)]
  exact h

private theorem trunc_of_checkVal_usize {bits : BitVec 128}
    (h : checkValV2 (.scalar ⟨.isize, false, bits⟩) (.int .isize false) = true) :
    truncateBits .isize bits = bits := by
  unfold checkValV2 checkVal Val.ty? ScalarVal.wf at h
  dsimp only at h
  cases hT : (truncateBits .isize bits == bits) with
  | true => exact eq_of_beq hT
  | false => rw [hT] at h; nomatch h

private theorem toNat_lt_pow64_of_trunc {bits : BitVec 128}
    (h : truncateBits .isize bits = bits) :
    bits.toNat < Nat.pow 2 64 := by
  rw [← h]
  unfold truncateBits
  dsimp only [IntWidth.bitWidth]
  change (bits.toNat % Nat.pow 2 64) % Nat.pow 2 128 < Nat.pow 2 64
  have hMod : bits.toNat % Nat.pow 2 64 < Nat.pow 2 64 :=
    Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hMod pow64_lt_pow128)]
  exact hMod

private theorem checkValV2_usize_of_lt {n : Nat} (h : n < Nat.pow 2 64) :
    checkValV2 (usizeVal n) (.int .isize false) = true := by
  unfold usizeVal checkValV2 checkVal Val.ty? ScalarVal.wf
  dsimp only
  rw [trunc_ofNat h, beq_self_eq_true]
  rfl

private theorem decodeScalar_usize {bits : BitVec 128}
    (h : truncateBits .isize bits = bits) :
    decodeScalar ⟨.isize, false, bits⟩ = Int.ofNat bits.toNat := by
  unfold decodeScalar
  dsimp only
  rw [ite_bool_false rfl, h]

private theorem scalarAsInt_usize {bits : BitVec 128}
    (h : truncateBits .isize bits = bits) :
    scalarAsInt ⟨.isize, false, bits⟩ = Int.ofNat bits.toNat := by
  unfold scalarAsInt
  exact decodeScalar_usize h

private theorem specInt_usizeVal {n : Nat} (h : n < Nat.pow 2 64) :
    Spec.specInt (usizeVal n) = Int.ofNat n := by
  unfold Spec.specInt usizeVal
  dsimp only
  rw [scalarAsInt_usize (trunc_ofNat h)]
  change Int.ofNat (n % Nat.pow 2 128) = Int.ofNat n
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h pow64_lt_pow128)]

private theorem nat_le_of_int_ofNat_le {a b : Nat}
    (h : Int.ofNat a ≤ Int.ofNat b) : a ≤ b := by
  cases a with
  | zero => exact Nat.zero_le b
  | succ a' =>
    change Int.NonNeg (Int.subNatNat b (Nat.succ a')) at h
    unfold Int.subNatNat at h
    cases hSub : Nat.succ a' - b with
    | zero => exact Nat.le_of_sub_eq_zero hSub
    | succ _ => rw [hSub] at h; nomatch h

private theorem nat_lt_pow64_of_le_usizeMax {n : Nat}
    (h : Int.ofNat n ≤ (18446744073709551615 : Int)) :
    n < Nat.pow 2 64 := by
  have hLe : n ≤ 18446744073709551615 := nat_le_of_int_ofNat_le h
  rw [← usizeMax_add_one]
  exact Nat.lt_succ_of_le hLe

private theorem not_lt_zero (n : Nat) : ¬ (Int.ofNat n < 0) :=
  fun h => nomatch h

private theorem not_ge_pow128 {n : Nat} (h : n < Nat.pow 2 128) :
    ¬ (HPow.hPow (2 : Int) 128 ≤ Int.ofNat n) := by
  intro hGe
  have hPow : HPow.hPow (2 : Int) 128 =
      Int.ofNat (Nat.succ (Nat.pow 2 128 - 1)) := by decide
  rw [hPow] at hGe
  change Int.NonNeg
    (Int.subNatNat n (Nat.succ (Nat.pow 2 128 - 1))) at hGe
  have hS : Nat.succ (Nat.pow 2 128 - 1) = Nat.pow 2 128 := by decide
  rw [hS] at hGe
  unfold Int.subNatNat at hGe
  cases hSub : Nat.pow 2 128 - n with
  | zero => exact Nat.not_le_of_gt h (Nat.le_of_sub_eq_zero hSub)
  | succ k => rw [hSub] at hGe; nomatch hGe

private theorem trunc_with_host_overflow_usize {n : Nat} (h : n < Nat.pow 2 64) :
    truncateScalarWithHostOverflow .isize false (Int.ofNat n) =
      .ok (⟨.isize, false, BitVec.ofNat 128 n⟩, false) := by
  have hB : bvOfInt 128 (Int.ofNat n) = BitVec.ofNat 128 n := by
    change BitVec.ofNat 128 (n % Nat.pow 2 128) = _
    rw [Nat.mod_eq_of_lt (Nat.lt_trans h pow64_lt_pow128)]
  have hTrunc : truncateScalar .isize false (Int.ofNat n) =
      .ok (⟨.isize, false, BitVec.ofNat 128 n⟩, false) := by
    unfold truncateScalar
    rw [ite_bool_false rfl]
    dsimp only
    rw [hB, trunc_ofNat h, bne_self_eq_false]
  unfold truncateScalarWithHostOverflow
  rw [hTrunc]
  dsimp only
  unfold intHostOverflow
  rw [ite_bool_false rfl,
    decide_eq_false (not_lt_zero n),
    decide_eq_false (not_ge_pow128 (Nat.lt_trans h pow64_lt_pow128))]
  rfl

private theorem int_ofNat_sub_of_le {a b : Nat} (h : b ≤ a) :
    Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := by
  cases b with
  | zero =>
    rw [Nat.sub_zero]
    rfl
  | succ b' =>
    change Int.subNatNat a (b' + 1) = Int.ofNat (a - (b' + 1))
    unfold Int.subNatNat
    have hZ : (b' + 1) - a = 0 := Nat.sub_eq_zero_of_le h
    rw [hZ]

private theorem checkValV2_usize_inv {v : Val}
    (h : checkValV2 v (.int .isize false) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨.isize, false, bits⟩ ∧ truncateBits .isize bits = bits :=
  checkValV2_int_iff.mp h

private theorem two_usize_args_inv {args : List Val}
    (h : checkArgsMatchV2 args [.int .isize false, .int .isize false] = true) :
    ∃ (a b : BitVec 128),
      args = [.scalar ⟨.isize, false, a⟩, .scalar ⟨.isize, false, b⟩] ∧
      truncateBits .isize a = a ∧ truncateBits .isize b = b := by
  cases args with
  | nil => unfold checkArgsMatchV2 at h; nomatch h
  | cons v0 rest =>
    cases rest with
    | nil =>
      unfold checkArgsMatchV2 at h
      have hR := bool_and_right' h
      unfold checkArgsMatchV2 at hR
      nomatch hR
    | cons v1 rest2 =>
      cases rest2 with
      | cons _ _ =>
        unfold checkArgsMatchV2 at h
        have hR := bool_and_right' (bool_and_right' h)
        unfold checkArgsMatchV2 at hR
        nomatch hR
      | nil =>
        unfold checkArgsMatchV2 at h
        have h0 := bool_and_left' h
        have h1 := bool_and_left' (bool_and_right' h)
        let ⟨a, ha, hta⟩ := checkValV2_usize_inv h0
        let ⟨b, hb, htb⟩ := checkValV2_usize_inv h1
        exact ⟨a, b, by rw [ha, hb], hta, htb⟩

/-! ## Checked-Arithmetic `NumExt::unchecked_{add,sub,mul}` Shared Stepper -/

private theorem evalStepV2_checkedArith_ok {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId}
    {locals locals1 locals2 : List LocalSlot} {cm : CallerMemory} {m : MemoryState}
    {op : CoreCallOp} {unwind : UnwindAction}
    {aSv bSv resSv : ScalarVal}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks 0 = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements 5 = none)
    (hEnd : Nat.beq 5 bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op [.move ⟨4, []⟩, .move ⟨5, []⟩] ⟨3, []⟩ (some 1) unwind)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals 3 = some (.option (.int .isize false)))
    (hArgs : evalArgOperandsV2 body.locals locals m [.move ⟨4, []⟩, .move ⟨5, []⟩] =
      .ok ([(.int .isize false, .scalar aSv), (.int .isize false, .scalar bSv)], locals1, m))
    (hDstSlot : Trusted.MirSemantics.getElem? locals1 3 = some (.immediate none))
    (hExec : execCoreCallOpWithMemOutcome m op
      [(.int .isize false, .scalar aSv), (.int .isize false, .scalar bSv)]
      (.option (.int .isize false)) =
      .ok (.optionVal (some (.scalar resSv))) m)
    (hWrite : writePlaceV2 body.locals locals1 m ⟨3, []⟩ (.option (.int .isize false))
      (.optionVal (some (.scalar resSv))) = .ok (locals2, m)) :
    evalStepV2 p (stateV2 (frameV2 defId 0 5 locals) cm m) =
      .step (stateV2 (frameV2 defId 1 0 locals2) cm m) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hDstTy]
  dsimp only
  rw [hArgs]
  dsimp only
  rw [hDstSlot]
  dsimp only
  rw [hExec]
  dsimp only
  rw [hWrite]
  rfl

private theorem evalStepV2_switchInt_one {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId}
    {locals locals1 : List LocalSlot} {cm : CallerMemory} {m : MemoryState}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks 1 = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements 4 = none)
    (hEnd : Nat.beq 4 bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt (.move ⟨6, []⟩)
      ⟨[(BitVec.ofNat 128 0, 3), (BitVec.ofNat 128 1, 4)], 2⟩)
    (hOp : evalPrimitiveOperandV2 body.locals locals m (.move ⟨6, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, locals1, m)) :
    evalStepV2 p (stateV2 (frameV2 defId 1 4 locals) cm m) =
      .step (stateV2 (frameV2 defId 4 0 locals1) cm m) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hOp]
  rfl

private theorem checkValV2_isize_one :
    checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩) (.int .isize true) = true := by
  decide

private theorem numExt_exec {defId : DefId} {body : Body}
    {op : CoreCallOp} {unwind : UnwindAction}
    {a b : BitVec 128} {res : Nat} {q : Query}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hArgs : q.args = [.scalar ⟨.isize, false, a⟩, .scalar ⟨.isize, false, b⟩])
    (hParams : (body.locals.drop 1).take body.argumentCount =
      [.int .isize false, .int .isize false])
    (hInit : ∀ v1 v2 : Val, initLocalsLoop body [v1, v2] 0 body.locals =
      [.immediate none, .immediate (some v1), .immediate (some v2),
       .dead, .dead, .dead, .immediate none, .dead, .dead])
    (hResLt : res < Nat.pow 2 64)
    (hCore : ∀ (m : MemoryState),
      execCoreCallOpWithMemOutcome m op
        [(.int .isize false, .scalar ⟨.isize, false, a⟩),
         (.int .isize false, .scalar ⟨.isize, false, b⟩)]
        (.option (.int .isize false)) =
      .ok (.optionVal (some (usizeVal res))) m)
    (hBB0 : ∀ bb, Trusted.MirSemantics.getElem? body.basicBlocks 0 = some bb →
      Trusted.MirSemantics.getElem? bb.statements 0 = some (.storageLive 3) ∧
      Trusted.MirSemantics.getElem? bb.statements 1 = some (.storageLive 4) ∧
      Trusted.MirSemantics.getElem? bb.statements 2 =
        some (.assign ⟨4, []⟩ (.use (.copy ⟨1, []⟩))) ∧
      Trusted.MirSemantics.getElem? bb.statements 3 = some (.storageLive 5) ∧
      Trusted.MirSemantics.getElem? bb.statements 4 =
        some (.assign ⟨5, []⟩ (.use (.copy ⟨2, []⟩))) ∧
      Trusted.MirSemantics.getElem? bb.statements 5 = none ∧
      Nat.beq 5 bb.statements.length = true ∧
      bb.terminator = .coreCall op [.move ⟨4, []⟩, .move ⟨5, []⟩] ⟨3, []⟩ (some 1) unwind)
    (hBB0Ex : ∃ bb, Trusted.MirSemantics.getElem? body.basicBlocks 0 = some bb)
    (hBB1 : ∀ bb, Trusted.MirSemantics.getElem? body.basicBlocks 1 = some bb →
      Trusted.MirSemantics.getElem? bb.statements 0 = some (.storageDead 5) ∧
      Trusted.MirSemantics.getElem? bb.statements 1 = some (.storageDead 4) ∧
      Trusted.MirSemantics.getElem? bb.statements 2 = some .nop ∧
      Trusted.MirSemantics.getElem? bb.statements 3 =
        some (.assign ⟨6, []⟩ (.discriminant ⟨3, []⟩)) ∧
      Trusted.MirSemantics.getElem? bb.statements 4 = none ∧
      Nat.beq 4 bb.statements.length = true ∧
      bb.terminator = .switchInt (.move ⟨6, []⟩)
        ⟨[(BitVec.ofNat 128 0, 3), (BitVec.ofNat 128 1, 4)], 2⟩)
    (hBB1Ex : ∃ bb, Trusted.MirSemantics.getElem? body.basicBlocks 1 = some bb)
    (hBB4 : ∀ bb, Trusted.MirSemantics.getElem? body.basicBlocks 4 = some bb →
      Trusted.MirSemantics.getElem? bb.statements 0 = some (.storageLive 7) ∧
      Trusted.MirSemantics.getElem? bb.statements 1 =
        some (.assign ⟨7, []⟩ (.use (.copy ⟨3, [.downcast 1, .field 0 (.int .isize false)]⟩))) ∧
      Trusted.MirSemantics.getElem? bb.statements 2 =
        some (.assign ⟨0, []⟩ (.use (.copy ⟨7, []⟩))) ∧
      Trusted.MirSemantics.getElem? bb.statements 3 = some (.storageDead 7) ∧
      Trusted.MirSemantics.getElem? bb.statements 4 = some (.storageDead 3) ∧
      Trusted.MirSemantics.getElem? bb.statements 5 = none ∧
      Nat.beq 5 bb.statements.length = true ∧
      bb.terminator = .return_ ∧
      bb.cleanup = false)
    (hBB4Ex : ∃ bb, Trusted.MirSemantics.getElem? body.basicBlocks 4 = some bb)
    (hLocs : body.locals =
      [.int .isize false, .int .isize false, .int .isize false,
       .option (.int .isize false), .int .isize false, .int .isize false,
       .int .isize true, .int .isize false, .never]) :
    execProgV2 (entryProgForBody Captured.program defId) 17 q
      (fun o => o = .returned ⟨usizeVal res, q.callerMem⟩) := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hCheckArgs : checkArgsMatchV2
      [.scalar ⟨.isize, false, a⟩, .scalar ⟨.isize, false, b⟩]
      [.int .isize false, .int .isize false] = true := by
    have h := hValid.2.1
    rw [hArgs, hParams] at h
    exact h
  have hCheckA : checkValV2 (.scalar ⟨.isize, false, a⟩) (.int .isize false) = true := by
    unfold checkArgsMatchV2 at hCheckArgs
    exact bool_and_left' hCheckArgs
  have hCheckB : checkValV2 (.scalar ⟨.isize, false, b⟩) (.int .isize false) = true := by
    unfold checkArgsMatchV2 at hCheckArgs
    have hTail := bool_and_right' hCheckArgs
    unfold checkArgsMatchV2 at hTail
    exact bool_and_left' hTail
  have hCheckRes : checkValV2 (usizeVal res) (.int .isize false) = true :=
    checkValV2_usize_of_lt hResLt
  have hCheckOpt : checkValV2 (.optionVal (some (.scalar ⟨.isize, false, BitVec.ofNat 128 res⟩)))
      (.option (.int .isize false)) = true := by
    unfold checkValV2
    exact hCheckRes
  let va : Val := .scalar ⟨.isize, false, a⟩
  let vb : Val := .scalar ⟨.isize, false, b⟩
  let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
  have hInitState :
      initStateV2 (entryProgForBody Captured.program defId) q =
      .ok (stateV2 (frameV2 defId 0 0
        [.immediate none, .immediate (some va), .immediate (some vb),
         .dead, .dead, .dead, .immediate none, .dead, .dead])
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    have h := ctx.initStateV2_ok_frameV2 hBody hAdm hValid (by rw [hParams]; rfl)
    rw [hArgs, hInit] at h
    exact h
  let ⟨bb0, hbb0⟩ := hBB0Ex
  let ⟨s00, s01, s02, s03, s04, s05, e0, t0⟩ := hBB0 bb0 hbb0
  let ⟨bb1, hbb1⟩ := hBB1Ex
  let ⟨s10, s11, s12, s13, s14, e1, t1⟩ := hBB1 bb1 hbb1
  let ⟨bb4, hbb4⟩ := hBB4Ex
  let ⟨s40, s41, s42, s43, s44, s45, e4, t4, c4⟩ := hBB4 bb4 hbb4
  have hBodyE : Trusted.MirSemantics.getElem?
      (entryProgForBody Captured.program defId).bodies defId = some body := hBody
  have hL0 : Trusted.MirSemantics.getElem? body.locals 0 = some (.int .isize false) := by rw [hLocs]; rfl
  have hL3 : Trusted.MirSemantics.getElem? body.locals 3 = some (.option (.int .isize false)) := by rw [hLocs]; rfl
  have hL4 : Trusted.MirSemantics.getElem? body.locals 4 = some (.int .isize false) := by rw [hLocs]; rfl
  have hL5 : Trusted.MirSemantics.getElem? body.locals 5 = some (.int .isize false) := by rw [hLocs]; rfl
  have hL7 : Trusted.MirSemantics.getElem? body.locals 7 = some (.int .isize false) := by rw [hLocs]; rfl
  unfold execProgV2
  rw [hInitState]
  apply execOutcomeStateV2_step (evalStepV2_storageLive hBodyE hbb0 s00 hL3 rfl rfl rfl)
  apply execOutcomeStateV2_step (evalStepV2_storageLive hBodyE hbb0 s01 hL4 rfl rfl rfl)
  apply execOutcomeStateV2_step (evalStepV2_assign_local hBodyE hbb0 s02 (by rw [hLocs]; rfl)
    (by rw [hLocs]; rfl)
    (writePlaceDestV2_immediate_ok hCheckA rfl rfl))
  apply execOutcomeStateV2_step (evalStepV2_storageLive hBodyE hbb0 s03 hL5 rfl rfl rfl)
  apply execOutcomeStateV2_step (evalStepV2_assign_local hBodyE hbb0 s04 (by rw [hLocs]; rfl)
    (by rw [hLocs]; rfl)
    (writePlaceDestV2_immediate_ok hCheckB rfl rfl))
  apply execOutcomeStateV2_step (evalStepV2_checkedArith_ok hBodyE hbb0 s05 e0 t0 hL3
    (by rw [hLocs]; rfl)
    rfl
    (hCore _)
    (by rw [hLocs]; unfold writePlaceV2 resolvePlaceDestV2 writePlaceDestV2; dsimp only; rw [hCheckOpt]; rfl))
  apply execOutcomeStateV2_step (evalStepV2_storageDead hBodyE hbb1 s10 rfl rfl rfl rfl)
  apply execOutcomeStateV2_step (evalStepV2_storageDead hBodyE hbb1 s11 rfl rfl rfl rfl)
  apply execOutcomeStateV2_step (evalStepV2_nop hBodyE hbb1 s12)
  apply execOutcomeStateV2_step (evalStepV2_assign_local hBodyE hbb1 s13 (by rw [hLocs]; rfl)
    (by rw [hLocs]; rfl)
    (writePlaceDestV2_immediate_ok checkValV2_isize_one rfl rfl))
  apply execOutcomeStateV2_step (evalStepV2_switchInt_one hBodyE hbb1 s14 e1 t1
    (by rw [hLocs]; rfl))
  apply execOutcomeStateV2_step (evalStepV2_storageLive hBodyE hbb4 s40 hL7 rfl rfl rfl)
  apply execOutcomeStateV2_step (evalStepV2_assign_local hBodyE hbb4 s41 (by rw [hLocs]; rfl)
    (by rw [hLocs]; rfl)
    (writePlaceDestV2_immediate_ok hCheckRes rfl rfl))
  apply execOutcomeStateV2_step (evalStepV2_assign_local hBodyE hbb4 s42 (by rw [hLocs]; rfl)
    (by rw [hLocs]; rfl)
    (writePlaceDestV2_immediate_ok hCheckRes rfl rfl))
  apply execOutcomeStateV2_step (evalStepV2_storageDead hBodyE hbb4 s43 rfl rfl rfl rfl)
  apply execOutcomeStateV2_step (evalStepV2_storageDead hBodyE hbb4 s44 rfl rfl rfl rfl)
  exact execOutcomeStateV2_done
    (evalStepV2_return_ok hBodyE hbb4 s45 e4 t4 c4 hL0 rfl rfl rfl rfl rfl)
    (by rw [extractReturnMemoryV2_entryMemory,
      extractCallerMemory_entry q.callerMem hCM])

private def zeroQuery : Query :=
  ⟨[.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩,
    .scalar ⟨.isize, false, BitVec.ofNat 128 0⟩], ⟨[]⟩⟩

private theorem valid_zeroQuery_of {body : Body}
    (hArgs : checkArgsMatchV2 zeroQuery.args
      ((body.locals.drop 1).take body.argumentCount) = true)
    (hRefs : refsValidInMemList (entryMemoryWithCaller zeroQuery.callerMem)
      ((body.locals.drop 1).take body.argumentCount) zeroQuery.args = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller zeroQuery.callerMem)
        ((body.locals.drop 1).take body.argumentCount) zeroQuery.args) = true) :
    ValidEntryArgsV2 body zeroQuery :=
  ⟨rfl, hArgs, hRefs, hDisj⟩

/-! ## Body 0 (`fn0`): `unchecked_add` -/

private theorem body0_core {q : Query}
    (hValid : ValidEntryArgsV2 Captured.body_0 q)
    (hPre : Spec.fn0_safety q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    SatisfiesSafeContractV2 (entryProgForBody Captured.program 0) q Spec.fn0_contract ∧
    ¬ DivergesV2 (entryProgForBody Captured.program 0) q := by
  let ⟨a, b, hArgs, hTA, hTB⟩ := two_usize_args_inv hValid.2.1
  have hPreNat : a.toNat + b.toNat < Nat.pow 2 64 := by
    unfold Spec.fn0_safety Spec.specArg Spec.specInt at hPre
    rw [hArgs] at hPre
    dsimp only [Trusted.MirSemantics.getElem?] at hPre
    rw [scalarAsInt_usize hTA, scalarAsInt_usize hTB] at hPre
    exact nat_lt_pow64_of_le_usizeMax hPre
  have hExec := numExt_exec (defId := 0) (body := Captured.body_0)
    (op := .numCheckedAdd .isize false) (unwind := .continue_)
    rfl (by decide) hValid hArgs rfl (fun _ _ => rfl) hPreNat
    (fun m => by
      dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
        execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
        execCoreContractOpOutcome, execCoreContractOpInfallible, CoreCallOutcome.ofExcept, execCheckedArith]
      rw [decodeScalar_usize hTA, decodeScalar_usize hTB]
      have hAdd : Int.ofNat a.toNat + Int.ofNat b.toNat = Int.ofNat (a.toNat + b.toNat) := rfl
      rw [hAdd, trunc_with_host_overflow_usize hPreNat]
      rfl)
    (fun bb h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨_, rfl⟩
    (fun bb h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨_, rfl⟩
    (fun bb h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨_, rfl⟩
    rfl
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  refine ⟨hRes.1, ?_, hRes.2.2.1⟩
  unfold SatisfiesSafeContractV2
  intro _
  apply hRes.2.2.2 (Spec.fn0_contract.post q)
  unfold SafeContractV2.post Spec.fn0_contract Spec.fn0_post Spec.specArg
  dsimp only
  rw [hArgs]
  dsimp only [Trusted.MirSemantics.getElem?]
  rw [specInt_usizeVal hPreNat]
  unfold Spec.specInt
  dsimp only
  rw [scalarAsInt_usize hTA, scalarAsInt_usize hTB]
  rfl

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0
      (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.fn0_obligation Captured.program := by
  have hId : Captured.body_0.identity = Spec.fn0_id := by decide
  have hAdm : BodyStaticAdmittedV2 Captured.program Captured.body_0 = true := by decide
  refine ⟨⟨rfl, hAdm, fun q hValid hSafe => ?_⟩, ?_⟩
  · have hPre : Spec.fn0_safety q := by
      have h := hSafe rfl
      unfold Spec.specs Spec.safety at h
      dsimp only at h
      rw [hId] at h
      have hEq : stringBeq Spec.fn0_id Spec.fn0_id = true := by decide
      rw [hEq] at h
      exact h
    exact (body0_core hValid hPre).1
  · unfold Spec.fn0_obligation Spec.fn0_defId
    refine ⟨hId, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, hAdm, fun q hValid hPre => (body0_core hValid hPre).2.1 hPre⟩,
      fun q hValid hPre => (body0_core hValid hPre).2.2,
      ⟨zeroQuery, valid_zeroQuery_of (by decide) (by decide) (by decide), by
        unfold Spec.fn0_contract SafeContractV2.behaviorPre Spec.fn0_safety Spec.specArg Spec.specInt zeroQuery
        dsimp only [Trusted.MirSemantics.getElem?, scalarAsInt, decodeScalar]
        decide⟩⟩

/-! ## Body 1 (`fn2`): `unchecked_sub` -/

private theorem body1_core {q : Query}
    (hValid : ValidEntryArgsV2 Captured.body_1 q)
    (hPre : Spec.fn2_safety q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    SatisfiesSafeContractV2 (entryProgForBody Captured.program 1) q Spec.fn2_contract ∧
    ¬ DivergesV2 (entryProgForBody Captured.program 1) q := by
  let ⟨a, b, hArgs, hTA, hTB⟩ := two_usize_args_inv hValid.2.1
  have hPreNat : b.toNat ≤ a.toNat := by
    unfold Spec.fn2_safety Spec.specArg Spec.specInt at hPre
    rw [hArgs] at hPre
    dsimp only [Trusted.MirSemantics.getElem?] at hPre
    rw [scalarAsInt_usize hTA, scalarAsInt_usize hTB] at hPre
    exact nat_le_of_int_ofNat_le hPre
  have hSubLt : a.toNat - b.toNat < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (toNat_lt_pow64_of_trunc hTA)
  have hExec := numExt_exec (defId := 1) (body := Captured.body_1)
    (op := .numCheckedSub .isize false) (unwind := .continue_)
    rfl (by decide) hValid hArgs rfl (fun _ _ => rfl) hSubLt
    (fun m => by
      dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
        execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
        execCoreContractOpOutcome, execCoreContractOpInfallible, CoreCallOutcome.ofExcept, execCheckedArith]
      rw [decodeScalar_usize hTA, decodeScalar_usize hTB,
        int_ofNat_sub_of_le hPreNat, trunc_with_host_overflow_usize hSubLt]
      rfl)
    (fun bb h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨_, rfl⟩
    (fun bb h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨_, rfl⟩
    (fun bb h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨_, rfl⟩
    rfl
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  refine ⟨hRes.1, ?_, hRes.2.2.1⟩
  unfold SatisfiesSafeContractV2
  intro _
  apply hRes.2.2.2 (Spec.fn2_contract.post q)
  unfold SafeContractV2.post Spec.fn2_contract Spec.fn2_post Spec.specArg
  dsimp only
  rw [hArgs]
  dsimp only [Trusted.MirSemantics.getElem?]
  rw [specInt_usizeVal hSubLt]
  unfold Spec.specInt
  dsimp only
  rw [scalarAsInt_usize hTA, scalarAsInt_usize hTB, int_ofNat_sub_of_le hPreNat]

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1
      (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.fn2_obligation Captured.program := by
  have hId : Captured.body_1.identity = Spec.fn2_id := by decide
  have hAdm : BodyStaticAdmittedV2 Captured.program Captured.body_1 = true := by decide
  refine ⟨⟨rfl, hAdm, fun q hValid hSafe => ?_⟩, ?_⟩
  · have hPre : Spec.fn2_safety q := by
      have h := hSafe rfl
      unfold Spec.specs Spec.safety at h
      dsimp only at h
      rw [hId] at h
      have hNe0 : stringBeq Spec.fn2_id Spec.fn0_id = false := by decide
      have hNe1 : stringBeq Spec.fn2_id Spec.fn1_id = false := by decide
      have hEq2 : stringBeq Spec.fn2_id Spec.fn2_id = true := by decide
      rw [hNe0, hNe1, hEq2] at h
      exact h
    exact (body1_core hValid hPre).1
  · unfold Spec.fn2_obligation Spec.fn2_defId
    refine ⟨hId, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, hAdm, fun q hValid hPre => (body1_core hValid hPre).2.1 hPre⟩,
      fun q hValid hPre => (body1_core hValid hPre).2.2,
      ⟨zeroQuery, valid_zeroQuery_of (by decide) (by decide) (by decide), by
        unfold Spec.fn2_contract SafeContractV2.behaviorPre Spec.fn2_safety Spec.specArg Spec.specInt zeroQuery
        dsimp only [Trusted.MirSemantics.getElem?, scalarAsInt, decodeScalar]
        decide⟩⟩

/-! ## Body 2 (`fn1`): `unchecked_mul` -/

private theorem body2_core {q : Query}
    (hValid : ValidEntryArgsV2 Captured.body_2 q)
    (hPre : Spec.fn1_safety q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q ∧
    SatisfiesSafeContractV2 (entryProgForBody Captured.program 2) q Spec.fn1_contract ∧
    ¬ DivergesV2 (entryProgForBody Captured.program 2) q := by
  let ⟨a, b, hArgs, hTA, hTB⟩ := two_usize_args_inv hValid.2.1
  have hPreNat : a.toNat * b.toNat < Nat.pow 2 64 := by
    unfold Spec.fn1_safety Spec.specArg Spec.specInt at hPre
    rw [hArgs] at hPre
    dsimp only [Trusted.MirSemantics.getElem?] at hPre
    rw [scalarAsInt_usize hTA, scalarAsInt_usize hTB] at hPre
    exact nat_lt_pow64_of_le_usizeMax hPre
  have hExec := numExt_exec (defId := 2) (body := Captured.body_2)
    (op := .numCheckedMul .isize false) (unwind := .continue_)
    rfl (by decide) hValid hArgs rfl (fun _ _ => rfl) hPreNat
    (fun m => by
      dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
        execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
        execCoreContractOpOutcome, execCoreContractOpInfallible, CoreCallOutcome.ofExcept, execCheckedArith]
      rw [decodeScalar_usize hTA, decodeScalar_usize hTB]
      have hMul : Int.ofNat a.toNat * Int.ofNat b.toNat = Int.ofNat (a.toNat * b.toNat) := rfl
      rw [hMul, trunc_with_host_overflow_usize hPreNat]
      rfl)
    (fun bb h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨_, rfl⟩
    (fun bb h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨_, rfl⟩
    (fun bb h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨_, rfl⟩
    rfl
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  refine ⟨hRes.1, ?_, hRes.2.2.1⟩
  unfold SatisfiesSafeContractV2
  intro _
  apply hRes.2.2.2 (Spec.fn1_contract.post q)
  unfold SafeContractV2.post Spec.fn1_contract Spec.fn1_post Spec.specArg
  dsimp only
  rw [hArgs]
  dsimp only [Trusted.MirSemantics.getElem?]
  rw [specInt_usizeVal hPreNat]
  unfold Spec.specInt
  dsimp only
  rw [scalarAsInt_usize hTA, scalarAsInt_usize hTB]
  rfl

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2
      (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.fn1_obligation Captured.program := by
  have hId : Captured.body_2.identity = Spec.fn1_id := by decide
  have hAdm : BodyStaticAdmittedV2 Captured.program Captured.body_2 = true := by decide
  refine ⟨⟨rfl, hAdm, fun q hValid hSafe => ?_⟩, ?_⟩
  · have hPre : Spec.fn1_safety q := by
      have h := hSafe rfl
      unfold Spec.specs Spec.safety at h
      dsimp only at h
      rw [hId] at h
      have hNe0 : stringBeq Spec.fn1_id Spec.fn0_id = false := by decide
      have hEq1 : stringBeq Spec.fn1_id Spec.fn1_id = true := by decide
      rw [hNe0, hEq1] at h
      exact h
    exact (body2_core hValid hPre).1
  · unfold Spec.fn1_obligation Spec.fn1_defId
    refine ⟨hId, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, hAdm, fun q hValid hPre => (body2_core hValid hPre).2.1 hPre⟩,
      fun q hValid hPre => (body2_core hValid hPre).2.2,
      ⟨zeroQuery, valid_zeroQuery_of (by decide) (by decide) (by decide), by
        unfold Spec.fn1_contract SafeContractV2.behaviorPre Spec.fn1_safety Spec.specArg Spec.specInt zeroQuery
        dsimp only [Trusted.MirSemantics.getElem?, scalarAsInt, decodeScalar]
        decide⟩⟩

/-! ## Top-Level Claim -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · exact
      forall_getElem?_cons body0_verified.1 (
      forall_getElem?_cons body1_verified.1 (
      forall_getElem?_cons body2_verified.1 (
      forall_getElem?_nil)))
  · exact ⟨body0_verified.2, body2_verified.2, body1_verified.2⟩

end Proof
