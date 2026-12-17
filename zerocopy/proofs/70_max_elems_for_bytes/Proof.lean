-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Omega
import Init.SimpLemmas
import Init.RCases
import Init.Data.List.Basic
import Init.Data.Nat.Bitwise.Lemmas
import Expected
import Anneal.InitLemmas
import Anneal.NatBitwise
import Anneal.MirWp.V2StepShield
import Anneal.MirWp.V2Memory
import Anneal.MirWp.ProofErgonomics
import Anneal.CallSummaryV2
import Anneal.AiPcc.MirBridge

namespace Proof

/-!
# Proof of `layout::max_elems_for_bytes`

1. **Steps.** `st_stmt`, `st_assign`, `st_coreCall`, `st_switch`, and
   `st_assert` each extend a `wpUntilV2` run backwards across one step of the
   active frame. Values of type `usize` and `NonZeroUsize` are `u64v x` for
   `x : BitVec 64`. The step rules and scalar operations are those of unit
   `65_trailing_slice_size_for_elems_unchecked`.
2. **Run.** `mefb_run` steps through `max_elems_for_bytes`: the division by the
   nonzero `elem_size` (`bin_div`, after the `divByZero` assertion passes by
   `bin_eq_zero`), then `checked_mul`, which `core_checkedMul` evaluates to
   `Some` because `bytes / elem_size * elem_size <= bytes` fits in `usize`.
   The `switchInt` on its discriminant therefore takes the `Some` arm, so the
   `const_unreachable!()` arm is never reached.
3. **Unit theorem.** `mefb_correct` decodes a valid entry, turns the run into
   `WellFormedV2` and `Spec.returnsExactly` with `entry_of_run`, and proves
   the Kani postcondition from `Nat.div_add_mod` and `Nat.mod_lt`. `verify`
   assembles `UnitTheoremV2`.
-/

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## Values -/

abbrev usizeTy : MirTy := .int .isize false
abbrev nzTy : MirTy := .nonZero .isize false

/-- The `usize` value with bits `x`. -/
abbrev u64v (x : BitVec 64) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩

abbrev iv (v : Val) : LocalSlot := .immediate (some v)
abbrev un : LocalSlot := .immediate none

/-- Frame of body `d` at block `b`, statement `i`, with locals `L`, returning
into `rd` and continuing at `rt`. -/
abbrev fr (d : DefId) (b i : Nat) (L : List LocalSlot) (rd : Option Place)
    (rt : Option BasicBlockId) : FrameState :=
  { defId := d, blockIdx := b, stmtIdx := i, locals := L, retDst? := rd,
    retTarget? := rt }

/-- The captured program with entry body `d`. Every body of the unit runs in
it, both as the entry body and as a callee. -/
noncomputable abbrev PG (d : DefId) : Program :=
  entryProgForBody Captured.program d

theorem u64_lt (x : BitVec 64) : x.toNat < Nat.pow 2 64 := x.isLt

theorem u64_toNat128 (x : BitVec 64) :
    (BitVec.ofNat 128 x.toNat).toNat = x.toNat :=
  toNat_bvOfNat_128 (Nat.lt_trans (u64_lt x) (by decide))

theorem u64_lt_mod (x : BitVec 64) :
    (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .isize := by
  rw [u64_toNat128]; exact u64_lt x

theorem chk_u64 (x : BitVec 64) : checkValV2 (u64v x) usizeTy = true :=
  checkVal_scalar_of_toNat_lt (w := .isize) (s := false)
    (x := BitVec.ofNat 128 x.toNat) (u64_lt_mod x)

/-! ## Steps

Each rule extends a `wpUntilV2` run backwards across one step of the active
frame `fr d b i L rd rt` above arbitrary caller frames. -/

section Steps

variable {p : Program} {stop : State → Prop} {onDone : TerminalOut → Prop}
  {onFault : FaultKind → Prop} {fuel : Nat} {body : Body} {bb : BasicBlock}
  {d : DefId} {b i : Nat} {L L1 L2 : List LocalSlot} {rd : Option Place}
  {rt : Option BasicBlockId} {callers : List FrameState} {cm : CallerMemory}
  {m m1 m2 m3 : MemoryState}

/-- A statement whose effect on the frame is computed by reduction. -/
theorem st_stmt {stmt : StatementKind}
    (hBody : activeFrameBody p (fr d b i L rd rt) = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = some stmt)
    (hS : evalStatementV2 body (fr d b i L rd rt) m cm stmt =
      .step (mkStateV2 [fr d b (i + 1) L1 rd rt] cm m1))
    (hK : wpUntilV2 p stop onDone onFault fuel
      (mkStateV2 (fr d b (i + 1) L1 rd rt :: callers) cm m1)) :
    wpUntilV2 p stop onDone onFault (fuel + 1)
      (mkStateV2 (fr d b i L rd rt :: callers) cm m) :=
  wpUntilV2_step_eq (evalStepV2_stmt_frame_step hBody hBB hStmt hS) hK

/-- An assignment to an unprojected local. -/
theorem st_assign {k : LocalId} {rv : Rvalue} {ty : MirTy} {v : Val}
    {old : Option Val}
    (hBody : activeFrameBody p (fr d b i L rd rt) = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign ⟨k, []⟩ rv))
    (hTy : placeStaticTyV2 body.locals ⟨k, []⟩ = some ty)
    (hRv : evalRvalueV2 body.locals L m ty rv body.vtables = .ok (v, L1, m1))
    (hChk : checkValV2 v ty = true)
    (hGet : Trusted.MirSemantics.getElem? L1 k = some (.immediate old))
    (hSet : setElem? L1 k (.immediate (some v)) = some L2)
    (hHaz : checkAssignCopyHazardV2 body.locals L m (.local k) ty rv = .ok ())
    (hK : wpUntilV2 p stop onDone onFault fuel
      (mkStateV2 (fr d b (i + 1) L2 rd rt :: callers) cm m1)) :
    wpUntilV2 p stop onDone onFault (fuel + 1)
      (mkStateV2 (fr d b i L rd rt :: callers) cm m) :=
  wpUntilV2_step_eq
    (evalStepV2_assign_local_callers (f := fr d b i L rd rt) hBody hBB hStmt
      hTy hRv (writePlaceDestV2_immediate_ok hChk hGet hSet) hHaz) hK

/-- Writing a checked value to an unprojected, immediate local. -/
theorem wr_local {bl : List MirTy} {k : LocalId} {ty : MirTy} {v : Val}
    {old : Option Val}
    (hChk : checkValV2 v ty = true)
    (hGet : Trusted.MirSemantics.getElem? L k = some (.immediate old))
    (hSet : setElem? L k (.immediate (some v)) = some L2) :
    writePlaceV2 bl L m ⟨k, []⟩ ty v = .ok (L2, m) := by
  unfold writePlaceV2
  exact writePlaceDestV2_immediate_ok hChk hGet hSet

/-- A `.coreCall` terminator. -/
theorem st_coreCall {op : CoreCallOp} {args : List Operand} {k : LocalId}
    {target : BasicBlockId} {uw : UnwindAction} {dstTy : MirTy}
    {typedArgs : List (MirTy × Val)} {resVal : Val} {old : Option Val}
    (hBody : activeFrameBody p (fr d b i L rd rt) = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args ⟨k, []⟩ (some target) uw)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals k = some dstTy)
    (hArgs : evalArgOperandsV2 body.locals L m args = .ok (typedArgs, L1, m1))
    (hCall : execCoreCallOpWithMemOutcome m1 op typedArgs dstTy =
      .ok resVal m2)
    (hChk : checkValV2 resVal dstTy = true)
    (hGet : Trusted.MirSemantics.getElem? L1 k = some (.immediate old))
    (hSet : setElem? L1 k (.immediate (some resVal)) = some L2)
    (hAdm : coreCallOperandsAdmittedV2 L op args ⟨k, []⟩ = true)
    (hVTab : execCoreCallOpWithVTablesOutcome body.vtables m1 op typedArgs
      dstTy = execCoreCallOpWithMemOutcome m1 op typedArgs dstTy)
    (hK : wpUntilV2 p stop onDone onFault fuel
      (mkStateV2 (fr d target 0 L2 rd rt :: callers) cm m2)) :
    wpUntilV2 p stop onDone onFault (fuel + 1)
      (mkStateV2 (fr d b i L rd rt :: callers) cm m) :=
  wpUntilV2_step_eq
    (evalStepV2_coreCall_ok (f := fr d b i L rd rt) hBody hBB hStmt hLen hTerm
      rfl hDstTy hArgs hCall (wr_local hChk hGet hSet) hAdm hVTab) hK

end Steps

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## Scalar Operations -/

/-- The `usize` value `n mod 2^64`. -/
abbrev uN (n : Nat) : Val := u64v (BitVec.ofNat 64 n)

theorem chk_nz (x : BitVec 64) (hx : x.toNat ≠ 0) :
    checkValV2 (u64v x) nzTy = true := by
  have h1 : checkVal (u64v x) usizeTy = true := chk_u64 x
  have h2 : Nat.beq (BitVec.ofNat 128 x.toNat).toNat 0 = false := by
    rw [u64_toNat128]
    cases hb : Nat.beq x.toNat 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) hx
  show (checkVal (u64v x) usizeTy && !Nat.beq (BitVec.ofNat 128 x.toNat).toNat
      0) = true
  rw [h1, h2]
  rfl

theorem core_nzGet (m : MemoryState) (x : BitVec 64) (hx : x.toNat ≠ 0) :
    execCoreCallOpWithMemOutcome m (.nonZeroGet .isize false) [(nzTy, u64v x)]
        usizeTy =
      .ok (u64v x) m := by
  have h := chk_nz x hx
  show CoreCallOutcome.ofExcept (if (!checkValV2 (u64v x) nzTy) = true
      then .error .undefined else .ok (u64v x, m)) = _
  rw [h]
  rfl

/-! ## Rvalues -/

theorem rv_binop {bl : List MirTy} {L L1 L2 : List LocalSlot} {m m1 m2
    : MemoryState}
    {ty : MirTy} {op : BinOp} {a b : Operand} {vt : List VTableDesc} {va vb res
        : Val}
    (hOp : op ≠ .offset)
    (ha : evalPrimitiveOperandV2 bl L m a = .ok (va, L1, m1))
    (hb : evalPrimitiveOperandV2 bl L1 m1 b = .ok (vb, L2, m2))
    (hop : evalBinOp op va vb = .ok res) :
    evalRvalueV2 bl L m ty (.binaryOp op a b) vt = .ok (res, L2, m2) := by
  cases op <;>
    first
    | exact absurd rfl hOp
    | (unfold evalRvalueV2; dsimp only; rw [ha]; dsimp only; rw [hb]; dsimp
        only; rw [hop])

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## More Steps and Operations -/

section Steps

variable {p : Program} {stop : State → Prop} {onDone : TerminalOut → Prop}
  {onFault : FaultKind → Prop} {fuel : Nat} {body : Body} {bb : BasicBlock}
  {d : DefId} {b i : Nat} {L L1 L2 : List LocalSlot} {rd : Option Place}
  {rt : Option BasicBlockId} {callers : List FrameState} {cm : CallerMemory}
  {m m1 m2 m3 : MemoryState}

/-- A `switchInt` terminator on an integer discriminant. -/
theorem st_switch {discr : Operand} {targets : SwitchTargets} {sv : ScalarVal}
    {target : BasicBlockId}
    (hBody : activeFrameBody p (fr d b i L rd rt) = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals L m discr =
      .ok (.scalar sv, L1, m1))
    (hBr : evalSwitchBranches sv.width sv.bits targets.otherwise
      targets.branches = .ok target)
    (hK : wpUntilV2 p stop onDone onFault fuel
      (mkStateV2 (fr d target 0 L1 rd rt :: callers) cm m1)) :
    wpUntilV2 p stop onDone onFault (fuel + 1)
      (mkStateV2 (fr d b i L rd rt :: callers) cm m) :=
  wpUntilV2_step_eq
    (evalStepV2_switchInt_scalar_callers (f := fr d b i L rd rt) hBody hBB
      hStmt hLen hTerm hDiscr hBr) hK

end Steps

/-- A struct aggregate. -/
theorem rv_struct {bl : List MirTy} {L L1 : List LocalSlot} {m m1 : MemoryState}
    {ty : MirTy} {lay : StructLayout} {fieldTys : List MirTy}
    {fields : List Operand} {vt : List VTableDesc}
    {typedVals : List (MirTy × Val)}
    (hTy : MirTy.beq ty (.struct_ lay fieldTys) = true)
    (hArgs : evalArgOperandsV2 bl L m fields = .ok (typedVals, L1, m1))
    (hMatch : typedArgsMatchV2 typedVals fieldTys = true)
    (hChk : checkValV2List (argValues typedVals) fieldTys = true) :
    evalRvalueV2 bl L m ty (.aggregateStruct (.struct_ lay fieldTys) fields) vt
        =
      .ok (.tuple (argValues typedVals), L1, m1) := by
  unfold evalRvalueV2; dsimp only; rw [hTy, hArgs]
  dsimp only; rw [hMatch, hChk]; rfl

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2

/-! ## Unchecked Operations -/

theorem ofNat64_toNat_of_lt {x : Nat} (h : x < 18446744073709551616) :
    (BitVec.ofNat 64 x).toNat = x :=
  Nat.mod_eq_of_lt h

theorem ofNat64_toNat (x : Nat) :
    (BitVec.ofNat 64 x).toNat = x % 18446744073709551616 := rfl

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2

/-! ## Assertions -/

section Steps

variable {p : Program} {stop : State → Prop} {onDone : TerminalOut → Prop}
  {onFault : FaultKind → Prop} {fuel : Nat} {body : Body} {bb : BasicBlock}
  {d : DefId} {b i : Nat} {L L1 : List LocalSlot} {rd : Option Place}
  {rt : Option BasicBlockId} {cm : CallerMemory} {m m1 : MemoryState}

/-- An `assert` terminator, in an entry frame, whose condition has its
expected value. -/
theorem st_assert {cond : Operand} {expected cv : Bool} {msg : AssertKind}
    {target : BasicBlockId} {uw : UnwindAction}
    (hBody : activeFrameBody p (fr d b i L rd rt) = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .assert cond expected msg target uw)
    (hCond : evalPrimitiveOperandV2 body.locals L m cond =
      .ok (.bool cv, L1, m1))
    (hEq : (cv == expected) = true)
    (hK : wpUntilV2 p stop onDone onFault fuel
      (mkStateV2 [fr d target 0 L1 rd rt] cm m1)) :
    wpUntilV2 p stop onDone onFault (fuel + 1)
      (mkStateV2 [fr d b i L rd rt] cm m) := by
  refine wpUntilV2_step_eq ?_ hK
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hTerm]
  dsimp only
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hCond]
  dsimp only
  rw [ite_bool_true hEq]
  rfl

end Steps

/-! ## Scalar Operations of `max_elems_for_bytes` -/

/-- `x == 0` on a nonzero `usize`. -/
theorem bin_eq_zero (x : BitVec 64) (hx : x.toNat ≠ 0) :
    evalBinOp .eq (u64v x) (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩) =
      .ok (.bool false) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).1,
    decodeScalar_unsigned_of_lt (u64_lt_mod x),
    decodeScalar_unsigned_of_lt (b := BitVec.ofNat 128 0) (by decide),
    u64_toNat128 x]
  cases h : (Int.ofNat x.toNat == Int.ofNat (BitVec.ofNat 128 0).toNat) with
  | false => rfl
  | true =>
    exact absurd (by
      have h1 := Int.ofNat.inj (eq_of_beq h)
      exact h1) hx

/-- `x / y` on `usize` values with `y` nonzero. -/
theorem bin_div (x y : BitVec 64) (hy : y.toNat ≠ 0) :
    evalBinOp .div (u64v x) (u64v y) = .ok (uN (x.toNat / y.toNat)) := by
  dsimp only [evalBinOp]
  rw [ite_bool_false (b := BinOp.div.isShift) rfl]
  show evalArithOp .div .isize false
      (decodeScalar ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩)
      (decodeScalar ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩) = _
  rw [decodeScalar_unsigned_of_lt (u64_lt_mod x),
    decodeScalar_unsigned_of_lt (u64_lt_mod y), u64_toNat128 x, u64_toNat128 y]
  dsimp only [evalArithOp]
  have hy0 : (Int.ofNat y.toNat == 0) = false := by
    cases h : (Int.ofNat y.toNat == 0) with
    | false => rfl
    | true => exact absurd (Int.ofNat.inj (eq_of_beq h)) hy
  have hDiv : intTdiv (Int.ofNat x.toNat) (Int.ofNat y.toNat) =
      Int.ofNat (x.toNat / y.toNat) := rfl
  have hq : x.toNat / y.toNat < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (u64_lt x)
  rw [ite_bool_false (b := (true && _)) (by rw [hy0]; rfl),
    ite_bool_false (b := (false && true && _)) rfl, hDiv, truncateScalar_unsigned_eq]
  dsimp only
  rw [ite_bool_false (b := (_ && BinOp.div.isUnchecked)) (Bool.and_false _),
    ite_bool_false (b := BinOp.div.isOverflowing) rfl]
  apply congrArg Except.ok
  apply congrArg (fun bv => Val.scalar ⟨.isize, false, bv⟩)
  apply bitVec_eq_of_toNat_eq
  rw [truncateBits_bvOfInt_ofNat_toNat, ofNat64_toNat_of_lt hq]
  have hqm : x.toNat / y.toNat < intWidthModulus .isize := hq
  show x.toNat / y.toNat % intWidthModulus .isize = _
  rw [Nat.mod_eq_of_lt hqm]
  exact (toNat_bvOfNat_128 (Nat.lt_trans hq (by decide))).symm

/-- `checked_mul` on `usize` values whose exact product fits in `usize`. -/
theorem core_checkedMul (m : MemoryState) (x y : BitVec 64)
    (h : x.toNat * y.toNat < 18446744073709551616) :
    execCoreCallOpWithMemOutcome m (.numCheckedMul .isize false)
      [(usizeTy, u64v x), (usizeTy, u64v y)] (.option usizeTy) =
      .ok (.optionVal (some (uN (x.toNat * y.toNat)))) m := by
  show execCoreCallWithMemOutcome m (.numCheckedMul .isize false)
    [(usizeTy, u64v x), (usizeTy, u64v y)] (.option usizeTy) = _
  unfold execCoreCallWithMemOutcome
  dsimp only
  unfold execCoreContractOpOutcome
  dsimp only
  unfold execCoreContractOpInfallible
  dsimp only
  show CoreCallOutcome.ofExcept (execCheckedArith .mul .isize false
    ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
    ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m) = _
  unfold execCheckedArith
  dsimp only
  rw [decodeScalar_unsigned_of_lt (u64_lt_mod x),
    decodeScalar_unsigned_of_lt (u64_lt_mod y), u64_toNat128 x, u64_toNat128 y]
  have hP : Int.ofNat x.toNat * Int.ofNat y.toNat =
      Int.ofNat (x.toNat * y.toNat) := rfl
  rw [hP]
  unfold truncateScalarWithHostOverflow
  rw [truncateScalar_unsigned_eq]
  dsimp only
  have h128 : x.toNat * y.toNat < Nat.pow 2 128 := Nat.lt_trans h (by decide)
  have hH : intHostOverflow false (Int.ofNat (x.toNat * y.toNat)) = false := by
    unfold intHostOverflow
    have h1 : decide (Int.ofNat (x.toNat * y.toNat) < 0) = false :=
      decide_eq_false (Int.not_lt.mpr (Int.ofNat_zero_le _))
    have h2 : decide (HPow.hPow (2 : Int) 128 ≤
        Int.ofNat (x.toNat * y.toNat)) = false := by
      apply decide_eq_false
      intro hle
      have hPowEq : (HPow.hPow (2 : Int) 128 : Int) =
          Int.ofNat (Nat.pow 2 128) := rfl
      rw [hPowEq] at hle
      exact Nat.not_lt_of_ge (Int.ofNat_le.mp hle) h128
    rw [h1, h2]
    rfl
  have hBv : (bvOfInt 128 (Int.ofNat (x.toNat * y.toNat))).toNat =
      x.toNat * y.toNat := by
    rw [bvOfInt_ofNat_toNat]
    exact Nat.mod_eq_of_lt h128
  have hT : truncateBits .isize (bvOfInt 128 (Int.ofNat (x.toNat * y.toNat))) =
      bvOfInt 128 (Int.ofNat (x.toNat * y.toNat)) := by
    apply bitVec_eq_of_toNat_eq
    rw [truncateBits_bvOfInt_ofNat_toNat, hBv]
    exact Nat.mod_eq_of_lt h
  have hBits : bvOfInt 128 (Int.ofNat (x.toNat * y.toNat)) =
      BitVec.ofNat 128 (BitVec.ofNat 64 (x.toNat * y.toNat)).toNat := by
    apply bitVec_eq_of_toNat_eq
    rw [hBv, ofNat64_toNat_of_lt h, toNat_bvOfNat_128 h128]
  rw [hH, hT, bne_self_eq_false, hBits]
  rfl

theorem chk_some_u64 (x : BitVec 64) :
    checkValV2 (.optionVal (some (u64v x))) (.option usizeTy) = true :=
  checkValV2_optionVal_of_option (fun v h => by
    injection h with h
    subst h
    exact chk_u64 x)

theorem chk_disc1 :
    checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩) (.int .isize true)
      = true := by decide

theorem chk_pair (a b : BitVec 64) :
    checkValV2List [u64v a, u64v b] [usizeTy, usizeTy] = true := by
  show (checkValV2 (u64v a) usizeTy && (checkValV2 (u64v b) usizeTy && true))
    = true
  rw [chk_u64 a, chk_u64 b]
  rfl

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2

/-! ## Valid Entry Arguments -/

theorem inv_u64 {v : Val} (h : checkValV2 v usizeTy = true) :
    ∃ x : BitVec 64, v = u64v x := by
  obtain ⟨bits, hv, htr⟩ := checkValV2_int_iff.mp h
  have hlt : bits.toNat < 18446744073709551616 := by
    have h1 := toNat_truncateBits .isize bits
    rw [htr] at h1
    have h2 : bits.toNat.mod (intWidthModulus .isize) < intWidthModulus .isize
        :=
      Nat.mod_lt _ (by decide)
    rw [← h1] at h2
    exact h2
  have h3 : BitVec.ofNat 128 (BitVec.ofNat 64 bits.toNat).toNat = bits := by
    apply bitVec_eq_of_toNat_eq
    rw [ofNat64_toNat, Nat.mod_eq_of_lt hlt]
    exact toNat_bvOfNat_128 bits.isLt
  refine ⟨BitVec.ofNat 64 bits.toNat, ?_⟩
  rw [hv]
  show Val.scalar ⟨.isize, false, bits⟩ =
    Val.scalar ⟨.isize, false,
      BitVec.ofNat 128 (BitVec.ofNat 64 bits.toNat).toNat⟩
  rw [h3]

theorem inv_nz {v : Val} (h : checkValV2 v nzTy = true) :
    ∃ x : BitVec 64, v = u64v x ∧ x.toNat ≠ 0 := by
  cases v with
  | scalar sv =>
    have h' : (checkValV2 (.scalar sv) usizeTy &&
        !Nat.beq sv.bits.toNat 0) = true := h
    obtain ⟨x, hx⟩ := inv_u64 (Anneal.InitLemmas.bool_and_left h')
    have h2 : (!Nat.beq sv.bits.toNat 0) = true
        := Anneal.InitLemmas.bool_and_right h'
    refine ⟨x, hx, ?_⟩
    intro h0
    injection hx with hsv
    subst hsv
    have h3 : (BitVec.ofNat 128 x.toNat).toNat = 0 := by
      rw [u64_toNat128 x]
      exact h0
    have h4 : (!Nat.beq (BitVec.ofNat 128 x.toNat).toNat 0) = true := h2
    rw [h3] at h4
    cases h4
  | optionVal val => cases val <;> cases h
  | boxPtr ptr len => cases len <;> cases h
  | _ => cases h

/-! ## Entry Runs -/

/-- A body that runs from its entry frame to a `return` terminator holding
`ret` in `_0`, with memory unchanged, is well-formed on entry `q` and returns
exactly `ret` with caller memory unchanged. -/
theorem entry_of_run {d : DefId} {body : Body} {q : Query}
    {L Lf : List LocalSlot} {ret : Val} {b i : Nat} {bb : BasicBlock}
    {retTy : MirTy}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies d =
      some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hInit : initLocalsLoop body q.args 0 body.locals = L)
    (hRun : (∃ f, wpUntilV2 (PG d) (fun _ => False)
        (fun o => o = .returned ⟨ret, q.callerMem⟩) (fun _ => False) f
        (mkStateV2 [fr d b i Lf none none] q.callerMem
          (entryMemoryWithCaller q.callerMem))) →
      ∃ F, wpUntilV2 (PG d) (fun _ => False)
        (fun o => o = .returned ⟨ret, q.callerMem⟩) (fun _ => False) F
        (mkStateV2 [fr d 0 0 L none none] q.callerMem
          (entryMemoryWithCaller q.callerMem)))
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRet : Trusted.MirSemantics.getElem? Lf 0 = some (.immediate (some ret)))
    (hStay : refsStayInCallerMem q.callerMem retTy ret = true)
    (hRefs : refsValidInMem (entryMemoryWithCaller q.callerMem) retTy ret =
      true)
    (hSpans : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller q.callerMem) retTy ret) = true)
    (hRaw : tyHasRawPtrV2 retTy = false)
    (hDyn : tyHasDynV2 retTy = false) :
    WellFormedV2 (entryProgForBody Captured.program d) q ∧
    Spec.returnsExactly Captured.program d q
      (.returned ⟨ret, q.callerMem⟩) := by
  let ctx : BodyCtx := ⟨Captured.program, d, body⟩
  have hI := ctx.initStateV2_ok_frameV2 hBody hAdm hValid hNoRaw
  have hI' : initStateV2 (PG d) q = .ok (mkStateV2 [fr d 0 0 L none none]
      q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    rw [← hInit]
    exact hI
  have hDone : evalStepV2 (PG d) (mkStateV2 [fr d b i Lf none none]
      q.callerMem (entryMemoryWithCaller q.callerMem)) =
      .done (.returned ⟨ret, q.callerMem⟩) :=
    evalStepV2_return_entry_ok (p := PG d) hValid.1 hBody hBB hStmt hEnd
      hTerm hClean hRetTy hRet hStay hRefs hSpans hRaw hDyn
  obtain ⟨F, hF⟩ := hRun ⟨1, wpUntilV2_done_eq hDone rfl⟩
  have hRes := wellFormed_and_spec_of_wpUntilV2 hI' hF (fun _ h => h.elim)
  obtain ⟨hSat, _, out, hBeh, hOut⟩ := hRes
  subst hOut
  exact ⟨hSat.1, hBeh, hSat⟩

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2

/-! ## `max_elems_for_bytes` (body 0) -/

/-- `elems = bytes / elem_size`, as a `usize`. -/
def mefbElems (x y : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (x.toNat / y.toNat)

/-- `used = elems * elem_size`, as a `usize`. -/
def mefbUsed (x y : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((mefbElems x y).toNat * y.toNat)

theorem mefbElems_toNat (x y : BitVec 64) :
    (mefbElems x y).toNat = x.toNat / y.toNat :=
  ofNat64_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (u64_lt x))

theorem mefb_mul_le (x y : BitVec 64) :
    (mefbElems x y).toNat * y.toNat ≤ x.toNat := by
  rw [mefbElems_toNat]
  exact Nat.div_mul_le_self _ _

theorem mefb_mul_lt (x y : BitVec 64) :
    (mefbElems x y).toNat * y.toNat < 18446744073709551616 :=
  Nat.lt_of_le_of_lt (mefb_mul_le x y) (u64_lt x)

theorem mefbUsed_toNat (x y : BitVec 64) :
    (mefbUsed x y).toNat = x.toNat / y.toNat * y.toNat := by
  unfold mefbUsed
  rw [ofNat64_toNat_of_lt (mefb_mul_lt x y), mefbElems_toNat]

theorem chk_tuple2 (a b : BitVec 64) :
    checkValV2 (.tuple [u64v a, u64v b]) Captured.ty_0 = true :=
  checkValV2_struct_iff.mpr ⟨_, rfl, chk_pair a b⟩

/-- The locals of `max_elems_for_bytes` when it returns `(elems, used)`. -/
noncomputable abbrev mefbFinal (x y : BitVec 64) : List LocalSlot :=
  [iv (.tuple [u64v (mefbElems x y), u64v (mefbUsed x y)]), iv (u64v x),
    iv (u64v y), .dead, .dead, .dead, .dead, liveUninitSlot .bool, .dead,
    .dead, .dead, .dead, .dead, liveUninitSlot (.int .isize true), .dead, un,
    .dead, .dead, .dead]

/-- The locals of `max_elems_for_bytes` on entry. -/
abbrev mefbInit (x y : BitVec 64) : List LocalSlot :=
  [un, iv (u64v x), iv (u64v y), .dead, .dead, .dead, .dead, un, .dead, .dead,
    .dead, .dead, .dead, un, .dead, un, .dead, .dead, .dead]

theorem mefb_run {stop : State → Prop} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {f : Nat} (x y : BitVec 64)
    (hy : y.toNat ≠ 0) (cm : CallerMemory) (m : MemoryState)
    (hK : wpUntilV2 (PG 0) stop onDone onFault f
      (mkStateV2 [fr 0 7 14 (mefbFinal x y) none none] cm m)) :
    wpUntilV2 (PG 0) stop onDone onFault (f + 42)
      (mkStateV2 [fr 0 0 0 (mefbInit x y) none none] cm m) := by
  -- bb0
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v x) rfl rfl rfl rfl rfl (chk_u64 x) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v y) rfl rfl rfl rfl rfl (chk_nz y hy) rfl rfl rfl
    ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v y)]) (resVal := u64v y)
    rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ y hy) (chk_u64 y) rfl rfl rfl
    rfl ?_
  -- bb1
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_eq_zero y hy)) rfl rfl rfl
    rfl ?_
  refine st_assert rfl rfl rfl rfl rfl rfl rfl ?_
  -- bb2
  refine st_assign rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_div x y hy)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v y) rfl rfl rfl rfl rfl (chk_nz y hy) rfl rfl rfl
    ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v y)]) (resVal := u64v y)
    rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ y hy) (chk_u64 y) rfl rfl rfl
    rfl ?_
  -- bb3
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_coreCall
    (typedArgs := [(usizeTy, u64v (mefbElems x y)), (usizeTy, u64v y)])
    (resVal := .optionVal (some (u64v (mefbUsed x y))))
    rfl rfl rfl rfl rfl rfl rfl
    (core_checkedMul _ (mefbElems x y) y (mefb_mul_lt x y))
    (chk_some_u64 _) rfl rfl rfl rfl ?_
  -- bb4
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
    rfl rfl rfl rfl rfl chk_disc1 rfl rfl rfl ?_
  refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
  -- bb7
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl (rv_struct rfl rfl rfl (chk_pair _ _))
    (chk_tuple2 _ _) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  exact hK

/-! ## The Unit Theorem -/

theorem mefb_correct (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    ∃ bytes elemSize : Nat, Spec.entryArgs q bytes elemSize ∧
      Spec.kaniPost bytes elemSize (bytes / elemSize)
        (bytes / elemSize * elemSize) ∧
      Spec.returnsExactly Captured.program 0 q
        (.returned ⟨Spec.pairVal (bytes / elemSize)
          (bytes / elemSize * elemSize), q.callerMem⟩) := by
  have hM : checkArgsMatchV2 q.args [usizeTy, nzTy] = true := hValid.2.1
  obtain ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv hM
  obtain ⟨x, hx⟩ := inv_u64 h0
  obtain ⟨y, hyv, hy⟩ := inv_nz h1
  subst hx
  subst hyv
  have hRes := entry_of_run (d := 0) (body := Captured.body_0)
    (L := mefbInit x y)
    (ret := .tuple [u64v (mefbElems x y), u64v (mefbUsed x y)]) rfl rfl
    hValid rfl (by rw [hArgs]; rfl)
    (fun hK => let ⟨_, hf⟩ := hK
      ⟨_, mefb_run x y hy q.callerMem _ hf⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hRet : Val.tuple [u64v (mefbElems x y), u64v (mefbUsed x y)] =
      Spec.pairVal (x.toNat / y.toNat) (x.toNat / y.toNat * y.toNat) := by
    show Val.tuple [Val.scalar ⟨.isize, false,
        BitVec.ofNat 128 (mefbElems x y).toNat⟩,
      Val.scalar ⟨.isize, false, BitVec.ofNat 128 (mefbUsed x y).toNat⟩] =
      Val.tuple [Val.scalar ⟨.isize, false,
        BitVec.ofNat 128 (x.toNat / y.toNat)⟩,
      Val.scalar ⟨.isize, false,
        BitVec.ofNat 128 (x.toNat / y.toNat * y.toNat)⟩]
    rw [mefbElems_toNat, mefbUsed_toNat]
  rw [hRet] at hRes
  refine ⟨hRes.1, x.toNat, y.toNat, ⟨u64_lt x, Nat.pos_of_ne_zero hy, u64_lt y,
    hArgs⟩, ?_, hRes.2⟩
  have hdm : x.toNat / y.toNat * y.toNat + x.toNat % y.toNat = x.toNat := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hmod : x.toNat % y.toNat < y.toNat := Nat.mod_lt _ (Nat.pos_of_ne_zero hy)
  have hlt : x.toNat / y.toNat * y.toNat < 18446744073709551616 := by
    have := mefb_mul_lt x y
    rw [mefbElems_toNat] at this
    exact this
  refine ⟨hlt, rfl, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro _
    omega

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      exact ⟨rfl, rfl, fun q hValid _ => (mefb_correct q hValid).1⟩
    | succ _ =>
      change none = some body at hBody
      cases hBody
  · show Captured.body_0.identity = Spec.maxElemsForBytesIdentity ∧
      Captured.body_0.isUnsafe = false ∧ Captured.body_0.argumentCount = 2 ∧
      ∀ q : Query, ValidEntryArgsV2 Captured.body_0 q → _
    refine ⟨by decide, rfl, rfl, ?_⟩
    intro q hValid
    exact (mefb_correct q hValid).2

end

end Proof
