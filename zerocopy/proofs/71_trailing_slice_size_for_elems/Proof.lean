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
import Anneal.MirWp.LeBytesBridge
import Anneal.MirWp.V2ReturnMem

namespace Proof


/-!
# Proof of `TrailingSliceLayout::size_for_elems`

The proof has five parts.

1. **Steps.** `st_stmt`, `st_assign`, `st_coreCall`, `st_sysroot`,
   `st_switch`, `st_switchB`, `st_goto`, and `st_call` each extend a
   `wpUntilV2` run backwards across one step of the active frame
   `fr d b i L rd rt` above arbitrary caller frames, so that one run of a body
   serves both as its entry run and as its run as a callee. Values of type
   `usize` are `u64v x` for `x : BitVec 64`. Checked arithmetic evaluates
   through `core_chk` with `ar_add_some`, `ar_sub_none`, and their siblings.
2. **`TrailingSliceLayout` in memory.** A self-contained section encodes,
   decodes, promotes, and reads `TrailingSliceLayout` values, both through a
   reference into caller memory and from the allocation that `&self` creates
   for a by-value `self`. Its header lists what it provides.
3. **Runs.** `pnf_run`, `comp_run`, `pfe_run`, `rd_run`, `mtb_run`, and
   `sfe_run` step through bodies `3`, `2`, `1`, `5`, `4`, and `0`. A run calls
   its callees through their `CalleeReturnsV2` summaries rather than
   re-executing them, and ends with the value written as the computation the
   MIR performs (`mtbVal` for `max_trailing_bytes`, `sfeVal` for
   `size_for_elems`). `mtb_run` and `sfe_run` branch on each `?` and on the
   size comparison, and take a continuation for every final frame. `sfe_run`
   starts by promoting `self` into a fresh allocation, so `sfe_ret` returns
   through `extractReturnMemoryV2`, which frees that allocation and leaves
   caller memory unchanged.
4. **Arithmetic.** For an encoding `e = 2^k + p` with `p < 2^k`,
   `compAlign_eq` and `compPhase_eq` decode `2^k` and `p`. `rd_eq` and
   `lor_low` evaluate `max_trailing_bytes(usize::MAX)`, `pfe_eq` evaluates the
   padding, and `fits_iff` shows that the `trailing_size > max_trailing_bytes`
   check fails exactly when the complete object size is at most `usize::MAX`.
   `sfe_val` combines them: `sfeVal` is `Spec.sizeForElemsResult`.
5. **Unit theorem.** `entry_of_run` and `entry_of_run'` turn a run from an
   entry frame into `WellFormedV2` and `Spec.returnsExactly`. `body4_wf`
   proves `max_trailing_bytes` well-formed for every valid
   `&TrailingSliceLayout` argument, `body0_correct` proves `size_for_elems` on
   every valid entry, and `verify` assembles `UnitTheoremV2`.

The steps and the runs of `padding_needed_for`, `components`, and
`padding_for_elems` are those of unit
`65_trailing_slice_size_for_elems_unchecked`, which uses the same body indices.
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

/-- A `.sysrootCall` binary arithmetic terminator. -/
theorem st_sysroot {op : SysrootNumOp} {args : List Operand} {k : LocalId}
    {target : BasicBlockId} {uw : UnwindAction} {t1 t2 : MirTy}
    {v1 v2 resVal : Val} {old : Option Val}
    (hBody : activeFrameBody p (fr d b i L rd rt) = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .sysrootCall op args ⟨k, []⟩ (some target) uw)
    (hAdm : sysrootCallTargetAdmittedV2 body (sysrootNumBody op) args ⟨k, []⟩
      (some target) uw p.panicStrategy = true)
    (hArgs : evalArgOperandsV2 body.locals L m args =
      .ok ([(t1, v1), (t2, v2)], L1, m1))
    (hBin : evalBinOp (sysrootNumBinOp op.kind) v1 v2 = .ok resVal)
    (hChk : checkValV2 resVal (.int op.width op.signed) = true)
    (hGet : Trusted.MirSemantics.getElem? L1 k = some (.immediate old))
    (hSet : setElem? L1 k (.immediate (some resVal)) = some L2)
    (hK : wpUntilV2 p stop onDone onFault fuel
      (mkStateV2 (fr d target 0 L2 rd rt :: callers) cm m1)) :
    wpUntilV2 p stop onDone onFault (fuel + 1)
      (mkStateV2 (fr d b i L rd rt :: callers) cm m) := by
  refine wpUntilV2_step_eq ?_ hK
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hTerm]
  dsimp only
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [ite_bool_false (by rw [hAdm]; rfl), hArgs]
  dsimp only
  rw [hBin]
  dsimp only
  rw [wr_local hChk hGet hSet]
  cases callers with
  | nil => rfl
  | cons _ _ => rfl

end Steps

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## Scalar Operations -/

/-- The `usize` value `n mod 2^64`. -/
abbrev uN (n : Nat) : Val := u64v (BitVec.ofNat 64 n)

theorem trunc_ofNat (n : Nat) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 (n %
        18446744073709551616) := by
  apply bitVec_eq_of_toNat_eq
  rw [toNat_truncateBits]
  show (n % 340282366920938463463374607431768211456) % 18446744073709551616 =
    (n % 18446744073709551616) % 340282366920938463463374607431768211456
  omega

theorem bin_sub (x y : BitVec 64) :
    evalBinOp .sub (u64v x) (u64v y) = .ok (uN (x.toNat + (18446744073709551616
        - y.toNat))) := by
  rw [evalBinOp_sub_unsigned_eq .isize (u64_lt_mod x) (u64_lt_mod y),
    u64_toNat128 x, u64_toNat128 y]
  rfl

theorem bin_add (x y : BitVec 64) :
    evalBinOp .add (u64v x) (u64v y) = .ok (uN (x.toNat + y.toNat)) := by
  rw [evalBinOp_add_unsigned_eq .isize (u64_lt_mod x) (u64_lt_mod y),
    u64_toNat128 x, u64_toNat128 y]
  rfl

theorem bin_mul (x y : BitVec 64) :
    evalBinOp .mul (u64v x) (u64v y) = .ok (uN (x.toNat * y.toNat)) := by
  rw [evalBinOp_mul_unsigned_eq .isize (u64_lt_mod x) (u64_lt_mod y),
    u64_toNat128 x, u64_toNat128 y]
  rfl

theorem bin_and (x y : BitVec 64) :
    evalBinOp .bitAnd (u64v x) (u64v y) = .ok (uN (Nat.land x.toNat y.toNat))
        := by
  rw [evalBinOp_bitAnd_eq .isize false _ _ (u64_lt_mod x) (u64_lt_mod y),
    u64_toNat128 x, u64_toNat128 y, trunc_ofNat]
  rfl

theorem bin_or (x y : BitVec 64) :
    evalBinOp .bitOr (u64v x) (u64v y) = .ok (uN (Nat.lor x.toNat y.toNat))
        := by
  rw [evalBinOp_bitOr_eq .isize false _ _ (u64_lt_mod x) (u64_lt_mod y),
    u64_toNat128 x, u64_toNat128 y, trunc_ofNat]
  rfl

theorem bin_xor (x y : BitVec 64) :
    evalBinOp .bitXor (u64v x) (u64v y) = .ok (uN (Nat.xor x.toNat y.toNat))
        := by
  rw [evalBinOp_bitXor_eq .isize false _ _ (u64_lt_mod x) (u64_lt_mod y),
    u64_toNat128 x, u64_toNat128 y, trunc_ofNat]
  rfl

theorem bin_shl (x y : BitVec 64) :
    evalBinOp .shl (u64v x) (u64v y) =
      .ok (uN (Nat.shiftLeft x.toNat (y.toNat % 64))) := by
  rw [evalBinOp_shl_unsigned_eq .isize .isize (u64_lt_mod x) (u64_lt_mod y),
    u64_toNat128 x, u64_toNat128 y]
  rfl


theorem xor_lt64 {a b : Nat} (ha : a < 18446744073709551616) (hb : b <
    18446744073709551616) :
    Nat.xor a b < 18446744073709551616 :=
  Nat.xor_lt_two_pow (n := 64) ha hb

theorem un_not (x : BitVec 64) :
    evalUnOp .not (u64v x) = .ok (uN (Nat.xor x.toNat (18446744073709551616 -
        1))) := by
  rw [Anneal.AiPcc.evalUnOp_int_not (w := .isize) (s := false)
    (b := BitVec.ofNat 128 x.toNat) (by rw [u64_toNat128]; exact u64_lt x),
    u64_toNat128 x]
  have h : Nat.xor x.toNat (18446744073709551616 - 1) % 18446744073709551616 =
      Nat.xor x.toNat (18446744073709551616 - 1) :=
    Nat.mod_eq_of_lt (xor_lt64 (u64_lt x) (by decide))
  show _ = Except.ok (Val.scalar ⟨.isize, false, BitVec.ofNat 128 (Nat.xor
      x.toNat (18446744073709551616 - 1) % 18446744073709551616)⟩)
  rw [h]
  rfl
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

theorem rv_unop {bl : List MirTy} {L L1 : List LocalSlot} {m m1 : MemoryState}
    {ty : MirTy} {a : Operand} {vt : List VTableDesc} {va res : Val}
    (ha : evalPrimitiveOperandV2 bl L m a = .ok (va, L1, m1))
    (hop : evalUnOp .not va = .ok res) :
    evalRvalueV2 bl L m ty (.unaryOp .not a) vt = .ok (res, L1, m1) := by
  unfold evalRvalueV2; dsimp only; rw [ha]; dsimp only; rw [hop]

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## `util::padding_needed_for` (body 3) -/

/-- Result of `padding_needed_for(len, align)`: `!(len - 1) & (align - 1)` in
64-bit wrapping arithmetic. -/
def pnfVal (len al : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.land
    (BitVec.ofNat 64 (Nat.xor
      (BitVec.ofNat 64 (len.toNat + (18446744073709551616 - 1))).toNat
          (18446744073709551616 - 1))).toNat
    (BitVec.ofNat 64 (al.toNat + (18446744073709551616 - 1))).toNat)

theorem pnf_run {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} {f : Nat}
    (len al : BitVec 64)
    (hal : al.toNat ≠ 0) (rd : Option Place) (rt : Option BasicBlockId)
    (callers : List FrameState) (cm : CallerMemory) (m : MemoryState)
    (hK : wpUntilV2 (PG pd) stop onDone onFault f
      (mkStateV2 (fr 3 2 9 [iv (u64v (pnfVal len al)), iv (u64v len),
        iv (u64v al), .dead, .dead, .dead, .dead, .dead, .dead, .dead]
        rd rt :: callers) cm m)) :
    wpUntilV2 (PG pd) stop onDone onFault (f + 22)
      (mkStateV2 (fr 3 0 0 [un, iv (u64v len), iv (u64v al), .dead, .dead,
        .dead, .dead, .dead, .dead, .dead] rd rt :: callers) cm m) := by
  -- bb0
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v al) rfl rfl rfl rfl rfl (chk_nz al hal) rfl rfl
    rfl ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v al)]) (resVal := u64v al)
    rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ al hal) (chk_u64 al) rfl rfl rfl
    rfl ?_
  -- bb1
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_sub al 1)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v len) rfl rfl rfl rfl rfl (chk_u64 len) rfl rfl
    rfl ?_
  refine st_sysroot (v1 := u64v len) (v2 := u64v 1) rfl rfl rfl rfl rfl rfl
    rfl (bin_sub len 1) (chk_u64 _) rfl rfl ?_
  -- bb2
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl (rv_unop rfl (un_not _)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := uN (al.toNat + (18446744073709551616 - 1))) rfl rfl rfl
      rfl rfl
    (chk_u64 _) rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_and _ _)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  exact hK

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

/-- An integer-to-integer cast. -/
theorem rv_cast {bl : List MirTy} {L L1 : List LocalSlot} {m m1 : MemoryState}
    {ty castTy srcTy : MirTy} {a : Operand} {vt : List VTableDesc}
    {va res : Val}
    (ha : evalOperandToSlotV2 bl L m a = .ok (srcTy, some va, L1, m1))
    (hInt : isIntLikeTy srcTy = true)
    (hTy : MirTy.beq ty castTy = true)
    (hc : evalIntToIntCast va castTy = .ok res) :
    evalRvalueV2 bl L m ty (.cast .intToInt a castTy) vt = .ok (res, L1, m1)
        := by
  unfold evalRvalueV2; dsimp only; rw [ha]; dsimp only; rw [hInt, hTy, hc]
  rfl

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

/-- `leading_zeros` of a `usize`, as the `u32` value the semantics returns. -/
noncomputable abbrev clzV (e : BitVec 64) : Val :=
  .scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128
    (leadingZerosFrom (truncateBits .isize (BitVec.ofNat 128 e.toNat)).toNat
        64))⟩

theorem core_clz (m : MemoryState) (e : BitVec 64) :
    execCoreCallOpWithMemOutcome m (.numLeadingZeros .isize false)
      [(usizeTy, u64v e)] (.int .i32 false) = .ok (clzV e) m := rfl

theorem chk_clz (e : BitVec 64) : checkValV2 (clzV e) (.int .i32 false) = true
    := by
  show checkVal (clzV e) (.int .i32 false) = true
  unfold checkVal Val.ty?
  dsimp only
  rw [scalarWf_truncateBits]
  rfl

/-- `leading_zeros` cast to `usize`. -/
noncomputable abbrev clzN (e : BitVec 64) : Nat :=
  ((truncateBits .i32 (BitVec.ofNat 128
    (leadingZerosFrom (truncateBits .isize (BitVec.ofNat 128 e.toNat)).toNat
        64))).toNat.mod
      (intWidthModulus .i32))

theorem cast_clz (e : BitVec 64) :
    evalIntToIntCast (clzV e) usizeTy = .ok (uN (clzN e)) :=
  evalIntToIntCast_unsigned .i32 .isize false _

/-- `NonZero::new` of a nonzero `usize`. -/
theorem core_nzNew (m : MemoryState) (a : BitVec 64) (ha : a.toNat ≠ 0)
    (lay : AdtEnumLayout) (vs : List MirTy)
    (hShape : adtOptionShapeV2 nzTy vs = true)
    (hLay : (layoutOfTyV2 (.adtEnum lay vs)).isNone = false) :
    execCoreCallOpWithMemOutcome m (.nonZeroNew .isize false)
      [(usizeTy, u64v a)] (.adtEnum lay vs) =
      .ok (.adtVal 1 (.tuple [u64v a])) m := by
  have h1 : checkVal (u64v a) usizeTy = true := chk_u64 a
  have h2 : Nat.beq (BitVec.ofNat 128 a.toNat).toNat 0 = false := by
    rw [u64_toNat128]
    cases hb : Nat.beq a.toNat 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) ha
  show CoreCallOutcome.ofExcept
    (if (!adtOptionShapeV2 nzTy vs || (layoutOfTyV2 (.adtEnum lay vs)).isNone) =
        true then
        .error .unsupported
      else if (!checkVal (u64v a) usizeTy) = true then .error .undefined
      else if Nat.beq (BitVec.ofNat 128 a.toNat).toNat 0 = true then
        .ok (.adtVal 0 (.tuple []), m)
      else .ok (.adtVal 1 (.tuple [u64v a]), m)) = _
  rw [hShape, hLay, h1, h2]
  rfl

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## `RoundingAlignAndPhase::components` (body 2) -/

/-- `shift = (usize::BITS - 1) - leading_zeros(e) as usize`, wrapping. -/
noncomputable def compShift (e : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64
    ((BitVec.ofNat 64 ((64 : BitVec 64).toNat + (18446744073709551616 - (1
        : BitVec 64).toNat))).toNat +
      (18446744073709551616 - (BitVec.ofNat 64 (clzN e)).toNat))

/-- `align = 1 << shift`, with the shift amount masked to six bits. -/
noncomputable def compAlign (e : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.shiftLeft (1 : BitVec 64).toNat ((compShift e).toNat %
      64))

/-- `phase = e ^ align`. -/
noncomputable def compPhase (e : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.xor e.toNat (compAlign e).toNat)

theorem chk_nz_pair (a p : BitVec 64) (ha : a.toNat ≠ 0) :
    checkValV2List [u64v a, u64v p] [nzTy, usizeTy] = true := by
  show (checkValV2 (u64v a) nzTy && (checkValV2 (u64v p) usizeTy && true)) =
      true
  rw [chk_nz a ha, chk_u64 p]
  rfl

theorem chk_some_nz (a : BitVec 64) (ha : a.toNat ≠ 0) :
    checkValV2 (.adtVal 1 (.tuple [u64v a])) Captured.ty_5 = true := by
  show (checkValV2 (u64v a) nzTy && true) = true
  rw [chk_nz a ha]
  rfl

theorem comp_run {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} {f : Nat}
    (e : BitVec 64)
    (he : e.toNat ≠ 0) (hA : (compAlign e).toNat ≠ 0) (rd : Option Place)
    (rt : Option BasicBlockId) (callers : List FrameState)
    (cm : CallerMemory) (m : MemoryState)
    (hK : wpUntilV2 (PG pd) stop onDone onFault f
      (mkStateV2 (fr 2 8 15 [iv (.tuple [u64v (compAlign e),
        u64v (compPhase e)]), iv (.tuple [u64v e]), .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, un,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead] rd rt ::
        callers) cm m)) :
    wpUntilV2 (PG pd) stop onDone onFault (f + 61)
      (mkStateV2 (fr 2 0 0 [un, iv (.tuple [u64v e]), .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, un,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead] rd rt ::
        callers) cm m) := by
  -- bb0
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_sub 64 1)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v e) rfl rfl rfl rfl rfl (chk_nz e he) rfl rfl
    rfl ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v e)]) (resVal := u64v e)
    rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ e he) (chk_u64 e) rfl rfl rfl
    rfl ?_
  -- bb1
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_coreCall (typedArgs := [(usizeTy, u64v e)]) (resVal := clzV e)
    rfl rfl rfl rfl rfl rfl rfl (core_clz _ e) (chk_clz e) rfl rfl rfl rfl ?_
  -- bb2
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl (rv_cast rfl rfl rfl (cast_clz e))
    (chk_u64 _) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (compShift e)) rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_sub _ _)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (compShift e)) rfl rfl rfl rfl rfl (chk_u64 _)
    rfl rfl rfl ?_
  refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_shl 1 (compShift e)))
    (chk_u64 _) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl (chk_u64 _)
    rfl rfl rfl ?_
  refine st_coreCall (typedArgs := [(usizeTy, u64v (compAlign e))])
    (resVal := .adtVal 1 (.tuple [u64v (compAlign e)]))
    rfl rfl rfl rfl rfl rfl rfl (core_nzNew _ _ hA _ _ rfl rfl)
    (chk_some_nz _ hA) rfl rfl rfl rfl ?_
  -- bb3
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
  -- bb6
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
    (chk_nz _ hA) rfl rfl rfl ?_
  refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
    (chk_nz _ hA) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v e) rfl rfl rfl rfl rfl (chk_nz e he) rfl rfl
    rfl ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v e)]) (resVal := u64v e)
    rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ e he) (chk_u64 e) rfl rfl rfl
    rfl ?_
  -- bb7
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
    (chk_nz _ hA) rfl rfl rfl ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v (compAlign e))])
    (resVal := u64v (compAlign e)) rfl rfl rfl rfl rfl rfl rfl
    (core_nzGet _ _ hA) (chk_u64 _) rfl rfl rfl rfl ?_
  -- bb8
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_xor e (compAlign e)))
    (chk_u64 _) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
    (chk_nz _ hA) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl (chk_u64 _)
    rfl rfl rfl ?_
  refine st_assign
    (v := .tuple [u64v (compAlign e), u64v (compPhase e)]) rfl rfl rfl rfl
    (rv_struct (typedVals := [(nzTy, u64v (compAlign e)),
      (usizeTy, u64v (compPhase e))]) rfl rfl rfl (chk_nz_pair _ _ hA))
    (chk_nz_pair _ _ hA) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  exact hK

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## Calls -/

/-- An intra-crate `.call` terminator whose callee returns according to the
result relation `R`. -/
theorem st_call {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} {body : Body}
    {calleeBody : Body} {bb : BasicBlock} {d : DefId} {b i : Nat}
    {L L1 : List LocalSlot} {rd : Option Place} {rt : Option BasicBlockId}
    {callers : List FrameState} {cm : CallerMemory} {m m1 : MemoryState}
    {callee : DefId} {args : List Operand} {k : LocalId} {t : BasicBlockId}
    {uw : UnwindAction} {dstTy retTy : MirTy}
    {typedArgs : List (MirTy × Val)} {dslot : LocalSlot}
    {R : Val → MemoryState → Prop}
    (hBody : activeFrameBody p (fr d b i L rd rt) = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .call callee args ⟨k, []⟩ (some t) uw)
    (hUnwind : ∀ c, uw ≠ .cleanup c)
    (hDisj : moveDefinitelyDisjoint args ⟨k, []⟩ = true)
    (hNoInPlace : callInPlaceArgsV2 L args = false)
    (hDstImm : localIsIndirectV2 L k = false)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals k = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRetTy : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hRetEq : MirTy.beq retTy dstTy = true)
    (hArgs : evalArgOperandsV2 body.locals L m args = .ok (typedArgs, L1, m1))
    (hDstSlot : Trusted.MirSemantics.getElem? L1 k = some dslot)
    (hDstLive : dslot ≠ .dead)
    (hTyped : typedArgsMatchV2 typedArgs (paramTysV2 calleeBody) = true)
    (hChk : checkArgsMatchV2 (argValues typedArgs) (paramTysV2 calleeBody) =
      true)
    (hRefs : refsValidInMemList m1 (paramTysV2 calleeBody)
      (argValues typedArgs) = true)
    (hSpans : spansPairwiseDisjoint (valueAccessSpansList m1
      (paramTysV2 calleeBody) (argValues typedArgs)) = true)
    (hDyn : tyListHasDynV2 (paramTysV2 calleeBody) = false)
    (hVt : (p.vtables.isEmpty && calleeBody.vtables.isEmpty ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true)
    (hSum : ∃ f, wpUntilV2 p
      (CalleeReturnsV2 p callee ⟨k, []⟩ t (fr d b i L1 rd rt :: callers) cm
        R)
      onDone onFault f
      (mkStateV2 (fr callee 0 0
        (initLocalsLoop calleeBody (argValues typedArgs) 0 calleeBody.locals)
        (some ⟨k, []⟩) (some t) :: fr d b i L1 rd rt :: callers) cm m1))
    (hCont : ∀ r memD, R r memD → ∃ L2 m2,
      writePlaceV2 body.locals L1 memD ⟨k, []⟩ dstTy r = .ok (L2, m2) ∧
      ∃ f, wpUntilV2 p stop onDone onFault f
        (mkStateV2 (fr d t 0 L2 rd rt :: callers) cm m2)) :
    ∃ F, wpUntilV2 p stop onDone onFault F
      (mkStateV2 (fr d b i L rd rt :: callers) cm m) :=
  wpUntilV2_call (caller1 := fr d b i L1 rd rt)
    (evalStepV2_call_ok (caller := fr d b i L rd rt) hBody hBB hStmt hEnd
      hTerm hUnwind hDisj hNoInPlace hDstImm hDstTy hCallee hAdm hRetTy hRetEq
      hArgs hDstSlot hDstLive hTyped hChk hRefs hSpans hDyn hVt)
    hBody hBB hTerm hDstTy hEnd rfl hSum hCont

/-! ## Callee Summaries -/

theorem chk_rap (e : BitVec 64) (he : e.toNat ≠ 0) :
    checkValV2 (.tuple [u64v e]) Captured.ty_0 = true := by
  show (checkValV2 (u64v e) nzTy && true) = true
  rw [chk_nz e he]
  rfl

/-- `components` called on the encoded value `e` returns
`(compAlign e, compPhase e)` and leaves memory unchanged. -/
theorem comp_summary {pd : DefId} {onDone : TerminalOut → Prop} {onFault
    : FaultKind → Prop}
    (e : BitVec 64) (he : e.toNat ≠ 0) (hA : (compAlign e).toNat ≠ 0)
    (dst : Place) (t : BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    ∃ f, wpUntilV2 (PG pd)
      (CalleeReturnsV2 (PG pd) 2 dst t stack cm (fun r memD =>
        r = .tuple [u64v (compAlign e), u64v (compPhase e)] ∧ memD = m))
      onDone onFault f
      (mkStateV2 (fr 2 0 0 [un, iv (.tuple [u64v e]), .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, un,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead] (some dst)
        (some t) :: stack) cm m) :=
  ⟨_, comp_run e he hA (some dst) (some t) stack cm m
    (wpUntilV2_stop (fuel := 0) ⟨_, Captured.body_2, _, _, _, m, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩)⟩

/-- `padding_needed_for(len, align)` returns `pnfVal len align` and leaves
memory unchanged. -/
theorem pnf_summary {pd : DefId} {onDone : TerminalOut → Prop} {onFault
    : FaultKind → Prop}
    (len al : BitVec 64) (hal : al.toNat ≠ 0)
    (dst : Place) (t : BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    ∃ f, wpUntilV2 (PG pd)
      (CalleeReturnsV2 (PG pd) 3 dst t stack cm (fun r memD =>
        r = u64v (pnfVal len al) ∧ memD = m))
      onDone onFault f
      (mkStateV2 (fr 3 0 0 [un, iv (u64v len), iv (u64v al), .dead, .dead,
        .dead, .dead, .dead, .dead, .dead] (some dst) (some t) :: stack) cm
        m) :=
  ⟨_, pnf_run len al hal (some dst) (some t) stack cm m
    (wpUntilV2_stop (fuel := 0) ⟨_, Captured.body_3, _, _, _, m, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩)⟩

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## `TrailingSliceLayout::padding_for_elems` (body 1) -/

/-- `size_mask = size_align - 1`. -/
noncomputable def pfeMask (e : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((compAlign e).toNat + (18446744073709551616 - (1 : BitVec
      64).toNat))

/-- `elem_remainder = elem_size & size_mask`. -/
noncomputable def pfeElemRem (es e : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.land es.toNat (pfeMask e).toNat)

/-- `trailing_remainder = elems.wrapping_mul(elem_remainder) & size_mask`. -/
noncomputable def pfeTrailRem (es n e : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.land
    (BitVec.ofNat 64 (n.toNat * (pfeElemRem es e).toNat)).toNat
    (pfeMask e).toNat)

/-- `rounding_input = size_phase.wrapping_add(trailing_remainder)`. -/
noncomputable def pfeRoundIn (es n e : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((compPhase e).toNat + (pfeTrailRem es n e).toNat)

/-- The value `padding_for_elems` returns. -/
noncomputable def pfeVal (off es sb e n : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64
    ((BitVec.ofNat 64
      ((BitVec.ofNat 64 (sb.toNat + (compPhase e).toNat)).toNat +
        (18446744073709551616 - off.toNat))).toNat +
      (pnfVal (pfeRoundIn es n e) (compAlign e)).toNat)

/-- The `TrailingSliceLayout` value with the given fields. -/
abbrev tslV (off es sb e : BitVec 64) : Val :=
  .tuple [u64v off, u64v es, u64v sb, .tuple [u64v e]]

/-- Compose a straight-line segment of `n` steps with the rest of a run. -/
theorem ex_seg {p : Program} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {s s' : State} (n : Nat)
    (h : ∀ fuel, wpUntilV2 p stop onDone onFault fuel s' →
      wpUntilV2 p stop onDone onFault (fuel + n) s)
    (hK : ∃ f, wpUntilV2 p stop onDone onFault f s') :
    ∃ F, wpUntilV2 p stop onDone onFault F s :=
  let ⟨f, hf⟩ := hK
  ⟨f + n, h f hf⟩

theorem chk_args_rap (e : BitVec 64) (he : e.toNat ≠ 0) :
    checkArgsMatchV2 [.tuple [u64v e]] [Captured.ty_0] = true := by
  show (checkValV2 (.tuple [u64v e]) Captured.ty_0 && true) = true
  rw [chk_rap e he]
  rfl

theorem chk_args_pnf (len al : BitVec 64) (hal : al.toNat ≠ 0) :
    checkArgsMatchV2 [u64v len, u64v al] [usizeTy, nzTy] = true := by
  show (checkValV2 (u64v len) usizeTy && (checkValV2 (u64v al) nzTy && true)) =
      true
  rw [chk_u64 len, chk_nz al hal]
  rfl

/-- `padding_for_elems(self, elems)` runs from its entry to its `return`
terminator with `pfeVal` in `_0`, calling `components` and
`padding_needed_for` through their summaries. -/
theorem pfe_run {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (off es sb e n : BitVec 64)
    (he : e.toNat ≠ 0) (hA : (compAlign e).toNat ≠ 0) (rd : Option Place)
    (rt : Option BasicBlockId) (callers : List FrameState)
    (cm : CallerMemory) (m : MemoryState)
    (hK : ∃ f, wpUntilV2 (PG pd) stop onDone onFault f
      (mkStateV2 (fr 1 8 9 [iv (u64v (pfeVal off es sb e n)),
        iv (tslV off es sb e), iv (u64v n), .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead] rd rt :: callers) cm m)) :
    ∃ F, wpUntilV2 (PG pd) stop onDone onFault F
      (mkStateV2 (fr 1 0 0 [un, iv (tslV off es sb e), iv (u64v n), .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead] rd rt :: callers) cm m) := by
  -- bb0
  refine ex_seg (s' := ?sA) 3 (fun fuel hk => ?segA) ?restA
  case segA =>
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := .tuple [u64v e]) rfl rfl rfl rfl rfl (chk_rap e he)
      rfl rfl rfl ?_
    exact hk
  refine st_call
    (R := fun r memD => r = .tuple [u64v (compAlign e), u64v (compPhase e)] ∧
      memD = m)
    (typedArgs := [(Captured.ty_0, .tuple [u64v e])])
    rfl rfl rfl rfl rfl (fun c h => by cases h) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (fun h => by cases h) rfl (chk_args_rap e he) rfl rfl rfl rfl
    (comp_summary e he hA _ _ _ _ _) ?_
  intro r memD hR
  obtain ⟨hr, hm⟩ := hR
  subst hr
  subst hm
  refine ⟨_, _, wr_local (chk_nz_pair _ _ hA) rfl rfl, ?_⟩
  refine ex_seg (s' := ?sB) 50 (fun fuel hk => ?segB) ?restB
  case segB =>
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl (chk_nz _ hA)
        rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl (chk_u64 _)
        rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl (chk_nz _ hA)
        rfl rfl rfl ?_
    refine st_coreCall (typedArgs := [(nzTy, u64v (compAlign e))]) (resVal
        := u64v (compAlign e))
      rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ _ hA) (chk_u64 _) rfl rfl rfl
          rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (pfeMask e)) rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl (bin_sub (compAlign e) 1))
          (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v es) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl
        ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (pfeMask e)) rfl rfl rfl rfl rfl (chk_u64 _) rfl
        rfl rfl ?_
    refine st_assign (v := u64v (pfeElemRem es e)) rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl (bin_and es (pfeMask e))) (chk_u64
          _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v n) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl
        ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (pfeElemRem es e)) rfl rfl rfl rfl rfl (chk_u64
        _) rfl rfl rfl ?_
    refine st_sysroot (v1 := u64v n) (v2 := u64v (pfeElemRem es e)) rfl rfl rfl
        rfl rfl rfl rfl
      (bin_mul n (pfeElemRem es e)) (chk_u64 _) rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (pfeMask e)) rfl rfl rfl rfl rfl (chk_u64 _) rfl
        rfl rfl ?_
    refine st_assign (v := u64v (pfeTrailRem es n e)) rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl (bin_and _ (pfeMask e))) (chk_u64
          _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl (chk_u64 _)
        rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (pfeTrailRem es n e)) rfl rfl rfl rfl rfl
        (chk_u64 _) rfl rfl rfl ?_
    refine st_sysroot (v1 := u64v (compPhase e)) (v2 := u64v (pfeTrailRem es n
        e)) rfl rfl rfl rfl rfl rfl rfl
      (bin_add (compPhase e) (pfeTrailRem es n e)) (chk_u64 _) rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (pfeRoundIn es n e)) rfl rfl rfl rfl rfl
        (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl (chk_nz _ hA)
        rfl rfl rfl ?_
    exact hk
  refine st_call
    (R := fun r memD' => r = u64v (pnfVal (pfeRoundIn es n e) (compAlign e)) ∧
        memD' = memD)
    (typedArgs := [(usizeTy, u64v (pfeRoundIn es n e)), (nzTy, u64v (compAlign
        e))])
    rfl rfl rfl rfl rfl (fun c h => by cases h) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (fun h => by cases h) rfl (chk_args_pnf _ _ hA) rfl rfl rfl
    rfl (pnf_summary _ _ hA _ _ _ _ _) ?_
  intro r memD' hR
  obtain ⟨hr, hm⟩ := hR
  subst hr
  subst hm
  refine ⟨_, _, wr_local (chk_u64 _) rfl rfl, ?_⟩
  refine ex_seg (s' := ?sC) 28 (fun fuel hk => ?segC) ?restC
  case segC =>
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v sb) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl
        ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl (chk_u64 _)
        rfl rfl rfl ?_
    refine st_sysroot (v1 := u64v sb) (v2 := u64v (compPhase e)) rfl rfl rfl rfl
        rfl rfl rfl
      (bin_add sb (compPhase e)) (chk_u64 _) rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v off) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl
        ?_
    refine st_sysroot (v1 := _) (v2 := u64v off) rfl rfl rfl rfl rfl rfl rfl
      (bin_sub _ off) (chk_u64 _) rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (pnfVal (pfeRoundIn es n e) (compAlign e))) rfl
        rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
    refine st_sysroot (v1 := _) (v2 := u64v (pnfVal (pfeRoundIn es n e)
        (compAlign e))) rfl rfl rfl rfl rfl rfl rfl
      (bin_add _ (pnfVal (pfeRoundIn es n e) (compAlign e))) (chk_u64 _) rfl rfl
          ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    exact hk
  exact hK

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

theorem ofNat64_toNat_of_lt {x : Nat} (h : x < 18446744073709551616) :
    (BitVec.ofNat 64 x).toNat = x :=
  Nat.mod_eq_of_lt h

/-! ## `padding_for_elems` as a Callee -/

theorem chk_tsl (off es sb e : BitVec 64) (he : e.toNat ≠ 0) :
    checkValV2 (tslV off es sb e) Captured.ty_1 = true := by
  show (checkValV2 (u64v off) usizeTy && (checkValV2 (u64v es) usizeTy &&
    (checkValV2 (u64v sb) usizeTy &&
      (checkValV2 (.tuple [u64v e]) Captured.ty_0 && true)))) = true
  rw [chk_u64 off, chk_u64 es, chk_u64 sb, chk_rap e he]
  rfl

theorem chk_args_tsl (off es sb e n : BitVec 64) (he : e.toNat ≠ 0) :
    checkArgsMatchV2 [tslV off es sb e, u64v n] [Captured.ty_1, usizeTy] =
      true := by
  show (checkValV2 (tslV off es sb e) Captured.ty_1 &&
    (checkValV2 (u64v n) usizeTy && true)) = true
  rw [chk_tsl off es sb e he, chk_u64 n]
  rfl

/-- `padding_for_elems(self, elems)` returns `pfeVal` and leaves memory
unchanged. -/
theorem pfe_summary {pd : DefId} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (off es sb e n : BitVec 64) (he : e.toNat ≠ 0)
    (hA : (compAlign e).toNat ≠ 0)
    (dst : Place) (t : BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    ∃ f, wpUntilV2 (PG pd)
      (CalleeReturnsV2 (PG pd) 1 dst t stack cm (fun r memD =>
        r = u64v (pfeVal off es sb e n) ∧ memD = m))
      onDone onFault f
      (mkStateV2 (fr 1 0 0 [un, iv (tslV off es sb e), iv (u64v n), .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead] (some dst) (some t) ::
        stack) cm m) :=
  pfe_run off es sb e n he hA (some dst) (some t) stack cm m
    ⟨0, wpUntilV2_stop (fuel := 0) ⟨_, Captured.body_1, _, _, _, m, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩⟩


end

section

open Trusted.MirSemantics Anneal.NatBitwise

/-! ## Arithmetic -/

theorem p2_pos (k : Nat) : 0 < Nat.pow 2 k :=
  Anneal.InitLemmas.nat_two_pow_pos k

theorem p2_le {i j : Nat} (h : i ≤ j) : Nat.pow 2 i ≤ Nat.pow 2 j :=
  Nat.pow_le_pow_right (by decide) h

theorem p2_le_63 {k : Nat} (hk : k < 64) :
    Nat.pow 2 k ≤ 9223372036854775808 :=
  p2_le (j := 63) (Nat.le_of_lt_succ hk)

/-- `2^k` divides `2^64` for `k < 64`. -/
theorem p2_mod_64 {k : Nat} (hk : k < 64) :
    18446744073709551616 % Nat.pow 2 k = 0 := by
  have h : Nat.pow 2 (k + (64 - k)) = Nat.pow 2 k * Nat.pow 2 (64 - k) :=
    Nat.pow_add 2 k (64 - k)
  have h64 : k + (64 - k) = 64 := by omega
  rw [h64] at h
  have h' : (18446744073709551616 : Nat) = Nat.pow 2 k * Nat.pow 2 (64 - k) := h
  rw [h']
  exact Nat.mul_mod_right _ _

/-- Every positive number below `2^n` is `2^k + p` with `p < 2^k`, where `k`
is the position of its highest set bit. -/
theorem pow2_decomp : ∀ (n e : Nat), 0 < e → e < Nat.pow 2 n →
    ∃ k p, k < n ∧ e = Nat.pow 2 k + p ∧ p < Nat.pow 2 k
  | 0, e, h0, h => by
    have h1 : e < 1 := h
    exfalso
    omega
  | n + 1, e, h0, h => by
    have hs : Nat.pow 2 (n + 1) = Nat.pow 2 n * 2 := rfl
    rw [hs] at h
    rcases Nat.lt_or_ge e (Nat.pow 2 n) with hlt | hge
    · obtain ⟨k, p, hk, he, hp⟩ := pow2_decomp n e h0 hlt
      exact ⟨k, p, Nat.lt_succ_of_lt hk, he, hp⟩
    · exact ⟨n, e - Nat.pow 2 n, Nat.lt_succ_self n, by omega, by omega⟩

/-- `((n * (es mod a)) mod m) mod a = (n * es) mod a` when `a` divides `m`. -/
theorem mul_mod_mask (n es a m : Nat) (hd : m % a = 0) :
    n * (es % a) % m % a = n * es % a := by
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hd), Nat.mul_mod n (es % a)
      a,
    Nat.mod_mod_of_dvd _ (Nat.dvd_refl a), ← Nat.mul_mod]

/-- `x` rounded up to a multiple of `a` is `x + pad` for the padding
`pad < a` that makes `x + pad` a multiple of `a`. -/
theorem roundUp_eq (x pad a : Nat) (ha : 0 < a) (hp : pad < a)
    (h0 : (x + pad) % a = 0) : (x + (a - 1)) / a * a = x + pad := by
  have hy := Nat.div_add_mod (x + pad) a
  rw [h0, Nat.add_zero] at hy
  generalize (x + pad) / a = c at hy
  have hx : x + (a - 1) = (a - 1 - pad) + a * c := by omega
  rw [hx, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (by omega),
    Nat.zero_add, Nat.mul_comm]
  exact hy

/-- The padding `(2^64 - 1 - (ri - 1 mod 2^64)) mod a` that
`padding_needed_for` computes makes `ri + pad` a multiple of `a`. -/
theorem pad_fact (ri a : Nat)
    (hd : 18446744073709551616 % a = 0) (hri : ri < 18446744073709551616) :
    (ri + (18446744073709551616 - 1 -
      (ri + (18446744073709551616 - 1)) % 18446744073709551616) % a) % a =
      0 := by
  rcases Nat.eq_zero_or_pos ri with h0 | hpos
  · subst h0
    have h1 : (18446744073709551616 - 1 -
        (0 + (18446744073709551616 - 1)) % 18446744073709551616) = 0 := by
      omega
    rw [h1, Nat.zero_mod, Nat.add_zero, Nat.zero_mod]
  · have h1 : (18446744073709551616 - 1 -
        (ri + (18446744073709551616 - 1)) % 18446744073709551616) =
        18446744073709551616 - ri := by
      omega
    rw [h1, Nat.add_mod_mod]
    have h2 : ri + (18446744073709551616 - ri) = 18446744073709551616 := by
      omega
    rw [h2]
    exact hd

/-! ## Bitwise Facts -/

theorem b_or_xor : ∀ (a b : Bool), (b = false → a = false) →
    (a || (a != b)) = b
  | false, false, _ => rfl
  | false, true, _ => rfl
  | true, true, _ => rfl
  | true, false, h => by cases h rfl

theorem b_and_xor : ∀ (a b : Bool), (b = false → a = false) →
    (a && (a != b)) = false
  | false, _, _ => rfl
  | true, true, _ => rfl
  | true, false, h => by cases h rfl

/-- XOR with the all-ones mask `2^n - 1` complements a value below `2^n`. -/
theorem xor_mask (n y : Nat) (h : y < Nat.pow 2 n) :
    Nat.xor y (Nat.pow 2 n - 1) = Nat.pow 2 n - 1 - y := by
  have hbit : ∀ i, decide (i < n) = false → y.testBit i = false :=
    fun i hi => testBit_eq_false_of_lt (Nat.lt_of_lt_of_le h
      (p2_le (Nat.le_of_not_lt (of_decide_eq_false hi))))
  have hor : Nat.lor y (Nat.xor y (Nat.pow 2 n - 1)) = Nat.pow 2 n - 1 :=
    eq_of_testBit_eq (fun i => by
      rw [testBit_lor, testBit_xor, testBit_two_pow_sub_one]
      exact b_or_xor _ _ (hbit i))
  have hand : Nat.land y (Nat.xor y (Nat.pow 2 n - 1)) = 0 :=
    eq_of_testBit_eq (fun i => by
      rw [testBit_land, testBit_xor, testBit_two_pow_sub_one, zero_testBit]
      exact b_and_xor _ _ (hbit i))
  have hsum := lor_add_land y (Nat.xor y (Nat.pow 2 n - 1))
  rw [hor, hand] at hsum
  omega

/-- `xor_mask` at 64 bits, with the mask written as the MIR computes it. -/
theorem xor_mask64 (y : Nat) (h : y < 18446744073709551616) :
    Nat.xor y (18446744073709551616 - 1) = 18446744073709551616 - 1 - y :=
  xor_mask 64 y h

/-- AND with the mask `2^k - 1` is reduction modulo `2^k`. -/
theorem land_mask (x k : Nat) :
    Nat.land x (Nat.pow 2 k - 1) = x % Nat.pow 2 k :=
  land_two_pow_sub_one_eq_mod x k

/-- XOR with the highest set bit `2^k` of `2^k + p` leaves `p`. -/
theorem xor_top (k p : Nat) (hp : p < Nat.pow 2 k) :
    Nat.xor (Nat.pow 2 k + p) (Nat.pow 2 k) = p := by
  have hpk : p.testBit k = false := testBit_eq_false_of_lt hp
  have hand : Nat.land (Nat.pow 2 k) p = 0 :=
    eq_of_testBit_eq (fun i => by
      rw [testBit_land, testBit_two_pow, zero_testBit]
      cases hd : decide (k = i) with
      | false => rfl
      | true =>
        have hki : k = i := of_decide_eq_true hd
        subst hki
        rw [hpk]
        rfl)
  have hsum := lor_add_land (Nat.pow 2 k) p
  rw [hand] at hsum
  have hlor : Nat.pow 2 k + p = Nat.lor (Nat.pow 2 k) p := by omega
  rw [hlor]
  exact eq_of_testBit_eq (fun i => by
    rw [testBit_xor, testBit_lor, testBit_two_pow]
    cases hd : decide (k = i) with
    | false => cases p.testBit i <;> rfl
    | true =>
      have hki : k = i := of_decide_eq_true hd
      subst hki
      rw [hpk]
      rfl)

/-! ## Leading Zeros -/

theorem lzf_succ (bits n : Nat) : leadingZerosFrom bits (n + 1) =
    if Nat.beq (Nat.land (Nat.shiftRight bits n) 1) 1 = true then 0
    else 1 + leadingZerosFrom bits n := rfl

theorem shr_eq (m n : Nat) : Nat.shiftRight m n = m / Nat.pow 2 n :=
  Nat.shiftRight_eq_div_pow m n

/-- Scanning `2^k + p` (with `p < 2^k`) from bit `k + j` down counts `j`
leading zeros. -/
theorem lzf_top (k p : Nat) (hp : p < Nat.pow 2 k) :
    ∀ j, leadingZerosFrom (Nat.pow 2 k + p) (k + 1 + j) = j
  | 0 => by
    show leadingZerosFrom (Nat.pow 2 k + p) (k + 1) = 0
    rw [lzf_succ, shr_eq]
    have hd : (Nat.pow 2 k + p) / Nat.pow 2 k = 1 := by
      have h := Nat.mul_add_div (p2_pos k) 1 p
      rw [Nat.mul_one, Nat.div_eq_of_lt hp] at h
      exact h
    rw [hd]
    rfl
  | j + 1 => by
    show leadingZerosFrom (Nat.pow 2 k + p) ((k + 1 + j) + 1) = j + 1
    rw [lzf_succ, shr_eq]
    have hlt : Nat.pow 2 k + p < Nat.pow 2 (k + 1 + j) := by
      have h1 : Nat.pow 2 (k + 1) ≤ Nat.pow 2 (k + 1 + j) :=
        p2_le (Nat.le_add_right _ _)
      have h2 : Nat.pow 2 (k + 1) = Nat.pow 2 k * 2 := rfl
      omega
    rw [Nat.div_eq_of_lt hlt, lzf_top k p hp j]
    show 1 + j = j + 1
    exact Nat.add_comm 1 j

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise

/-! ## Values of the Callees -/

theorem ofNat64_toNat (x : Nat) :
    (BitVec.ofNat 64 x).toNat = x % 18446744073709551616 := rfl

section Decomp

variable {e : BitVec 64} {k p : Nat} (hk : k < 64)
  (he : e.toNat = Nat.pow 2 k + p) (hp : p < Nat.pow 2 k)

include hk he hp

theorem clzN_eq : clzN e = 63 - k := by
  have h1 : (truncateBits .isize (BitVec.ofNat 128 e.toNat)).toNat = e.toNat
      := by
    rw [truncateBits_ofNat_of_lt .isize (u64_lt e)]
    exact u64_toNat128 e
  have h2 : leadingZerosFrom e.toNat 64 = 63 - k := by
    rw [he]
    have h := lzf_top k p hp (63 - k)
    have h64 : k + 1 + (63 - k) = 64 := by omega
    rw [h64] at h
    exact h
  show ((truncateBits .i32 (BitVec.ofNat 128
    (leadingZerosFrom (truncateBits .isize (BitVec.ofNat 128 e.toNat)).toNat
        64))).toNat.mod
      (intWidthModulus .i32)) = 63 - k
  rw [h1, h2, toNat_truncateBits]
  show (63 - k) % 340282366920938463463374607431768211456 % 4294967296 %
    4294967296 = 63 - k
  omega

theorem compShift_eq : (compShift e).toNat = k := by
  show ((BitVec.ofNat 64 ((64 : BitVec 64).toNat +
    (18446744073709551616 - (1 : BitVec 64).toNat))).toNat +
      (18446744073709551616 - (BitVec.ofNat 64 (clzN e)).toNat)) %
          18446744073709551616 = k
  rw [clzN_eq hk he hp]
  show ((64 + (18446744073709551616 - 1)) % 18446744073709551616 +
    (18446744073709551616 - (63 - k) % 18446744073709551616)) %
      18446744073709551616 = k
  omega

theorem compAlign_eq : (compAlign e).toNat = Nat.pow 2 k := by
  show (Nat.shiftLeft (1 : BitVec 64).toNat ((compShift e).toNat % 64)) %
    18446744073709551616 = Nat.pow 2 k
  rw [compShift_eq hk he hp, Nat.mod_eq_of_lt hk]
  show (1 <<< k) % 18446744073709551616 = Nat.pow 2 k
  rw [Nat.one_shiftLeft]
  have h := p2_le_63 hk
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))

theorem compPhase_eq : (compPhase e).toNat = p := by
  show (Nat.xor e.toNat (compAlign e).toNat) % 18446744073709551616 = p
  rw [compAlign_eq hk he hp, he, xor_top k p hp]
  have h := p2_le_63 hk
  exact Nat.mod_eq_of_lt (by omega)

end Decomp

/-- The alignment `components` computes is never zero, because a shift
amount is masked to six bits. -/
theorem compAlign_ne (e : BitVec 64) : (compAlign e).toNat ≠ 0 := by
  show (Nat.shiftLeft (1 : BitVec 64).toNat ((compShift e).toNat % 64)) %
    18446744073709551616 ≠ 0
  have hj : (compShift e).toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize (compShift e).toNat % 64 = j at hj
  show (1 <<< j) % 18446744073709551616 ≠ 0
  rw [Nat.one_shiftLeft]
  have h1 := p2_le_63 hj
  have h2 := p2_pos j
  have h3 : Nat.pow 2 j % 18446744073709551616 = Nat.pow 2 j :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 (by decide))
  show Nat.pow 2 j % 18446744073709551616 ≠ 0
  rw [h3]
  exact Nat.pos_iff_ne_zero.mp h2

/-- `padding_needed_for(len, 2^k)`. -/
theorem pnf_eq (len al : BitVec 64) {k : Nat} (hk : k < 64)
    (hal : al.toNat = Nat.pow 2 k) :
    (pnfVal len al).toNat =
      (18446744073709551616 - 1 -
        (len.toNat + (18446744073709551616 - 1)) % 18446744073709551616) %
        Nat.pow 2 k := by
  have h63 := p2_le_63 hk
  have hpos := p2_pos k
  unfold pnfVal
  rw [ofNat64_toNat, ofNat64_toNat, ofNat64_toNat, ofNat64_toNat]
  have hy : (len.toNat + (18446744073709551616 - 1)) % 18446744073709551616 <
      18446744073709551616 := Nat.mod_lt _ (by decide)
  generalize (len.toNat + (18446744073709551616 - 1)) % 18446744073709551616 = y
    at hy
  have hmask : (al.toNat + (18446744073709551616 - 1)) % 18446744073709551616 =
      Nat.pow 2 k - 1 := by
    rw [hal]
    omega
  have hmod : (18446744073709551616 - 1 - y) % 18446744073709551616 =
      18446744073709551616 - 1 - y := Nat.mod_eq_of_lt (by omega)
  rw [xor_mask64 y hy, hmask, hmod, land_mask]
  have hlt : (18446744073709551616 - 1 - y) % Nat.pow 2 k < Nat.pow 2 k :=
    Nat.mod_lt _ hpos
  exact Nat.mod_eq_of_lt (by omega)

section Padding

variable {e : BitVec 64} {k p : Nat} (hk : k < 64)
  (he : e.toNat = Nat.pow 2 k + p) (hp : p < Nat.pow 2 k)

include hk he hp

theorem pfeMask_eq : (pfeMask e).toNat = Nat.pow 2 k - 1 := by
  have h63 := p2_le_63 hk
  have hpos := p2_pos k
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  unfold pfeMask
  rw [ofNat64_toNat, compAlign_eq hk he hp, h1]
  omega

theorem pfeElemRem_eq (es : BitVec 64) :
    (pfeElemRem es e).toNat = es.toNat % Nat.pow 2 k := by
  have h63 := p2_le_63 hk
  have hlt := Nat.mod_lt es.toNat (p2_pos k)
  unfold pfeElemRem
  rw [ofNat64_toNat, pfeMask_eq hk he hp, land_mask]
  exact Nat.mod_eq_of_lt (by omega)

theorem pfeTrailRem_eq (es n : BitVec 64) :
    (pfeTrailRem es n e).toNat = n.toNat * es.toNat % Nat.pow 2 k := by
  have h63 := p2_le_63 hk
  have hlt := Nat.mod_lt (n.toNat * es.toNat) (p2_pos k)
  unfold pfeTrailRem
  rw [ofNat64_toNat, ofNat64_toNat, pfeMask_eq hk he hp,
    pfeElemRem_eq hk he hp, land_mask,
    mul_mod_mask _ _ _ _ (p2_mod_64 hk)]
  exact Nat.mod_eq_of_lt (by omega)

theorem pfeRoundIn_eq (es n : BitVec 64) :
    (pfeRoundIn es n e).toNat =
      (p + n.toNat * es.toNat % Nat.pow 2 k) % 18446744073709551616 := by
  unfold pfeRoundIn
  rw [ofNat64_toNat, compPhase_eq hk he hp, pfeTrailRem_eq hk he hp]

/-- The value `padding_for_elems` returns is the difference between the
object size `size_base + round_up(size_phase + elems * elem_size, size_align)`
and the end `offset + elems * elem_size` of the trailing slice, modulo
`2^64`. -/
theorem pfe_eq (off es sb n : BitVec 64) :
    ((pfeVal off es sb e n).toNat + (off.toNat + n.toNat * es.toNat)) %
        18446744073709551616 =
      (sb.toNat + (p + n.toNat * es.toNat + (Nat.pow 2 k - 1)) / Nat.pow 2 k *
        Nat.pow 2 k) % 18446744073709551616 := by
  have hpos := p2_pos k
  have hd := p2_mod_64 hk
  have hri := pfeRoundIn_eq hk he hp es n
  have hriLt : (pfeRoundIn es n e).toNat < 18446744073709551616 :=
    u64_lt (pfeRoundIn es n e)
  have hpad := pnf_eq (pfeRoundIn es n e) (compAlign e) hk
    (compAlign_eq hk he hp)
  have hzero := pad_fact (pfeRoundIn es n e).toNat (Nat.pow 2 k) hd hriLt
  rw [← hpad] at hzero
  have hpadLt : (pnfVal (pfeRoundIn es n e) (compAlign e)).toNat <
      Nat.pow 2 k := by
    rw [hpad]
    exact Nat.mod_lt _ hpos
  have hriMod : (pfeRoundIn es n e).toNat % Nat.pow 2 k =
      (p + n.toNat * es.toNat) % Nat.pow 2 k := by
    rw [hri, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hd), Nat.add_mod_mod]
  have hx0 : (p + n.toNat * es.toNat +
      (pnfVal (pfeRoundIn es n e) (compAlign e)).toNat) % Nat.pow 2 k = 0 := by
    rw [← Nat.mod_add_mod, ← hriMod, Nat.mod_add_mod]
    exact hzero
  rw [roundUp_eq (p + n.toNat * es.toNat) _ (Nat.pow 2 k) hpos hpadLt hx0]
  unfold pfeVal
  rw [ofNat64_toNat, ofNat64_toNat, ofNat64_toNat, compPhase_eq hk he hp]
  have hoff : off.toNat < 18446744073709551616 := u64_lt off
  generalize (pnfVal (pfeRoundIn es n e) (compAlign e)).toNat = pad
  generalize n.toNat * es.toNat = t
  omega

end Padding

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Encoded Alignments -/

/-- An encoding `2^k + p` that fits in `usize` has `k < 64`. -/
theorem lt_64_of_pow_lt {k : Nat} (h : Nat.pow 2 k < 18446744073709551616) :
    k < 64 :=
  Nat.lt_of_not_le (fun hle =>
    Nat.lt_irrefl (Nat.pow 2 64) (Nat.lt_of_le_of_lt (p2_le hle) h))


end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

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

theorem inv_rap {v : Val} (h : checkValV2 v Captured.ty_0 = true) :
    ∃ e : BitVec 64, v = .tuple [u64v e] ∧ e.toNat ≠ 0 := by
  obtain ⟨vs, hv, hl⟩ := checkValV2_struct_iff.mp h
  obtain ⟨v0, r0, hvs0, h0, hl0⟩ := checkValV2List_cons_iff.mp hl
  have hnil := checkValV2List_nil_iff.mp hl0
  obtain ⟨e, he, hne⟩ := inv_nz h0
  subst hv
  subst hvs0
  subst hnil
  subst he
  exact ⟨e, rfl, hne⟩

theorem inv_tsl {v : Val} (h : checkValV2 v Captured.ty_1 = true) :
    ∃ off es sb e : BitVec 64, v = tslV off es sb e ∧ e.toNat ≠ 0 := by
  obtain ⟨vs, hv, hl⟩ := checkValV2_struct_iff.mp h
  obtain ⟨v0, r0, hvs0, h0, hl0⟩ := checkValV2List_cons_iff.mp hl
  obtain ⟨v1, r1, hvs1, h1, hl1⟩ := checkValV2List_cons_iff.mp hl0
  obtain ⟨v2, r2, hvs2, h2, hl2⟩ := checkValV2List_cons_iff.mp hl1
  obtain ⟨v3, r3, hvs3, h3, hl3⟩ := checkValV2List_cons_iff.mp hl2
  have hnil := checkValV2List_nil_iff.mp hl3
  obtain ⟨off, hoff⟩ := inv_u64 h0
  obtain ⟨es, hes⟩ := inv_u64 h1
  obtain ⟨sb, hsb⟩ := inv_u64 h2
  obtain ⟨e, he, hne⟩ := inv_rap h3
  subst hv
  subst hvs0
  subst hvs1
  subst hvs2
  subst hvs3
  subst hnil
  subst hoff
  subst hes
  subst hsb
  subst he
  exact ⟨off, es, sb, e, rfl, hne⟩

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
open Anneal.CallSummaryV2

/-! ## The Callees on Every Valid Entry -/

/-- `padding_needed_for` is well-formed on every valid entry. -/
theorem body3_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    WellFormedV2 (entryProgForBody Captured.program 3) q := by
  have hM : checkArgsMatchV2 q.args [usizeTy, nzTy] = true := hValid.2.1
  obtain ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv hM
  obtain ⟨len, hlen⟩ := inv_u64 h0
  obtain ⟨al, hal, hne⟩ := inv_nz h1
  subst hlen
  subst hal
  exact (entry_of_run (d := 3) (body := Captured.body_3)
    (L := [un, iv (u64v len), iv (u64v al), .dead, .dead, .dead, .dead,
      .dead, .dead, .dead])
    (ret := u64v (pnfVal len al)) rfl rfl hValid rfl
    (by rw [hArgs]; rfl)
    (fun hK => let ⟨_, hf⟩ := hK
      ⟨_, pnf_run len al hne none none [] q.callerMem _ hf⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1

/-- `components` is well-formed on every valid entry. -/
theorem body2_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q := by
  have hM : checkArgsMatchV2 q.args [Captured.ty_0] = true := hValid.2.1
  obtain ⟨v0, hArgs, h0⟩ := checkArgsMatchV2_singleton_inv hM
  obtain ⟨e, he, hne⟩ := inv_rap h0
  subst he
  exact (entry_of_run (d := 2) (body := Captured.body_2)
    (L := [un, iv (.tuple [u64v e]), .dead, .dead, .dead, .dead, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, un, .dead, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead])
    (ret := .tuple [u64v (compAlign e), u64v (compPhase e)]) rfl rfl hValid
    rfl (by rw [hArgs]; rfl)
    (fun hK => let ⟨_, hf⟩ := hK
      ⟨_, comp_run e hne (compAlign_ne e) none none [] q.callerMem _ hf⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1

/-- `padding_for_elems` is well-formed on every valid entry. -/
theorem body1_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q := by
  have hM : checkArgsMatchV2 q.args [Captured.ty_1, usizeTy] = true :=
    hValid.2.1
  obtain ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv hM
  obtain ⟨off, es, sb, e, hself, hne⟩ := inv_tsl h0
  obtain ⟨n, hn⟩ := inv_u64 h1
  subst hself
  subst hn
  exact (entry_of_run (d := 1) (body := Captured.body_1)
    (L := [un, iv (tslV off es sb e), iv (u64v n), .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead])
    (ret := u64v (pfeVal off es sb e n)) rfl rfl hValid rfl
    (by rw [hArgs]; rfl)
    (fun hK => pfe_run off es sb e n hne (compAlign_ne e) none none []
      q.callerMem _ hK)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## More Terminators -/

section Steps

variable {p : Program} {stop : State → Prop} {onDone : TerminalOut → Prop}
  {onFault : FaultKind → Prop} {fuel : Nat} {body : Body} {bb : BasicBlock}
  {d : DefId} {b i : Nat} {L L1 : List LocalSlot} {rd : Option Place}
  {rt : Option BasicBlockId} {callers : List FrameState} {cm : CallerMemory}
  {m m1 : MemoryState}

/-- A `switchInt` terminator on a `bool` discriminant. -/
theorem st_switchB {discr : Operand} {targets : SwitchTargets} {bv : Bool}
    {target : BasicBlockId}
    (hBody : activeFrameBody p (fr d b i L rd rt) = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals L m discr =
      .ok (.bool bv, L1, m1))
    (hBr : evalBoolSwitchBranches bv targets.otherwise targets.branches =
      .ok target)
    (hK : wpUntilV2 p stop onDone onFault fuel
      (mkStateV2 (fr d target 0 L1 rd rt :: callers) cm m1)) :
    wpUntilV2 p stop onDone onFault (fuel + 1)
      (mkStateV2 (fr d b i L rd rt :: callers) cm m) :=
  wpUntilV2_step_eq
    (evalStepV2_switchInt_bool_callers (f := fr d b i L rd rt) hBody hBB
      hStmt hLen hTerm hDiscr hBr) hK

/-- A `goto` terminator. -/
theorem st_goto {target : BasicBlockId}
    (hBody : activeFrameBody p (fr d b i L rd rt) = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .goto target)
    (hK : wpUntilV2 p stop onDone onFault fuel
      (mkStateV2 (fr d target 0 L rd rt :: callers) cm m)) :
    wpUntilV2 p stop onDone onFault (fuel + 1)
      (mkStateV2 (fr d b i L rd rt :: callers) cm m) :=
  wpUntilV2_step_eq
    (evalStepV2_goto_callers (f := fr d b i L rd rt) hBody hBB hStmt hLen
      hTerm) hK

end Steps

/-! ## `util::round_down_to_next_multiple_of_alignment` (body 5) -/

/-- Result of `round_down_to_next_multiple_of_alignment(n, align)`:
`n & !(align - 1)` in 64-bit wrapping arithmetic. -/
def rdVal (n al : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.land n.toNat
    (BitVec.ofNat 64 (Nat.xor
      (BitVec.ofNat 64 (al.toNat + (18446744073709551616 - 1))).toNat
      (18446744073709551616 - 1))).toNat)

theorem rd_run {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} {f : Nat}
    (n al : BitVec 64)
    (hal : al.toNat ≠ 0) (rd : Option Place) (rt : Option BasicBlockId)
    (callers : List FrameState) (cm : CallerMemory) (m : MemoryState)
    (hK : wpUntilV2 (PG pd) stop onDone onFault f
      (mkStateV2 (fr 5 7 19 [iv (u64v (rdVal n al)), iv (u64v n),
        iv (u64v al), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead] rd rt :: callers) cm m)) :
    wpUntilV2 (PG pd) stop onDone onFault (f + 30)
      (mkStateV2 (fr 5 0 0 [un, iv (u64v n), iv (u64v al), .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead] rd rt :: callers) cm m) := by
  -- bb0
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v al) rfl rfl rfl rfl rfl (chk_nz al hal) rfl rfl
    rfl ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v al)]) (resVal := u64v al)
    rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ al hal) (chk_u64 al) rfl rfl rfl
    rfl ?_
  -- bb1: `debug_assert!` is compiled out (`cfg!(debug_assertions)` is false)
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := .bool false) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine st_switchB rfl rfl rfl rfl rfl rfl rfl ?_
  -- bb6
  refine st_assign (v := .unit) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine st_goto rfl rfl rfl rfl rfl ?_
  -- bb7
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v al) rfl rfl rfl rfl rfl (chk_u64 al) rfl rfl
    rfl ?_
  refine st_assign rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_sub al 1)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl (rv_unop rfl (un_not _)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v n) rfl rfl rfl rfl rfl (chk_u64 n) rfl rfl
    rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_and _ _)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  exact hK

/-- `round_down_to_next_multiple_of_alignment(n, align)` returns
`rdVal n align` and leaves memory unchanged. -/
theorem rd_summary {pd : DefId} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (n al : BitVec 64) (hal : al.toNat ≠ 0)
    (dst : Place) (t : BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    ∃ f, wpUntilV2 (PG pd)
      (CalleeReturnsV2 (PG pd) 5 dst t stack cm (fun r memD =>
        r = u64v (rdVal n al) ∧ memD = m))
      onDone onFault f
      (mkStateV2 (fr 5 0 0 [un, iv (u64v n), iv (u64v al), .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead] (some dst) (some t) :: stack) cm m) :=
  ⟨_, rd_run n al hal (some dst) (some t) stack cm m
    (wpUntilV2_stop (fuel := 0) ⟨_, Captured.body_5, _, _, _, m, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩)⟩

/-- `round_down_to_next_multiple_of_alignment` is well-formed on every valid
entry. -/
theorem body5_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_5 q) :
    WellFormedV2 (entryProgForBody Captured.program 5) q := by
  have hM : checkArgsMatchV2 q.args [usizeTy, nzTy] = true := hValid.2.1
  obtain ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv hM
  obtain ⟨n, hn⟩ := inv_u64 h0
  obtain ⟨al, hal, hne⟩ := inv_nz h1
  subst hn
  subst hal
  exact (entry_of_run (d := 5) (body := Captured.body_5)
    (L := [un, iv (u64v n), iv (u64v al), .dead, .dead, .dead, .dead, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead])
    (ret := u64v (rdVal n al)) rfl rfl hValid rfl
    (by rw [hArgs]; rfl)
    (fun hK => let ⟨_, hf⟩ := hK
      ⟨_, rd_run n al hne none none [] q.callerMem _ hf⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1

end

/-! ## `TrailingSliceLayout` in Memory

This section is self-contained so that units about other `&self` methods of
`TrailingSliceLayout` (`Captured.ty_1`) can copy it verbatim. From earlier
sections it uses only `usizeTy`, `nzTy`, `u64v`, `iv`, `tslV`, `u64_lt`,
`u64_toNat128`, `chk_u64`, `chk_nz`, `chk_rap`, `chk_tsl`, `inv_u64`, and
`inv_nz`.

`TrailingSliceLayout` occupies 32 bytes with alignment `2^3`. rustc places its
fields `offset`, `elem_size`, `size_base`, and `size_rounding_align_and_phase`
at byte offsets 8, 16, 24, and 0. The last field is a one-field struct
(`Captured.ty_0`) around a `NonZeroUsize`.

* **Codec.** `enc_tsl` and `dec_tsl` show that `tslV off es sb e` encodes to,
  and decodes from, `tslBytes off es sb e`: the little-endian bytes of `e`,
  `off`, `es`, and `sb` in memory order. `dec_tsl_inv` inverts any successful
  decode of 32 bytes, yielding the decoded `size_base` and
  `size_rounding_align_and_phase` fields.
* **Promotion.** `&self` on a by-value `self` stores it into a fresh
  allocation: `store_tsl_fresh` computes that store, `refValid_tsl_of` shows
  that the resulting reference is valid, and `rv_ref_local` evaluates the
  `Rvalue.ref`. `rd_ind_field` and `rd_ind_all`, with `load_at` and `al_k`,
  read a field, or the whole value, back from the promoted local.
* **Reads through `&self`.** `TslRef m p sb e` says that `(*p).size_base` and
  `(*p).size_rounding_align_and_phase` read as `sb` and `.tuple [e]` in memory
  `m`. `rd_deref_tsl` performs those reads, and `haz_deref` discharges their
  copy-overlap check. `tslRef_of_alloc` establishes `TslRef` from allocation
  facts, both for a promoted local and, through `refValid_tsl_inv` and
  `dec_tsl_inv`, for every valid `&TrailingSliceLayout` entry argument.
-/

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.LeBytesBridge

/-- The little-endian bytes of the `usize` value `x`, as the semantics encodes
`u64v x`. -/
noncomputable def u64Bytes (x : BitVec 64) : List AllocByte :=
  (encodeUInt profileV2TargetEndian 8 (BitVec.ofNat 128 x.toNat).toNat).map
    (fun b => AllocByte.init b none)

/-- The bytes of `tslV off es sb e` in memory order. -/
noncomputable def tslBytes (off es sb e : BitVec 64) : List AllocByte :=
  u64Bytes e ++ u64Bytes off ++ u64Bytes es ++ u64Bytes sb

theorem enc_u64 (x : BitVec 64) :
    encodeValV2 profileV2TargetEndian usizeTy (u64v x) = .ok (u64Bytes x) := by
  have h1 : checkVal (u64v x) usizeTy = true := chk_u64 x
  change (if !checkValV2 (u64v x) usizeTy then Except.error FaultKind.unsupported
    else encodeVal profileV2TargetEndian usizeTy (u64v x)) = _
  rw [ite_bool_false (by rw [chk_u64 x]; rfl)]
  unfold encodeVal
  rw [ite_bool_false (by rw [h1]; rfl)]
  rfl

theorem enc_nz (x : BitVec 64) (hx : x.toNat ≠ 0) :
    encodeValV2 profileV2TargetEndian nzTy (u64v x) = .ok (u64Bytes x) := by
  unfold encodeValV2
  rw [ite_bool_false (by rw [chk_nz x hx]; rfl)]
  rfl

theorem enc_rap (e : BitVec 64) (he : e.toNat ≠ 0) :
    encodeValV2 profileV2TargetEndian Captured.ty_0 (.tuple [u64v e]) =
      .ok (u64Bytes e) := by
  unfold encodeValV2
  rw [ite_bool_false (by rw [chk_rap e he]; rfl)]
  dsimp only
  unfold encodeStructFieldsV2
  rw [enc_nz e he]
  rfl

theorem enc_tsl (off es sb e : BitVec 64) (he : e.toNat ≠ 0) :
    encodeValV2 profileV2TargetEndian Captured.ty_1 (tslV off es sb e) =
      .ok (tslBytes off es sb e) := by
  unfold encodeValV2
  rw [ite_bool_false (by rw [chk_tsl off es sb e he]; rfl)]
  dsimp only
  unfold encodeStructFieldsV2
  rw [enc_u64 off]
  dsimp only
  unfold encodeStructFieldsV2
  rw [enc_u64 es]
  dsimp only
  unfold encodeStructFieldsV2
  rw [enc_u64 sb]
  dsimp only
  unfold encodeStructFieldsV2
  rw [enc_rap e he]
  rfl

theorem lay_tsl : layoutOfTyV2 Captured.ty_1 = some ⟨32, 3⟩ := rfl
theorem lay_rap : layoutOfTyV2 Captured.ty_0 = some ⟨8, 3⟩ := rfl
theorem lay_u64 : layoutOfTyV2 usizeTy = some ⟨8, 3⟩ := rfl
theorem lay_nz : layoutOfTyV2 nzTy = some ⟨8, 3⟩ := rfl

theorem dec_u64 (x : BitVec 64) :
    decodeValV2 profileV2TargetEndian usizeTy (u64Bytes x) =
      .ok (some (u64v x)) := by
  have hDec : decodeUInt profileV2TargetEndian
      (encodeUInt profileV2TargetEndian 8 (BitVec.ofNat 128 x.toNat).toNat) =
      x.toNat := by
    rw [decodeUInt_encodeUInt, u64_toNat128]
    exact Nat.mod_eq_of_lt (u64_lt x)
  have hT : truncateBits .isize (BitVec.ofNat 128 x.toNat) =
      BitVec.ofNat 128 x.toNat := truncateBits_ofNat_of_lt .isize (u64_lt x)
  change decodeVal profileV2TargetEndian usizeTy (u64Bytes x) = _
  unfold decodeVal
  dsimp only [layoutOfTy, intLayout]
  rw [ite_bool_false (by rfl), ite_bool_false (b := Nat.beq 8 0) rfl]
  dsimp only [u64Bytes]
  rw [initBytes?_map_init]
  unfold evalConstLit
  dsimp only
  rw [hDec, hT]
  rw [ite_bool_false (bv128_bne_self_eq_false _)]

theorem evc_nz (x : BitVec 64) (hx : x.toNat ≠ 0) :
    evalConstLitV2 nzTy (.scalar (BitVec.ofNat 128 x.toNat)) = .ok (u64v x) := by
  have hT : truncateBits .isize (BitVec.ofNat 128 x.toNat) =
      BitVec.ofNat 128 x.toNat := truncateBits_ofNat_of_lt .isize (u64_lt x)
  have hb : Nat.beq (BitVec.ofNat 128 x.toNat).toNat 0 = false := by
    rw [u64_toNat128]
    cases hb : Nat.beq x.toNat 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) hx
  unfold evalConstLitV2
  dsimp only
  rw [hT, ite_bool_false (bv128_bne_self_eq_false _), ite_bool_false hb]

theorem dec_nz (x : BitVec 64) (hx : x.toNat ≠ 0) :
    decodeValV2 profileV2TargetEndian nzTy (u64Bytes x) =
      .ok (some (u64v x)) := by
  have hDec : decodeUInt profileV2TargetEndian
      (encodeUInt profileV2TargetEndian 8 (BitVec.ofNat 128 x.toNat).toNat) =
      x.toNat := by
    rw [decodeUInt_encodeUInt, u64_toNat128]
    exact Nat.mod_eq_of_lt (u64_lt x)
  unfold decodeValV2
  rw [ite_bool_false (by rfl)]
  dsimp only [u64Bytes]
  rw [initBytes?_map_init]
  dsimp only
  rw [hDec, evc_nz x hx]

theorem dec_rap (e : BitVec 64) (he : e.toNat ≠ 0) :
    decodeValV2 profileV2TargetEndian Captured.ty_0 (u64Bytes e) =
      .ok (some (.tuple [u64v e])) := by
  unfold decodeValV2
  dsimp only
  rw [lay_rap]
  dsimp only
  rw [ite_bool_false (by rfl)]
  unfold decodeStructFieldsV2
  rw [lay_nz]
  dsimp only
  rw [show ((u64Bytes e).drop 0).take 8 = u64Bytes e from rfl, dec_nz e he]
  rfl

theorem dec_tsl (off es sb e : BitVec 64) (he : e.toNat ≠ 0) :
    decodeValV2 profileV2TargetEndian Captured.ty_1 (tslBytes off es sb e) =
      .ok (some (tslV off es sb e)) := by
  unfold decodeValV2
  dsimp only
  rw [lay_tsl]
  dsimp only
  rw [ite_bool_false (by rfl)]
  unfold decodeStructFieldsV2
  rw [lay_u64]
  dsimp only
  rw [show ((tslBytes off es sb e).drop 8).take 8 = u64Bytes off from rfl,
    dec_u64 off]
  unfold decodeStructFieldsV2
  rw [lay_u64]
  dsimp only
  rw [show ((tslBytes off es sb e).drop 16).take 8 = u64Bytes es from rfl,
    dec_u64 es]
  unfold decodeStructFieldsV2
  rw [lay_u64]
  dsimp only
  rw [show ((tslBytes off es sb e).drop 24).take 8 = u64Bytes sb from rfl,
    dec_u64 sb]
  unfold decodeStructFieldsV2
  rw [lay_rap]
  dsimp only
  rw [show ((tslBytes off es sb e).drop 0).take 8 = u64Bytes e from rfl,
    dec_rap e he]
  rfl

/-- A typed load of the bytes `bs` from a live, in-bounds, aligned
allocation. -/
theorem load_at {m : MemoryState} {aid : AllocId} {a : Allocation} {o : Nat}
    {ty : MirTy} {sz al : Nat} {bs : List AllocByte} {ov : Option Val}
    (hLay : layoutOfTyV2 ty = some ⟨sz, al⟩)
    (hFind : findAllocation aid m.allocations = some a) (hLive : a.live = true)
    (hBnd : isInBounds a o sz = true) (hAl : isAligned a o al = true)
    (hSlice : (a.bytes.drop o).take sz = bs)
    (hDec : decodeValV2 profileV2TargetEndian ty bs = .ok ov) :
    loadIndirectV2 m ty ⟨aid, o⟩ = .ok ov := by
  unfold loadIndirectV2
  rw [hLay]
  dsimp only
  rw [readBytes_ok_of_alloc (place := ⟨aid, o⟩) hFind hLive hBnd hAl]
  dsimp only
  rw [hSlice, hDec]

/-- Storing `tslV off es sb e` into the fresh, uninitialized allocation that
`&local` reserves for a `TrailingSliceLayout` local. -/
theorem store_tsl_fresh {pref : List Allocation} {nidX : AllocId}
    (hLt : ∀ a ∈ pref, a.allocId < nidX) (off es sb e : BitVec 64)
    (he : e.toNat ≠ 0) :
    storeIndirectV2
      ⟨nidX + 1, pref ++ [⟨nidX, 3, .mut, List.replicate 32 .uninit, true⟩], []⟩
      Captured.ty_1 ⟨nidX, 0⟩ (tslV off es sb e) =
      .ok ⟨nidX + 1, pref ++ [⟨nidX, 3, .mut, tslBytes off es sb e, true⟩], []⟩
        := by
  unfold storeIndirectV2
  rw [lay_tsl, enc_tsl off es sb e he]
  dsimp only
  have hFind : findAllocation nidX
      (pref ++ [⟨nidX, 3, .mut, List.replicate 32 .uninit, true⟩]) =
      some ⟨nidX, 3, .mut, List.replicate 32 .uninit, true⟩ := by
    rw [findAllocation_append_of_lt hLt]
    exact findAllocation_cons_eq (Nat.beq_refl nidX)
  rw [writeBytes_nonempty_ok_of_alloc rfl hFind rfl rfl rfl rfl]
  dsimp only [List.take, List.nil_append]
  rw [show (tslBytes off es sb e).length = 32 from rfl]
  rw [show (List.replicate 32 AllocByte.uninit).drop 32 = [] from rfl,
    List.append_nil]
  rw [replaceAllocation_append_of_lt hLt]
  rw [replaceAllocation_cons_eq (Nat.beq_refl nidX)]

/-- A shared reference to 32 bytes that encode `tslV off es sb e` is valid. -/
theorem refValid_tsl_of {m : MemoryState} {p : PtrVal} {aid : AllocId}
    {a : Allocation} {off es sb e : BitVec 64} (he : e.toNat ≠ 0)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a p.offsetBytes.toNat 32 = true)
    (hAl : isAligned a p.offsetBytes.toNat 3 = true)
    (hSlice : (a.bytes.drop p.offsetBytes.toNat).take 32 =
      tslBytes off es sb e) :
    refValidInMem m .shared Captured.ty_1 (.ptr p) = .ok () := by
  unfold refValidInMem
  dsimp only
  rw [ite_bool_false (rfl : (!isSupportedV2PointeeTy Captured.ty_1 &&
    !isOwnedDataTyV2 Captured.ty_1) = false)]
  rw [lay_tsl]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hFind]
  dsimp only
  rw [ite_bool_false (by rw [hLive, hBnd, hAl]; rfl)]
  rw [ite_bool_false (by rfl)]
  rw [ite_bool_false (rfl : tyContainsUnsafeCellOrAtomic Captured.ty_1 = false)]
  rw [hSlice, dec_tsl off es sb e he]
  rfl

/-- `&local` of an immediate local whose value is stored into a fresh
allocation `m.nextAllocId`. -/
theorem rv_ref_local
    {bodyLocals : List MirTy} {locals locals1 : List LocalSlot}
    {m m1 : MemoryState} {localId : LocalId} {localTy : MirTy}
    {lay : LayoutData} {v : Val} {vtables : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals localId = some localTy)
    (hSlot : Trusted.MirSemantics.getElem? locals localId =
      some (.immediate (some v)))
    (hLay : layoutOfTyV2 localTy = some lay)
    (hStore : storeIndirectV2
      ⟨m.nextAllocId + 1, m.allocations ++
        [⟨m.nextAllocId, lay.alignLog2, .mut, List.replicate lay.size .uninit,
          true⟩], m.exposedAllocs⟩
      localTy ⟨m.nextAllocId, 0⟩ v = .ok m1)
    (hSet : setElem? locals localId (.indirect ⟨m.nextAllocId, 0⟩) =
      some locals1)
    (hRef : refValidInMem m1 .shared localTy
      (.ptr ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩) = .ok ()) :
    evalRvalueV2 bodyLocals locals m (.ref .shared localTy)
      (.ref .shared ⟨localId, []⟩) vtables =
      .ok (.ptr ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩, locals1, m1) := by
  have hProm : promoteLocalToMemory bodyLocals locals m localId =
      .ok (localTy, ⟨m.nextAllocId, 0⟩, locals1, m1) := by
    unfold promoteLocalToMemory
    rw [hTy, hSlot]
    dsimp only
    rw [hLay]
    dsimp only [allocateStack, MemoryState.reserveAllocId]
    rw [hStore]
    dsimp only
    rw [hSet]
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only [List.isEmpty]
  rw [hProm]
  dsimp only
  have hBeq : (!MirTy.beq (.ref .shared localTy) (.ref .shared localTy)) =
      false := by
    rw [MirTy.beq_iff.mpr rfl]; rfl
  rw [ite_bool_false hBeq, hRef]

/-- `Rvalue.use (.copy place)` of a place that reads as `v`. -/
theorem rv_copy {bl : List MirTy} {L : List LocalSlot} {m : MemoryState}
    {ty : MirTy} {place : Place} {v : Val} {vt : List VTableDesc}
    (hRead : readPlaceV2 bl L m false place = .ok (ty, some v, L, m)) :
    evalRvalueV2 bl L m ty (.use (.copy place)) vt = .ok (v, L, m) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [hRead]
  dsimp only
  rw [mirTy_beq_refl ty]
  rfl

/-- Reading field `j` of a local held in memory at `mp`. -/
theorem rd_ind_field {bl : List MirTy} {L : List LocalSlot} {m : MemoryState}
    {k : LocalId} {baseTy fty : MirTy} {mp : MemPlace} {j off : Nat}
    {ov : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bl k = some baseTy)
    (hSlot : Trusted.MirSemantics.getElem? L k = some (.indirect mp))
    (hProj : projectMemoryPlaceV2 m mp.allocId mp.offset baseTy []
      [.field j fty] = .ok (fty, off))
    (hLoad : loadPlaceLeafAtV2 m baseTy [.field j fty] fty
      ⟨mp.allocId, off⟩ = .ok ov) :
    readPlaceV2 bl L m false ⟨k, [.field j fty]⟩ = .ok (fty, ov, L, m) := by
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [resolveIndexProjsV2]
  rw [ite_bool_false rfl]
  dsimp only [consResolvedProjV2]
  rw [hProj]
  dsimp only
  rw [hLoad]

/-- Reading the whole value of a local held in memory at `mp`. -/
theorem rd_ind_all {bl : List MirTy} {L : List LocalSlot} {m : MemoryState}
    {k : LocalId} {ty : MirTy} {mp : MemPlace} {ov : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bl k = some ty)
    (hSlot : Trusted.MirSemantics.getElem? L k = some (.indirect mp))
    (hSup : isSupportedV2LocalTy ty = true)
    (hLoad : loadIndirectV2 m ty mp = .ok ov) :
    readPlaceV2 bl L m false ⟨k, []⟩ = .ok (ty, ov, L, m) := by
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [hSup]
  change (if false = true then Except.error FaultKind.unsupported else _) = _
  rw [ite_bool_false rfl]
  rw [hLoad]
  rfl

/-- Through the shared reference `p`, `(*p).size_rounding_align_and_phase`
reads as `.tuple [u64v e]` and `(*p).size_base` reads as `u64v sb` in memory
`m`, and `p` points to 32 live, in-bounds, aligned bytes. -/
def TslRef (m : MemoryState) (p : PtrVal) (sb e : BitVec 64) : Prop :=
  ∃ (aid : AllocId) (a : Allocation),
    p.allocId = some aid ∧ findAllocation aid m.allocations = some a ∧
    a.live = true ∧ isInBounds a p.offsetBytes.toNat 32 = true ∧
    isAligned a p.offsetBytes.toNat 3 = true ∧
    p.offsetBytes.toNat + 24 < Nat.pow 2 64 ∧
    loadIndirectV2 m Captured.ty_0 ⟨aid, p.offsetBytes.toNat + 0⟩ =
      .ok (some (.tuple [u64v e])) ∧
    loadIndirectV2 m usizeTy ⟨aid, p.offsetBytes.toNat + 24⟩ =
      .ok (some (u64v sb))

/-- Reading field `j` of `*p` through a `&TrailingSliceLayout` local. -/
theorem rd_deref_tsl {bl : List MirTy} {L : List LocalSlot} {m : MemoryState}
    {k : LocalId} {p : PtrVal} {aid : AllocId} {a : Allocation} {j sub : Nat}
    {fty : MirTy} {fsz fal : Nat} {ov : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bl k =
      some (.ref .shared Captured.ty_1))
    (hSlot : Trusted.MirSemantics.getElem? L k = some (iv (.ptr p)))
    (hProj : projectMemoryLayoutV2 Captured.ty_1 [.field j fty] =
      .ok (fty, sub))
    (hFLay : layoutOfTyV2 fty = some ⟨fsz, fal⟩)
    (hUA : underAlignedPlaceAlignV2 (.rawPtr .shared Captured.ty_1)
      [.deref, .field j fty] = none)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a p.offsetBytes.toNat 32 = true)
    (hAl : isAligned a p.offsetBytes.toNat 3 = true)
    (hLt : p.offsetBytes.toNat + sub < Nat.pow 2 64)
    (hLoad : loadIndirectV2 m fty ⟨aid, p.offsetBytes.toNat + sub⟩ = .ok ov) :
    readPlaceV2 bl L m false ⟨k, [.deref, .field j fty]⟩ =
      .ok (fty, ov, L, m) := by
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [resolveIndexProjsV2]
  rw [ite_bool_false rfl,
    ite_bool_true (rfl : (!([.field j fty] : List ProjectionElem).isEmpty) = true)]
  dsimp only [consResolvedProjV2]
  unfold readDerefProjectedV2
  rw [ite_bool_false (rfl : isUnsizedTy Captured.ty_1 = false), lay_tsl]
  dsimp only
  rw [hProj]
  dsimp only
  rw [hFLay]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hFind]
  dsimp only
  rw [ite_bool_false (by rw [hAl, hLive, hBnd, Nat.blt_eq.mpr hLt]; rfl)]
  unfold loadPlaceLeafAtV2
  rw [hUA]
  dsimp only
  rw [hLoad]

theorem al_k {a : Allocation} (ha : a.alignLog2 = 3) {k : Nat}
    (hk : k % 8 = 0) : isAligned a k 3 = true := by
  unfold isAligned
  rw [ha]
  show Nat.beq (k % 8) 0 = true
  rw [hk]
  rfl

/-- The copy-overlap check for `local = copy (*j).f` into an immediate local:
the source lies in memory and the destination does not. -/
theorem haz_deref {bl : List MirTy} {L : List LocalSlot} {m : MemoryState}
    {k j : LocalId} {ty fty pt : MirTy} {f sub : Nat} {p : PtrVal}
    {aid : AllocId} {o : Option Val} {lay : LayoutData}
    (hTy : Trusted.MirSemantics.getElem? bl j = some (.ref .shared pt))
    (hSlot : Trusted.MirSemantics.getElem? L j = some (iv (.ptr p)))
    (hAid : p.allocId = some aid)
    (hProj : projectMemoryLayoutV2 pt [.field f fty] = .ok (fty, sub))
    (hFLay : layoutOfTyV2 fty = some lay)
    (hDst : Trusted.MirSemantics.getElem? L k = some (.immediate o)) :
    checkAssignCopyHazardV2 bl L m (.local k) ty
      (.use (.copy ⟨j, [.deref, .field f fty]⟩)) = .ok () := by
  unfold checkAssignCopyHazardV2 destCopySpanV2 srcPlaceCopySpanV2
  cases isMemoryCopyReprTyV2 ty with
  | false => rfl
  | true =>
    dsimp only
    rw [ite_bool_false (rfl : (!true) = false)]
    rw [hDst, hTy, hSlot]
    dsimp only
    rw [hAid]
    dsimp only [resolveIndexProjsV2]
    rw [ite_bool_false (rfl : [ProjectionElem.field f fty].isEmpty = false)]
    dsimp only [consResolvedProjV2]
    rw [hProj]
    dsimp only
    rw [hFLay]
    rfl

theorem dec_u64_inv {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian usizeTy bs = .ok (some v)) :
    ∃ x : BitVec 64, v = u64v x := by
  change decodeVal profileV2TargetEndian usizeTy bs = .ok (some v) at h
  unfold decodeVal at h
  dsimp only [layoutOfTy, intLayout] at h
  cases hLen : Nat.beq bs.length 8 with
  | false => rw [hLen] at h; cases h
  | true =>
    rw [hLen] at h
    dsimp only [Bool.not, Nat.beq] at h
    rw [ite_bool_false rfl, ite_bool_false rfl] at h
    cases hInit : initBytes? bs with
    | none => rw [hInit] at h; cases h
    | some raw =>
      rw [hInit] at h
      unfold evalConstLit at h
      dsimp only at h
      cases hTr : (truncateBits .isize
          (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
          BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
      | true => rw [hTr] at h; cases h
      | false =>
        rw [hTr] at h
        injection h with hSome
        injection hSome with hVal
        have hEq : truncateBits .isize
            (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) =
            BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw) := by
          cases hB : (truncateBits .isize
              (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) ==
              BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
          | true => exact beq_iff_eq.mp hB
          | false =>
            have hT : (truncateBits .isize
                (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
                BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) =
                true := by
              change (!(_ == _)) = true; rw [hB]; rfl
            rw [hT] at hTr; cases hTr
        subst hVal
        exact inv_u64 (checkValV2_int_iff.mpr ⟨_, rfl, by rw [hEq]; exact hEq⟩)

theorem dec_nz_inv {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian nzTy bs = .ok (some v)) :
    ∃ x : BitVec 64, v = u64v x ∧ x.toNat ≠ 0 := by
  unfold decodeValV2 at h
  rw [show IntWidth.isize.byteSize = 8 from rfl] at h
  cases hLen : Nat.beq bs.length 8 with
  | false => rw [hLen] at h; cases h
  | true =>
    rw [ite_bool_false (by rw [hLen]; rfl)] at h
    cases hInit : initBytes? bs with
    | none => rw [hInit] at h; cases h
    | some raw =>
      rw [hInit] at h
      dsimp only at h
      unfold evalConstLitV2 at h
      dsimp only at h
      cases hTr : (truncateBits .isize
          (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
          BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
      | true => rw [hTr] at h; cases h
      | false =>
        rw [hTr] at h
        cases hZ : Nat.beq (BitVec.ofNat 128
            (decodeUInt profileV2TargetEndian raw)).toNat 0 with
        | true => rw [ite_bool_false rfl, hZ] at h; cases h
        | false =>
          rw [ite_bool_false rfl, hZ] at h
          injection h with hSome
          injection hSome with hVal
          have hEq : truncateBits .isize
              (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) =
              BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw) := by
            cases hB : (truncateBits .isize
                (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) ==
                BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
            | true => exact beq_iff_eq.mp hB
            | false =>
              have hT : (truncateBits .isize
                  (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
                  BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) =
                  true := by
                change (!(_ == _)) = true; rw [hB]; rfl
              rw [hT] at hTr; cases hTr
          subst hVal
          rw [hEq]
          apply inv_nz
          have h1 : checkVal (.scalar ⟨.isize, false, BitVec.ofNat 128
              (decodeUInt profileV2TargetEndian raw)⟩) usizeTy = true :=
            checkValV2_int_iff.mpr ⟨_, rfl, hEq⟩
          show (checkVal _ usizeTy && !Nat.beq _ 0) = true
          rw [h1, hZ]
          rfl

/-- One field of a successful struct decode. -/
theorem dsf_cons_inv {bs : List AllocByte} {off : Nat} {offs : List Nat}
    {ty : MirTy} {tys : List MirTy} {vs : List Val}
    (h : decodeStructFieldsV2 profileV2TargetEndian bs (off :: offs)
      (ty :: tys) = .ok (some vs)) :
    ∃ (fl : LayoutData) (v : Val) (vs' : List Val),
      layoutOfTyV2 ty = some fl ∧
      decodeValV2 profileV2TargetEndian ty ((bs.drop off).take fl.size) =
        .ok (some v) ∧
      decodeStructFieldsV2 profileV2TargetEndian bs offs tys =
        .ok (some vs') ∧ vs = v :: vs' := by
  unfold decodeStructFieldsV2 at h
  cases hL : layoutOfTyV2 ty with
  | none => rw [hL] at h; cases h
  | some fl =>
    rw [hL] at h
    dsimp only at h
    cases hD : decodeValV2 profileV2TargetEndian ty ((bs.drop off).take fl.size)
      with
    | error k => rw [hD] at h; cases h
    | ok ov =>
      cases hR : decodeStructFieldsV2 profileV2TargetEndian bs offs tys with
      | error k => rw [hD, hR] at h; cases ov <;> cases h
      | ok ovs =>
        rw [hD, hR] at h
        cases ov with
        | none => cases h
        | some v =>
          cases ovs with
          | none => cases h
          | some vs' =>
            injection h with h
            injection h with h
            exact ⟨fl, v, vs', rfl, hD, rfl, h.symm⟩

theorem dec_rap_inv {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian Captured.ty_0 bs = .ok (some v)) :
    ∃ e : BitVec 64, v = .tuple [u64v e] ∧ e.toNat ≠ 0 := by
  unfold decodeValV2 at h
  dsimp only at h
  rw [lay_rap] at h
  dsimp only at h
  cases hLen : Nat.beq bs.length 8 with
  | false => rw [hLen] at h; cases h
  | true =>
    rw [ite_bool_false (by rw [hLen]; rfl)] at h
    cases hD : decodeStructFieldsV2 profileV2TargetEndian bs [0] [nzTy] with
    | error k => rw [hD] at h; cases h
    | ok ovs =>
      rw [hD] at h
      cases ovs with
      | none => cases h
      | some vs =>
        injection h with h
        injection h with h
        obtain ⟨fl, w, vs', hL, hW, hR, hvs⟩ := dsf_cons_inv hD
        rw [lay_nz] at hL
        injection hL with hL
        subst hL
        have hnil : vs' = [] := by
          unfold decodeStructFieldsV2 at hR
          injection hR with hR
          injection hR with hR
          exact hR.symm
        obtain ⟨e, he, hne⟩ := dec_nz_inv hW
        subst hnil
        subst he
        subst hvs
        exact ⟨e, h.symm, hne⟩

theorem dec_tsl_inv {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian Captured.ty_1 bs = .ok (some v)) :
    ∃ sb e : BitVec 64, e.toNat ≠ 0 ∧
      decodeValV2 profileV2TargetEndian usizeTy ((bs.drop 24).take 8) =
        .ok (some (u64v sb)) ∧
      decodeValV2 profileV2TargetEndian Captured.ty_0 ((bs.drop 0).take 8) =
        .ok (some (.tuple [u64v e])) := by
  unfold decodeValV2 at h
  dsimp only at h
  rw [lay_tsl] at h
  dsimp only at h
  cases hLen : Nat.beq bs.length 32 with
  | false => rw [hLen] at h; cases h
  | true =>
    rw [ite_bool_false (by rw [hLen]; rfl)] at h
    cases hD : decodeStructFieldsV2 profileV2TargetEndian bs [8, 16, 24, 0]
        [usizeTy, usizeTy, usizeTy, Captured.ty_0] with
    | error k => rw [hD] at h; cases h
    | ok ovs =>
      rw [hD] at h
      cases ovs with
      | none => cases h
      | some vs =>
        obtain ⟨_, _, _, _, _, hR0, _⟩ := dsf_cons_inv hD
        obtain ⟨_, _, _, _, _, hR1, _⟩ := dsf_cons_inv hR0
        obtain ⟨fl2, w2, _, hL2, hW2, hR2, _⟩ := dsf_cons_inv hR1
        obtain ⟨fl3, w3, _, hL3, hW3, _, _⟩ := dsf_cons_inv hR2
        rw [lay_u64] at hL2
        injection hL2 with hL2
        subst hL2
        rw [lay_rap] at hL3
        injection hL3 with hL3
        subst hL3
        obtain ⟨sb, hsb⟩ := dec_u64_inv hW2
        obtain ⟨e, he, hne⟩ := dec_rap_inv hW3
        subst hsb
        subst he
        exact ⟨sb, e, hne, hW2, hW3⟩

/-- A valid shared reference to a `TrailingSliceLayout` points to 32 live,
in-bounds, aligned bytes that decode as one. -/
theorem refValid_tsl_inv {m : MemoryState} {p : PtrVal}
    (h : refValidInMem m .shared Captured.ty_1 (.ptr p) = .ok ()) :
    ∃ (aid : AllocId) (a : Allocation) (v : Val),
      p.allocId = some aid ∧ findAllocation aid m.allocations = some a ∧
      a.live = true ∧ isInBounds a p.offsetBytes.toNat 32 = true ∧
      isAligned a p.offsetBytes.toNat 3 = true ∧
      decodeValV2 profileV2TargetEndian Captured.ty_1
        ((a.bytes.drop p.offsetBytes.toNat).take 32) = .ok (some v) := by
  unfold refValidInMem at h
  dsimp only at h
  rw [ite_bool_false (rfl : (!isSupportedV2PointeeTy Captured.ty_1 &&
    !isOwnedDataTyV2 Captured.ty_1) = false)] at h
  rw [lay_tsl] at h
  dsimp only at h
  cases hAid : p.allocId with
  | none =>
    rw [hAid] at h
    dsimp only at h
    have hZ : (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 32) = true := by
      cases Nat.beq p.offsetBytes.toNat 0 <;> rfl
    rw [ite_bool_true hZ] at h
    cases h
  | some aid =>
    rw [hAid] at h
    dsimp only at h
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at h; cases h
    | some a =>
      rw [hFind] at h
      dsimp only at h
      cases hLive : a.live with
      | false => rw [hLive] at h; cases h
      | true =>
        rw [hLive] at h
        cases hBnd : isInBounds a p.offsetBytes.toNat 32 with
        | false => rw [hBnd] at h; cases h
        | true =>
          rw [hBnd] at h
          cases hAl : isAligned a p.offsetBytes.toNat 3 with
          | false => rw [hAl] at h; cases h
          | true =>
            rw [hAl] at h
            rw [ite_bool_false (by rfl)] at h
            rw [ite_bool_false (rfl : tyContainsUnsafeCellOrAtomic
              Captured.ty_1 = false)] at h
            cases hDec : decodeValV2 profileV2TargetEndian Captured.ty_1
                ((a.bytes.drop p.offsetBytes.toNat).take 32) with
            | error k => rw [hDec] at h; cases h
            | ok ov =>
              rw [hDec] at h
              cases ov with
              | none => cases h
              | some v =>
                refine ⟨aid, a, v, ?_, ?_, ?_, ?_, ?_, hDec⟩ <;>
                  first | rfl | assumption

theorem take_take_le {α : Type} :
    ∀ (l : List α) (n j : Nat), j ≤ n → (l.take n).take j = l.take j
  | _, _, 0, _ => rfl
  | [], n, _ + 1, _ => by cases n <;> rfl
  | _ :: _, 0, _ + 1, h => absurd h (by omega)
  | a :: l, n + 1, j + 1, h =>
    congrArg (a :: ·) (take_take_le l n j (by omega))

theorem drop_take' {α : Type} :
    ∀ (l : List α) (n k : Nat), (l.take n).drop k = (l.drop k).take (n - k)
  | _, _, 0 => rfl
  | [], n, k + 1 => by
    have h : ∀ j, ([] : List α).take j = [] := fun j => by cases j <;> rfl
    rw [h n]
    exact (h (n - (k + 1))).symm
  | _ :: _, 0, k + 1 => by rw [Nat.zero_sub]; rfl
  | a :: l, n + 1, k + 1 => by
    rw [Nat.add_sub_add_right]
    exact drop_take' l n k

theorem drop_drop' {α : Type} :
    ∀ (l : List α) (o k : Nat), (l.drop o).drop k = l.drop (o + k)
  | l, 0, k => by rw [Nat.zero_add]; rfl
  | [], _ + 1, k => by cases k <;> rfl
  | _ :: l, o + 1, k => by
    rw [Nat.add_right_comm]
    exact drop_drop' l o k

/-- The 8 bytes at offset `k` of the 32 bytes at offset `o`. -/
theorem slice_sub {α : Type} (l : List α) (o k : Nat) (hk : k + 8 ≤ 32) :
    (((l.drop o).take 32).drop k).take 8 = (l.drop (o + k)).take 8 := by
  rw [drop_take', take_take_le _ _ _ (by omega), drop_drop']

theorem bnd_sub {a : Allocation} {o k : Nat}
    (h : isInBounds a o 32 = true) (hk : k + 8 ≤ 32) :
    isInBounds a (o + k) 8 = true := by
  unfold isInBounds at *
  rw [Nat.ble_eq] at *
  omega

theorem al_sub {a : Allocation} {o k : Nat}
    (h : isAligned a o 3 = true) (hk : k % 8 = 0) :
    isAligned a (o + k) 3 = true := by
  unfold isAligned at *
  cases hb : Nat.ble 3 a.alignLog2 with
  | false => rw [hb] at h; cases h
  | true =>
    rw [hb] at h
    have h1 : o % 8 = 0 := Nat.eq_of_beq_eq_true h
    have h2 : (o + k) % 8 = 0 := by omega
    show Nat.beq ((o + k) % 8) 0 = true
    rw [h2]
    rfl

/-- `TslRef` from the allocation facts that `refValidInMem` provides. -/
theorem tslRef_of_alloc {m : MemoryState} {p : PtrVal} {aid : AllocId}
    {a : Allocation} {sb e : BitVec 64}
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a p.offsetBytes.toNat 32 = true)
    (hAl : isAligned a p.offsetBytes.toNat 3 = true)
    (hLen : a.bytes.length < Nat.pow 2 64)
    (hD24 : decodeValV2 profileV2TargetEndian usizeTy
      ((((a.bytes.drop p.offsetBytes.toNat).take 32).drop 24).take 8) =
        .ok (some (u64v sb)))
    (hD0 : decodeValV2 profileV2TargetEndian Captured.ty_0
      ((((a.bytes.drop p.offsetBytes.toNat).take 32).drop 0).take 8) =
        .ok (some (.tuple [u64v e]))) :
    TslRef m p sb e := by
  have hB : p.offsetBytes.toNat + 32 ≤ a.bytes.length := by
    have h := hBnd
    unfold isInBounds at h
    rw [Nat.ble_eq] at h
    exact h
  refine ⟨aid, a, hAid, hFind, hLive, hBnd, hAl, by omega, ?_, ?_⟩
  · exact load_at lay_rap hFind hLive (bnd_sub hBnd (by decide))
      (al_sub hAl (by decide)) (slice_sub _ _ _ (by decide)).symm hD0
  · exact load_at lay_u64 hFind hLive (bnd_sub hBnd (by decide))
      (al_sub hAl (by decide)) (slice_sub _ _ _ (by decide)).symm hD24

theorem refsValid_cons_inv {m : MemoryState} {t : MirTy}
    {ts : List MirTy} {v : Val} {vs : List Val}
    (h : refsValidInMemList m (t :: ts) (v :: vs) = true) :
    refsValidInMem m t v = true ∧ refsValidInMemList m ts vs = true := by
  change (refsValidInMem m t v && refsValidInMemList m ts vs) = true at h
  cases h1 : refsValidInMem m t v with
  | false => rw [h1] at h; cases h
  | true => rw [h1] at h; exact ⟨rfl, h⟩

theorem refValid_of_refsValid {m : MemoryState} {reqMut : Mutability}
    {pt : MirTy} {v : Val}
    (h : refsValidInMem m (.ref reqMut pt) v = true) :
    refValidInMem m reqMut pt v = .ok () := by
  unfold refsValidInMem at h
  cases hR : refValidInMem m reqMut pt v with
  | error _ => rw [hR] at h; cases h
  | ok u => cases u; rfl

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## Comparisons and Checked Arithmetic -/

theorem dec_u64s (x : BitVec 64) :
    decodeScalar ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩ = Int.ofNat x.toNat :=
  by rw [decodeScalar_unsigned_of_lt (u64_lt_mod x), u64_toNat128 x]

/-- `x == 0` on a zero `usize`. -/
theorem bin_eq0_t (x : BitVec 64) (hx : x.toNat = 0) :
    evalBinOp .eq (u64v x) (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩) =
      .ok (.bool true) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).1, dec_u64s x,
    decodeScalar_unsigned_of_lt (b := BitVec.ofNat 128 0) (by decide), hx]
  rfl

/-- `x == 0` on a nonzero `usize`. -/
theorem bin_eq0_f (x : BitVec 64) (hx : x.toNat ≠ 0) :
    evalBinOp .eq (u64v x) (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩) =
      .ok (.bool false) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).1, dec_u64s x,
    decodeScalar_unsigned_of_lt (b := BitVec.ofNat 128 0) (by decide)]
  cases h : (Int.ofNat x.toNat == Int.ofNat (BitVec.ofNat 128 0).toNat) with
  | false => rfl
  | true => exact absurd (Int.ofNat.inj (eq_of_beq h)) hx

/-- `x > y` on `usize` values with `y < x`. -/
theorem bin_gt_t (x y : BitVec 64) (h : y.toNat < x.toNat) :
    evalBinOp .gt (u64v x) (u64v y) = .ok (.bool true) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.2.1, dec_u64s x, dec_u64s y,
    decide_eq_true (show Int.ofNat x.toNat > Int.ofNat y.toNat from
      Int.ofNat_lt.mpr h)]

/-- `x > y` on `usize` values with `x ≤ y`. -/
theorem bin_gt_f (x y : BitVec 64) (h : x.toNat ≤ y.toNat) :
    evalBinOp .gt (u64v x) (u64v y) = .ok (.bool false) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.2.1, dec_u64s x, dec_u64s y,
    decide_eq_false (show ¬ (Int.ofNat x.toNat > Int.ofNat y.toNat) from
      fun hlt => Nat.not_lt_of_ge h (Int.ofNat_lt.mp hlt))]

theorem trunc_ok (n : Nat) (h : n < 18446744073709551616) :
    truncateScalarWithHostOverflow .isize false (Int.ofNat n) =
      .ok (⟨.isize, false, BitVec.ofNat 128 (BitVec.ofNat 64 n).toNat⟩,
        false) := by
  have h128 : n < Nat.pow 2 128 := Nat.lt_trans h (by decide)
  have hH : intHostOverflow false (Int.ofNat n) = false := by
    unfold intHostOverflow
    have h1 : decide (Int.ofNat n < 0) = false :=
      decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
    have h2 : decide (HPow.hPow (2 : Int) 128 ≤ Int.ofNat n) = false := by
      apply decide_eq_false
      intro hle
      have hPowEq : (HPow.hPow (2 : Int) 128 : Int) =
          Int.ofNat (Nat.pow 2 128) := rfl
      rw [hPowEq] at hle
      exact Nat.not_lt_of_ge (Int.ofNat_le.mp hle) h128
    rw [h1, h2]
    rfl
  have hBv : (bvOfInt 128 (Int.ofNat n)).toNat = n := by
    rw [bvOfInt_ofNat_toNat]
    exact Nat.mod_eq_of_lt h128
  have hT : truncateBits .isize (bvOfInt 128 (Int.ofNat n)) =
      bvOfInt 128 (Int.ofNat n) := by
    apply bitVec_eq_of_toNat_eq
    rw [truncateBits_bvOfInt_ofNat_toNat, hBv]
    exact Nat.mod_eq_of_lt h
  have hBits : bvOfInt 128 (Int.ofNat n) =
      BitVec.ofNat 128 (BitVec.ofNat 64 n).toNat := by
    apply bitVec_eq_of_toNat_eq
    rw [hBv, ofNat64_toNat_of_lt h, toNat_bvOfNat_128 h128]
  unfold truncateScalarWithHostOverflow
  rw [truncateScalar_unsigned_eq]
  dsimp only
  rw [hH, hT, bne_self_eq_false, hBits]
  rfl

theorem trunc_big (n : Nat) (h1 : 18446744073709551616 ≤ n)
    (h2 : n < Nat.pow 2 128) :
    truncateScalarWithHostOverflow .isize false (Int.ofNat n) =
      .ok (⟨.isize, false, truncateBits .isize (bvOfInt 128 (Int.ofNat n))⟩,
        true) := by
  have hH : intHostOverflow false (Int.ofNat n) = false := by
    unfold intHostOverflow
    have h1 : decide (Int.ofNat n < 0) = false :=
      decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
    have h2 : decide (HPow.hPow (2 : Int) 128 ≤ Int.ofNat n) = false := by
      apply decide_eq_false
      intro hle
      have hPowEq : (HPow.hPow (2 : Int) 128 : Int) =
          Int.ofNat (Nat.pow 2 128) := rfl
      rw [hPowEq] at hle
      exact Nat.not_lt_of_ge (Int.ofNat_le.mp hle) h2
    rw [h1, h2]
    rfl
  have hBv : (bvOfInt 128 (Int.ofNat n)).toNat = n := by
    rw [bvOfInt_ofNat_toNat]
    exact Nat.mod_eq_of_lt h2
  have hNe : truncateBits .isize (bvOfInt 128 (Int.ofNat n)) ≠
      bvOfInt 128 (Int.ofNat n) := by
    intro hEq
    have h3 := congrArg BitVec.toNat hEq
    rw [truncateBits_bvOfInt_ofNat_toNat, hBv] at h3
    have h4 : Nat.mod n (intWidthModulus .isize) < 18446744073709551616 :=
      Nat.mod_lt _ (by decide)
    rw [h3] at h4
    exact Nat.not_lt_of_ge h1 h4
  have hB : (truncateBits .isize (bvOfInt 128 (Int.ofNat n)) ==
      bvOfInt 128 (Int.ofNat n)) = false := by
    cases hb : (truncateBits .isize (bvOfInt 128 (Int.ofNat n)) ==
        bvOfInt 128 (Int.ofNat n)) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp hb) hNe
  unfold truncateScalarWithHostOverflow
  rw [truncateScalar_unsigned_eq]
  dsimp only
  rw [hH]
  show Except.ok (_, false || !(truncateBits .isize (bvOfInt 128 (Int.ofNat n)) ==
      bvOfInt 128 (Int.ofNat n))) = _
  rw [hB]
  rfl

theorem trunc_neg (v : Int) (h : v < 0) :
    truncateScalarWithHostOverflow .isize false v =
      .ok (⟨.isize, false, truncateBits .isize (bvOfInt 128 v)⟩, true) := by
  have hH : intHostOverflow false v = true := by
    unfold intHostOverflow
    rw [decide_eq_true h]
    rfl
  unfold truncateScalarWithHostOverflow
  rw [truncateScalar_unsigned_eq]
  dsimp only
  rw [hH]
  rfl

/-- A checked arithmetic contract on two `usize` arguments. -/
theorem core_chk (m : MemoryState) (op : BinOp) (cop : CoreCallOp)
    (x y : BitVec 64)
    (hop : execCoreCallOpWithMemOutcome m cop
      [(usizeTy, u64v x), (usizeTy, u64v y)] (.option usizeTy) =
      CoreCallOutcome.ofExcept (execCheckedArith op .isize false
        ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
        ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m))
    {r : Val} (hr : execCheckedArith op .isize false
        ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
        ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m = .ok (r, m)) :
    execCoreCallOpWithMemOutcome m cop
      [(usizeTy, u64v x), (usizeTy, u64v y)] (.option usizeTy) = .ok r m := by
  rw [hop, hr]
  rfl

theorem red_add (m : MemoryState) (x y : BitVec 64) :
    execCoreCallOpWithMemOutcome m (.numCheckedAdd .isize false)
      [(usizeTy, u64v x), (usizeTy, u64v y)] (.option usizeTy) =
      CoreCallOutcome.ofExcept (execCheckedArith .add .isize false
        ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
        ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m) := by
  show execCoreCallWithMemOutcome m (.numCheckedAdd .isize false)
    [(usizeTy, u64v x), (usizeTy, u64v y)] (.option usizeTy) = _
  unfold execCoreCallWithMemOutcome
  dsimp only
  unfold execCoreContractOpOutcome
  dsimp only
  unfold execCoreContractOpInfallible
  dsimp only
  rfl

theorem red_sub (m : MemoryState) (x y : BitVec 64) :
    execCoreCallOpWithMemOutcome m (.numCheckedSub .isize false)
      [(usizeTy, u64v x), (usizeTy, u64v y)] (.option usizeTy) =
      CoreCallOutcome.ofExcept (execCheckedArith .sub .isize false
        ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
        ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m) := by
  show execCoreCallWithMemOutcome m (.numCheckedSub .isize false)
    [(usizeTy, u64v x), (usizeTy, u64v y)] (.option usizeTy) = _
  unfold execCoreCallWithMemOutcome
  dsimp only
  unfold execCoreContractOpOutcome
  dsimp only
  unfold execCoreContractOpInfallible
  dsimp only
  rfl

theorem red_mul (m : MemoryState) (x y : BitVec 64) :
    execCoreCallOpWithMemOutcome m (.numCheckedMul .isize false)
      [(usizeTy, u64v x), (usizeTy, u64v y)] (.option usizeTy) =
      CoreCallOutcome.ofExcept (execCheckedArith .mul .isize false
        ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
        ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m) := by
  show execCoreCallWithMemOutcome m (.numCheckedMul .isize false)
    [(usizeTy, u64v x), (usizeTy, u64v y)] (.option usizeTy) = _
  unfold execCoreCallWithMemOutcome
  dsimp only
  unfold execCoreContractOpOutcome
  dsimp only
  unfold execCoreContractOpInfallible
  dsimp only
  rfl

theorem ar_add_some (m : MemoryState) (x y : BitVec 64)
    (h : x.toNat + y.toNat < 18446744073709551616) :
    execCheckedArith .add .isize false
      ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
      ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m =
      .ok (.optionVal (some (uN (x.toNat + y.toNat))), m) := by
  unfold execCheckedArith
  dsimp only
  rw [dec_u64s x, dec_u64s y,
    show Int.ofNat x.toNat + Int.ofNat y.toNat = Int.ofNat (x.toNat + y.toNat)
      from rfl, trunc_ok _ h]
  rfl

theorem ar_add_none (m : MemoryState) (x y : BitVec 64)
    (h : 18446744073709551616 ≤ x.toNat + y.toNat) :
    execCheckedArith .add .isize false
      ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
      ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m =
      .ok (.optionVal none, m) := by
  have h2 : x.toNat + y.toNat < Nat.pow 2 128 := by
    have := u64_lt x; have := u64_lt y
    have h64 : Nat.pow 2 64 = 18446744073709551616 := rfl
    have h128 : Nat.pow 2 128 = 340282366920938463463374607431768211456 := rfl
    omega
  unfold execCheckedArith
  dsimp only
  rw [dec_u64s x, dec_u64s y,
    show Int.ofNat x.toNat + Int.ofNat y.toNat = Int.ofNat (x.toNat + y.toNat)
      from rfl, trunc_big _ h h2]
  rfl

theorem ar_sub_some (m : MemoryState) (x y : BitVec 64)
    (h : y.toNat ≤ x.toNat) :
    execCheckedArith .sub .isize false
      ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
      ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m =
      .ok (.optionVal (some (uN (x.toNat - y.toNat))), m) := by
  have hlt : x.toNat - y.toNat < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (u64_lt x)
  unfold execCheckedArith
  dsimp only
  rw [dec_u64s x, dec_u64s y,
    show Int.ofNat x.toNat - Int.ofNat y.toNat = Int.ofNat (x.toNat - y.toNat)
      by show ((x.toNat : Int) - (y.toNat : Int) = ((x.toNat - y.toNat : Nat) : Int))
         omega, trunc_ok _ hlt]
  rfl

theorem ar_sub_none (m : MemoryState) (x y : BitVec 64)
    (h : x.toNat < y.toNat) :
    execCheckedArith .sub .isize false
      ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
      ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m =
      .ok (.optionVal none, m) := by
  unfold execCheckedArith
  dsimp only
  rw [dec_u64s x, dec_u64s y,
    trunc_neg _ (show Int.ofNat x.toNat - Int.ofNat y.toNat < 0 by
      show ((x.toNat : Int) - (y.toNat : Int) < 0)
      omega)]
  rfl

theorem ar_mul_some (m : MemoryState) (x y : BitVec 64)
    (h : x.toNat * y.toNat < 18446744073709551616) :
    execCheckedArith .mul .isize false
      ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
      ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m =
      .ok (.optionVal (some (uN (x.toNat * y.toNat))), m) := by
  unfold execCheckedArith
  dsimp only
  rw [dec_u64s x, dec_u64s y,
    show Int.ofNat x.toNat * Int.ofNat y.toNat = Int.ofNat (x.toNat * y.toNat)
      from rfl, trunc_ok _ h]
  rfl

theorem ar_mul_none (m : MemoryState) (x y : BitVec 64)
    (h : 18446744073709551616 ≤ x.toNat * y.toNat) :
    execCheckedArith .mul .isize false
      ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩
      ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ m =
      .ok (.optionVal none, m) := by
  have h2 : x.toNat * y.toNat < Nat.pow 2 128 := by
    have hx := u64_lt x
    have hy := u64_lt y
    have h128 : Nat.pow 2 128 = Nat.pow 2 64 * Nat.pow 2 64 := rfl
    rw [h128]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  unfold execCheckedArith
  dsimp only
  rw [dec_u64s x, dec_u64s y,
    show Int.ofNat x.toNat * Int.ofNat y.toNat = Int.ofNat (x.toNat * y.toNat)
      from rfl, trunc_big _ h h2]
  rfl

theorem chk_opt_some (x : BitVec 64) :
    checkValV2 (.optionVal (some (u64v x))) (.option usizeTy) = true :=
  checkValV2_optionVal_of_option (fun v h => by
    injection h with h
    subst h
    exact chk_u64 x)

theorem chk_opt_none :
    checkValV2 (.optionVal none) (.option usizeTy) = true := rfl

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## `TrailingSliceLayout::max_trailing_bytes` (body 4) -/

/-- The `Option<usize>` value `o`. -/
def optV : Option (BitVec 64) → Val
  | none => .optionVal none
  | some x => .optionVal (some (u64v x))

/-- `min_size = size_base.checked_add(initial_padding)`, wrapped. -/
noncomputable def mtbMs (sb r : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (sb.toNat + r.toNat)

/-- `excess = available - min_size`, wrapped. -/
noncomputable def mtbEx (sb avail r : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (avail.toNat - (mtbMs sb r).toNat)

/-- `initial_padding - size_phase`, wrapped. -/
noncomputable def mtbIp (e r : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (r.toNat + (18446744073709551616 - (compPhase e).toNat))

/-- What `max_trailing_bytes(available)` returns when `initial_padding` is
`r`. -/
noncomputable def mtbValR (sb e avail r : BitVec 64) : Option (BitVec 64) :=
  if 18446744073709551616 ≤ sb.toNat + r.toNat then none
  else if avail.toNat < (mtbMs sb r).toNat then none
  else some (BitVec.ofNat 64 (Nat.lor
    (rdVal (mtbEx sb avail r) (compAlign e)).toNat (mtbIp e r).toNat))

/-- `initial_padding`: `0` if the phase is `0`, and the alignment otherwise. -/
noncomputable def mtbRp (e : BitVec 64) : BitVec 64 :=
  if (compPhase e).toNat = 0 then 0 else compAlign e

/-- What `max_trailing_bytes(available)` returns. -/
noncomputable def mtbVal (sb e avail : BitVec 64) : Option (BitVec 64) :=
  mtbValR sb e avail (mtbRp e)

/-- The locals of `max_trailing_bytes` after `initial_padding` is computed. -/
abbrev mtbL5 (p : PtrVal) (avail al ph r : BitVec 64) : List LocalSlot :=
  [un, iv (.ptr p), iv (u64v avail), iv (u64v al), iv (u64v ph), .dead,
    .dead, iv (u64v r), .dead, .dead, .dead, .dead, .dead, .dead, .dead, un,
    .dead, un, .dead, .dead, .dead, .dead, un, .dead, un, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead]

theorem chk_disc0 :
    checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩) (.int .isize true)
      = true := by decide

theorem chk_disc1 :
    checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩) (.int .isize true)
      = true := by decide

/-- `Option::Some(op)` of a checked `usize` operand. -/
theorem rv_some {bl : List MirTy} {L L1 : List LocalSlot} {m m1 : MemoryState}
    {k : LocalId} {v : Val} {vt : List VTableDesc}
    (hOp : evalOperandToSlotV2 bl L m (.move ⟨k, []⟩) =
      .ok (usizeTy, some v, L1, m1))
    (hChk : checkValV2 v usizeTy = true) :
    evalRvalueV2 bl L m (.option usizeTy)
      (.aggregateOption 1 usizeTy (some (.move ⟨k, []⟩))) vt =
      .ok (.optionVal (some v), L1, m1) := by
  unfold evalRvalueV2
  dsimp only
  rw [ite_bool_false (rfl : (!MirTy.beq (.option usizeTy) (.option usizeTy)) =
    false)]
  show (match evalOperandToSlotV2 bl L m (.move ⟨k, []⟩) with
    | Except.error k => Except.error k
    | Except.ok (pTy, some pVal, locals1, mem1) =>
      if (!pTy.beq usizeTy || !checkValV2 pVal usizeTy) = true then
        Except.error FaultKind.unsupported
      else Except.ok (Val.optionVal (some pVal), locals1, mem1)
    | Except.ok (_, none, _, _) => Except.error FaultKind.undefined) = _
  rw [hOp]
  dsimp only
  rw [hChk]
  rfl

theorem mtb_tail {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (p : PtrVal) (sb e avail r : BitVec 64)
    (hA : (compAlign e).toNat ≠ 0) (rd : Option Place)
    (rt : Option BasicBlockId) (callers : List FrameState)
    (cm : CallerMemory) (m : MemoryState) (hR : TslRef m p sb e)
    (hK : ∀ Lf, Trusted.MirSemantics.getElem? Lf 0 =
        some (iv (optV (mtbValR sb e avail r))) →
      deallocateFrameLocalsV2 m Lf = .ok m →
      ∃ f, wpUntilV2 (PG pd) stop onDone onFault f
        (mkStateV2 (fr 4 15 0 Lf rd rt :: callers) cm m)) :
    ∃ F, wpUntilV2 (PG pd) stop onDone onFault F
      (mkStateV2 (fr 4 5 1 (mtbL5 p avail (compAlign e) (compPhase e) r) rd
        rt :: callers) cm m) := by
  obtain ⟨aid, a, hAid, hFind, hLive, hBnd, hAl, hLt, hL0, hL24⟩ := hR
  -- bb5
  refine ex_seg (s' := ?sA) 6 (fun fuel hk => ?segA) ?restA
  case segA =>
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v sb) rfl rfl rfl rfl
      (rv_copy (rd_deref_tsl (j := 2) (sub := 24) rfl rfl rfl lay_u64 rfl hAid
        hFind hLive hBnd hAl hLt hL24)) (chk_u64 sb) rfl rfl
      (haz_deref rfl rfl hAid rfl lay_u64 rfl) ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v r) rfl rfl rfl rfl rfl (chk_u64 r) rfl rfl rfl
      ?_
    exact hk
  by_cases h1 : sb.toNat + r.toNat < 18446744073709551616
  · refine ex_seg (s' := ?sC) 17 (fun fuel hk => ?segC) ?restC
    case segC =>
      refine st_coreCall (typedArgs := [(usizeTy, u64v sb), (usizeTy, u64v r)])
        (resVal := .optionVal (some (u64v (mtbMs sb r)))) rfl rfl rfl rfl rfl
        rfl rfl (core_chk _ _ _ _ _ (red_add _ _ _) (ar_add_some _ _ _ h1))
        (chk_opt_some _) rfl rfl rfl rfl ?_
      -- bb6
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
        rfl rfl rfl rfl rfl chk_disc1 rfl rfl rfl ?_
      refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
      -- bb9
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v (mtbMs sb r)) rfl rfl rfl rfl rfl (chk_u64 _)
        rfl rfl rfl ?_
      refine st_assign (v := u64v (mtbMs sb r)) rfl rfl rfl rfl rfl (chk_u64 _)
        rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v avail) rfl rfl rfl rfl rfl (chk_u64 _) rfl
        rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v (mtbMs sb r)) rfl rfl rfl rfl rfl (chk_u64 _)
        rfl rfl rfl ?_
      exact hk
    by_cases h2 : (mtbMs sb r).toNat ≤ avail.toNat
    · have hv : mtbValR sb e avail r = some (BitVec.ofNat 64 (Nat.lor
          (rdVal (mtbEx sb avail r) (compAlign e)).toNat (mtbIp e r).toNat)) := by
        unfold mtbValR
        rw [ite_eq_right (by omega),
          ite_eq_right (Nat.not_lt_of_ge h2)]
      rw [hv] at hK
      refine ex_seg (s' := ?sD) 16 (fun fuel hk => ?segD) ?restD
      case segD =>
        refine st_coreCall
          (typedArgs := [(usizeTy, u64v avail), (usizeTy, u64v (mtbMs sb r))])
          (resVal := .optionVal (some (u64v (mtbEx sb avail r)))) rfl rfl rfl
          rfl rfl rfl rfl
          (core_chk _ _ _ _ _ (red_sub _ _ _) (ar_sub_some _ _ _ h2))
          (chk_opt_some _) rfl rfl rfl rfl ?_
        -- bb10
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
          rfl rfl rfl rfl rfl chk_disc1 rfl rfl rfl ?_
        refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
        -- bb12
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := u64v (mtbEx sb avail r)) rfl rfl rfl rfl rfl
          (chk_u64 _) rfl rfl rfl ?_
        refine st_assign (v := u64v (mtbEx sb avail r)) rfl rfl rfl rfl rfl
          (chk_u64 _) rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := u64v (mtbEx sb avail r)) rfl rfl rfl rfl rfl
          (chk_u64 _) rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
          (chk_nz _ hA) rfl rfl rfl ?_
        exact hk
      refine st_call
        (R := fun r' memD => r' = u64v (rdVal (mtbEx sb avail r) (compAlign e)) ∧
          memD = m)
        (typedArgs := [(usizeTy, u64v (mtbEx sb avail r)),
          (nzTy, u64v (compAlign e))])
        rfl rfl rfl rfl rfl (fun c h => by cases h) rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl (fun h => by cases h) rfl (chk_args_pnf _ _ hA) rfl rfl rfl
        rfl (rd_summary _ _ hA _ _ _ _ _) ?_
      intro r' memD hR'
      obtain ⟨hr, hm⟩ := hR'
      subst hr
      subst hm
      refine ⟨_, _, wr_local (chk_u64 _) rfl rfl, ?_⟩
      refine ex_seg (s' := ?sE) 31 (fun fuel hk => ?segE) ?restE
      case segE =>
        -- bb13
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := u64v r) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
          rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl
          (chk_u64 _) rfl rfl rfl ?_
        refine st_assign (v := u64v (mtbIp e r)) rfl rfl rfl rfl
          (rv_binop (by intro h; cases h) rfl rfl (bin_sub r (compPhase e)))
          (chk_u64 _) rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := u64v (rdVal (mtbEx sb avail r) (compAlign e)))
          rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := u64v (mtbIp e r)) rfl rfl rfl rfl rfl
          (chk_u64 _) rfl rfl rfl ?_
        refine st_assign rfl rfl rfl rfl
          (rv_binop (by intro h; cases h) rfl rfl (bin_or _ _))
          (chk_u64 _) rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
        refine st_assign (v := .optionVal (some (u64v (BitVec.ofNat 64 (Nat.lor
          (rdVal (mtbEx sb avail r) (compAlign e)).toNat (mtbIp e r).toNat)))))
          rfl rfl rfl rfl (rv_some rfl (chk_u64 _)) (chk_opt_some _) rfl rfl rfl
          ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_goto rfl rfl rfl rfl rfl ?_
        exact hk
      exact hK _ rfl rfl
    · have hv : mtbValR sb e avail r = none := by
        unfold mtbValR
        rw [ite_eq_right (by omega), ite_eq_left (Nat.lt_of_not_le h2)]
      rw [hv] at hK
      refine ex_seg (s' := ?sF) 15 (fun fuel hk => ?segF) ?restF
      case segF =>
        refine st_coreCall
          (typedArgs := [(usizeTy, u64v avail), (usizeTy, u64v (mtbMs sb r))])
          (resVal := .optionVal none) rfl rfl rfl rfl rfl rfl rfl
          (core_chk _ _ _ _ _ (red_sub _ _ _)
            (ar_sub_none _ _ _ (Nat.lt_of_not_le h2)))
          chk_opt_none rfl rfl rfl rfl ?_
        -- bb10
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := .scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
          rfl rfl rfl rfl rfl chk_disc0 rfl rfl rfl ?_
        refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
        -- bb11
        refine st_assign (v := .optionVal none) rfl rfl rfl rfl rfl
          chk_opt_none rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_goto rfl rfl rfl rfl rfl ?_
        -- bb14
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_goto rfl rfl rfl rfl rfl ?_
        exact hk
      exact hK _ rfl rfl
  · have hv : mtbValR sb e avail r = none := by
      unfold mtbValR
      rw [ite_eq_left (Nat.le_of_not_lt h1)]
    rw [hv] at hK
    refine ex_seg (s' := ?sB) 14 (fun fuel hk => ?segB) ?restB
    case segB =>
      refine st_coreCall (typedArgs := [(usizeTy, u64v sb), (usizeTy, u64v r)])
        (resVal := .optionVal none) rfl rfl rfl rfl rfl rfl rfl
        (core_chk _ _ _ _ _ (red_add _ _ _)
          (ar_add_none _ _ _ (Nat.le_of_not_lt h1)))
        chk_opt_none rfl rfl rfl rfl ?_
      -- bb6
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := .scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
        rfl rfl rfl rfl rfl chk_disc0 rfl rfl rfl ?_
      refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
      -- bb8
      refine st_assign (v := .optionVal none) rfl rfl rfl rfl rfl chk_opt_none
        rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_goto rfl rfl rfl rfl rfl ?_
      -- bb14
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_goto rfl rfl rfl rfl rfl ?_
      exact hk
    exact hK _ rfl rfl

/-- The entry locals of `max_trailing_bytes(self, available)`. -/
abbrev mtbL0 (p : PtrVal) (avail : BitVec 64) : List LocalSlot :=
  [un, iv (.ptr p), iv (u64v avail), .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, un, .dead, .dead,
    .dead, .dead, un, .dead, un, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead]

/-- `max_trailing_bytes(available)` through a reference `p` to a
`TrailingSliceLayout` with `size_base` `sb` and encoded rounding `e` runs from
its entry to its `return` terminator with `mtbVal sb e avail` in `_0`, leaving
memory unchanged. -/
theorem mtb_run {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (p : PtrVal) (sb e avail : BitVec 64) (he : e.toNat ≠ 0)
    (hA : (compAlign e).toNat ≠ 0) (rd : Option Place)
    (rt : Option BasicBlockId) (callers : List FrameState)
    (cm : CallerMemory) (m : MemoryState) (hR : TslRef m p sb e)
    (hK : ∀ Lf, Trusted.MirSemantics.getElem? Lf 0 =
        some (iv (optV (mtbVal sb e avail))) →
      deallocateFrameLocalsV2 m Lf = .ok m →
      ∃ f, wpUntilV2 (PG pd) stop onDone onFault f
        (mkStateV2 (fr 4 15 0 Lf rd rt :: callers) cm m)) :
    ∃ F, wpUntilV2 (PG pd) stop onDone onFault F
      (mkStateV2 (fr 4 0 0 (mtbL0 p avail) rd rt :: callers) cm m) := by
  have hR' := hR
  obtain ⟨aid, a, hAid, hFind, hLive, hBnd, hAl, hLt, hL0, hL24⟩ := hR'
  have hLt0 : p.offsetBytes.toNat + 0 < Nat.pow 2 64 := by omega
  -- bb0
  refine ex_seg (s' := ?sA) 3 (fun fuel hk => ?segA) ?restA
  case segA =>
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := .tuple [u64v e]) rfl rfl rfl rfl
      (rv_copy (rd_deref_tsl (j := 3) (sub := 0) rfl rfl rfl lay_rap rfl hAid
        hFind hLive hBnd hAl hLt0 hL0)) (chk_rap e he) rfl rfl
      (haz_deref rfl rfl hAid rfl lay_rap rfl) ?_
    exact hk
  refine st_call
    (R := fun r memD => r = .tuple [u64v (compAlign e), u64v (compPhase e)] ∧
      memD = m)
    (typedArgs := [(Captured.ty_0, .tuple [u64v e])])
    rfl rfl rfl rfl rfl (fun c h => by cases h) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (fun h => by cases h) rfl (chk_args_rap e he) rfl rfl rfl rfl
    (comp_summary e he hA _ _ _ _ _) ?_
  intro r memD hRes
  obtain ⟨hr, hm⟩ := hRes
  subst hr
  subst hm
  refine ⟨_, _, wr_local (chk_nz_pair _ _ hA) rfl rfl, ?_⟩
  unfold mtbVal mtbRp at hK
  by_cases hP : (compPhase e).toNat = 0
  · rw [ite_eq_left hP] at hK
    refine ex_seg (s' := ?sB) 17 (fun fuel hk => ?segB) ?restB
    case segB =>
      -- bb1
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
        (chk_nz _ hA) rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl
        (chk_u64 _) rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl
        (chk_u64 _) rfl rfl rfl ?_
      refine st_assign rfl rfl rfl rfl
        (rv_binop (by intro h; cases h) rfl rfl (bin_eq0_t _ hP)) rfl rfl rfl
        rfl ?_
      refine st_switchB rfl rfl rfl rfl rfl rfl rfl ?_
      -- bb2
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v 0) rfl rfl rfl rfl rfl (chk_u64 0) rfl rfl
        rfl ?_
      refine st_goto rfl rfl rfl rfl rfl ?_
      -- bb5
      refine st_stmt rfl rfl rfl rfl ?_
      exact hk
    exact mtb_tail p sb e avail 0 hA rd rt callers cm _ hR hK
  · rw [ite_eq_right hP] at hK
    refine ex_seg (s' := ?sC) 20 (fun fuel hk => ?segC) ?restC
    case segC =>
      -- bb1
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
        (chk_nz _ hA) rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl
        (chk_u64 _) rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl
        (chk_u64 _) rfl rfl rfl ?_
      refine st_assign rfl rfl rfl rfl
        (rv_binop (by intro h; cases h) rfl rfl (bin_eq0_f _ hP)) rfl rfl rfl
        rfl ?_
      refine st_switchB rfl rfl rfl rfl rfl rfl rfl ?_
      -- bb3
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
        (chk_nz _ hA) rfl rfl rfl ?_
      refine st_coreCall (typedArgs := [(nzTy, u64v (compAlign e))])
        (resVal := u64v (compAlign e)) rfl rfl rfl rfl rfl rfl rfl
        (core_nzGet _ _ hA) (chk_u64 _) rfl rfl rfl rfl ?_
      -- bb4
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_goto rfl rfl rfl rfl rfl ?_
      -- bb5
      refine st_stmt rfl rfl rfl rfl ?_
      exact hk
    exact mtb_tail p sb e avail (compAlign e) hA rd rt callers cm _ hR hK

theorem refs_optV (m : MemoryState) (o : Option (BitVec 64)) :
    refsValidInMem m (.option usizeTy) (optV o) = true := by
  cases o <;> rfl

theorem spans_optV (m : MemoryState) (o : Option (BitVec 64)) :
    spansPairwiseDisjoint (valueAccessSpans m (.option usizeTy) (optV o)) =
      true := by
  cases o <;> rfl

/-- `max_trailing_bytes(available)` called with a reference `p` to a
`TrailingSliceLayout` returns `optV (mtbVal sb e avail)` and leaves memory
unchanged. -/
theorem mtb_summary {pd : DefId} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (p : PtrVal) (sb e avail : BitVec 64) (he : e.toNat ≠ 0)
    (hA : (compAlign e).toNat ≠ 0)
    (dst : Place) (t : BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) (hR : TslRef m p sb e) :
    ∃ f, wpUntilV2 (PG pd)
      (CalleeReturnsV2 (PG pd) 4 dst t stack cm (fun r memD =>
        r = optV (mtbVal sb e avail) ∧ memD = m))
      onDone onFault f
      (mkStateV2 (fr 4 0 0 (mtbL0 p avail) (some dst) (some t) :: stack) cm
        m) :=
  mtb_run p sb e avail he hA (some dst) (some t) stack cm m hR
    (fun _ h0 hD => ⟨0, wpUntilV2_stop ⟨_, Captured.body_4, _, _, _, m, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h0, hD,
      refs_optV m _, spans_optV m _, rfl, rfl⟩⟩)

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## `max_trailing_bytes` on Every Valid Entry -/

/-- `entry_of_run` for a body whose run reaches its `return` terminator with
any final locals holding `ret` in `_0`. -/
theorem entry_of_run' {d : DefId} {body : Body} {q : Query}
    {L : List LocalSlot} {ret : Val} {b i : Nat} {bb : BasicBlock}
    {retTy : MirTy}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies d =
      some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hInit : initLocalsLoop body q.args 0 body.locals = L)
    (hRun : (∀ Lf, Trusted.MirSemantics.getElem? Lf 0 =
          some (.immediate (some ret)) →
        ∃ f, wpUntilV2 (PG d) (fun _ => False)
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
  obtain ⟨F, hF⟩ := hRun (fun Lf hRet => ⟨1, wpUntilV2_done_eq
    (evalStepV2_return_entry_ok (p := PG d) hValid.1 hBody hBB hStmt hEnd
      hTerm hClean hRetTy hRet hStay hRefs hSpans hRaw hDyn) rfl⟩)
  have hRes := wellFormed_and_spec_of_wpUntilV2 hI' hF (fun _ h => h.elim)
  obtain ⟨hSat, _, out, hBeh, hOut⟩ := hRes
  subst hOut
  exact ⟨hSat.1, hBeh, hSat⟩

theorem stay_optV (cm : CallerMemory) (o : Option (BitVec 64)) :
    refsStayInCallerMem cm (.option usizeTy) (optV o) = true := by
  cases o <;> rfl

/-- `max_trailing_bytes` is well-formed on every valid entry, for every
valid `&TrailingSliceLayout` into caller memory. -/
theorem body4_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_4 q) :
    WellFormedV2 (entryProgForBody Captured.program 4) q := by
  have hM : checkArgsMatchV2 q.args [.ref .shared Captured.ty_1, usizeTy] =
      true := hValid.2.1
  obtain ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv hM
  obtain ⟨avail, hav⟩ := inv_u64 h1
  subst hav
  have hRefs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [.ref .shared Captured.ty_1, usizeTy] q.args = true := hValid.2.2.1
  rw [hArgs] at hRefs
  have hRV := refValid_of_refsValid (refsValid_cons_inv hRefs).1
  cases v0 with
  | ptr p =>
    obtain ⟨aid, a, v, hAid, hFind, hLive, hBnd, hAl, hDec⟩ :=
      refValid_tsl_inv hRV
    obtain ⟨sb, e, he, hD24, hD0⟩ := dec_tsl_inv hDec
    have hR : TslRef (entryMemoryWithCaller q.callerMem) p sb e :=
      tslRef_of_alloc hAid hFind hLive hBnd hAl
        (entryMemoryWithCaller_bytes_lt q.callerMem hValid.1 hFind) hD24 hD0
    exact (entry_of_run' (d := 4) (body := Captured.body_4)
      (L := mtbL0 p avail) (ret := optV (mtbVal sb e avail)) rfl rfl hValid
      rfl (by rw [hArgs]; rfl)
      (fun hK => mtb_run p sb e avail he (compAlign_ne e) none none []
        q.callerMem _ hR (fun Lf h0 _ => hK Lf h0))
      rfl rfl rfl rfl rfl rfl (stay_optV _ _) (refs_optV _ _) (spans_optV _ _)
      rfl rfl).1
  | optionVal val => cases val <;> cases h0
  | boxPtr ptr len => cases len <;> cases h0
  | _ => cases h0

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## `TrailingSliceLayout::size_for_elems` (body 0) -/

/-- `usize::MAX`. -/
abbrev umax : BitVec 64 := BitVec.ofNat 64 18446744073709551615

/-- `trailing_size = elem_size * elems`, wrapped. -/
noncomputable def sfeTs (es n : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (es.toNat * n.toNat)

/-- `offset.wrapping_add(trailing_size).wrapping_add(padding)`. -/
noncomputable def sfeRes (off es sb e n : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((BitVec.ofNat 64 (off.toNat + (sfeTs es n).toNat)).toNat +
    (pfeVal off es sb e n).toNat)

/-- What `size_for_elems(elems)` returns, step by step as the MIR computes
it. -/
noncomputable def sfeVal (off es sb e n : BitVec 64) : Option (BitVec 64) :=
  match mtbVal sb e umax with
  | none => none
  | some mt =>
    if 18446744073709551616 ≤ es.toNat * n.toNat then none
    else if mt.toNat < (sfeTs es n).toNat then none
    else some (sfeRes off es sb e n)

/-- The entry locals of `size_for_elems(self, elems)`. -/
abbrev sfeL0 (off es sb e n : BitVec 64) : List LocalSlot :=
  [un, iv (tslV off es sb e), iv (u64v n), .dead, .dead, .dead, un, .dead, un,
    .dead, .dead, .dead, .dead, un, .dead, un, .dead, .dead, .dead, .dead, un,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]

/-- The allocation that `&self` creates for the by-value `self`. -/
noncomputable abbrev sfeA (nid : AllocId) (off es sb e : BitVec 64) : Allocation :=
  ⟨nid, 3, .mut, tslBytes off es sb e, true⟩

/-- Memory after `&self` promotes `self` into a fresh allocation. -/
noncomputable abbrev sfeM1 (cm : CallerMemory) (off es sb e : BitVec 64) : MemoryState :=
  ⟨(entryMemoryWithCaller cm).nextAllocId + 1,
    cm.allocations ++ [sfeA (entryMemoryWithCaller cm).nextAllocId off es sb e],
    []⟩

theorem chk_optV (o : Option (BitVec 64)) :
    checkValV2 (optV o) (.option usizeTy) = true := by
  cases o with
  | none => rfl
  | some x => exact chk_opt_some x

theorem refs_args4 {m : MemoryState} {q : PtrVal} (x : BitVec 64)
    (h : refValidInMem m .shared Captured.ty_1 (.ptr q) = .ok ()) :
    refsValidInMemList m [.ref .shared Captured.ty_1, usizeTy]
      [.ptr q, u64v x] = true := by
  change (refsValidInMem m (.ref .shared Captured.ty_1) (.ptr q) &&
    (refsValidInMem m usizeTy (u64v x) && true)) = true
  have h1 : refsValidInMem m (.ref .shared Captured.ty_1) (.ptr q) = true := by
    unfold refsValidInMem
    rw [h]
  rw [h1]
  rfl

theorem sfe_run {stop : State → Prop} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (off es sb e n : BitVec 64) (he : e.toNat ≠ 0)
    (hA : (compAlign e).toNat ≠ 0) (cm : CallerMemory)
    (hK : ∀ Lf, Trusted.MirSemantics.getElem? Lf 0 =
        some (iv (optV (sfeVal off es sb e n))) →
      frameLocalAllocIds Lf = [(entryMemoryWithCaller cm).nextAllocId] →
      ∃ f, wpUntilV2 (PG 0) stop onDone onFault f
        (mkStateV2 [fr 0 15 0 Lf none none] cm (sfeM1 cm off es sb e))) :
    ∃ F, wpUntilV2 (PG 0) stop onDone onFault F
      (mkStateV2 [fr 0 0 0 (sfeL0 off es sb e n) none none] cm
        (entryMemoryWithCaller cm)) := by
  have hLt0 := entry_allocId_lt cm
  have hFind1 : findAllocation (entryMemoryWithCaller cm).nextAllocId
      (sfeM1 cm off es sb e).allocations =
      some (sfeA (entryMemoryWithCaller cm).nextAllocId off es sb e) := by
    change findAllocation _ (cm.allocations ++ [_]) = _
    rw [findAllocation_append_of_lt hLt0]
    exact Anneal.MirWp.findAllocation_cons_eq (Nat.beq_refl _)
  have hRef1 : refValidInMem (sfeM1 cm off es sb e) .shared Captured.ty_1
      (.ptr ⟨some (entryMemoryWithCaller cm).nextAllocId, UInt64.ofNat 0,
        .isize⟩) = .ok () :=
    refValid_tsl_of he rfl hFind1 rfl rfl rfl rfl
  have hR1 : TslRef (sfeM1 cm off es sb e)
      ⟨some (entryMemoryWithCaller cm).nextAllocId, UInt64.ofNat 0, .isize⟩
      sb e :=
    tslRef_of_alloc rfl hFind1 rfl rfl rfl
      (by
        show (tslBytes off es sb e).length < Nat.pow 2 64
        rw [show (tslBytes off es sb e).length = 32 from rfl]
        decide) (dec_u64 sb)
      (dec_rap e he)
  -- bb0
  refine ex_seg (s' := ?sA) 4 (fun fuel hk => ?segA) ?restA
  case segA =>
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign rfl rfl rfl rfl
      (rv_ref_local rfl rfl lay_tsl
        (store_tsl_fresh hLt0 off es sb e he) rfl hRef1) rfl rfl rfl rfl ?_
    exact hk
  refine st_call
    (R := fun r memD => r = optV (mtbVal sb e umax) ∧
      memD = sfeM1 cm off es sb e)
    (typedArgs := [(.ref .shared Captured.ty_1,
      .ptr ⟨some (entryMemoryWithCaller cm).nextAllocId, UInt64.ofNat 0,
        .isize⟩), (usizeTy, u64v umax)])
    rfl rfl rfl rfl rfl (fun c h => by cases h) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (fun h => by cases h) rfl rfl (refs_args4 _ hRef1) rfl rfl rfl
    (mtb_summary _ sb e umax he hA _ _ _ _ _ hR1) ?_
  intro r memD hRes
  obtain ⟨hr, hm⟩ := hRes
  subst hr
  subst hm
  refine ⟨_, _, wr_local (chk_optV _) rfl rfl, ?_⟩
  unfold sfeVal at hK
  cases hmv : mtbVal sb e umax with
  | none =>
    rw [hmv] at hK
    refine ex_seg (s' := ?sB) 9 (fun fuel hk => ?segB) ?restB
    case segB =>
      -- bb1
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := .scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
        rfl rfl rfl rfl rfl chk_disc0 rfl rfl rfl ?_
      refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
      -- bb3
      refine st_assign (v := .optionVal none) rfl rfl rfl rfl rfl chk_opt_none
        rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_goto rfl rfl rfl rfl rfl ?_
      -- bb14
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_goto rfl rfl rfl rfl rfl ?_
      exact hk
    exact hK _ rfl rfl
  | some mt =>
    rw [hmv] at hK
    dsimp only at hK
    refine ex_seg (s' := ?sC) 15 (fun fuel hk => ?segC) ?restC
    case segC =>
      -- bb1
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
        rfl rfl rfl rfl rfl chk_disc1 rfl rfl rfl ?_
      refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
      -- bb4
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v mt) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
        rfl ?_
      refine st_assign (v := u64v mt) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
        rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v es) rfl rfl rfl rfl
        (rv_copy (rd_ind_field rfl rfl rfl
          (load_at lay_u64 hFind1 rfl rfl
            (al_k rfl (by show (16 : Nat) % 8 = 0; rfl)) rfl (dec_u64 es))))
        (chk_u64 _) rfl rfl rfl ?_
      refine st_stmt rfl rfl rfl rfl ?_
      refine st_assign (v := u64v n) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
        rfl ?_
      exact hk
    by_cases hM : es.toNat * n.toNat < 18446744073709551616
    · rw [ite_eq_right (Nat.not_le_of_lt hM)] at hK
      refine ex_seg (s' := ?sD) 17 (fun fuel hk => ?segD) ?restD
      case segD =>
        refine st_coreCall (typedArgs := [(usizeTy, u64v es), (usizeTy, u64v n)])
          (resVal := .optionVal (some (u64v (sfeTs es n)))) rfl rfl rfl rfl rfl
          rfl rfl (core_chk _ _ _ _ _ (red_mul _ _ _) (ar_mul_some _ _ _ hM))
          (chk_opt_some _) rfl rfl rfl rfl ?_
        -- bb5
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
          rfl rfl rfl rfl rfl chk_disc1 rfl rfl rfl ?_
        refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
        -- bb7
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := u64v (sfeTs es n)) rfl rfl rfl rfl rfl
          (chk_u64 _) rfl rfl rfl ?_
        refine st_assign (v := u64v (sfeTs es n)) rfl rfl rfl rfl rfl
          (chk_u64 _) rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := u64v (sfeTs es n)) rfl rfl rfl rfl rfl
          (chk_u64 _) rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := u64v mt) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
          rfl ?_
        exact hk
      by_cases hG : mt.toNat < (sfeTs es n).toNat
      · rw [ite_eq_left hG] at hK
        refine ex_seg (s' := ?sE) 12 (fun fuel hk => ?segE) ?restE
        case segE =>
          refine st_assign rfl rfl rfl rfl
            (rv_binop (by intro h; cases h) rfl rfl (bin_gt_t _ _ hG)) rfl rfl
            rfl rfl ?_
          refine st_switchB rfl rfl rfl rfl rfl rfl rfl ?_
          -- bb8
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_assign (v := .optionVal none) rfl rfl rfl rfl rfl
            chk_opt_none rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_goto rfl rfl rfl rfl rfl ?_
          -- bb13
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_goto rfl rfl rfl rfl rfl ?_
          -- bb14
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_goto rfl rfl rfl rfl rfl ?_
          exact hk
        exact hK _ rfl rfl
      · rw [ite_eq_right hG] at hK
        refine ex_seg (s' := ?sF) 23 (fun fuel hk => ?segF) ?restF
        case segF =>
          refine st_assign rfl rfl rfl rfl
            (rv_binop (by intro h; cases h) rfl rfl
              (bin_gt_f _ _ (Nat.le_of_not_lt hG))) rfl rfl rfl rfl ?_
          refine st_switchB rfl rfl rfl rfl rfl rfl rfl ?_
          -- bb9
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_assign (v := .unit) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_assign (v := u64v off) rfl rfl rfl rfl
            (rv_copy (rd_ind_field rfl rfl rfl
              (load_at lay_u64 hFind1 rfl rfl
                (al_k rfl (by show (8 : Nat) % 8 = 0; rfl)) rfl (dec_u64 off))))
            (chk_u64 _) rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_assign (v := u64v (sfeTs es n)) rfl rfl rfl rfl rfl
            (chk_u64 _) rfl rfl rfl ?_
          refine st_sysroot (v1 := u64v off) (v2 := u64v (sfeTs es n)) rfl rfl
            rfl rfl rfl rfl rfl (bin_add off (sfeTs es n)) (chk_u64 _) rfl rfl
            ?_
          -- bb10
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_assign rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_assign (v := tslV off es sb e) rfl rfl rfl rfl
            (rv_copy (rd_ind_all rfl rfl rfl
              (load_at lay_tsl hFind1 rfl rfl
                (al_k rfl (by show (0 : Nat) % 8 = 0; rfl)) rfl
                (dec_tsl off es sb e he))))
            (chk_tsl off es sb e he) rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_assign (v := u64v n) rfl rfl rfl rfl rfl (chk_u64 _) rfl
            rfl rfl ?_
          exact hk
        refine st_call
          (R := fun r memD => r = u64v (pfeVal off es sb e n) ∧
            memD = sfeM1 cm off es sb e)
          (typedArgs := [(Captured.ty_1, tslV off es sb e), (usizeTy, u64v n)])
          rfl rfl rfl rfl rfl (fun c h => by cases h) rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl (fun h => by cases h) rfl
          (chk_args_tsl off es sb e n he) rfl rfl rfl rfl
          (pfe_summary off es sb e n he hA _ _ _ _ _) ?_
        intro r memD hRes
        obtain ⟨hr, hm⟩ := hRes
        subst hr
        subst hm
        refine ⟨_, _, wr_local (chk_u64 _) rfl rfl, ?_⟩
        refine ex_seg (s' := ?sG) 14 (fun fuel hk => ?segG) ?restG
        case segG =>
          -- bb11
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_sysroot rfl rfl rfl rfl rfl rfl rfl (bin_add _ _)
            (chk_u64 _) rfl rfl ?_
          -- bb12
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_assign rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl ?_
          refine st_assign (v := .optionVal (some (u64v (sfeRes off es sb e n))))
            rfl rfl rfl rfl (rv_some rfl (chk_u64 _)) (chk_opt_some _) rfl rfl
            rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_stmt rfl rfl rfl rfl ?_
          refine st_goto rfl rfl rfl rfl rfl ?_
          exact hk
        exact hK _ rfl rfl
    · rw [ite_eq_left (Nat.le_of_not_lt hM)] at hK
      refine ex_seg (s' := ?sH) 13 (fun fuel hk => ?segH) ?restH
      case segH =>
        refine st_coreCall (typedArgs := [(usizeTy, u64v es), (usizeTy, u64v n)])
          (resVal := .optionVal none) rfl rfl rfl rfl rfl rfl rfl
          (core_chk _ _ _ _ _ (red_mul _ _ _)
            (ar_mul_none _ _ _ (Nat.le_of_not_lt hM)))
          chk_opt_none rfl rfl rfl rfl ?_
        -- bb5
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_assign (v := .scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
          rfl rfl rfl rfl rfl chk_disc0 rfl rfl rfl ?_
        refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
        -- bb6
        refine st_assign (v := .optionVal none) rfl rfl rfl rfl rfl
          chk_opt_none rfl rfl rfl ?_
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_goto rfl rfl rfl rfl rfl ?_
        -- bb13
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_goto rfl rfl rfl rfl rfl ?_
        -- bb14
        refine st_stmt rfl rfl rfl rfl ?_
        refine st_goto rfl rfl rfl rfl rfl ?_
        exact hk
      exact hK _ rfl rfl

theorem natNotElem_self (x : AllocId) :
    natNotElem x [x] = false := by
  unfold natNotElem
  rw [Nat.beq_refl]
  rfl

/-- The final `return` of `size_for_elems` frees the allocation that `&self`
created and returns caller memory unchanged. -/
theorem sfe_ret (cm : CallerMemory) (hCM : validCallerMemory cm = true)
    (off es sb e : BitVec 64) (o : Option (BitVec 64)) (Lf : List LocalSlot)
    (h0 : Trusted.MirSemantics.getElem? Lf 0 = some (iv (optV o)))
    (hIds : frameLocalAllocIds Lf = [(entryMemoryWithCaller cm).nextAllocId]) :
    evalStepV2 (PG 0) (mkStateV2 [fr 0 15 0 Lf none none] cm
      (sfeM1 cm off es sb e)) = .done (.returned ⟨optV o, cm⟩) := by
  have hStep := evalStepV2_return_ok (p := PG 0) (body := Captured.body_0)
    (defId := 0) (b := 15) (i := 0) (l := Lf) (cm := cm)
    (m := ⟨(entryMemoryWithCaller cm).nextAllocId + 1,
      cm.allocations ++ [sfeA (entryMemoryWithCaller cm).nextAllocId off es sb e],
      []⟩)
    (retTy := .option usizeTy) (retVal := optV o)
    rfl rfl rfl rfl rfl rfl rfl h0 (stay_optV _ _) (refs_optV _ _)
    (spans_optV _ _)
  rw [extractReturnMemoryV2_append hCM, hIds,
    calleeLiveAllocations_cons_frame
      (a := sfeA (entryMemoryWithCaller cm).nextAllocId off es sb e)
      (fIds := [(entryMemoryWithCaller cm).nextAllocId])
      (natNotElem_self _)] at hStep
  have hCmNil : ∀ c : CallerMemory, ⟨c.allocations ++ []⟩ = c :=
    fun ⟨a⟩ => congrArg CallerMemory.mk (List.append_nil a)
  change _ = StepResult.done (TerminalOut.returned
    ⟨optV o, ⟨cm.allocations ++ []⟩⟩) at hStep
  rw [hCmNil cm] at hStep
  exact hStep

/-- `size_for_elems(self, elems)` on the entry `[self, elems]` is well-formed
and returns exactly `sfeVal`, leaving caller memory unchanged. -/
theorem sfe_entry (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q)
    (off es sb e n : BitVec 64) (he : e.toNat ≠ 0)
    (hArgs : q.args = [tslV off es sb e, u64v n]) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    Spec.returnsExactly Captured.program 0 q
      (.returned ⟨optV (sfeVal off es sb e n), q.callerMem⟩) := by
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  have hI := ctx.initStateV2_ok_frameV2 rfl rfl hValid rfl
  have hI' : initStateV2 (PG 0) q = .ok (mkStateV2
      [fr 0 0 0 (sfeL0 off es sb e n) none none] q.callerMem
      (entryMemoryWithCaller q.callerMem)) := by
    rw [← (show initLocalsLoop Captured.body_0 q.args 0 Captured.body_0.locals =
      sfeL0 off es sb e n by rw [hArgs]; rfl)]
    exact hI
  obtain ⟨F, hF⟩ := sfe_run (stop := fun _ => False)
    (onDone := fun o => o = .returned ⟨optV (sfeVal off es sb e n),
      q.callerMem⟩)
    (onFault := fun _ => False) off es sb e n he (compAlign_ne e) q.callerMem
    (fun Lf h0 hIds => ⟨1, wpUntilV2_done_eq
      (sfe_ret q.callerMem hValid.1 off es sb e _ Lf h0 hIds) rfl⟩)
  have hRes := wellFormed_and_spec_of_wpUntilV2 hI' hF (fun _ h => h.elim)
  obtain ⟨hSat, _, out, hBeh, hOut⟩ := hRes
  subst hOut
  exact ⟨hSat.1, hBeh, hSat⟩

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise

/-! ## Value of `size_for_elems` -/

theorem shl_eq : ∀ n a : Nat, Nat.shiftLeft a n = a * Nat.pow 2 n
  | 0, a => by
    change a = a * 1
    exact (Nat.mul_one a).symm
  | n + 1, a => by
    have hStep : Nat.shiftLeft a (n + 1) = Nat.shiftLeft (2 * a) n := rfl
    rw [hStep, shl_eq n (2 * a), Anneal.InitLemmas.nat_pow_succ,
      Nat.mul_comm 2 a, Nat.mul_assoc, Nat.mul_comm 2 (Nat.pow 2 n)]

/-- Bit `i` of `2^64 - 2^k` is set exactly when `k ≤ i < 64`. -/
theorem testBit_hiMask {k : Nat} (hk : k < 64) (i : Nat) :
    Nat.testBit (18446744073709551616 - Nat.pow 2 k) i =
      (decide (k ≤ i) && decide (i < 64)) := by
  have hEq : 18446744073709551616 - Nat.pow 2 k =
      Nat.shiftLeft (Nat.pow 2 (64 - k) - 1) k := by
    rw [shl_eq, Nat.sub_one_mul]
    have h : Nat.pow 2 (64 - k + k) = Nat.pow 2 (64 - k) * Nat.pow 2 k :=
      Nat.pow_add 2 (64 - k) k
    rw [show 64 - k + k = 64 by omega] at h
    have h' : (18446744073709551616 : Nat) =
        Nat.pow 2 (64 - k) * Nat.pow 2 k := h
    rw [← h']
  rw [hEq, testBit_shiftLeft, testBit_two_pow_sub_one]
  cases Nat.lt_or_ge i k with
  | inl hLt =>
    rw [decide_eq_false (Nat.not_le_of_gt hLt)]
    rfl
  | inr hGe =>
    cases Nat.lt_or_ge i 64 with
    | inl h64 =>
      rw [decide_eq_true hGe, decide_eq_true (by omega : i - k < 64 - k),
        decide_eq_true h64]
    | inr h64 =>
      rw [decide_eq_true hGe, decide_eq_false (by omega : ¬ i - k < 64 - k),
        decide_eq_false (Nat.not_lt_of_ge h64)]

/-- `n & !(2^k - 1)` on 64 bits is `n / 2^k * 2^k`. -/
theorem land_hiMask {n k : Nat} (hn : n < 18446744073709551616) (hk : k < 64) :
    Nat.land n (18446744073709551616 - Nat.pow 2 k) =
      n / Nat.pow 2 k * Nat.pow 2 k := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_land, testBit_hiMask hk, ← shl_eq, testBit_shiftLeft,
    ← shr_eq, testBit_shiftRight]
  cases Nat.lt_or_ge i k with
  | inl hLt =>
    rw [decide_eq_false (Nat.not_le_of_gt hLt)]
    cases n.testBit i <;> rfl
  | inr hGe =>
    rw [decide_eq_true hGe, Nat.sub_add_cancel hGe]
    cases Nat.lt_or_ge i 64 with
    | inl h64 =>
      rw [decide_eq_true h64]
      cases n.testBit i <;> rfl
    | inr h64 =>
      have hnPow : n < Nat.pow 2 i := Nat.lt_of_lt_of_le hn (p2_le h64)
      rw [testBit_eq_false_of_lt hnPow, decide_eq_false (Nat.not_lt_of_ge h64)]
      rfl

/-- OR with a value below `2^k` adds it to a multiple of `2^k`. -/
theorem lor_low (q r k : Nat) (hr : r < Nat.pow 2 k) :
    Nat.lor (q * Nat.pow 2 k) r = q * Nat.pow 2 k + r := by
  have hand : Nat.land (q * Nat.pow 2 k) r = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, ← shl_eq, testBit_shiftLeft, zero_testBit]
    cases Nat.lt_or_ge i k with
    | inl hLt =>
      rw [decide_eq_false (Nat.not_le_of_gt hLt)]
      rfl
    | inr hGe =>
      rw [testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hr (p2_le hGe))]
      cases decide (k ≤ i) <;> cases q.testBit (i - k) <;> rfl
  have h := lor_add_land (q * Nat.pow 2 k) r
  rw [hand] at h
  omega

/-- `(x + (a - 1)) / a ≤ m` exactly when `x ≤ m * a`. -/
theorem ceil_le {x a m : Nat} (ha : 0 < a) :
    (x + (a - 1)) / a ≤ m ↔ x ≤ m * a := by
  have h := Nat.div_lt_iff_lt_mul (x := x + (a - 1)) (y := m + 1) ha
  rw [Nat.succ_mul] at h
  constructor
  · intro hle
    have := h.mp (Nat.lt_succ_of_le hle)
    omega
  · intro hle
    exact Nat.le_of_lt_succ (h.mpr (by omega))

/-- `x ≤ round_up(x, a)`. -/
theorem le_roundUp (x a : Nat) (ha : 0 < a) : x ≤ (x + (a - 1)) / a * a := by
  have h := Nat.div_add_mod (x + (a - 1)) a
  have hr := Nat.mod_lt (x + (a - 1)) ha
  rw [Nat.mul_comm] at h
  omega

/-- The `trailing_size > max_trailing_bytes` check of `size_for_elems` passes
exactly when the object size fits: with `rp` the initial padding (`0` for
phase `0`, else the alignment `a`), the size `sb + round_up(P + T, a)` is at
most `S` exactly when `T` is at most
`round_down(S - (sb + rp), a) + (rp - P)`. -/
theorem fits_iff (a sb rp P T S : Nat) (ha : 0 < a)
    (hcase : (P = 0 ∧ rp = 0) ∨ (0 < P ∧ rp = a)) (hPa : P < a)
    (hs : sb + rp ≤ S) :
    sb + (P + T + (a - 1)) / a * a ≤ S ↔
      T ≤ (S - (sb + rp)) / a * a + (rp - P) := by
  have hRHS : ∀ c, rp = c * a →
      (T ≤ (S - (sb + rp)) / a * a + (rp - P) ↔
        (P + T + (a - 1)) / a ≤ (S - (sb + rp)) / a + c) := by
    intro c hc
    rw [ceil_le ha, Nat.add_mul]
    constructor <;> intro h <;> rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hLHS : ∀ c, rp = c * a →
      (sb + (P + T + (a - 1)) / a * a ≤ S ↔
        (P + T + (a - 1)) / a ≤ (S - (sb + rp)) / a + c) := by
    intro c hc
    have hsub : S - sb = (S - (sb + rp)) + c * a := by omega
    have hdiv : (S - sb) / a = (S - (sb + rp)) / a + c := by
      rw [hsub, Nat.add_mul_div_right _ _ ha]
    rw [← hdiv, Nat.le_div_iff_mul_le ha]
    constructor <;> intro h <;> omega
  rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [hLHS 0 (by rw [h2, Nat.zero_mul]), hRHS 0 (by rw [h2, Nat.zero_mul])]
  · rw [hLHS 1 (by rw [h2, Nat.one_mul]), hRHS 1 (by rw [h2, Nat.one_mul])]

section SfeVal

variable {e : BitVec 64} {k p : Nat} (hk : k < 64)
  (he : e.toNat = Nat.pow 2 k + p) (hp : p < Nat.pow 2 k)

include hk he hp

theorem mtbRp_eq : (mtbRp e).toNat = if p = 0 then 0 else Nat.pow 2 k := by
  unfold mtbRp
  rw [compPhase_eq hk he hp]
  by_cases h0 : p = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    rfl
  · rw [ite_eq_right h0, ite_eq_right h0, compAlign_eq hk he hp]

theorem rd_eq (x : BitVec 64) :
    (rdVal x (compAlign e)).toNat = x.toNat / Nat.pow 2 k * Nat.pow 2 k := by
  have hpos := p2_pos k
  have h63 := p2_le_63 hk
  unfold rdVal
  rw [ofNat64_toNat, ofNat64_toNat, ofNat64_toNat, compAlign_eq hk he hp]
  have h1 : (Nat.pow 2 k + (18446744073709551616 - 1)) % 18446744073709551616 =
      Nat.pow 2 k - 1 := by omega
  rw [h1, xor_mask64 _ (by omega)]
  have h2 : (18446744073709551616 - 1 - (Nat.pow 2 k - 1)) %
      18446744073709551616 = 18446744073709551616 - Nat.pow 2 k := by omega
  rw [h2, land_hiMask (u64_lt x) hk]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (u64_lt x))

/-- `size_for_elems` returns `Spec.sizeForElemsResult`. -/
theorem sfe_val (off es sb n : BitVec 64) :
    optV (sfeVal off es sb e n) = Spec.optUsizeVal
      (Spec.sizeForElemsResult es.toNat sb.toNat n.toNat k p) := by
  have hpos := p2_pos k
  have h63 := p2_le_63 hk
  have hRp := mtbRp_eq hk he hp
  have hcase : (p = 0 ∧ (mtbRp e).toNat = 0) ∨
      (0 < p ∧ (mtbRp e).toNat = Nat.pow 2 k) := by
    by_cases h0 : p = 0
    · left
      rw [hRp, ite_eq_left h0]
      exact ⟨h0, rfl⟩
    · right
      rw [hRp, ite_eq_right h0]
      exact ⟨Nat.pos_of_ne_zero h0, rfl⟩
  have hsb := u64_lt sb
  have hes := u64_lt es
  have hn := u64_lt n
  have hoff := u64_lt off
  have hRU := le_roundUp (p + n.toNat * es.toNat) (Nat.pow 2 k) hpos
  have hRUrp : (mtbRp e).toNat ≤
      (p + n.toNat * es.toNat + (Nat.pow 2 k - 1)) / Nat.pow 2 k *
        Nat.pow 2 k := by
    rcases hcase with ⟨_, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      exact Nat.zero_le _
    · rw [h2]
      have h3 : 1 ≤ (p + n.toNat * es.toNat + (Nat.pow 2 k - 1)) /
          Nat.pow 2 k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h4 := Nat.mul_le_mul_right (Nat.pow 2 k) h3
      rw [Nat.one_mul] at h4
      exact h4
  unfold sfeVal Spec.sizeForElemsResult
  by_cases h1 : 18446744073709551616 ≤ sb.toNat + (mtbRp e).toNat
  · have hv : mtbVal sb e umax = none := by
      unfold mtbVal mtbValR
      rw [ite_eq_left h1]
    rw [hv, ite_eq_right (by
      unfold Spec.objectSize Spec.roundUp Spec.usizeModulus
      omega)]
    rfl
  · have hMs : (mtbMs sb (mtbRp e)).toNat = sb.toNat + (mtbRp e).toNat := by
      unfold mtbMs
      rw [ofNat64_toNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hEx : (mtbEx sb umax (mtbRp e)).toNat =
        18446744073709551615 - (sb.toNat + (mtbRp e).toNat) := by
      unfold mtbEx
      rw [ofNat64_toNat, hMs]
      exact Nat.mod_eq_of_lt (by omega)
    have hIp : (mtbIp e (mtbRp e)).toNat = (mtbRp e).toNat - p := by
      unfold mtbIp
      rw [ofNat64_toNat, compPhase_eq hk he hp]
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hIpLt : (mtbIp e (mtbRp e)).toNat < Nat.pow 2 k := by
      rw [hIp]
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hRdLe := Nat.div_mul_le_self
      (18446744073709551615 - (sb.toNat + (mtbRp e).toNat)) (Nat.pow 2 k)
    have hv : mtbVal sb e umax = some (BitVec.ofNat 64 (Nat.lor
        (rdVal (mtbEx sb umax (mtbRp e)) (compAlign e)).toNat
        (mtbIp e (mtbRp e)).toNat)) := by
      unfold mtbVal mtbValR
      rw [ite_eq_right h1, ite_eq_right (by
        rw [hMs]
        show ¬ 18446744073709551615 < _
        omega)]
    have hMv : (BitVec.ofNat 64 (Nat.lor
        (rdVal (mtbEx sb umax (mtbRp e)) (compAlign e)).toNat
        (mtbIp e (mtbRp e)).toNat)).toNat =
        (18446744073709551615 - (sb.toNat + (mtbRp e).toNat)) /
          Nat.pow 2 k * Nat.pow 2 k + ((mtbRp e).toNat - p) := by
      rw [ofNat64_toNat, rd_eq hk he hp, hEx, lor_low _ _ _ hIpLt, hIp]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hv]
    dsimp only
    by_cases hM : 18446744073709551616 ≤ es.toNat * n.toNat
    · rw [ite_eq_left hM, ite_eq_right (by
        unfold Spec.objectSize Spec.roundUp Spec.usizeModulus
        rw [Nat.mul_comm n.toNat es.toNat] at hRU ⊢
        omega)]
      rfl
    · rw [ite_eq_right hM]
      have hT : (sfeTs es n).toNat = n.toNat * es.toNat := by
        unfold sfeTs
        rw [ofNat64_toNat, Nat.mul_comm]
        exact Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; omega)
      have hFits := fits_iff (Nat.pow 2 k) sb.toNat (mtbRp e).toNat p
        (n.toNat * es.toNat) 18446744073709551615 hpos hcase hp (by omega)
      rw [hMv, hT]
      by_cases hG : (18446744073709551615 - (sb.toNat + (mtbRp e).toNat)) /
          Nat.pow 2 k * Nat.pow 2 k + ((mtbRp e).toNat - p) <
          n.toNat * es.toNat
      · rw [ite_eq_left hG, ite_eq_right (by
          unfold Spec.objectSize Spec.roundUp Spec.usizeModulus
          intro hlt
          exact Nat.not_le_of_lt hG (hFits.mp (by omega)))]
        rfl
      · have hle := hFits.mpr (Nat.le_of_not_lt hG)
        have hObj : Spec.objectSize es.toNat sb.toNat n.toNat k p <
            Spec.usizeModulus := by
          unfold Spec.objectSize Spec.roundUp Spec.usizeModulus
          omega
        rw [ite_eq_right hG, ite_eq_left hObj]
        show Val.optionVal (some (u64v (sfeRes off es sb e n))) =
          Val.optionVal (some (Spec.usizeVal
            (Spec.objectSize es.toNat sb.toNat n.toNat k p)))
        have hPfe := pfe_eq hk he hp off es sb n
        have hRes : (sfeRes off es sb e n).toNat =
            Spec.objectSize es.toNat sb.toNat n.toNat k p := by
          unfold sfeRes
          rw [ofNat64_toNat, ofNat64_toNat, hT]
          unfold Spec.objectSize Spec.roundUp
          unfold Spec.objectSize Spec.roundUp Spec.usizeModulus at hObj
          generalize (pfeVal off es sb e n).toNat = pf at hPfe ⊢
          omega
        unfold Spec.usizeVal
        show Val.optionVal (some (.scalar ⟨.isize, false,
          BitVec.ofNat 128 (sfeRes off es sb e n).toNat⟩)) = _
        rw [hRes]

end SfeVal

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## `size_for_elems` on Every Valid Entry -/

/-- Every valid entry of `size_for_elems` passes a `TrailingSliceLayout` and a
`usize`, in the form `Spec.entryArgs` describes. -/
theorem entryArgs_of_valid (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ offset elemSize sizeBase elems k phase : Nat,
      Spec.entryArgs q offset elemSize sizeBase elems k phase := by
  have hM : checkArgsMatchV2 q.args [Captured.ty_1, usizeTy] = true :=
    hValid.2.1
  obtain ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv hM
  obtain ⟨off, es, sb, e, hself, hne⟩ := inv_tsl h0
  obtain ⟨n, hn⟩ := inv_u64 h1
  subst hself
  subst hn
  obtain ⟨k, p, _, he, hp⟩ := pow2_decomp 64 e.toNat
    (Nat.pos_of_ne_zero hne) (u64_lt e)
  refine ⟨off.toNat, es.toNat, sb.toNat, n.toNat, k, p, u64_lt off,
    u64_lt es, u64_lt sb, u64_lt n, hp, ?_, ?_⟩
  · rw [← he]
    exact u64_lt e
  · rw [hArgs, ← he]
    rfl

/-- On every valid entry, `size_for_elems` is well-formed and returns exactly
`Spec.sizeForElemsResult` with caller memory unchanged. -/
theorem body0_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q)
    {offset elemSize sizeBase elems k phase : Nat}
    (hArgs : Spec.entryArgs q offset elemSize sizeBase elems k phase) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    Spec.returnsExactly Captured.program 0 q
      (.returned ⟨Spec.optUsizeVal
        (Spec.sizeForElemsResult elemSize sizeBase elems k phase),
        q.callerMem⟩) := by
  obtain ⟨ho, hes, hsb, hn, hp, hEnc, hq⟩ := hArgs
  obtain ⟨off, rfl⟩ : ∃ off : BitVec 64, off.toNat = offset :=
    ⟨_, ofNat64_toNat_of_lt ho⟩
  obtain ⟨es, rfl⟩ : ∃ es : BitVec 64, es.toNat = elemSize :=
    ⟨_, ofNat64_toNat_of_lt hes⟩
  obtain ⟨sb, rfl⟩ : ∃ sb : BitVec 64, sb.toNat = sizeBase :=
    ⟨_, ofNat64_toNat_of_lt hsb⟩
  obtain ⟨n, rfl⟩ : ∃ n : BitVec 64, n.toNat = elems :=
    ⟨_, ofNat64_toNat_of_lt hn⟩
  obtain ⟨e, he⟩ : ∃ e : BitVec 64, e.toNat = Nat.pow 2 k + phase :=
    ⟨_, ofNat64_toNat_of_lt hEnc⟩
  rw [← he] at hq
  have hq' : q.args = [tslV off es sb e, u64v n] := hq
  have hk : k < 64 :=
    lt_64_of_pow_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hEnc)
  have hne : e.toNat ≠ 0 := by
    have hpos := p2_pos k
    omega
  have hRes := sfe_entry q hValid off es sb e n hne hq'
  rw [sfe_val hk he hp off es sb n] at hRes
  exact hRes

/-! ## The Unit Theorem -/

theorem sizeForElemsPost_holds :
    Spec.sizeForElemsPost Captured.program := by
  show Captured.body_0.identity = Spec.sizeForElemsIdentity ∧
    Captured.body_0.isUnsafe = false ∧ Captured.body_0.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 Captured.body_0 q → _
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro q hValid
  exact ⟨entryArgs_of_valid q hValid,
    fun _ _ _ _ _ _ hArgs => (body0_correct q hValid hArgs).2⟩

theorem body0_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q := by
  obtain ⟨_, _, _, _, _, _, hArgs⟩ := entryArgs_of_valid q hValid
  exact (body0_correct q hValid hArgs).1

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      exact ⟨rfl, rfl, fun q hValid _ => body0_wf q hValid⟩
    | succ d1 =>
      cases d1 with
      | zero =>
        change some Captured.body_1 = some body at hBody
        cases hBody
        exact ⟨rfl, rfl, fun q hValid _ => body1_wf q hValid⟩
      | succ d2 =>
        cases d2 with
        | zero =>
          change some Captured.body_2 = some body at hBody
          cases hBody
          exact ⟨rfl, rfl, fun q hValid _ => body2_wf q hValid⟩
        | succ d3 =>
          cases d3 with
          | zero =>
            change some Captured.body_3 = some body at hBody
            cases hBody
            exact ⟨rfl, rfl, fun q hValid _ => body3_wf q hValid⟩
          | succ d4 =>
            cases d4 with
            | zero =>
              change some Captured.body_4 = some body at hBody
              cases hBody
              exact ⟨rfl, rfl, fun q hValid _ => body4_wf q hValid⟩
            | succ d5 =>
              cases d5 with
              | zero =>
                change some Captured.body_5 = some body at hBody
                cases hBody
                exact ⟨rfl, rfl, fun q hValid _ => body5_wf q hValid⟩
              | succ _ =>
                change none = some body at hBody
                cases hBody
  · exact ⟨sizeForElemsPost_holds, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

end

end Proof
