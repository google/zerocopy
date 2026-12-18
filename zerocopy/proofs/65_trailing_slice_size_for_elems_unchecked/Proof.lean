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
# Proof of `TrailingSliceLayout::size_for_elems_unchecked`

The proof has four parts.

1. **Steps.** `st_stmt`, `st_assign`, `st_coreCall`, `st_sysroot`,
   `st_switch`, and `st_call` each extend a `wpUntilV2` run backwards across
   one step of the active frame `fr d b i L rd rt` above arbitrary caller
   frames, so that one run of a body serves both as its entry run and as its
   run as a callee. Values of type `usize` are `u64v x` for `x : BitVec 64`,
   which makes every value well typed without a side condition, and the
   scalar operations are stated on them (`bin_sub`, `bin_and`, `un_not`, ...).
   `bin_mul_unchecked` and `bin_add_unchecked` evaluate `unchecked_mul` and
   `unchecked_add` given that the exact result fits in `usize`.
2. **Runs.** `pnf_run`, `comp_run`, `pfe_run`, and `sfe_run` step through
   `padding_needed_for`, `components`, `padding_for_elems`, and
   `size_for_elems_unchecked`. A run calls its callees through their
   `CalleeReturnsV2` summaries (`pnf_summary`, `comp_summary`, `pfe_summary`)
   rather than re-executing them. Each run ends with a value written as the
   computation the MIR performs (`pnfVal`, `compAlign`, `compPhase`, `pfeVal`,
   `sfeVal`). `sfe_run` assumes that none of its three unchecked operations
   overflows.
3. **Arithmetic.** For an encoding `e = 2^k + p` with `p < 2^k`,
   `compAlign_eq` and `compPhase_eq` show that `components` decodes `2^k` and
   `p`, and `pfe_eq` shows that `pfeVal` is the difference between the complete
   object size and the end of the trailing slice, modulo `2^64`. `sfe_arith`
   shows that under `Spec.safeCall` this difference is the exact trailing
   padding, so that none of the three unchecked operations overflows and
   `sfeVal` is the complete object size. `compAlign_ne` shows that the decoded
   alignment is nonzero for every `e`, so the `const_unreachable!()` arm of
   `components`, which the capture records as `TerminatorKind.unsupported`,
   is never reached.
4. **Unit theorem.** `entry_of_run` turns a run from an entry frame into
   `WellFormedV2` and `Spec.returnsExactly`, `inv_u64`, `inv_nz`, `inv_rap`,
   and `inv_tsl` decode the arguments of a valid entry, `body0_correct` proves
   `size_for_elems_unchecked` on every valid entry that meets its safety
   precondition, and `verify` assembles `UnitTheoremV2`.
   `safety_satisfiable` exhibits a valid entry that meets the safety
   precondition.

The steps, the runs of `padding_needed_for`, `components`, and
`padding_for_elems`, and the arithmetic about them are those of unit
`64_trailing_slice_padding_for_elems`, in which the same three functions are
bodies `0`, `1`, and `2` rather than `1`, `2`, and `3`.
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

/-! ## Unchecked Operations -/

theorem ofNat64_toNat_of_lt {x : Nat} (h : x < 18446744073709551616) :
    (BitVec.ofNat 64 x).toNat = x :=
  Nat.mod_eq_of_lt h

/-- `unchecked_mul` whose exact product fits in `usize`. -/
theorem bin_mul_unchecked (x y : BitVec 64)
    (h : x.toNat * y.toNat < 18446744073709551616) :
    evalBinOp .mulUnchecked (u64v x) (u64v y) =
      .ok (uN (x.toNat * y.toNat)) := by
  have h' : (BitVec.ofNat 128 x.toNat).toNat * (BitVec.ofNat 128 y.toNat).toNat
      < intWidthModulus .isize := by
    rw [u64_toNat128 x, u64_toNat128 y]
    exact h
  rw [evalBinOp_mulUnchecked_unsigned_of_lt .isize (u64_lt_mod x) (u64_lt_mod y)
    h', u64_toNat128 x, u64_toNat128 y]
  show Except.ok (Val.scalar ⟨.isize, false,
      BitVec.ofNat 128 (x.toNat * y.toNat)⟩) =
    Except.ok (Val.scalar ⟨.isize, false,
      BitVec.ofNat 128 (BitVec.ofNat 64 (x.toNat * y.toNat)).toNat⟩)
  rw [ofNat64_toNat_of_lt h]

/-- `unchecked_add` whose exact sum fits in `usize`. -/
theorem bin_add_unchecked (x y : BitVec 64)
    (h : x.toNat + y.toNat < 18446744073709551616) :
    evalBinOp .addUnchecked (u64v x) (u64v y) =
      .ok (uN (x.toNat + y.toNat)) := by
  have h' : (BitVec.ofNat 128 x.toNat).toNat + (BitVec.ofNat 128 y.toNat).toNat
      < intWidthModulus .isize := by
    rw [u64_toNat128 x, u64_toNat128 y]
    exact h
  rw [evalBinOp_addUnchecked_unsigned_of_lt .isize (u64_lt_mod x) (u64_lt_mod y)
    h', u64_toNat128 x, u64_toNat128 y]
  show Except.ok (Val.scalar ⟨.isize, false,
      BitVec.ofNat 128 (x.toNat + y.toNat)⟩) =
    Except.ok (Val.scalar ⟨.isize, false,
      BitVec.ofNat 128 (BitVec.ofNat 64 (x.toNat + y.toNat)).toNat⟩)
  rw [ofNat64_toNat_of_lt h]

/-! ## `TrailingSliceLayout::size_for_elems_unchecked` (body 0) -/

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

/-- `trailing_size = elems.unchecked_mul(self.elem_size)`. -/
def sfeTrailSize (es n : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (n.toNat * es.toNat)

/-- `trailing_end = self.offset.unchecked_add(trailing_size)`. -/
def sfeTrailEnd (off es n : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (off.toNat + (sfeTrailSize es n).toNat)

/-- The value `size_for_elems_unchecked` returns:
`trailing_end.unchecked_add(self.padding_for_elems(elems))`. -/
noncomputable def sfeVal (off es sb e n : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64
    ((sfeTrailEnd off es n).toNat + (pfeVal off es sb e n).toNat)

/-- `size_for_elems_unchecked(self, elems)` runs from its entry to its
`return` terminator with `sfeVal` in `_0`, provided that none of its three
unchecked operations overflows. It calls `padding_for_elems` through its
summary. -/
theorem sfe_run {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (off es sb e n : BitVec 64)
    (he : e.toNat ≠ 0) (hA : (compAlign e).toNat ≠ 0)
    (hMul : n.toNat * es.toNat < 18446744073709551616)
    (hEnd : off.toNat + (sfeTrailSize es n).toNat < 18446744073709551616)
    (hSize : (sfeTrailEnd off es n).toNat + (pfeVal off es sb e n).toNat <
      18446744073709551616)
    (rd : Option Place) (rt : Option BasicBlockId)
    (callers : List FrameState) (cm : CallerMemory) (m : MemoryState)
    (hK : ∃ f, wpUntilV2 (PG pd) stop onDone onFault f
      (mkStateV2 (fr 0 4 4 [iv (u64v (sfeVal off es sb e n)),
        iv (tslV off es sb e), iv (u64v n), .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead] rd rt :: callers) cm m)) :
    ∃ F, wpUntilV2 (PG pd) stop onDone onFault F
      (mkStateV2 (fr 0 0 0 [un, iv (tslV off es sb e), iv (u64v n), .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead] rd rt
        :: callers) cm m) := by
  refine ex_seg (s' := ?sA) 23 (fun fuel hk => ?segA) ?restA
  case segA =>
    -- bb0: `trailing_size = elems.unchecked_mul(self.elem_size)`
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v n) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl
      ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v es) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl
      ?_
    refine st_sysroot (v1 := u64v n) (v2 := u64v es) rfl rfl rfl rfl rfl rfl
      rfl (bin_mul_unchecked n es hMul) (chk_u64 _) rfl rfl ?_
    -- bb1: `trailing_end = self.offset.unchecked_add(trailing_size)`
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v off) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
      rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (sfeTrailSize es n)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    refine st_sysroot (v1 := u64v off) (v2 := u64v (sfeTrailSize es n)) rfl
      rfl rfl rfl rfl rfl rfl
      (bin_add_unchecked off (sfeTrailSize es n) hEnd) (chk_u64 _) rfl rfl ?_
    -- bb2: the arguments of `self.padding_for_elems(elems)`
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (sfeTrailEnd off es n)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := tslV off es sb e) rfl rfl rfl rfl rfl
      (chk_tsl off es sb e he) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v n) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl rfl
      ?_
    exact hk
  refine st_call
    (R := fun r memD => r = u64v (pfeVal off es sb e n) ∧ memD = m)
    (typedArgs := [(Captured.ty_1, tslV off es sb e), (usizeTy, u64v n)])
    rfl rfl rfl rfl rfl (fun c h => by cases h) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (fun h => by cases h) rfl (chk_args_tsl off es sb e n he) rfl
    rfl rfl rfl (pfe_summary off es sb e n he hA _ _ _ _ _) ?_
  intro r memD hR
  obtain ⟨hr, hm⟩ := hR
  subst hr
  subst hm
  refine ⟨_, _, wr_local (chk_u64 _) rfl rfl, ?_⟩
  refine ex_seg (s' := ?sC) 7 (fun fuel hk => ?segC) ?restC
  case segC =>
    -- bb3: `trailing_end.unchecked_add(padding)`
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_sysroot (v1 := u64v (sfeTrailEnd off es n))
      (v2 := u64v (pfeVal off es sb e n)) rfl rfl rfl rfl rfl rfl rfl
      (bin_add_unchecked (sfeTrailEnd off es n) (pfeVal off es sb e n) hSize)
      (chk_u64 _) rfl rfl ?_
    -- bb4
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    exact hk
  exact hK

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

/-! ## Value of `size_for_elems_unchecked` -/

/-- An encoding `2^k + p` that fits in `usize` has `k < 64`. -/
theorem lt_64_of_pow_lt {k : Nat} (h : Nat.pow 2 k < 18446744073709551616) :
    k < 64 :=
  Nat.lt_of_not_le (fun hle =>
    Nat.lt_irrefl (Nat.pow 2 64) (Nat.lt_of_le_of_lt (p2_le hle) h))

/-- Under the `# Safety` requirement of `size_for_elems_unchecked`, the
modular difference `pfeVal` that `padding_for_elems` returns is the exact
trailing padding `padding`. Hence neither `unchecked_add` overflows, and the
function returns the complete object size. The hypotheses are those of
`Spec.safeCall`, with `Spec.roundUp` unfolded. -/
theorem sfe_arith (off es sb e n : BitVec 64) {k p padding : Nat}
    (hk : k < 64) (he : e.toNat = Nat.pow 2 k + p) (hp : p < Nat.pow 2 k)
    (hMul : n.toNat * es.toNat < 18446744073709551616)
    (hEnd : off.toNat + n.toNat * es.toNat < 18446744073709551616)
    (hEq : off.toNat + n.toNat * es.toNat + padding =
      sb.toNat + (p + n.toNat * es.toNat + (Nat.pow 2 k - 1)) / Nat.pow 2 k *
        Nat.pow 2 k)
    (hFit : off.toNat + n.toNat * es.toNat + padding < 18446744073709551616) :
    off.toNat + (sfeTrailSize es n).toNat < 18446744073709551616 ∧
    (sfeTrailEnd off es n).toNat + (pfeVal off es sb e n).toNat <
      18446744073709551616 ∧
    (sfeVal off es sb e n).toNat =
      off.toNat + n.toNat * es.toNat + padding := by
  have hts : (sfeTrailSize es n).toNat = n.toNat * es.toNat :=
    ofNat64_toNat_of_lt hMul
  have hte : (sfeTrailEnd off es n).toNat = off.toNat + n.toNat * es.toNat := by
    show (BitVec.ofNat 64 (off.toNat + (sfeTrailSize es n).toNat)).toNat = _
    rw [hts]
    exact ofNat64_toNat_of_lt hEnd
  have hpad : (pfeVal off es sb e n).toNat = padding := by
    have hpfe := pfe_eq hk he hp off es sb n
    have hpv : (pfeVal off es sb e n).toNat < 18446744073709551616 :=
      u64_lt (pfeVal off es sb e n)
    generalize (pfeVal off es sb e n).toNat = pv at hpfe hpv
    generalize (p + n.toNat * es.toNat + (Nat.pow 2 k - 1)) / Nat.pow 2 k *
      Nat.pow 2 k = r at hpfe hEq
    generalize n.toNat * es.toNat = t at hpfe hEq hEnd hFit
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hts]
    exact hEnd
  · rw [hte, hpad]
    exact hFit
  · show (BitVec.ofNat 64
      ((sfeTrailEnd off es n).toNat + (pfeVal off es sb e n).toNat)).toNat = _
    rw [hte, hpad]
    exact ofNat64_toNat_of_lt hFit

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

/-! ## `size_for_elems_unchecked` on Every Safe Valid Entry -/

/-- Every valid entry of `size_for_elems_unchecked` passes a
`TrailingSliceLayout` and a `usize`, in the form `Spec.entryArgs`
describes. -/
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

/-- On a valid entry whose arguments meet `Spec.safeCall`,
`size_for_elems_unchecked` is well-formed and returns exactly the complete
object size with caller memory unchanged. -/
theorem body0_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q)
    {offset elemSize sizeBase elems k phase padding : Nat}
    (hArgs : Spec.entryArgs q offset elemSize sizeBase elems k phase)
    (hCall : Spec.safeCall offset elemSize sizeBase elems k phase padding) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    Spec.returnsExactly Captured.program 0 q
      (.returned ⟨Spec.usizeVal (offset + elems * elemSize + padding),
        q.callerMem⟩) := by
  obtain ⟨ho, hes, hsb, hn, hp, hEnc, hq⟩ := hArgs
  obtain ⟨hMul, hEnd, hEq, hFit⟩ := hCall
  -- Name the `usize` arguments by their bits.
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
  obtain ⟨hEnd', hSize, hVal⟩ :=
    sfe_arith off es sb e n hk he hp hMul hEnd hEq hFit
  have hRes := entry_of_run (d := 0) (body := Captured.body_0)
    (L := [un, iv (tslV off es sb e), iv (u64v n), .dead, .dead, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead])
    (ret := u64v (sfeVal off es sb e n)) rfl rfl hValid rfl
    (by rw [hq']; rfl)
    (fun hK => sfe_run off es sb e n hne (compAlign_ne e) hMul hEnd' hSize
      none none [] q.callerMem _ hK)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hRet : u64v (sfeVal off es sb e n) =
      Spec.usizeVal (off.toNat + n.toNat * es.toNat + padding) := by
    show Val.scalar ⟨.isize, false,
        BitVec.ofNat 128 (sfeVal off es sb e n).toNat⟩ =
      Val.scalar ⟨.isize, false,
        BitVec.ofNat 128 (off.toNat + n.toNat * es.toNat + padding)⟩
    rw [hVal]
  rw [hRet] at hRes
  exact hRes

/-- The safety precondition that `Spec.safetyPre` assigns to body `0`. -/
theorem safety_of_safetyPre {q : Query}
    (h : Spec.safetyPre Captured.body_0.identity q) :
    Spec.sizeForElemsUncheckedSafety q := by
  have hId : Captured.body_0.identity = Spec.sizeForElemsUncheckedIdentity :=
    by decide
  rw [hId] at h
  unfold Spec.safetyPre at h
  split at h
  · exact h
  · exact absurd rfl (by assumption)

/-- The safety precondition is satisfiable: this valid entry meets it. Its
arguments describe a layout such as that of
`#[repr(C)] struct { head: u64, tail: [u32] }`: the trailing slice starts at
offset `8`, its elements occupy `4` bytes each, and the object size is
`8 + round_up(4 * elems, 8)`. With `3` elements the trailing slice ends at
byte `20`, and `4` bytes of padding complete the `24`-byte object. -/
theorem safety_satisfiable :
    ∃ q : Query, ValidEntryArgsV2 Captured.body_0 q ∧
      Spec.sizeForElemsUncheckedSafety q :=
  ⟨⟨[Spec.trailingSliceLayoutVal 8 4 8 8, Spec.usizeVal 3], {}⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩,
    8, 4, 8, 3, 3, 0, 4,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨by decide, by decide, by decide, by decide⟩⟩

/-! ## The Unit Theorem -/

theorem sizeForElemsUncheckedPost_holds :
    Spec.sizeForElemsUncheckedPost Captured.program := by
  show Captured.body_0.identity = Spec.sizeForElemsUncheckedIdentity ∧
    Captured.body_0.isUnsafe = true ∧ Captured.body_0.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 Captured.body_0 q → _
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro q hValid
  exact ⟨entryArgs_of_valid q hValid,
    fun _ _ _ _ _ _ _ hArgs hCall => (body0_correct q hValid hArgs hCall).2⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      refine ⟨rfl, rfl, ?_⟩
      intro q hValid hSafe
      obtain ⟨_, _, _, _, _, _, _, hArgs, hCall⟩ :=
        safety_of_safetyPre (hSafe rfl)
      exact (body0_correct q hValid hArgs hCall).1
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
          | succ _ =>
            change none = some body at hBody
            cases hBody
  · exact ⟨sizeForElemsUncheckedPost_holds,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

end

end Proof
