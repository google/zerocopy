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
import Anneal.MirWp.Scalars
import Anneal.MirWp.Reflection
import Anneal.MirWp.ProofErgonomics
import Anneal.CallSummaryV2
import Anneal.AiPcc.MirBridge

namespace Proof

/-!
# Proof of `TrailingSliceLayout::advance` under `--panic abort`

The proof has four parts.

1. **Steps.** `st_stmt`, `st_assign`, `st_coreCall`, `st_switch`,
   `st_switchB`, `st_goto`, and `st_call` each extend a `wpUntilV2` run
   backwards across one step of the active frame `fr d b i L rd rt` above
   arbitrary caller frames, so that one run of a body serves both as its entry
   run and as its run as a callee. Values of type `usize` are `u64v x` for
   `x : BitVec 64`, which makes every value well typed without a side
   condition, and the scalar operations are stated on them (`bin_sub`,
   `bin_or`, `bin_gt`, `un_not`, ...).
2. **Runs.** `comp_run`, `rd_run`, and `new_run` step through `components`,
   `round_down_to_next_multiple_of_alignment`, and the valid path of
   `RoundingAlignAndPhase::new`. `adv_prefix` steps through `advance` up to its
   `bytes > max_advance` switch, and `adv_none_run` and `adv_some_run` finish
   its two arms. A run calls its callees through their `CalleeReturnsV2`
   summaries (`comp_summary`, `rd_summary`, `new_summary`) rather than
   re-executing them. Each run ends with a value written as the computation
   the MIR performs (`compAlign`, `compPhase`, `rdVal`, `newEnc`, `advMax`,
   `advBase`, `advEnc`, ...).
3. **Arithmetic.** For an encoding `e = 2^k + p` with `p < 2^k`,
   `compAlign_eq` and `compPhase_eq` show that `components` decodes `2^k` and
   `p`, and `compAlign_ne` shows that the decoded alignment is nonzero for
   every `e`, so the `const_unreachable!()` arm of `components`, which the
   capture records as `TerminatorKind.unsupported`, is never reached.
   `advMax_eq` shows that `max_advance = usize::MAX - round_down(size_base,
   2^k) - p`, so `bytes > max_advance` exactly when the advanced size offset
   does not fit in `usize`. On the other arm, `advBase_eq`, `advNorm_eq`, and
   `advEnc_eq` evaluate the new base and encoding, and `advPow` shows that
   `RoundingAlignAndPhase::new` receives a power-of-two alignment, so neither
   of its `const_assert!`s fails.
4. **Unit theorem.** `entry_of_run` turns a run from an entry frame into
   `WellFormedV2` and `Spec.returnsExactly`, and `inv_u64`, `inv_nz`,
   `inv_rap`, and `inv_tsl` decode the arguments of a valid entry.
   `adv_core` proves `advance` on every valid entry, `comp_correct` and
   `rd_correct` prove the first two callees, and `new_correct`, which proves
   both the clean abort of `RoundingAlignAndPhase::new` on invalid arguments
   and its return on valid ones, is that of unit
   `68_layout_new_zst_and_rounding_new_abort`. `verify` assembles
   `UnitTheoremV2`.

The steps, the run of `components`, and its arithmetic are those of unit
`65_trailing_slice_size_for_elems_unchecked`, in which `components` is body
`2` rather than `1`.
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

/-! ## Boolean Switches, Gotos, Enum Aggregates, and Comparisons -/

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

/-- A payload enum aggregate. -/
theorem rv_enum {bl : List MirTy} {L L1 : List LocalSlot} {m m1 : MemoryState}
    {ty enumTy : MirTy} {vi : Nat} {fields : List Operand}
    {vt : List VTableDesc} {vs : List MirTy} {lay : LayoutData}
    {sl : StructLayout} {fieldTys : List MirTy}
    {typedVals : List (MirTy × Val)}
    (hVs : adtVariantsV2 enumTy = some vs)
    (hLay : layoutOfTyV2 enumTy = some lay)
    (hVi : Trusted.MirSemantics.getElem? vs vi = some (.struct_ sl fieldTys))
    (hTy : MirTy.beq ty enumTy = true)
    (hArgs : evalArgOperandsV2 bl L m fields = .ok (typedVals, L1, m1))
    (hMatch : typedArgsMatchV2 typedVals fieldTys = true)
    (hChk : checkValV2List (argValues typedVals) fieldTys = true) :
    evalRvalueV2 bl L m ty (.aggregateAdtEnum enumTy vi fields) vt =
      .ok (.adtVal vi (.tuple (argValues typedVals)), L1, m1) := by
  unfold evalRvalueV2; dsimp only; rw [hVs, hLay]; dsimp only; rw [hVi]
  dsimp only; rw [hTy, hArgs]; dsimp only; rw [hMatch, hChk]; rfl

theorem dec_u64 (x : BitVec 64) :
    decodeScalar ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩ =
      Int.ofNat x.toNat := by
  rw [decodeScalar_unsigned_of_lt (w := .isize) (u64_lt_mod x), u64_toNat128]

theorem dec_int_lt (a b : Nat) :
    decide (Int.ofNat a < Int.ofNat b) = decide (a < b) := by
  cases h : decide (a < b) with
  | true =>
    exact decide_eq_true
      ((Anneal.InitLemmas.int_ofNat_lt_iff a b).mpr (of_decide_eq_true h))
  | false =>
    exact decide_eq_false (fun hl =>
      absurd ((Anneal.InitLemmas.int_ofNat_lt_iff a b).mp hl)
        (of_decide_eq_false h))

theorem bin_gt (x y : BitVec 64) :
    evalBinOp .gt (u64v x) (u64v y) =
      .ok (.bool (decide (y.toNat < x.toNat))) := by
  show Except.ok (Val.bool (decide
    (decodeScalar ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩ <
      decodeScalar ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩))) = _
  rw [dec_u64, dec_u64, dec_int_lt]

theorem bin_lt (x y : BitVec 64) :
    evalBinOp .lt (u64v x) (u64v y) =
      .ok (.bool (decide (x.toNat < y.toNat))) := by
  show Except.ok (Val.bool (decide
    (decodeScalar ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩ <
      decodeScalar ⟨.isize, false, BitVec.ofNat 128 y.toNat⟩))) = _
  rw [dec_u64, dec_u64, dec_int_lt]

/-- `usize::is_power_of_two`. -/
theorem core_isPow (m : MemoryState) (a : BitVec 64) :
    execCoreCallOpWithMemOutcome m (.numIsPowerOfTwo .isize)
      [(usizeTy, u64v a)] .bool =
      .ok (.bool (Nat.beq (countOnesFrom
        (truncateBits .isize (BitVec.ofNat 128 a.toNat)).toNat 64) 1)) m :=
  rfl

theorem chk_some_nz8 (a : BitVec 64) (ha : a.toNat ≠ 0) :
    checkValV2 (.adtVal 1 (.tuple [u64v a])) Captured.ty_8 = true := by
  show (checkValV2 (u64v a) nzTy && true) = true
  rw [chk_nz a ha]
  rfl

theorem chk_nz1 (a : BitVec 64) (ha : a.toNat ≠ 0) :
    checkValV2List [u64v a] [nzTy] = true := by
  show (checkValV2 (u64v a) nzTy && true) = true
  rw [chk_nz a ha]
  rfl

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## `RoundingAlignAndPhase::components` (body 1) -/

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
    checkValV2 (.adtVal 1 (.tuple [u64v a])) Captured.ty_8 = true := by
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
      (mkStateV2 (fr 1 8 15 [iv (.tuple [u64v (compAlign e),
        u64v (compPhase e)]), iv (.tuple [u64v e]), .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, un,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead] rd rt ::
        callers) cm m)) :
    wpUntilV2 (PG pd) stop onDone onFault (f + 61)
      (mkStateV2 (fr 1 0 0 [un, iv (.tuple [u64v e]), .dead, .dead, .dead,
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
      (CalleeReturnsV2 (PG pd) 1 dst t stack cm (fun r memD =>
        r = .tuple [u64v (compAlign e), u64v (compPhase e)] ∧ memD = m))
      onDone onFault f
      (mkStateV2 (fr 1 0 0 [un, iv (.tuple [u64v e]), .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, un,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead] (some dst)
        (some t) :: stack) cm m) :=
  ⟨_, comp_run e he hA (some dst) (some t) stack cm m
    (wpUntilV2_stop (fuel := 0) ⟨_, Captured.body_1, _, _, _, m, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩)⟩

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2

/-! ## `util::round_down_to_next_multiple_of_alignment` (body 2) -/

/-- `!(align - 1)` in 64-bit wrapping arithmetic. -/
def rdNot (a : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.xor
    (BitVec.ofNat 64 (a.toNat + (18446744073709551616 - (1 : BitVec 64).toNat))).toNat
    (18446744073709551616 - 1))

/-- The value `round_down_to_next_multiple_of_alignment(n, align)` returns:
`n & !(align - 1)`. -/
def rdVal (n a : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.land n.toNat (rdNot a).toNat)

/-- `round_down_to_next_multiple_of_alignment(n, a)` runs from its entry to
its `return` terminator with `rdVal n a` in `_0`. The `debug_assert!` is
compiled out: its condition is the constant `false`, so the switch on it
skips the assertion. -/
theorem rd_run {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} {f : Nat}
    (n a : BitVec 64) (ha : a.toNat ≠ 0) (rd : Option Place)
    (rt : Option BasicBlockId) (callers : List FrameState)
    (cm : CallerMemory) (m : MemoryState)
    (hK : wpUntilV2 (PG pd) stop onDone onFault f
      (mkStateV2 (fr 2 7 19 [iv (u64v (rdVal n a)), iv (u64v n), iv (u64v a),
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead] rd rt :: callers) cm m)) :
    wpUntilV2 (PG pd) stop onDone onFault (f + 30)
      (mkStateV2 (fr 2 0 0 [un, iv (u64v n), iv (u64v a), .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]
        rd rt :: callers) cm m) := by
  -- bb0
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v a) rfl rfl rfl rfl rfl (chk_nz a ha) rfl rfl
    rfl ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v a)]) (resVal := u64v a)
    rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ a ha) (chk_u64 a) rfl rfl rfl
    rfl ?_
  -- bb1: the compiled-out `debug_assert!`
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := .bool false) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine st_switchB rfl rfl rfl rfl rfl rfl rfl ?_
  -- bb6
  refine st_assign (v := .unit) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine st_goto rfl rfl rfl rfl rfl ?_
  -- bb7: `n & !(align - 1)`
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v a) rfl rfl rfl rfl rfl (chk_u64 a) rfl rfl
    rfl ?_
  refine st_assign rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_sub a 1)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl (rv_unop rfl (un_not _)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v n) rfl rfl rfl rfl rfl (chk_u64 n) rfl rfl
    rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (rdNot a)) rfl rfl rfl rfl rfl (chk_u64 _) rfl
    rfl rfl ?_
  refine st_assign (v := u64v (rdVal n a)) rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_and n (rdNot a)))
    (chk_u64 _) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  exact hK

/-- `round_down_to_next_multiple_of_alignment(n, a)` returns `rdVal n a` and
leaves memory unchanged. -/
theorem rd_summary {pd : DefId} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (n a : BitVec 64) (ha : a.toNat ≠ 0)
    (dst : Place) (t : BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    ∃ f, wpUntilV2 (PG pd)
      (CalleeReturnsV2 (PG pd) 2 dst t stack cm (fun r memD =>
        r = u64v (rdVal n a) ∧ memD = m))
      onDone onFault f
      (mkStateV2 (fr 2 0 0 [un, iv (u64v n), iv (u64v a), .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]
        (some dst) (some t) :: stack) cm m) :=
  ⟨_, rd_run n a ha (some dst) (some t) stack cm m
    (wpUntilV2_stop (fuel := 0) ⟨_, Captured.body_2, _, _, _, m, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩)⟩

/-! ## `RoundingAlignAndPhase::new` (body 3) on Valid Arguments -/

/-- `align | phase`. -/
def newEnc (a p : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.lor a.toNat p.toNat)

/-- `RoundingAlignAndPhase::new(a, p)` runs from its entry to its `return`
terminator with `RoundingAlignAndPhase(a | p)` in `_0`, provided that `a` is
a power of two and `p < a`, so that both `const_assert!`s pass. -/
theorem new_run {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} {f : Nat}
    (a p : BitVec 64) (ha : a.toNat ≠ 0)
    (hPow : Nat.beq (countOnesFrom
      (truncateBits .isize (BitVec.ofNat 128 a.toNat)).toNat 64) 1 = true)
    (hLt : p.toNat < a.toNat) (hEnc : (newEnc a p).toNat ≠ 0)
    (rd : Option Place) (rt : Option BasicBlockId)
    (callers : List FrameState) (cm : CallerMemory) (m : MemoryState)
    (hK : wpUntilV2 (PG pd) stop onDone onFault f
      (mkStateV2 (fr 3 12 9 [iv (.tuple [u64v (newEnc a p)]), iv (u64v a),
        iv (u64v p), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, un, .dead, .dead, un, .dead] rd rt :: callers) cm m)) :
    wpUntilV2 (PG pd) stop onDone onFault (f + 63)
      (mkStateV2 (fr 3 0 0 [un, iv (u64v a), iv (u64v p), .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, .dead, un, .dead]
        rd rt :: callers) cm m) := by
  -- bb0: `align.get()`
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v a) rfl rfl rfl rfl rfl (chk_nz a ha) rfl rfl
    rfl ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v a)]) (resVal := u64v a)
    rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ a ha) (chk_u64 a) rfl rfl rfl
    rfl ?_
  -- bb1: `is_power_of_two`
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_coreCall (typedArgs := [(usizeTy, u64v a)]) (resVal := .bool true)
    rfl rfl rfl rfl rfl rfl rfl ((core_isPow _ a).trans (by rw [hPow]))
    rfl rfl rfl rfl rfl ?_
  -- bb2: the first `const_assert!` passes
  refine st_switchB rfl rfl rfl rfl rfl rfl rfl ?_
  -- bb3
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := .unit) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := .unit) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v p) rfl rfl rfl rfl rfl (chk_u64 p) rfl rfl
    rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v a) rfl rfl rfl rfl rfl (chk_nz a ha) rfl rfl
    rfl ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v a)]) (resVal := u64v a)
    rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ a ha) (chk_u64 a) rfl rfl rfl
    rfl ?_
  -- bb5: `phase < align.get()`; the second `const_assert!` passes
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := .bool true) rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl
      ((bin_lt p a).trans (by rw [decide_eq_true hLt])))
    rfl rfl rfl rfl ?_
  refine st_switchB rfl rfl rfl rfl rfl rfl rfl ?_
  -- bb6
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := .unit) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := .unit) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v a) rfl rfl rfl rfl rfl (chk_nz a ha) rfl rfl
    rfl ?_
  refine st_coreCall (typedArgs := [(nzTy, u64v a)]) (resVal := u64v a)
    rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ a ha) (chk_u64 a) rfl rfl rfl
    rfl ?_
  -- bb8: `align.get() | phase` and `NonZeroUsize::new`
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v p) rfl rfl rfl rfl rfl (chk_u64 p) rfl rfl
    rfl ?_
  refine st_assign (v := u64v (newEnc a p)) rfl rfl rfl rfl
    (rv_binop (by intro h; cases h) rfl rfl (bin_or a p)) (chk_u64 _) rfl
    rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (newEnc a p)) rfl rfl rfl rfl rfl (chk_u64 _)
    rfl rfl rfl ?_
  refine st_coreCall (typedArgs := [(usizeTy, u64v (newEnc a p))])
    (resVal := .adtVal 1 (.tuple [u64v (newEnc a p)]))
    rfl rfl rfl rfl rfl rfl rfl (core_nzNew _ _ hEnc _ _ rfl rfl)
    (chk_some_nz8 _ hEnc) rfl rfl rfl rfl ?_
  -- bb9: the `Some` arm
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine st_switch rfl rfl rfl rfl rfl rfl rfl ?_
  -- bb12: `Self(encoded)`
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (newEnc a p)) rfl rfl rfl rfl rfl
    (chk_nz _ hEnc) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_assign (v := u64v (newEnc a p)) rfl rfl rfl rfl rfl
    (chk_nz _ hEnc) rfl rfl rfl ?_
  refine st_assign (v := .tuple [u64v (newEnc a p)]) rfl rfl rfl rfl
    (rv_struct (typedVals := [(nzTy, u64v (newEnc a p))]) rfl rfl rfl
      (chk_nz1 _ hEnc))
    (chk_rap _ hEnc) rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  refine st_stmt rfl rfl rfl rfl ?_
  exact hK

/-- `RoundingAlignAndPhase::new(a, p)`, for a power of two `a` and `p < a`,
returns `RoundingAlignAndPhase(a | p)` and leaves memory unchanged. -/
theorem new_summary {pd : DefId} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop}
    (a p : BitVec 64) (ha : a.toNat ≠ 0)
    (hPow : Nat.beq (countOnesFrom
      (truncateBits .isize (BitVec.ofNat 128 a.toNat)).toNat 64) 1 = true)
    (hLt : p.toNat < a.toNat) (hEnc : (newEnc a p).toNat ≠ 0)
    (dst : Place) (t : BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    ∃ f, wpUntilV2 (PG pd)
      (CalleeReturnsV2 (PG pd) 3 dst t stack cm (fun r memD =>
        r = .tuple [u64v (newEnc a p)] ∧ memD = m))
      onDone onFault f
      (mkStateV2 (fr 3 0 0 [un, iv (u64v a), iv (u64v p), .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
        .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, .dead, un, .dead]
        (some dst) (some t) :: stack) cm m) :=
  ⟨_, new_run a p ha hPow hLt hEnc (some dst) (some t) stack cm m
    (wpUntilV2_stop (fuel := 0) ⟨_, Captured.body_3, _, _, _, m, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩)⟩

/-! ## `TrailingSliceLayout::advance` (body 0) -/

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

/-- The `TrailingSliceLayout` value with the given fields. -/
abbrev tslV (off es sb e : BitVec 64) : Val :=
  .tuple [u64v off, u64v es, u64v sb, .tuple [u64v e]]

theorem chk_tslL (off es sb e : BitVec 64) (he : e.toNat ≠ 0) :
    checkValV2List [u64v off, u64v es, u64v sb, .tuple [u64v e]]
      [usizeTy, usizeTy, usizeTy, Captured.ty_0] = true := by
  show (checkValV2 (u64v off) usizeTy && (checkValV2 (u64v es) usizeTy &&
    (checkValV2 (u64v sb) usizeTy &&
      (checkValV2 (.tuple [u64v e]) Captured.ty_0 && true)))) = true
  rw [chk_u64 off, chk_u64 es, chk_u64 sb, chk_rap e he]
  rfl

theorem chk_tsl (off es sb e : BitVec 64) (he : e.toNat ≠ 0) :
    checkValV2 (tslV off es sb e) Captured.ty_2 = true :=
  chk_tslL off es sb e he

theorem chk_tsl1 (off es sb e : BitVec 64) (he : e.toNat ≠ 0) :
    checkValV2List [tslV off es sb e] [Captured.ty_2] = true := by
  show (checkValV2 (tslV off es sb e) Captured.ty_2 && true) = true
  rw [chk_tsl off es sb e he]
  rfl

theorem chk_some_tsl (off es sb e : BitVec 64) (he : e.toNat ≠ 0) :
    checkValV2 (.adtVal 1 (.tuple [tslV off es sb e])) Captured.ty_4 =
      true := by
  show (checkValV2 (tslV off es sb e) Captured.ty_2 && true) = true
  rw [chk_tsl off es sb e he]
  rfl

theorem chk_args_rap (e : BitVec 64) (he : e.toNat ≠ 0) :
    checkArgsMatchV2 [.tuple [u64v e]] [Captured.ty_0] = true := by
  show (checkValV2 (.tuple [u64v e]) Captured.ty_0 && true) = true
  rw [chk_rap e he]
  rfl

theorem chk_args_rd (n a : BitVec 64) (ha : a.toNat ≠ 0) :
    checkArgsMatchV2 [u64v n, u64v a] [usizeTy, nzTy] = true := by
  show (checkValV2 (u64v n) usizeTy && (checkValV2 (u64v a) nzTy && true)) =
    true
  rw [chk_u64 n, chk_nz a ha]
  rfl

theorem chk_args_new (a p : BitVec 64) (ha : a.toNat ≠ 0) :
    checkArgsMatchV2 [u64v a, u64v p] [nzTy, usizeTy] = true := by
  show (checkValV2 (u64v a) nzTy && (checkValV2 (u64v p) usizeTy && true)) =
    true
  rw [chk_nz a ha, chk_u64 p]
  rfl

/-- `align_mask = size_align - 1`. -/
noncomputable def advMask (e : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64
    ((compAlign e).toNat + (18446744073709551616 - (1 : BitVec 64).toNat))

/-- `usize::MAX - self.size_base`. -/
def advCap (sb : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((18446744073709551615 : BitVec 64).toNat +
    (18446744073709551616 - sb.toNat))

/-- `phase_capacity = (usize::MAX - self.size_base) | align_mask`. -/
noncomputable def advPCap (sb e : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.lor (advCap sb).toNat (advMask e).toNat)

/-- `max_advance = phase_capacity - size_phase`. -/
noncomputable def advMax (sb e : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64
    ((advPCap sb e).toNat + (18446744073709551616 - (compPhase e).toNat))

/-- `advanced_phase = size_phase + bytes`. -/
noncomputable def advSum (e bt : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((compPhase e).toNat + bt.toNat)

/-- `normalized_phase = advanced_phase & align_mask`. -/
noncomputable def advNorm (e bt : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.land (advSum e bt).toNat (advMask e).toNat)

/-- `whole_bytes = round_down(advanced_phase, size_align)`. -/
noncomputable abbrev advWhole (e bt : BitVec 64) : BitVec 64 :=
  rdVal (advSum e bt) (compAlign e)

/-- `size_base = self.size_base + whole_bytes`. -/
noncomputable def advBase (sb e bt : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (sb.toNat + (advWhole e bt).toNat)

/-- The encoding `size_align | normalized_phase` that
`RoundingAlignAndPhase::new` returns. -/
noncomputable abbrev advEnc (e bt : BitVec 64) : BitVec 64 :=
  newEnc (compAlign e) (advNorm e bt)

/-- The locals of `advance` on entry. -/
abbrev advInit (off es sb e bt ns : BitVec 64) : List LocalSlot :=
  [un, iv (tslV off es sb e), iv (u64v bt), iv (u64v ns), .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead]

/-- The locals of `advance` before its `bytes > max_advance` switch, where
`bv` is the comparison. -/
noncomputable abbrev advMid (off es sb e bt ns : BitVec 64) (bv : Bool) : List LocalSlot :=
  [un, iv (tslV off es sb e), iv (u64v bt), iv (u64v ns),
    iv (u64v (compAlign e)), iv (u64v (compPhase e)), .dead, .dead,
    iv (u64v (advMask e)), .dead, .dead, iv (u64v (advPCap sb e)), .dead,
    .dead, .dead, iv (u64v (advMax sb e)), .dead, .dead, iv .unit,
    iv (.bool bv),
    un, un, un, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]

/-- The locals of `advance` at its `return`, with `ret` in `_0`. -/
abbrev advFinal (ret : Val) (off es sb e bt ns : BitVec 64) :
    List LocalSlot :=
  [iv ret, iv (tslV off es sb e), iv (u64v bt), iv (u64v ns), .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead]

/-- `advance` runs from its entry to its `bytes > max_advance` switch,
calling `components` through its summary. -/
theorem adv_prefix {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (off es sb e bt ns : BitVec 64)
    (he : e.toNat ≠ 0) (hA : (compAlign e).toNat ≠ 0) (rd : Option Place)
    (rt : Option BasicBlockId) (callers : List FrameState)
    (cm : CallerMemory) (m : MemoryState)
    (hK : ∃ f, wpUntilV2 (PG pd) stop onDone onFault f
      (mkStateV2 (fr 0 2 29 (advMid off es sb e bt ns
        (decide ((advMax sb e).toNat < bt.toNat))) rd rt :: callers) cm m)) :
    ∃ F, wpUntilV2 (PG pd) stop onDone onFault F
      (mkStateV2 (fr 0 0 0 (advInit off es sb e bt ns) rd rt :: callers) cm
        m) := by
  -- bb0: `self.size_rounding_align_and_phase.components()`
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
  subst memD
  refine ⟨_, _, wr_local (chk_nz_pair _ _ hA) rfl rfl, ?_⟩
  refine ex_seg (s' := ?sB) 41 (fun fuel hk => ?segB) ?restB
  case segB =>
    -- bb1: destructure `(size_align, size_phase)`; `size_align.get()`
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
    refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
      (chk_nz _ hA) rfl rfl rfl ?_
    refine st_coreCall (typedArgs := [(nzTy, u64v (compAlign e))])
      (resVal := u64v (compAlign e))
      rfl rfl rfl rfl rfl rfl rfl (core_nzGet _ _ hA) (chk_u64 _) rfl rfl rfl
      rfl ?_
    -- bb2: `align_mask`, `phase_capacity`, `max_advance`, `bytes > max_advance`
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (advMask e)) rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl (bin_sub (compAlign e) 1))
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v sb) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
      rfl ?_
    refine st_assign (v := u64v (advCap sb)) rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl
        (bin_sub 18446744073709551615 sb))
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (advMask e)) rfl rfl rfl rfl rfl (chk_u64 _)
      rfl rfl rfl ?_
    refine st_assign (v := u64v (advPCap sb e)) rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl (bin_or (advCap sb) (advMask e)))
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (advPCap sb e)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    refine st_assign (v := u64v (advMax sb e)) rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl
        (bin_sub (advPCap sb e) (compPhase e)))
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v bt) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
      rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (advMax sb e)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    refine st_assign (v := .bool (decide ((advMax sb e).toNat < bt.toNat)))
      rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl (bin_gt bt (advMax sb e)))
      rfl rfl rfl rfl ?_
    exact hk
  exact hK

/-- When `bytes > max_advance`, `advance` returns `None`. -/
theorem adv_none_run {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (off es sb e bt ns : BitVec 64)
    (he : e.toNat ≠ 0) (hA : (compAlign e).toNat ≠ 0)
    (hGt : (advMax sb e).toNat < bt.toNat) (rd : Option Place)
    (rt : Option BasicBlockId) (callers : List FrameState)
    (cm : CallerMemory) (m : MemoryState)
    (hK : ∃ f, wpUntilV2 (PG pd) stop onDone onFault f
      (mkStateV2 (fr 0 7 0 (advFinal (.adtVal 0 (.tuple []))
        off es sb e bt ns) rd rt :: callers) cm m)) :
    ∃ F, wpUntilV2 (PG pd) stop onDone onFault F
      (mkStateV2 (fr 0 0 0 (advInit off es sb e bt ns) rd rt :: callers) cm
        m) := by
  refine adv_prefix off es sb e bt ns he hA rd rt callers cm m ?_
  rw [decide_eq_true hGt]
  refine ex_seg (s' := ?sA) 12 (fun fuel hk => ?segA) ?restA
  case segA =>
    -- bb2: `bytes > max_advance`
    refine st_switchB rfl rfl rfl rfl rfl rfl rfl ?_
    -- bb3: `return None`
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := .adtVal 0 (.tuple [])) rfl rfl rfl rfl
      (rv_enum (typedVals := []) rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_goto rfl rfl rfl rfl rfl ?_
    exact hk
  exact hK

/-- When `bytes <= max_advance`, `advance` returns `Some` of the advanced
layout, calling `round_down_to_next_multiple_of_alignment` and
`RoundingAlignAndPhase::new` through their summaries. -/
theorem adv_some_run {pd : DefId} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (off es sb e bt ns : BitVec 64)
    (he : e.toNat ≠ 0) (hA : (compAlign e).toNat ≠ 0)
    (hLe : ¬ (advMax sb e).toNat < bt.toNat)
    (hPow : Nat.beq (countOnesFrom
      (truncateBits .isize (BitVec.ofNat 128 (compAlign e).toNat)).toNat 64)
        1 = true)
    (hNLt : (advNorm e bt).toNat < (compAlign e).toNat)
    (hEnc : (advEnc e bt).toNat ≠ 0) (rd : Option Place)
    (rt : Option BasicBlockId) (callers : List FrameState)
    (cm : CallerMemory) (m : MemoryState)
    (hK : ∃ f, wpUntilV2 (PG pd) stop onDone onFault f
      (mkStateV2 (fr 0 7 0 (advFinal
        (.adtVal 1 (.tuple [tslV off ns (advBase sb e bt) (advEnc e bt)]))
        off es sb e bt ns) rd rt :: callers) cm m)) :
    ∃ F, wpUntilV2 (PG pd) stop onDone onFault F
      (mkStateV2 (fr 0 0 0 (advInit off es sb e bt ns) rd rt :: callers) cm
        m) := by
  refine adv_prefix off es sb e bt ns he hA rd rt callers cm m ?_
  rw [decide_eq_false hLe]
  refine ex_seg (s' := ?sA) 27 (fun fuel hk => ?segA) ?restA
  case segA =>
    -- bb2: `bytes > max_advance` is false
    refine st_switchB rfl rfl rfl rfl rfl rfl rfl ?_
    -- bb4: `advanced_phase`, `normalized_phase`, and the arguments of
    -- `round_down_to_next_multiple_of_alignment`
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := .unit) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (compPhase e)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v bt) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
      rfl ?_
    refine st_assign (v := u64v (advSum e bt)) rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl (bin_add (compPhase e) bt))
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (advSum e bt)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (advMask e)) rfl rfl rfl rfl rfl (chk_u64 _)
      rfl rfl rfl ?_
    refine st_assign (v := u64v (advNorm e bt)) rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl
        (bin_and (advSum e bt) (advMask e)))
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (advSum e bt)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
      (chk_nz _ hA) rfl rfl rfl ?_
    exact hk
  refine st_call
    (R := fun r memD => r = u64v (advWhole e bt) ∧ memD = m)
    (typedArgs := [(usizeTy, u64v (advSum e bt)), (nzTy, u64v (compAlign e))])
    rfl rfl rfl rfl rfl (fun c h => by cases h) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (fun h => by cases h) rfl (chk_args_rd _ _ hA) rfl rfl rfl rfl
    (rd_summary _ _ hA _ _ _ _ _) ?_
  intro r memD hR
  obtain ⟨hr, hm⟩ := hR
  subst hr
  subst memD
  refine ⟨_, _, wr_local (chk_u64 _) rfl rfl, ?_⟩
  refine ex_seg (s' := ?sB) 22 (fun fuel hk => ?segB) ?restB
  case segB =>
    -- bb5: the new `size_base` and the arguments of
    -- `RoundingAlignAndPhase::new`
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v sb) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
      rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (advWhole e bt)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    refine st_assign (v := u64v (advBase sb e bt)) rfl rfl rfl rfl
      (rv_binop (by intro h; cases h) rfl rfl (bin_add sb (advWhole e bt)))
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v off) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
      rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v ns) rfl rfl rfl rfl rfl (chk_u64 _) rfl rfl
      rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (advBase sb e bt)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (compAlign e)) rfl rfl rfl rfl rfl
      (chk_nz _ hA) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := u64v (advNorm e bt)) rfl rfl rfl rfl rfl
      (chk_u64 _) rfl rfl rfl ?_
    exact hk
  refine st_call
    (R := fun r memD => r = .tuple [u64v (advEnc e bt)] ∧ memD = m)
    (typedArgs := [(nzTy, u64v (compAlign e)), (usizeTy, u64v (advNorm e bt))])
    rfl rfl rfl rfl rfl (fun c h => by cases h) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (fun h => by cases h) rfl (chk_args_new _ _ hA) rfl rfl rfl
    rfl (new_summary _ _ hA hPow hNLt hEnc _ _ _ _ _) ?_
  intro r memD hR
  obtain ⟨hr, hm⟩ := hR
  subst hr
  subst memD
  refine ⟨_, _, wr_local (chk_rap _ hEnc) rfl rfl, ?_⟩
  refine ex_seg (s' := ?sC) 19 (fun fuel hk => ?segC) ?restC
  case segC =>
    -- bb6: `Some(Self { .. })`
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign (v := tslV off ns (advBase sb e bt) (advEnc e bt))
      rfl rfl rfl rfl
      (rv_struct (typedVals := [(usizeTy, u64v off), (usizeTy, u64v ns),
        (usizeTy, u64v (advBase sb e bt)),
        (Captured.ty_0, .tuple [u64v (advEnc e bt)])]) rfl rfl rfl
        (chk_tslL _ _ _ _ hEnc))
      (chk_tsl _ _ _ _ hEnc) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
    refine st_assign
      (v := .adtVal 1 (.tuple [tslV off ns (advBase sb e bt) (advEnc e bt)]))
      rfl rfl rfl rfl
      (rv_enum (typedVals := [(Captured.ty_2,
        tslV off ns (advBase sb e bt) (advEnc e bt))]) rfl rfl rfl rfl rfl rfl
        (chk_tsl1 _ _ _ _ hEnc))
      (chk_some_tsl _ _ _ _ hEnc) rfl rfl rfl ?_
    refine st_stmt rfl rfl rfl rfl ?_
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

end

section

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

private theorem returnsExactly_of_runsV2 {defId : DefId} {q : Query}
    {s₀ : State} {out : TerminalOut}
    (hInit : initStateV2 (entryProgForBody Captured.program defId) q = .ok s₀)
    (hRuns : RunsV2 (entryProgForBody Captured.program defId) (fun o => o = out) s₀) :
    WellFormedV2 (entryProgForBody Captured.program defId) q ∧
    Spec.returnsExactly Captured.program defId q out := by
  have hWb := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hWb.1, hWb.2, hWb.1, fun o hBeh => ?_⟩
  exact behaviorV2_eq_of_runsV2 hInit hRuns hBeh

private theorem bool_and_true_inv {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

/-! ## Power-of-Two & Bitwise-OR Arithmetic -/

private theorem countOnesFrom_succ_eq (bits k : Nat) :
    countOnesFrom bits (k + 1) =
      bits % 2 + countOnesFrom (bits / 2) k := by
  change Nat.land bits 1 + countOnesFrom (bits >>> 1) k = _
  rw [Anneal.NatBitwise.land_two_pow_sub_one_eq_mod bits 1,
      Nat.shiftRight_eq_div_pow bits 1]
  rfl

private theorem countOnesFrom_zero : ∀ k : Nat, countOnesFrom 0 k = 0
  | 0 => rfl
  | k + 1 => by
    rw [countOnesFrom_succ_eq, Nat.zero_mod, Nat.zero_div, countOnesFrom_zero k]

private theorem countOnesFrom_one (k : Nat) : countOnesFrom 1 (k + 1) = 1 := by
  rw [countOnesFrom_succ_eq]
  change 1 + countOnesFrom 0 k = 1
  rw [countOnesFrom_zero k]

private theorem nat_div_two_lt_pow {n k : Nat} (hn : n < 2 ^ (k + 1)) :
    n / 2 < 2 ^ k := by
  cases Nat.lt_or_ge (n / 2) (2 ^ k) with
  | inl hlt => exact hlt
  | inr hge =>
    have hmul : 2 * 2 ^ k ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 hge
    have hle : 2 * (n / 2) ≤ n := by
      have h0 : 2 * (n / 2) ≤ 2 * (n / 2) + n % 2 := Nat.le_add_right _ _
      rw [Nat.div_add_mod] at h0
      exact h0
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hn
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hmul hle) hn)

private theorem countOnesFrom_eq_zero_imp_zero :
    ∀ (k n : Nat), n < 2 ^ k → countOnesFrom n k = 0 → n = 0
  | 0, n, hn, _ => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
  | k + 1, n, hn, hC => by
    rw [countOnesFrom_succ_eq] at hC
    have hMod : n % 2 = 0 := (Nat.eq_zero_of_add_eq_zero hC).1
    have hRec : countOnesFrom (n / 2) k = 0 := (Nat.eq_zero_of_add_eq_zero hC).2
    have hDiv : n / 2 = 0 :=
      countOnesFrom_eq_zero_imp_zero k (n / 2) (nat_div_two_lt_pow hn) hRec
    have hSplit := Nat.div_add_mod n 2
    rw [hDiv, hMod] at hSplit
    exact hSplit.symm

private theorem countOnesFrom_two_pow :
    ∀ {k j : Nat}, j < k → countOnesFrom (2 ^ j) k = 1
  | 0, _, h => nomatch h
  | k + 1, 0, _ => countOnesFrom_one k
  | k + 1, j + 1, h => by
    rw [countOnesFrom_succ_eq, Nat.pow_succ, Nat.mul_mod_left,
        Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.zero_add]
    exact countOnesFrom_two_pow (Nat.lt_of_succ_lt_succ h)

private theorem countOnesFrom_eq_one_imp_pow2 :
    ∀ (k n : Nat), n < 2 ^ k → countOnesFrom n k = 1 →
      ∃ j : Nat, j < k ∧ n = 2 ^ j
  | 0, _, _, hC => by cases hC
  | k + 1, n, hn, hC => by
    rw [countOnesFrom_succ_eq] at hC
    have hModLt : n % 2 < 2 := Nat.mod_lt n (by decide : 0 < 2)
    cases hm : n % 2 with
    | zero =>
      rw [hm, Nat.zero_add] at hC
      let ⟨j, hjLt, hDiv⟩ :=
        countOnesFrom_eq_one_imp_pow2 k (n / 2) (nat_div_two_lt_pow hn) hC
      refine ⟨j + 1, Nat.succ_lt_succ hjLt, ?_⟩
      have hSplit := Nat.div_add_mod n 2
      rw [hDiv, hm, Nat.add_zero, Nat.mul_comm, ← Nat.pow_succ] at hSplit
      exact hSplit.symm
    | succ r =>
      cases r with
      | zero =>
        rw [hm] at hC
        have hRec : countOnesFrom (n / 2) k = 0 := by
          have h1 : 1 + countOnesFrom (n / 2) k = 1 + 0 := hC
          exact Nat.add_left_cancel h1
        have hDiv : n / 2 = 0 :=
          countOnesFrom_eq_zero_imp_zero k (n / 2) (nat_div_two_lt_pow hn) hRec
        refine ⟨0, Nat.zero_lt_succ k, ?_⟩
        have hSplit := Nat.div_add_mod n 2
        rw [hDiv, hm] at hSplit
        exact hSplit.symm
      | succ m =>
        rw [hm] at hModLt
        exact False.elim (Nat.not_lt_zero m
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hModLt)))

private theorem countOnesFrom_64_beq_one_iff {n : Nat} (hn : n < Nat.pow 2 64) :
    Nat.beq (countOnesFrom n 64) 1 = true ↔ Spec.isPowerOfTwoUsize n := by
  constructor
  · intro hBeq
    exact countOnesFrom_eq_one_imp_pow2 64 n hn (Nat.eq_of_beq_eq_true hBeq)
  · intro ⟨j, hjLt, hEq⟩
    rw [hEq]
    change Nat.beq (countOnesFrom (2 ^ j) 64) 1 = true
    rw [countOnesFrom_two_pow hjLt]
    rfl

private theorem lor_pow2_eq_add {k phase : Nat} (hPh : phase < Nat.pow 2 k) :
    Nat.lor (Nat.pow 2 k) phase = Nat.pow 2 k + phase := by
  have hLand : Nat.land (Nat.pow 2 k) phase = 0 := by
    apply Anneal.NatBitwise.eq_of_testBit_eq
    intro i
    rw [Anneal.NatBitwise.testBit_land, Anneal.NatBitwise.zero_testBit,
        Anneal.NatBitwise.testBit_two_pow]
    cases hEq : decide (k = i) with
    | false => rw [Bool.false_and]
    | true =>
      have hi : k = i := of_decide_eq_true hEq
      subst hi
      rw [Anneal.NatBitwise.testBit_eq_false_of_lt hPh, Bool.and_false]
  have hSum := Anneal.NatBitwise.lor_add_land (Nat.pow 2 k) phase
  rw [hLand, Nat.add_zero] at hSum
  exact hSum

private theorem pow2_add_lt_64 {k phase : Nat} (hk : k < 64)
    (hPh : phase < Nat.pow 2 k) :
    Nat.pow 2 k + phase < Nat.pow 2 64 := by
  have h1 : 2 ^ k + phase < 2 ^ k + 2 ^ k :=
    Nat.add_lt_add_left hPh _
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
    rw [← Nat.mul_two, ← Nat.pow_succ]
  have h3 : 2 ^ (k + 1) ≤ 2 ^ 64 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le h1 h3

private theorem nat_beq_zero_false_of_pos {n : Nat} (h : 0 < n) :
    Nat.beq n 0 = false := by
  cases n with
  | zero => cases h
  | succ _ => rfl

private theorem decide_int_ofNat_lt_true {a b : Nat} (h : a < b) :
    decide (Int.ofNat a < Int.ofNat b) = true :=
  decide_eq_true ((Anneal.InitLemmas.int_ofNat_lt_iff a b).mpr h)

private theorem decide_int_ofNat_lt_false {a b : Nat} (h : b ≤ a) :
    decide (Int.ofNat a < Int.ofNat b) = false :=
  decide_eq_false (fun hLt =>
    Nat.not_lt_of_ge h ((Anneal.InitLemmas.int_ofNat_lt_iff a b).mp hLt))

/-! ## Scalar & ADT Entry Inversion Helpers -/

private theorem checkValV2_of_checkVal_int {sv : ScalarVal} {w : IntWidth} {s : Bool}
    (h : checkVal (.scalar sv) (.int w s) = true) :
    checkValV2 (.scalar sv) (.int w s) = true := h

private theorem checkVal_usize_inv {v : Val}
    (h : checkValV2 v (.int .isize false) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨.isize, false, bits⟩ ∧
      truncateBits .isize bits = bits ∧
      bits.toNat < Nat.pow 2 64 ∧
      checkVal (.scalar ⟨.isize, false, bits⟩) (.int .isize false) = true := by
  cases v with
  | scalar sv =>
    have hInt : checkVal (.scalar sv) (.int .isize false) = true := h
    let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp hInt
    injection hEq with hSv
    subst hSv
    have hLt : bits.toNat < Nat.pow 2 64 := by
      rw [← hTrunc, toNat_truncateBits]
      exact Nat.mod_lt _ (intWidth_modulus_pos .isize)
    exact ⟨bits, rfl, hTrunc, hLt, hInt⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem checkVal_nonZeroUsize_inv {v : Val}
    (h : checkValV2 v (.nonZero .isize false) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨.isize, false, bits⟩ ∧
      truncateBits .isize bits = bits ∧
      bits.toNat < Nat.pow 2 64 ∧
      Nat.beq bits.toNat 0 = false ∧
      checkVal (.scalar ⟨.isize, false, bits⟩) (.int .isize false) = true ∧
      checkValV2 (.scalar ⟨.isize, false, bits⟩) (.nonZero .isize false) = true := by
  cases v with
  | scalar sv =>
    have hSplit :
        (checkVal (.scalar sv) (.int .isize false) &&
          !Nat.beq sv.bits.toNat 0) = true := h
    let ⟨hInt, hNotZero⟩ := bool_and_true_inv hSplit
    let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp hInt
    injection hEq with hSv
    subst hSv
    have hNz : Nat.beq bits.toNat 0 = false := by
      cases hb : Nat.beq bits.toNat 0 with
      | false => rfl
      | true => rw [hb] at hNotZero; cases hNotZero
    have hLt : bits.toNat < Nat.pow 2 64 := by
      rw [← hTrunc, toNat_truncateBits]
      exact Nat.mod_lt _ (intWidth_modulus_pos .isize)
    exact ⟨bits, rfl, hTrunc, hLt, hNz, hInt, h⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem new_args_inv {q : Query}
    (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    ∃ alignBits phaseBits : BitVec 128,
      q.args = [.scalar ⟨.isize, false, alignBits⟩,
                .scalar ⟨.isize, false, phaseBits⟩] ∧
      truncateBits .isize alignBits = alignBits ∧
      alignBits.toNat < Nat.pow 2 64 ∧
      Nat.beq alignBits.toNat 0 = false ∧
      checkVal (.scalar ⟨.isize, false, alignBits⟩) (.int .isize false) = true ∧
      checkValV2 (.scalar ⟨.isize, false, alignBits⟩) (.nonZero .isize false) = true ∧
      truncateBits .isize phaseBits = phaseBits ∧
      phaseBits.toNat < Nat.pow 2 64 ∧
      checkVal (.scalar ⟨.isize, false, phaseBits⟩) (.int .isize false) = true := by
  have hMatch :
      checkArgsMatchV2 q.args [.nonZero .isize false, .int .isize false] = true :=
    hValid.2.1
  cases hQ : q.args with
  | nil => rw [hQ] at hMatch; cases hMatch
  | cons a0 rest =>
    rw [hQ] at hMatch
    dsimp only [checkArgsMatchV2] at hMatch
    let ⟨h0, hRest⟩ := bool_and_true_inv hMatch
    let ⟨a1, hR, h1⟩ := checkArgsMatchV2_singleton_inv hRest
    let ⟨ab, hA0, hATr, hALt, hANz, hAInt, hANzChk⟩ := checkVal_nonZeroUsize_inv h0
    let ⟨pb, hA1, hPTr, hPLt, hPInt⟩ := checkVal_usize_inv h1
    subst hR hA0 hA1
    exact ⟨ab, pb, rfl, hATr, hALt, hANz, hAInt, hANzChk, hPTr, hPLt, hPInt⟩

/-! ## Core-Call Contract Evaluation Helpers -/

private theorem execCoreCall_nonZeroGet_usize (m : MemoryState) (sv : ScalarVal)
    (hNz : checkValV2 (.scalar sv) (.nonZero .isize false) = true) :
    execCoreCallWithMemOutcome m (.nonZeroGet .isize false)
      [(.nonZero .isize false, .scalar sv)] (.int .isize false) =
      .ok (.scalar sv) m := by
  change (match (if !checkValV2 (.scalar sv) (.nonZero .isize false) then
      Except.error FaultKind.undefined
    else Except.ok (Val.scalar sv, m)) with
    | Except.ok (v, m') => CoreCallOutcome.ok v m'
    | Except.error k => CoreCallOutcome.fault k) = _
  rw [hNz]
  rfl

private theorem execCoreCall_numIsPowerOfTwo_usize (m : MemoryState)
    (bits : BitVec 128) (hTrunc : truncateBits .isize bits = bits) :
    execCoreCallWithMemOutcome m (.numIsPowerOfTwo .isize)
      [(.int .isize false, .scalar ⟨.isize, false, bits⟩)] .bool =
      .ok (.bool (Nat.beq (countOnesFrom bits.toNat 64) 1)) m := by
  change CoreCallOutcome.ok
    (.bool (Nat.beq (countOnesFrom (truncateBits .isize bits).toNat 64) 1)) m = _
  rw [hTrunc]

private theorem execCoreCall_nonZeroNew_usize_some (m : MemoryState) (sv : ScalarVal)
    (hInt : checkVal (.scalar sv) (.int .isize false) = true)
    (hNz : Nat.beq sv.bits.toNat 0 = false) :
    execCoreCallWithMemOutcome m (.nonZeroNew .isize false)
      [(.int .isize false, .scalar sv)] Captured.ty_8 =
      .ok (.adtVal 1 (.tuple [.scalar sv])) m := by
  change (match (if !checkVal (.scalar sv) (.int .isize false) then
      Except.error FaultKind.undefined
    else if Nat.beq sv.bits.toNat 0 = true then
      Except.ok (Val.adtVal 0 (.tuple []), m)
    else
      Except.ok (Val.adtVal 1 (.tuple [.scalar sv]), m)) with
    | Except.ok (v, m') => CoreCallOutcome.ok v m'
    | Except.error k => CoreCallOutcome.fault k) = _
  rw [hInt, hNz]
  rfl

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise

/-! ## Values of `round_down` and `advance`

`rdVal_land` and `rdVal_eq` evaluate `round_down_to_next_multiple_of_alignment`,
the latter for a power-of-two alignment `2^k` by the bitwise argument of unit
`62_util_layout_alignment_math`. For an encoding `e = 2^k + p` with `p < 2^k`,
the `adv*_eq` lemmas evaluate each `usize` value that `advance` computes over
the natural numbers. The key step is `advPCap_eq`: with `A = 2^k`,

```text
(usize::MAX - size_base) | (A - 1) = usize::MAX - round_down(size_base, A)
```

so that `bytes > max_advance` exactly when the advanced size offset
`round_down(size_base, A) + p + bytes` does not fit in `usize`. -/

theorem ofNat64_toNat_of_lt {x : Nat} (h : x < 18446744073709551616) :
    (BitVec.ofNat 64 x).toNat = x :=
  Nat.mod_eq_of_lt h

/-- An encoding `2^k + p` that fits in `usize` has `k < 64`. -/
theorem lt_64_of_pow_lt {k : Nat} (h : Nat.pow 2 k < 18446744073709551616) :
    k < 64 :=
  Nat.lt_of_not_le (fun hle =>
    Nat.lt_irrefl (Nat.pow 2 64) (Nat.lt_of_le_of_lt (p2_le hle) h))

theorem shiftRight_eq_div_pow2 (x : Nat) :
    ∀ n : Nat, Nat.shiftRight x n = x / Nat.pow 2 n
  | 0 => by
    change x = x / 1
    exact (Nat.div_one x).symm
  | n + 1 => by
    have hStep : Nat.shiftRight x (n + 1) = Nat.shiftRight x n / 2 := rfl
    rw [hStep, shiftRight_eq_div_pow2 x n, Nat.div_div_eq_div_mul,
        Anneal.InitLemmas.nat_pow_succ]

theorem shiftLeft_eq_mul_pow2 :
    ∀ n a : Nat, Nat.shiftLeft a n = a * Nat.pow 2 n
  | 0, a => by
    change a = a * 1
    exact (Nat.mul_one a).symm
  | n + 1, a => by
    have hStep : Nat.shiftLeft a (n + 1) = Nat.shiftLeft (2 * a) n := rfl
    rw [hStep, shiftLeft_eq_mul_pow2 n (2 * a), Anneal.InitLemmas.nat_pow_succ,
        Nat.mul_comm 2 a, Nat.mul_assoc, Nat.mul_comm 2 (Nat.pow 2 n)]

/-- `2^64 = 2^k * 2^(64 - k)` for `k ≤ 64`. -/
theorem modulus_split {k : Nat} (hk : k ≤ 64) :
    (18446744073709551616 : Nat) = Nat.pow 2 k * Nat.pow 2 (64 - k) := by
  have hPow := Anneal.InitLemmas.nat_pow_add 2 k (64 - k)
  rw [Nat.add_sub_of_le hk] at hPow
  exact hPow

/-- Bit `i` of the 64-bit mask `!(2^k - 1) = 2^64 - 2^k` is set exactly when
`k ≤ i < 64`. -/
theorem testBit_hiMask {k : Nat} (hk : k ≤ 64) (i : Nat) :
    Nat.testBit (18446744073709551616 - Nat.pow 2 k) i =
      (decide (k ≤ i) && decide (i < 64)) := by
  have hEq : 18446744073709551616 - Nat.pow 2 k =
      Nat.shiftLeft (Nat.pow 2 (64 - k) - 1) k := by
    rw [shiftLeft_eq_mul_pow2, Nat.sub_one_mul, modulus_split hk,
        Nat.mul_comm (Nat.pow 2 k)]
  rw [hEq, testBit_shiftLeft, testBit_two_pow_sub_one]
  cases Nat.lt_or_ge i k with
  | inl hLt =>
    rw [decide_eq_false (Nat.not_le_of_gt hLt), Bool.false_and, Bool.false_and]
  | inr hGe =>
    cases Nat.lt_or_ge i 64 with
    | inl h64 =>
      rw [decide_eq_true (by omega : i - k < 64 - k), decide_eq_true h64]
    | inr h64 =>
      rw [decide_eq_false (by omega : ¬ i - k < 64 - k),
          decide_eq_false (Nat.not_lt_of_ge h64)]

/-- `n & !(2^k - 1)` on a 64-bit `usize` is `n / 2^k * 2^k`. -/
theorem land_hiMask {n k : Nat} (hn : n < 18446744073709551616) (hk : k ≤ 64) :
    Nat.land n (18446744073709551616 - Nat.pow 2 k) =
      n / Nat.pow 2 k * Nat.pow 2 k := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_land, testBit_hiMask hk, ← shiftLeft_eq_mul_pow2,
      testBit_shiftLeft, ← shiftRight_eq_div_pow2, testBit_shiftRight]
  cases Nat.lt_or_ge i k with
  | inl hLt =>
    rw [decide_eq_false (Nat.not_le_of_gt hLt), Bool.false_and, Bool.false_and,
        Bool.and_false]
  | inr hGe =>
    rw [decide_eq_true hGe, Bool.true_and, Bool.true_and, Nat.sub_add_cancel hGe]
    cases Nat.lt_or_ge i 64 with
    | inl h64 => rw [decide_eq_true h64, Bool.and_true]
    | inr h64 =>
      have hnPow : n < Nat.pow 2 i := Nat.lt_of_lt_of_le hn (p2_le h64)
      rw [testBit_eq_false_of_lt hnPow, Bool.false_and]

/-- `round_down_to_next_multiple_of_alignment(n, a)` for nonzero `a`:
`n & (2^64 - 1 - (a - 1))`. -/
theorem rdVal_land (n a : BitVec 64) (ha : a.toNat ≠ 0) :
    (rdVal n a).toNat =
      Nat.land n.toNat (18446744073709551616 - 1 - (a.toNat - 1)) := by
  have hal : a.toNat < 18446744073709551616 := u64_lt a
  have hnl : n.toNat < 18446744073709551616 := u64_lt n
  have h1 : (BitVec.ofNat 64 (a.toNat + (18446744073709551616 -
      (1 : BitVec 64).toNat))).toNat = a.toNat - 1 := by
    rw [ofNat64_toNat]
    show (a.toNat + (18446744073709551616 - 1)) % 18446744073709551616 = _
    omega
  have h2 : (rdNot a).toNat = 18446744073709551616 - 1 - (a.toNat - 1) := by
    unfold rdNot
    rw [ofNat64_toNat, h1, xor_mask64 _ (by omega)]
    omega
  unfold rdVal
  rw [ofNat64_toNat, h2]
  have hle := land_le_left n.toNat (18446744073709551616 - 1 - (a.toNat - 1))
  exact Nat.mod_eq_of_lt (by omega)

/-- `round_down_to_next_multiple_of_alignment(n, 2^k)` is `n / 2^k * 2^k`. -/
theorem rdVal_eq (n a : BitVec 64) {k : Nat} (hk : k < 64)
    (ha : a.toNat = Nat.pow 2 k) :
    (rdVal n a).toNat = n.toNat / Nat.pow 2 k * Nat.pow 2 k := by
  have hpos := p2_pos k
  have h63 := p2_le_63 hk
  rw [rdVal_land n a (by omega), ha]
  have hm : 18446744073709551616 - 1 - (Nat.pow 2 k - 1) =
      18446744073709551616 - Nat.pow 2 k := by omega
  rw [hm]
  exact land_hiMask (u64_lt n) (Nat.le_of_lt hk)

/-- `x | (2^k - 1) = round_down(x, 2^k) + (2^k - 1)`. -/
theorem lor_low (x k : Nat) :
    Nat.lor x (Nat.pow 2 k - 1) =
      x / Nat.pow 2 k * Nat.pow 2 k + (Nat.pow 2 k - 1) := by
  have h1 := lor_add_land x (Nat.pow 2 k - 1)
  rw [land_mask] at h1
  have h2 := Nat.div_add_mod x (Nat.pow 2 k)
  have h3 := Nat.mul_comm (x / Nat.pow 2 k) (Nat.pow 2 k)
  have h4 := Nat.mod_lt x (p2_pos k)
  omega

/-- `2^k * (2^64 / 2^k) = 2^64` for `k < 64`. -/
theorem modulus_div {k : Nat} (hk : k < 64) :
    Nat.pow 2 k * (18446744073709551616 / Nat.pow 2 k) =
      18446744073709551616 := by
  have h := Nat.div_add_mod 18446744073709551616 (Nat.pow 2 k)
  rw [p2_mod_64 hk, Nat.add_zero] at h
  exact h

/-- A multiple of `2^k` below `2^64` is at most `2^64 - 2^k`. -/
theorem rd_add_le {x k : Nat} (hk : k < 64) (hx : x < 18446744073709551616) :
    x / Nat.pow 2 k * Nat.pow 2 k + Nat.pow 2 k ≤ 18446744073709551616 := by
  have hpos := p2_pos k
  have hM := modulus_div hk
  have hxd := Nat.div_add_mod x (Nat.pow 2 k)
  have hcomm := Nat.mul_comm (x / Nat.pow 2 k) (Nat.pow 2 k)
  generalize 18446744073709551616 / Nat.pow 2 k = t at hM
  generalize x / Nat.pow 2 k = q at hxd hcomm ⊢
  generalize x % Nat.pow 2 k = r at hxd
  generalize Nat.pow 2 k = A at hM hxd hcomm hpos ⊢
  have hqt : q < t := Nat.lt_of_not_le (fun h => by
    have := Nat.mul_le_mul_left A h
    omega)
  have h := Nat.mul_le_mul_left A (Nat.succ_le_of_lt hqt)
  rw [Nat.mul_succ] at h
  omega

/-- `round_down(usize::MAX - x, 2^k) = 2^64 - 2^k - round_down(x, 2^k)`. -/
theorem cap_div {x k : Nat} (hk : k < 64) (hx : x < 18446744073709551616) :
    (18446744073709551615 - x) / Nat.pow 2 k * Nat.pow 2 k =
      18446744073709551616 - Nat.pow 2 k - x / Nat.pow 2 k * Nat.pow 2 k := by
  have hpos := p2_pos k
  have hM := modulus_div hk
  have hxd := Nat.div_add_mod x (Nat.pow 2 k)
  have hr := Nat.mod_lt x hpos
  have hcomm := Nat.mul_comm (x / Nat.pow 2 k) (Nat.pow 2 k)
  generalize 18446744073709551616 / Nat.pow 2 k = t at hM
  generalize x / Nat.pow 2 k = q at hxd hcomm ⊢
  generalize x % Nat.pow 2 k = r at hxd hr
  generalize Nat.pow 2 k = A at hM hxd hr hcomm hpos ⊢
  have hqt : q < t := Nat.lt_of_not_le (fun h => by
    have := Nat.mul_le_mul_left A h
    omega)
  have hu : A * (t - 1 - q + q + 1) = A * (t - 1 - q) + A * q + A := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have ht : t - 1 - q + q + 1 = t := by omega
  rw [ht] at hu
  have hc : 18446744073709551615 - x = (A - 1 - r) + A * (t - 1 - q) := by
    omega
  rw [hc, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.zero_add]
  have := Nat.mul_comm (t - 1 - q) A
  omega

/-- `2^k | p = 2^k + p` for `p < 2^k`. -/
theorem lor_pow2_add {k p : Nat} (hp : p < Nat.pow 2 k) :
    Nat.lor (Nat.pow 2 k) p = Nat.pow 2 k + p := by
  have hLand : Nat.land (Nat.pow 2 k) p = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, zero_testBit, testBit_two_pow]
    cases hEq : decide (k = i) with
    | false => rw [Bool.false_and]
    | true =>
      have hi : k = i := of_decide_eq_true hEq
      subst hi
      rw [testBit_eq_false_of_lt hp, Bool.and_false]
  have hSum := lor_add_land (Nat.pow 2 k) p
  rw [hLand, Nat.add_zero] at hSum
  exact hSum

theorem advCap_eq (sb : BitVec 64) :
    (advCap sb).toNat = 18446744073709551615 - sb.toNat := by
  have hsb : sb.toNat < 18446744073709551616 := u64_lt sb
  have h1 : (18446744073709551615 : BitVec 64).toNat = 18446744073709551615 :=
    rfl
  unfold advCap
  rw [ofNat64_toNat, h1]
  omega

section Advance

variable {e : BitVec 64} {k p : Nat} (hk : k < 64)
  (he : e.toNat = Nat.pow 2 k + p) (hp : p < Nat.pow 2 k)

include hk he hp

theorem advMask_eq : (advMask e).toNat = Nat.pow 2 k - 1 := by
  have h63 := p2_le_63 hk
  have hpos := p2_pos k
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  unfold advMask
  rw [ofNat64_toNat, compAlign_eq hk he hp, h1]
  omega

theorem advPCap_eq (sb : BitVec 64) :
    (advPCap sb e).toNat =
      18446744073709551615 - sb.toNat / Nat.pow 2 k * Nat.pow 2 k := by
  have hsb : sb.toNat < 18446744073709551616 := u64_lt sb
  have hpos := p2_pos k
  have hle := rd_add_le hk hsb
  unfold advPCap
  rw [ofNat64_toNat, advCap_eq, advMask_eq hk he hp, lor_low, cap_div hk hsb]
  omega

theorem advMax_eq (sb : BitVec 64) :
    (advMax sb e).toNat =
      18446744073709551615 - sb.toNat / Nat.pow 2 k * Nat.pow 2 k - p := by
  have hsb : sb.toNat < 18446744073709551616 := u64_lt sb
  have hle := rd_add_le hk hsb
  unfold advMax
  rw [ofNat64_toNat, advPCap_eq hk he hp, compPhase_eq hk he hp]
  omega

section Fit

variable {sb bt : BitVec 64}
  (hfit : sb.toNat / Nat.pow 2 k * Nat.pow 2 k + p + bt.toNat <
    18446744073709551616)

include hfit

theorem advSum_eq : (advSum e bt).toNat = p + bt.toNat := by
  unfold advSum
  rw [ofNat64_toNat, compPhase_eq hk he hp]
  omega

theorem advNorm_eq : (advNorm e bt).toNat = (p + bt.toNat) % Nat.pow 2 k := by
  have h63 := p2_le_63 hk
  have hlt := Nat.mod_lt (p + bt.toNat) (p2_pos k)
  unfold advNorm
  rw [ofNat64_toNat, advSum_eq hk he hp hfit, advMask_eq hk he hp, land_mask]
  exact Nat.mod_eq_of_lt (by omega)

theorem advWhole_eq :
    (advWhole e bt).toNat = (p + bt.toNat) / Nat.pow 2 k * Nat.pow 2 k := by
  show (rdVal (advSum e bt) (compAlign e)).toNat = _
  rw [rdVal_eq _ _ hk (compAlign_eq hk he hp), advSum_eq hk he hp hfit]

omit he hp in
/-- The advanced base `size_base + round_down(p + bytes, 2^k)` fits in
`usize`. -/
theorem base_fit :
    sb.toNat + (p + bt.toNat) / Nat.pow 2 k * Nat.pow 2 k <
      18446744073709551616 := by
  have hpos := p2_pos k
  have h1 := rd_add_le hk hfit
  have h2 := Nat.mul_add_div hpos (sb.toNat / Nat.pow 2 k) (p + bt.toNat)
  have h3 := Nat.div_add_mod sb.toNat (Nat.pow 2 k)
  have h4 := Nat.mod_lt sb.toNat hpos
  have h5 := Nat.mul_comm (sb.toNat / Nat.pow 2 k) (Nat.pow 2 k)
  have h6 : sb.toNat / Nat.pow 2 k * Nat.pow 2 k + p + bt.toNat =
      Nat.pow 2 k * (sb.toNat / Nat.pow 2 k) + (p + bt.toNat) := by omega
  rw [h6, h2, Nat.add_mul] at h1
  have h7 := Nat.mul_comm (sb.toNat / Nat.pow 2 k) (Nat.pow 2 k)
  omega

theorem advBase_eq :
    (advBase sb e bt).toNat =
      sb.toNat + (p + bt.toNat) / Nat.pow 2 k * Nat.pow 2 k := by
  unfold advBase
  rw [ofNat64_toNat, advWhole_eq hk he hp hfit]
  exact Nat.mod_eq_of_lt (base_fit hk hfit)

theorem advEnc_eq :
    (advEnc e bt).toNat = Nat.pow 2 k + (p + bt.toNat) % Nat.pow 2 k := by
  have h63 := p2_le_63 hk
  have hlt := Nat.mod_lt (p + bt.toNat) (p2_pos k)
  show (BitVec.ofNat 64 (Nat.lor (compAlign e).toNat
    (advNorm e bt).toNat)).toNat = _
  rw [ofNat64_toNat, compAlign_eq hk he hp, advNorm_eq hk he hp hfit,
    lor_pow2_add hlt]
  exact Nat.mod_eq_of_lt (by omega)

end Fit

/-- `size_align` is a power of two, so the first `const_assert!` of
`RoundingAlignAndPhase::new` passes. -/
theorem advPow :
    Nat.beq (countOnesFrom
      (truncateBits .isize (BitVec.ofNat 128 (compAlign e).toNat)).toNat 64)
        1 = true := by
  rw [truncateBits_ofNat_of_lt .isize (u64_lt (compAlign e)), u64_toNat128,
    compAlign_eq hk he hp]
  have h63 := p2_le_63 hk
  exact (countOnesFrom_64_beq_one_iff
    (Nat.lt_of_le_of_lt h63 (by decide))).mpr ⟨k, hk, rfl⟩

end Advance

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## `RoundingAlignAndPhase::new` (body 3) on Every Valid Entry -/

private theorem new_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    match q.args with
    | [.scalar align, .scalar phase] =>
      WellFormedV2 (entryProgForBody Captured.program 3) q ∧
      (Spec.isPowerOfTwoUsize align.bits.toNat ∧
        phase.bits.toNat < align.bits.toNat →
        let encoded := align.bits.toNat + phase.bits.toNat
        Nat.lor align.bits.toNat phase.bits.toNat = encoded ∧
        0 < encoded ∧
        encoded < Nat.pow 2 64 ∧
        Spec.returnsExactly Captured.program 3 q
          (TerminalOut.returned
            ⟨.tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 encoded⟩],
             q.callerMem⟩)) ∧
      (¬ (Spec.isPowerOfTwoUsize align.bits.toNat ∧
        phase.bits.toNat < align.bits.toNat) →
        Spec.abortsExactly Captured.program 3 q)
    | _ => False := by
  let ⟨ab, pb, hArgs, hATr, hALt, hANz, hAInt, hANzChk, hPTr, hPLt, hPInt⟩ :=
    new_args_inv hValid
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let alignSv : ScalarVal := ⟨.isize, false, ab⟩
  let phaseSv : ScalarVal := ⟨.isize, false, pb⟩
  rw [hArgs]
  change WellFormedV2 (entryProgForBody Captured.program 3) q ∧
    (Spec.isPowerOfTwoUsize ab.toNat ∧ pb.toNat < ab.toNat →
      let encoded := ab.toNat + pb.toNat
      Nat.lor ab.toNat pb.toNat = encoded ∧
      0 < encoded ∧
      encoded < Nat.pow 2 64 ∧
      Spec.returnsExactly Captured.program 3 q
        (TerminalOut.returned
          ⟨.tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 encoded⟩],
           q.callerMem⟩)) ∧
    (¬ (Spec.isPowerOfTwoUsize ab.toNat ∧ pb.toNat < ab.toNat) →
      Spec.abortsExactly Captured.program 3 q)
  let p0 : Program := entryProgForBody Captured.program 3
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  let ctx : BodyCtx := ⟨Captured.program, 3, Captured.body_3⟩
  let s0 : State :=
    stateV2
      (frameV2 3 0 0
        [.immediate none, .immediate (some (.scalar alignSv)),
         .immediate (some (.scalar phaseSv)),
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
         .dead, .immediate none, .dead, .dead, .immediate none, .dead])
      q.callerMem m0
  have hInit : initStateV2 p0 q = .ok s0 := by
    have hI := ctx.initStateV2_ok_frameV2 rfl (by decide) hValid rfl
    rw [hArgs] at hI
    exact hI
  -- Prefix from bb0 stmt 0 through bb2 stmt 0 (after `is_power_of_two` call)
  let isPow : Bool := Nat.beq (countOnesFrom ab.toNat 64) 1
  let sBB2 : State :=
    stateV2
      (frameV2 3 2 0
        [.immediate none, .immediate (some (.scalar alignSv)),
         .immediate (some (.scalar phaseSv)),
         .immediate (some .unit), .immediate (some .unit),
         .immediate (some (.bool isPow)),
         .immediate none, .dead, .dead, .dead, .dead, .dead,
         .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
         .dead, .immediate none, .dead, .dead, .immediate none, .dead])
      q.callerMem m0
  have hToBB2 : RunsToV2 p0 s0 sBB2 := by
    -- bb0: storageLive 3, 4, 5, 6, 7
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    apply RunsToV2.step rfl
    -- bb0 stmt 5: _7 = copy _1
    apply RunsToV2.step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hANzChk rfl rfl))
    -- bb0 term: coreCall nonZeroGet [move _7] -> _6, goto bb1
    apply RunsToV2.step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_nonZeroGet_usize m0 alignSv hANzChk)
        (writePlaceV2_immediate_ok (checkValV2_of_checkVal_int hAInt) rfl rfl))
    -- bb1 stmt 0: storageDead 7
    apply RunsToV2.step rfl
    -- bb1 term: coreCall numIsPowerOfTwo [move _6] -> _5, goto bb2
    apply RunsToV2.step
      (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
        (execCoreCall_numIsPowerOfTwo_usize m0 ab hATr)
        (writePlaceV2_immediate_ok rfl rfl rfl))
    exact RunsToV2.refl _
  cases hPow : isPow with
  | false =>
    have hNotPow : ¬ Spec.isPowerOfTwoUsize ab.toNat := fun hP => by
      have hT : isPow = true := (countOnesFrom_64_beq_one_iff hALt).mpr hP
      rw [hPow] at hT
      cases hT
    have hRuns : RunsV2 p0 (fun o => o = TerminalOut.aborted q.callerMem) s0 := by
      refine runsToV2_runsV2 hToBB2 ?_
      dsimp only [sBB2]
      rw [hPow]
      -- bb2 term: switchInt _5 (= false) -> bb4
      apply runsV2_step rfl
      -- bb4 stmt 0: storageDead 6
      apply runsV2_step rfl
      -- bb4 stmt 1: storageLive 8
      apply runsV2_step rfl
      -- bb4 term: coreCall panicAbort -> .aborted q.callerMem
      exact runsV2_done
        (evalStepV2_coreCall_panicAbort_rodata_entry_ok (callers := [])
          hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        rfl
    have hRes := returnsExactly_of_runsV2 hInit hRuns
    refine ⟨hRes.1, fun hPre => False.elim (hNotPow hPre.1), fun _ => hRes.2⟩
  | true =>
    have hPowProp : Spec.isPowerOfTwoUsize ab.toNat :=
      (countOnesFrom_64_beq_one_iff hALt).mp hPow
    let ⟨k, hkLt, hAbPow⟩ := hPowProp
    -- Prefix from bb2 (isPow = true) through bb5 stmt 1 (before `BinOp.lt`)
    let sBB5Lt : State :=
      stateV2
        (frameV2 3 5 1
          [.immediate none, .immediate (some (.scalar alignSv)),
           .immediate (some (.scalar phaseSv)),
           .dead, .dead, .dead, .dead, .dead, .dead,
           .immediate (some .unit), .immediate (some .unit), .immediate none,
           .immediate (some (.scalar phaseSv)), .immediate (some (.scalar alignSv)),
           .dead, .dead, .dead, .dead, .dead, .dead, .dead,
           .dead, .immediate none, .dead, .dead, .immediate none, .dead])
        q.callerMem m0
    have hToBB5Lt : RunsToV2 p0 sBB2 sBB5Lt := by
      dsimp only [sBB2]
      rw [hPow]
      -- bb2 term: switchInt _5 (= true) -> bb3
      apply RunsToV2.step rfl
      -- bb3 stmt 0: storageDead 6
      apply RunsToV2.step rfl
      -- bb3 stmt 1: _4 = ()
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      -- bb3 stmt 2, 3: storageDead 5, 4
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      -- bb3 stmt 4: _3 = ()
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok rfl rfl rfl))
      -- bb3 stmt 5: storageDead 3
      apply RunsToV2.step rfl
      -- bb3 stmt 6..9: storageLive 9, 10, 11, 12
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      -- bb3 stmt 10: _12 = copy _2
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok (checkValV2_of_checkVal_int hPInt) rfl rfl))
      -- bb3 stmt 11, 12: storageLive 13, 14
      apply RunsToV2.step rfl
      apply RunsToV2.step rfl
      -- bb3 stmt 13: _14 = copy _1
      apply RunsToV2.step
        (evalStepV2_assign_local rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hANzChk rfl rfl))
      -- bb3 term: coreCall nonZeroGet [move _14] -> _13, goto bb5
      apply RunsToV2.step
        (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
          (execCoreCall_nonZeroGet_usize m0 alignSv hANzChk)
          (writePlaceV2_immediate_ok (checkValV2_of_checkVal_int hAInt) rfl rfl))
      -- bb5 stmt 0: storageDead 14
      apply RunsToV2.step rfl
      exact RunsToV2.refl _
    have hDecP : decodeScalar phaseSv = Int.ofNat pb.toNat :=
      decodeScalar_unsigned_of_lt (w := .isize) hPLt
    have hDecA : decodeScalar alignSv = Int.ofNat ab.toNat :=
      decodeScalar_unsigned_of_lt (w := .isize) hALt
    cases Nat.lt_or_ge pb.toNat ab.toNat with
    | inr hGe =>
      have hLtRv :
          evalRvalueV2 Captured.body_3.locals
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some .unit), .immediate (some .unit), .immediate none,
             .immediate (some (.scalar phaseSv)), .immediate (some (.scalar alignSv)),
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .immediate none, .dead, .dead, .immediate none, .dead]
            m0 .bool
            (.binaryOp .lt (.move ⟨12, []⟩) (.move ⟨13, []⟩))
            Captured.body_3.vtables =
          .ok (.bool false,
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some .unit), .immediate (some .unit), .immediate none,
             .immediate none, .immediate none,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .immediate none, .dead, .dead, .immediate none, .dead],
            m0) := by
        change (match evalBinOp .lt (.scalar phaseSv) (.scalar alignSv) with
          | Except.error k => Except.error k
          | Except.ok v => Except.ok (v, _, m0)) = _
        have hBin : evalBinOp .lt (.scalar phaseSv) (.scalar alignSv) = .ok (.bool false) := by
          change Except.ok (Val.bool (decide (decodeScalar phaseSv < decodeScalar alignSv))) = _
          rw [hDecP, hDecA, decide_int_ofNat_lt_false hGe]
        rw [hBin]
        rfl
      have hRuns : RunsV2 p0 (fun o => o = TerminalOut.aborted q.callerMem) s0 := by
        refine runsToV2_runsV2 (runsToV2_trans hToBB2 hToBB5Lt) ?_
        -- bb5 stmt 1: _11 = move _12 < move _13 (= false)
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl hLtRv
            (writePlaceDestV2_immediate_ok rfl rfl rfl))
        -- bb5 term: switchInt _11 (= false) -> bb7
        apply runsV2_step rfl
        -- bb7 stmt 0, 1, 2: storageDead 13, 12; storageLive 15
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb7 term: coreCall panicAbort -> .aborted q.callerMem
        exact runsV2_done
          (evalStepV2_coreCall_panicAbort_rodata_entry_ok (callers := [])
            hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          rfl
      have hRes := returnsExactly_of_runsV2 hInit hRuns
      refine ⟨hRes.1, fun hPre => False.elim (Nat.not_lt_of_ge hGe hPre.2),
              fun _ => hRes.2⟩
    | inl hLt =>
      have hPhLtPow : pb.toNat < Nat.pow 2 k := by rw [← hAbPow]; exact hLt
      have hLorEq : Nat.lor ab.toNat pb.toNat = ab.toNat + pb.toNat := by
        rw [hAbPow]
        exact lor_pow2_eq_add hPhLtPow
      let encoded : Nat := ab.toNat + pb.toNat
      have hEncPos : 0 < encoded := by
        dsimp only [encoded]
        rw [hAbPow]
        exact Nat.lt_of_lt_of_le (Nat.two_pow_pos k) (Nat.le_add_right _ _)
      have hEncLt64 : encoded < Nat.pow 2 64 := by
        dsimp only [encoded]
        rw [hAbPow]
        exact pow2_add_lt_64 hkLt hPhLtPow
      have hEncLt128 : encoded < Nat.pow 2 128 :=
        Nat.lt_trans hEncLt64 (by decide)
      let encBits : BitVec 128 := BitVec.ofNat 128 encoded
      have hEncToNat : encBits.toNat = encoded :=
        Nat.mod_eq_of_lt hEncLt128
      have hEncBitsLt : encBits.toNat < intWidthModulus .isize := by
        rw [hEncToNat]; exact hEncLt64
      let encSv : ScalarVal := ⟨.isize, false, encBits⟩
      have hEncIntChk : checkVal (.scalar encSv) (.int .isize false) = true :=
        checkVal_scalar_of_toNat_lt hEncBitsLt
      have hEncNz : Nat.beq encSv.bits.toNat 0 = false := by
        change Nat.beq encBits.toNat 0 = false
        rw [hEncToNat]
        exact nat_beq_zero_false_of_pos hEncPos
      have hEncNzChk : checkValV2 (.scalar encSv) (.nonZero .isize false) = true := by
        change (checkVal (.scalar encSv) (.int .isize false) &&
          !Nat.beq encSv.bits.toNat 0) = true
        rw [hEncIntChk, hEncNz]
        rfl
      have hOptEncChk :
          checkValV2 (.adtVal 1 (.tuple [.scalar encSv])) Captured.ty_8 = true := by
        change (checkValV2 (.scalar encSv) (.nonZero .isize false) && true) = true
        rw [hEncNzChk]
        rfl
      have hOutChk : checkValV2 (.tuple [.scalar encSv]) Captured.ty_0 = true := by
        change (checkValV2 (.scalar encSv) (.nonZero .isize false) && true) = true
        rw [hEncNzChk]
        rfl
      have hLtRv :
          evalRvalueV2 Captured.body_3.locals
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some .unit), .immediate (some .unit), .immediate none,
             .immediate (some (.scalar phaseSv)), .immediate (some (.scalar alignSv)),
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .immediate none, .dead, .dead, .immediate none, .dead]
            m0 .bool
            (.binaryOp .lt (.move ⟨12, []⟩) (.move ⟨13, []⟩))
            Captured.body_3.vtables =
          .ok (.bool true,
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some .unit), .immediate (some .unit), .immediate none,
             .immediate none, .immediate none,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .immediate none, .dead, .dead, .immediate none, .dead],
            m0) := by
        change (match evalBinOp .lt (.scalar phaseSv) (.scalar alignSv) with
          | Except.error k => Except.error k
          | Except.ok v => Except.ok (v, _, m0)) = _
        have hBin : evalBinOp .lt (.scalar phaseSv) (.scalar alignSv) = .ok (.bool true) := by
          change Except.ok (Val.bool (decide (decodeScalar phaseSv < decodeScalar alignSv))) = _
          rw [hDecP, hDecA, decide_int_ofNat_lt_true hLt]
        rw [hBin]
        rfl
      have hOrBin :
          evalBinOp .bitOr (.scalar alignSv) (.scalar phaseSv) = .ok (.scalar encSv) := by
        have hB := evalBinOp_bitOr_eq .isize false ab pb hALt hPLt
        rw [hLorEq] at hB
        change evalBinOp .bitOr (.scalar alignSv) (.scalar phaseSv) =
          .ok (.scalar ⟨.isize, false, truncateBits .isize encBits⟩) at hB
        rw [truncateBits_of_toNat_lt hEncBitsLt] at hB
        exact hB
      have hOrRv :
          evalRvalueV2 Captured.body_3.locals
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate none, .immediate (some (.scalar alignSv)), .dead,
             .immediate (some (.scalar phaseSv)), .dead, .dead, .immediate none,
             .dead, .dead, .immediate none, .dead]
            m0 (.int .isize false)
            (.binaryOp .bitOr (.move ⟨17, []⟩) (.move ⟨19, []⟩))
            Captured.body_3.vtables =
          .ok (.scalar encSv,
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate none, .immediate none, .dead,
             .immediate none, .dead, .dead, .immediate none,
             .dead, .dead, .immediate none, .dead],
            m0) := by
        change (match evalBinOp .bitOr (.scalar alignSv) (.scalar phaseSv) with
          | Except.error k => Except.error k
          | Except.ok v => Except.ok (v, _, m0)) = _
        rw [hOrBin]
        rfl
      have hAggRv :
          evalRvalueV2 Captured.body_3.locals
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some (.scalar encSv)), .dead, .dead, .dead,
             .immediate (some (.adtVal 1 (.tuple [.scalar encSv]))), .dead,
             .immediate none, .immediate (some (.scalar encSv)),
             .immediate (some (.scalar encSv)), .immediate none, .dead]
            m0 Captured.ty_0
            (.aggregateStruct Captured.ty_0 [.move ⟨24, []⟩])
            Captured.body_3.vtables =
          .ok (.tuple [.scalar encSv],
            [.immediate none, .immediate (some (.scalar alignSv)),
             .immediate (some (.scalar phaseSv)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .dead, .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate (some (.scalar encSv)), .dead, .dead, .dead,
             .immediate (some (.adtVal 1 (.tuple [.scalar encSv]))), .dead,
             .immediate none, .immediate (some (.scalar encSv)),
             .immediate none, .immediate none, .dead],
            m0) := by
        change (if (!true || !(checkValV2 (.scalar encSv) (.nonZero .isize false) && true)) = true then
            Except.error FaultKind.unsupported
          else _) = _
        rw [hEncNzChk]
        rfl
      have hRuns :
          RunsV2 p0
            (fun o => o = TerminalOut.returned ⟨.tuple [.scalar encSv], q.callerMem⟩)
            s0 := by
        refine runsToV2_runsV2 (runsToV2_trans hToBB2 hToBB5Lt) ?_
        -- bb5 stmt 1: _11 = move _12 < move _13 (= true)
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl hLtRv
            (writePlaceDestV2_immediate_ok rfl rfl rfl))
        -- bb5 term: switchInt _11 (= true) -> bb6
        apply runsV2_step rfl
        -- bb6 stmt 0, 1: storageDead 13, 12
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb6 stmt 2: _10 = ()
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok rfl rfl rfl))
        -- bb6 stmt 3, 4: storageDead 11, 10
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb6 stmt 5: _9 = ()
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok rfl rfl rfl))
        -- bb6 stmt 6..9: storageDead 9; storageLive 16, 17, 18
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb6 stmt 10: _18 = copy _1
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok hANzChk rfl rfl))
        -- bb6 term: coreCall nonZeroGet [move _18] -> _17, goto bb8
        apply runsV2_step
          (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
            (execCoreCall_nonZeroGet_usize m0 alignSv hANzChk)
            (writePlaceV2_immediate_ok (checkValV2_of_checkVal_int hAInt) rfl rfl))
        -- bb8 stmt 0, 1: storageDead 18; storageLive 19
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb8 stmt 2: _19 = copy _2
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok (checkValV2_of_checkVal_int hPInt) rfl rfl))
        -- bb8 stmt 3: _16 = move _17 | move _19 (= encSv)
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl hOrRv
            (writePlaceDestV2_immediate_ok (checkValV2_of_checkVal_int hEncIntChk) rfl rfl))
        -- bb8 stmt 4..7: storageDead 19, 17; storageLive 20, 21
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb8 stmt 8: _21 = copy _16
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok (checkValV2_of_checkVal_int hEncIntChk) rfl rfl))
        -- bb8 term: coreCall nonZeroNew [move _21] -> _20, goto bb9
        apply runsV2_step
          (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
            (execCoreCall_nonZeroNew_usize_some m0 encSv hEncIntChk hEncNz)
            (writePlaceV2_immediate_ok hOptEncChk rfl rfl))
        -- bb9 stmt 0, 1: storageDead 21; nop
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb9 stmt 2: _22 = discriminant _20 (= 1isize)
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok rfl rfl rfl))
        -- bb9 term: switchInt _22 (= 1) -> bb12
        apply runsV2_step rfl
        -- bb12 stmt 0: storageLive 23
        apply runsV2_step rfl
        -- bb12 stmt 1: _23 = copy _20.downcast(1).0
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok hEncNzChk rfl rfl))
        -- bb12 stmt 2: storageLive 24
        apply runsV2_step rfl
        -- bb12 stmt 3: _24 = copy _23
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl rfl
            (writePlaceDestV2_immediate_ok hEncNzChk rfl rfl))
        -- bb12 stmt 4: _0 = aggregateStruct ty_0 [move _24]
        apply runsV2_step
          (evalStepV2_assign_local rfl rfl rfl rfl hAggRv
            (writePlaceDestV2_immediate_ok hOutChk rfl rfl))
        -- bb12 stmt 5..8: storageDead 24, 23, 16, 20
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        apply runsV2_step rfl
        -- bb12 term: return_
        exact runsV2_done
          (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
            rfl rfl rfl)
          rfl
      have hRes := returnsExactly_of_runsV2 hInit hRuns
      refine ⟨hRes.1,
              fun _ => ⟨hLorEq, hEncPos, hEncLt64, hRes.2⟩,
              fun hNeg => False.elim (hNeg ⟨hPowProp, hLt⟩)⟩

private theorem new_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3
      (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.roundingNewPost Captured.program := by
  refine ⟨⟨rfl, by decide, fun q hValid _ => ?_⟩, ?_⟩
  · have hCor := new_correct q hValid
    let ⟨_, _, hArgs, _, _, _, _, _, _, _, _⟩ := new_args_inv hValid
    rw [hArgs] at hCor
    exact hCor.1
  · refine ⟨by decide, rfl, rfl, fun q hValid => ?_⟩
    have hCor := new_correct q hValid
    let ⟨_, _, hArgs, _, _, _, _, _, _, _, _⟩ := new_args_inv hValid
    rw [hArgs] at hCor ⊢
    exact hCor.2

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

theorem inv_tsl {v : Val} (h : checkValV2 v Captured.ty_2 = true) :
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

theorem checkArgsMatchV2_triple_inv {args : List Val} {t0 t1 t2 : MirTy}
    (h : checkArgsMatchV2 args [t0, t1, t2] = true) :
    ∃ v0 v1 v2 : Val, args = [v0, v1, v2] ∧ checkValV2 v0 t0 = true ∧
      checkValV2 v1 t1 = true ∧ checkValV2 v2 t2 = true := by
  obtain ⟨v0, rest, hArgs, h0, hRest⟩ := checkArgsMatchV2_cons_iff.mp h
  obtain ⟨v1, v2, hR, h1, h2⟩ := checkArgsMatchV2_pair_inv hRest
  subst hR
  exact ⟨v0, v1, v2, hArgs, h0, h1, h2⟩

/-- `components` on the encoding `e` is well-formed and returns exactly
`(compAlign e, compPhase e)` with caller memory unchanged. -/
theorem comp_correct (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q)
    (e : BitVec 64) (he : e.toNat ≠ 0) (hq : q.args = [.tuple [u64v e]]) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    Spec.returnsExactly Captured.program 1 q
      (.returned ⟨.tuple [u64v (compAlign e), u64v (compPhase e)],
        q.callerMem⟩) :=
  entry_of_run (d := 1) (body := Captured.body_1)
    (L := [un, iv (.tuple [u64v e]), .dead, .dead, .dead, .dead, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, un, .dead, un, .dead, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead])
    (ret := .tuple [u64v (compAlign e), u64v (compPhase e)]) rfl rfl hValid
    rfl (by rw [hq]; rfl)
    (fun hK => let ⟨_, hf⟩ := hK
      ⟨_, comp_run e he (compAlign_ne e) none none [] q.callerMem _ hf⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem componentsPost_holds : Spec.componentsPost Captured.program := by
  show Captured.body_1.identity = Spec.componentsIdentity ∧
    Captured.body_1.isUnsafe = false ∧ Captured.body_1.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 Captured.body_1 q → _
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro q hValid
  refine ⟨?_, ?_⟩
  · have hM : checkArgsMatchV2 q.args [Captured.ty_0] = true := hValid.2.1
    obtain ⟨v0, hArgs, h0⟩ := checkArgsMatchV2_singleton_inv hM
    obtain ⟨e, he, hne⟩ := inv_rap h0
    subst he
    obtain ⟨k, p, _, hke, hp⟩ := pow2_decomp 64 e.toNat
      (Nat.pos_of_ne_zero hne) (u64_lt e)
    refine ⟨k, p, hp, ?_, ?_⟩
    · rw [← hke]
      exact u64_lt e
    · rw [hArgs, ← hke]
      rfl
  · intro k phase hArgs
    obtain ⟨hp, hEnc, hq⟩ := hArgs
    obtain ⟨e, he⟩ : ∃ e : BitVec 64, e.toNat = Nat.pow 2 k + phase :=
      ⟨_, ofNat64_toNat_of_lt hEnc⟩
    rw [← he] at hq
    have hq' : q.args = [.tuple [u64v e]] := hq
    have hk : k < 64 :=
      lt_64_of_pow_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hEnc)
    have hne : e.toNat ≠ 0 := by
      have hpos := p2_pos k
      omega
    have hR := (comp_correct q hValid e hne hq').2
    have hRet : Val.tuple [u64v (compAlign e), u64v (compPhase e)] =
        .tuple [Spec.usizeVal (Nat.pow 2 k), Spec.usizeVal phase] := by
      show Val.tuple [Val.scalar ⟨.isize, false,
          BitVec.ofNat 128 (compAlign e).toNat⟩,
        Val.scalar ⟨.isize, false, BitVec.ofNat 128 (compPhase e).toNat⟩] =
        Val.tuple [Val.scalar ⟨.isize, false, BitVec.ofNat 128 (Nat.pow 2 k)⟩,
          Val.scalar ⟨.isize, false, BitVec.ofNat 128 phase⟩]
      rw [compAlign_eq hk he hp, compPhase_eq hk he hp]
    rw [hRet] at hR
    exact hR

/-- `round_down_to_next_multiple_of_alignment` is well-formed on every valid
entry and returns exactly `rdVal n a` with caller memory unchanged. -/
theorem rd_correct (q : Query) (hValid : ValidEntryArgsV2 Captured.body_2 q)
    (n a : BitVec 64) (ha : a.toNat ≠ 0) (hq : q.args = [u64v n, u64v a]) :
    WellFormedV2 (entryProgForBody Captured.program 2) q ∧
    Spec.returnsExactly Captured.program 2 q
      (.returned ⟨u64v (rdVal n a), q.callerMem⟩) :=
  entry_of_run (d := 2) (body := Captured.body_2)
    (L := [un, iv (u64v n), iv (u64v a), .dead, .dead, .dead, .dead, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead])
    (ret := u64v (rdVal n a)) rfl rfl hValid rfl (by rw [hq]; rfl)
    (fun hK => let ⟨_, hf⟩ := hK
      ⟨_, rd_run n a ha none none [] q.callerMem _ hf⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem rd_args_inv (q : Query) (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    ∃ n a : BitVec 64, a.toNat ≠ 0 ∧ q.args = [u64v n, u64v a] := by
  have hM : checkArgsMatchV2 q.args [usizeTy, nzTy] = true := hValid.2.1
  obtain ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv hM
  obtain ⟨n, hn⟩ := inv_u64 h0
  obtain ⟨a, ha, hne⟩ := inv_nz h1
  subst hn
  subst ha
  exact ⟨n, a, hne, hArgs⟩

theorem roundDownPost_holds : Spec.roundDownPost Captured.program := by
  show Captured.body_2.identity = Spec.roundDownIdentity ∧
    Captured.body_2.isUnsafe = false ∧ Captured.body_2.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 Captured.body_2 q → _
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro q hValid
  obtain ⟨n, a, hne, hq⟩ := rd_args_inv q hValid
  have hR := (rd_correct q hValid n a hne hq).2
  rw [hq]
  show Spec.returnsExactly Captured.program 2 q
    (.returned ⟨Spec.usizeVal (Nat.land (BitVec.ofNat 128 n.toNat).toNat
      (18446744073709551616 - 1 - ((BitVec.ofNat 128 a.toNat).toNat - 1))),
      q.callerMem⟩)
  rw [u64_toNat128 n, u64_toNat128 a, ← rdVal_land n a hne]
  exact hR

/-! ## `advance` on Every Valid Entry -/

theorem adv_args_inv (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ off es sb e bt ns : BitVec 64, e.toNat ≠ 0 ∧
      q.args = [tslV off es sb e, u64v bt, u64v ns] := by
  have hM : checkArgsMatchV2 q.args [Captured.ty_2, usizeTy, usizeTy] = true :=
    hValid.2.1
  obtain ⟨v0, v1, v2, hArgs, h0, h1, h2⟩ := checkArgsMatchV2_triple_inv hM
  obtain ⟨off, es, sb, e, hself, hne⟩ := inv_tsl h0
  obtain ⟨bt, hbt⟩ := inv_u64 h1
  obtain ⟨ns, hns⟩ := inv_u64 h2
  subst hself
  subst hbt
  subst hns
  exact ⟨off, es, sb, e, bt, ns, hne, hArgs⟩

/-- On an entry with the layout `(off, es, sb, 2^k + p)`, `bytes = bt`, and
`elem_size = ns`, `advance` is well-formed and returns exactly `Some` of the
advanced layout when `round_down(sb, 2^k) + p + bt` fits in `usize`, and
`None` otherwise. -/
theorem adv_core (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q)
    (off es sb e bt ns : BitVec 64) {k p : Nat} (hk : k < 64)
    (he : e.toNat = Nat.pow 2 k + p) (hp : p < Nat.pow 2 k)
    (hq : q.args = [tslV off es sb e, u64v bt, u64v ns]) :
    (sb.toNat / Nat.pow 2 k * Nat.pow 2 k + p + bt.toNat <
        18446744073709551616 →
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      Spec.returnsExactly Captured.program 0 q
        (.returned ⟨.adtVal 1 (.tuple [tslV off ns (advBase sb e bt)
          (advEnc e bt)]), q.callerMem⟩)) ∧
    (18446744073709551616 ≤
        sb.toNat / Nat.pow 2 k * Nat.pow 2 k + p + bt.toNat →
      WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      Spec.returnsExactly Captured.program 0 q
        (.returned ⟨.adtVal 0 (.tuple []), q.callerMem⟩)) := by
  have hne : e.toNat ≠ 0 := by
    have hpos := p2_pos k
    omega
  have hMax := advMax_eq hk he hp sb
  have hsb : sb.toNat < 18446744073709551616 := u64_lt sb
  have hle := rd_add_le hk hsb
  refine ⟨fun hfit => ?_, fun hover => ?_⟩
  · have hLe : ¬ (advMax sb e).toNat < bt.toNat := by
      rw [hMax]
      omega
    have hNLt : (advNorm e bt).toNat < (compAlign e).toNat := by
      rw [advNorm_eq hk he hp hfit, compAlign_eq hk he hp]
      exact Nat.mod_lt _ (p2_pos k)
    have hEnc : (advEnc e bt).toNat ≠ 0 := by
      rw [advEnc_eq hk he hp hfit]
      have hpos := p2_pos k
      omega
    exact entry_of_run (d := 0) (body := Captured.body_0)
      (L := advInit off es sb e bt ns)
      (ret := .adtVal 1 (.tuple [tslV off ns (advBase sb e bt) (advEnc e bt)]))
      rfl rfl hValid rfl (by rw [hq]; rfl)
      (fun hK => adv_some_run off es sb e bt ns hne (compAlign_ne e) hLe
        (advPow hk he hp) hNLt hEnc none none [] q.callerMem _ hK)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · have hGt : (advMax sb e).toNat < bt.toNat := by
      rw [hMax]
      omega
    exact entry_of_run (d := 0) (body := Captured.body_0)
      (L := advInit off es sb e bt ns)
      (ret := .adtVal 0 (.tuple []))
      rfl rfl hValid rfl (by rw [hq]; rfl)
      (fun hK => adv_none_run off es sb e bt ns hne (compAlign_ne e) hGt
        none none [] q.callerMem _ hK)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `advance` is well-formed on every valid entry. -/
theorem adv_wf (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q := by
  obtain ⟨off, es, sb, e, bt, ns, hne, hq⟩ := adv_args_inv q hValid
  obtain ⟨k, p, hk, he, hp⟩ := pow2_decomp 64 e.toNat
    (Nat.pos_of_ne_zero hne) (u64_lt e)
  have hC := adv_core q hValid off es sb e bt ns hk he hp hq
  cases Nat.lt_or_ge (sb.toNat / Nat.pow 2 k * Nat.pow 2 k + p + bt.toNat)
    18446744073709551616 with
  | inl h => exact (hC.1 h).1
  | inr h => exact (hC.2 h).1

theorem advancePost_holds : Spec.advancePost Captured.program := by
  show Captured.body_0.identity = Spec.advanceIdentity ∧
    Captured.body_0.isUnsafe = false ∧ Captured.body_0.argumentCount = 3 ∧
    ∀ q : Query, ValidEntryArgsV2 Captured.body_0 q → _
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro q hValid
  refine ⟨?_, ?_⟩
  · obtain ⟨off, es, sb, e, bt, ns, hne, hq⟩ := adv_args_inv q hValid
    obtain ⟨k, p, _, he, hp⟩ := pow2_decomp 64 e.toNat
      (Nat.pos_of_ne_zero hne) (u64_lt e)
    refine ⟨off.toNat, es.toNat, sb.toNat, k, p, bt.toNat, ns.toNat,
      u64_lt off, u64_lt es, u64_lt sb, hp, ?_, u64_lt bt, u64_lt ns, ?_⟩
    · rw [← he]
      exact u64_lt e
    · rw [hq, ← he]
      rfl
  · intro offset elemSize sizeBase k phase bytes newElemSize hArgs
    obtain ⟨ho, hes, hsb, hp, hEnc, hbt, hns, hq⟩ := hArgs
    -- Name the `usize` arguments by their bits.
    obtain ⟨off, rfl⟩ : ∃ off : BitVec 64, off.toNat = offset :=
      ⟨_, ofNat64_toNat_of_lt ho⟩
    obtain ⟨es, rfl⟩ : ∃ es : BitVec 64, es.toNat = elemSize :=
      ⟨_, ofNat64_toNat_of_lt hes⟩
    obtain ⟨sb, rfl⟩ : ∃ sb : BitVec 64, sb.toNat = sizeBase :=
      ⟨_, ofNat64_toNat_of_lt hsb⟩
    obtain ⟨bt, rfl⟩ : ∃ bt : BitVec 64, bt.toNat = bytes :=
      ⟨_, ofNat64_toNat_of_lt hbt⟩
    obtain ⟨ns, rfl⟩ : ∃ ns : BitVec 64, ns.toNat = newElemSize :=
      ⟨_, ofNat64_toNat_of_lt hns⟩
    obtain ⟨e, he⟩ : ∃ e : BitVec 64, e.toNat = Nat.pow 2 k + phase :=
      ⟨_, ofNat64_toNat_of_lt hEnc⟩
    rw [← he] at hq
    have hq' : q.args = [tslV off es sb e, u64v bt, u64v ns] := hq
    have hk : k < 64 :=
      lt_64_of_pow_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hEnc)
    have hC := adv_core q hValid off es sb e bt ns hk he hp hq'
    refine ⟨fun hfit => ?_, fun hover => ?_⟩
    · have hfit' : sb.toNat / Nat.pow 2 k * Nat.pow 2 k + phase + bt.toNat <
          18446744073709551616 := hfit
      have hB : (advBase sb e bt).toNat =
          Spec.advancedBase sb.toNat k phase bt.toNat :=
        advBase_eq hk he hp hfit'
      have hE : (advEnc e bt).toNat =
          Nat.pow 2 k + Spec.advancedPhase k phase bt.toNat :=
        advEnc_eq hk he hp hfit'
      have hRet : Val.adtVal 1 (.tuple [tslV off ns (advBase sb e bt)
          (advEnc e bt)]) =
          Spec.someVal (Spec.trailingSliceLayoutVal off.toNat ns.toNat
            (Spec.advancedBase sb.toNat k phase bt.toNat)
            (Nat.pow 2 k + Spec.advancedPhase k phase bt.toNat)) := by
        rw [← hB, ← hE]
        try rfl
      have hR := (hC.1 hfit').2
      rw [hRet] at hR
      have hpos := p2_pos k
      refine ⟨base_fit hk hfit', Nat.mod_lt _ hpos, ?_, ?_, hR⟩
      · show (sb.toNat + (phase + bt.toNat) / Nat.pow 2 k * Nat.pow 2 k) /
            Nat.pow 2 k * Nat.pow 2 k + (phase + bt.toNat) % Nat.pow 2 k =
          sb.toNat / Nat.pow 2 k * Nat.pow 2 k + phase + bt.toNat
        rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul]
        have h1 := Nat.div_add_mod (phase + bt.toNat) (Nat.pow 2 k)
        have h2 := Nat.mul_comm (Nat.pow 2 k) ((phase + bt.toNat) / Nat.pow 2 k)
        omega
      · show (sb.toNat + (phase + bt.toNat) / Nat.pow 2 k * Nat.pow 2 k) %
            Nat.pow 2 k = sb.toNat % Nat.pow 2 k
        exact Nat.add_mul_mod_self_right _ _ _
    · have hover' : 18446744073709551616 ≤
          sb.toNat / Nat.pow 2 k * Nat.pow 2 k + phase + bt.toNat := hover
      exact (hC.2 hover').2

end

section

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## The Unit Theorem -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · exact
      forall_getElem?_cons
        ⟨rfl, by decide, fun q hValid _ => adv_wf q hValid⟩ (
      forall_getElem?_cons
        ⟨rfl, by decide, fun q hValid _ =>
          let ⟨_, hne, hq⟩ := (show ∃ e : BitVec 64, e.toNat ≠ 0 ∧
              q.args = [.tuple [u64v e]] from by
            have hM : checkArgsMatchV2 q.args [Captured.ty_0] = true :=
              hValid.2.1
            obtain ⟨v0, hArgs, h0⟩ := checkArgsMatchV2_singleton_inv hM
            obtain ⟨e, he, hne⟩ := inv_rap h0
            subst he
            exact ⟨e, hne, hArgs⟩)
          (comp_correct q hValid _ hne hq).1⟩ (
      forall_getElem?_cons
        ⟨rfl, by decide, fun q hValid _ =>
          let ⟨_, _, hne, hq⟩ := rd_args_inv q hValid
          (rd_correct q hValid _ _ hne hq).1⟩ (
      forall_getElem?_cons new_verified.1 (
      forall_getElem?_nil))))
  · exact ⟨rfl, rfl, advancePost_holds, componentsPost_holds,
      roundDownPost_holds, new_verified.2⟩

end

end Proof
