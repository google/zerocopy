-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.LoopInvV2
public import Anneal.MirWp.Scalars
public import Anneal.MirWp.Reflection
public import Anneal.InitLemmas

public section

namespace Anneal.LoopInvV2.CountCanary

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2

/-!
# Profile v2 Loop Canary: a Captured Counting Loop

`countBody` is the Profile v2 MIR that `anneal-rustc-capture` (with
`--panic abort --overflow-checks`) produces for

```
pub fn count(n: usize) -> usize {
    let mut i = 0;
    while i < n {
        i += 1;
    }
    i
}
```

written with the abbreviations `usizeTy`, `usizeConst`, and `unitConst`. The
loop is a counted index loop: the header `bb1` compares the index with the
bound, and the body `bb2`/`bb3` increments the index under an overflow check.
`count_spec` proves, for every valid query, that the program returns its
argument. The trip count is the symbolic argument, so the proof uses
`wpLoopV2_countdown` with the structural loop head `LoopHeadV2`, and
`wellFormed_and_spec_of_wpUntilV2` for the whole execution.
-/

/-! ## The Captured Program -/

/-- `usize`. -/
abbrev usizeTy : MirTy := .int .isize false

/-- `const k_usize`. -/
abbrev usizeConst (k : Nat) : Operand :=
  .constant ⟨usizeTy, .scalar (BitVec.ofNat 128 k)⟩

/-- `const ()`. -/
abbrev unitConst : Operand := .constant ⟨.unit, .zeroSized⟩

/-- Entry block `bb0`: `let mut i = 0;`. -/
@[expose] def countBb0 : BasicBlock := {
  statements := [.storageLive 2, .assign ⟨2, []⟩ (.use (usizeConst 0)),
    .storageLive 3]
  terminator := .goto 1
}

/-- Loop header `bb1`: `switchInt(i < n) -> [0: bb4, otherwise: bb2]`. -/
@[expose] def countBb1 : BasicBlock := {
  statements := [.storageLive 5, .storageLive 6,
    .assign ⟨6, []⟩ (.use (.copy ⟨2, []⟩)), .storageLive 7,
    .assign ⟨7, []⟩ (.use (.copy ⟨1, []⟩)),
    .assign ⟨5, []⟩ (.binaryOp .lt (.move ⟨6, []⟩) (.move ⟨7, []⟩))]
  terminator := .switchInt (.move ⟨5, []⟩) ⟨[(BitVec.ofNat 128 0, 4)], 2⟩
}

/-- Loop body `bb2`: `_8 = AddWithOverflow(i, 1)` and its overflow check. -/
@[expose] def countBb2 : BasicBlock := {
  statements := [.storageDead 7, .storageDead 6,
    .assign ⟨8, []⟩
      (.binaryOp .addWithOverflow (.copy ⟨2, []⟩) (usizeConst 1))]
  terminator := .assert (.move ⟨8, [.field 1 .bool]⟩) false
    (.overflow .add) 3 .unreachable
}

/-- Loop body `bb3`: `i = move _8.0` and back to the header. -/
@[expose] def countBb3 : BasicBlock := {
  statements := [.assign ⟨2, []⟩ (.use (.move ⟨8, [.field 0 usizeTy]⟩)),
    .assign ⟨4, []⟩ (.use unitConst), .storageDead 5]
  terminator := .goto 1
}

/-- Exit block `bb4`: return `i`. -/
@[expose] def countBb4 : BasicBlock := {
  statements := [.storageDead 7, .storageDead 6, .storageLive 10,
    .assign ⟨3, []⟩ (.use unitConst), .storageDead 10, .storageDead 5,
    .storageDead 3, .assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩)), .storageDead 2]
  terminator := .return_
}

/-- Captured body of `count`. -/
@[expose] def countBody : Body := {
  argumentCount := 1
  locals := [usizeTy, usizeTy, usizeTy, .unit, .unit, .bool, usizeTy, usizeTy,
    .tuple [usizeTy, .bool], .never, .unit, .never]
  basicBlocks := [countBb0, countBb1, countBb2, countBb3, countBb4]
  identity := stringAppend
    (String.ofList [Char.ofNat 114, Char.ofNat 117, Char.ofNat 115,
      Char.ofNat 116, Char.ofNat 45, Char.ofNat 112, Char.ofNat 97,
      Char.ofNat 116, Char.ofNat 104, Char.ofNat 45, Char.ofNat 118,
      Char.ofNat 49, Char.ofNat 58, Char.ofNat 58, Char.ofNat 99,
      Char.ofNat 111])
    (String.ofList [Char.ofNat 117, Char.ofNat 110, Char.ofNat 116])
}

/-- Captured program of `count`. -/
@[expose] def countProg : Program := {
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit
  entryDefId := 0
  bodies := [countBody]
  overflowChecks := true
  panicStrategy := .abort
  hasLocalPanicHandler := false
}

/-! ## Scalar Facts -/

/-- The `usize` value `i`. -/
abbrev usz (i : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 i⟩

theorem usz_toNat {i : Nat} (h : i < Nat.pow 2 64) :
    (BitVec.ofNat 128 i).toNat = i :=
  toNat_bvOfNat_128 (Nat.lt_trans h (by decide))

theorem checkValV2_usz {i : Nat} (h : i < Nat.pow 2 64) :
    checkValV2 (usz i) usizeTy = true :=
  checkVal_scalar_of_toNat_lt (w := .isize) (s := false)
    (x := BitVec.ofNat 128 i) (by rw [usz_toNat h]; exact h)

theorem decode_usz {i : Nat} (h : i < Nat.pow 2 64) :
    decodeScalar ⟨.isize, false, BitVec.ofNat 128 i⟩ = Int.ofNat i := by
  rw [decodeScalar_unsigned_of_lt (by rw [usz_toNat h]; exact h), usz_toNat h]

/-- `i < n` on `usize` values below `2^64`. -/
theorem evalBinOp_lt_usz {i n : Nat} (hi : i < Nat.pow 2 64)
    (hn : n < Nat.pow 2 64) :
    evalBinOp .lt (usz i) (usz n) =
      .ok (.bool (decide (Int.ofNat i < Int.ofNat n))) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.1, decode_usz hi, decode_usz hn]

theorem decide_ofNat_lt_true {i n : Nat} (h : i < n) :
    decide (Int.ofNat i < Int.ofNat n) = true :=
  decide_eq_true ((Anneal.InitLemmas.int_ofNat_lt_iff i n).mpr h)

theorem decide_ofNat_lt_self (n : Nat) :
    decide (Int.ofNat n < Int.ofNat n) = false :=
  decide_eq_false (fun h =>
    Nat.lt_irrefl n ((Anneal.InitLemmas.int_ofNat_lt_iff n n).mp h))

/-- `i + 1` with overflow check on `usize`, below `2^64`. -/
theorem evalBinOp_addWithOverflow_usz {i : Nat}
    (h : i + 1 < Nat.pow 2 64) :
    evalBinOp .addWithOverflow (usz i) (usz 1) =
      .ok (.tuple [usz (i + 1), .bool false]) := by
  have hi : i < Nat.pow 2 64 := Nat.lt_trans (Nat.lt_succ_self i) h
  have h1 : 1 < Nat.pow 2 64 := by decide
  have hRaw : bvOfInt 128 (Int.ofNat (i + 1)) = BitVec.ofNat 128 (i + 1) :=
    bitVec_eq_of_toNat_eq (bvOfInt_ofNat_toNat 128 (i + 1))
  have hX : truncateBits .isize (bvOfInt 128 (Int.ofNat (i + 1))) =
      BitVec.ofNat 128 (i + 1) := by
    rw [hRaw]
    exact truncateBits_ofNat_of_lt .isize h
  have hNeg : decide (Int.ofNat (i + 1) < 0) = false :=
    decide_eq_false (fun hLt =>
      Nat.not_lt_zero (i + 1)
        ((Anneal.InitLemmas.int_ofNat_lt_iff (i + 1) 0).mp hLt))
  have hPow : (HPow.hPow (2 : Int) 128 : Int) =
      Int.ofNat (Nat.pow 2 128) := rfl
  have hBig : decide (Int.ofNat (i + 1) ≥ HPow.hPow (2 : Int) 128) =
      false := by
    rw [hPow]
    exact decide_eq_false (fun hGe =>
      Nat.lt_irrefl (i + 1)
        (Nat.lt_of_lt_of_le (Nat.lt_trans h (by decide))
          ((Anneal.InitLemmas.int_ofNat_le_iff _ _).mp hGe)))
  have hLossy : (truncateBits .isize (bvOfInt 128 (Int.ofNat (i + 1))) !=
      bvOfInt 128 (Int.ofNat (i + 1))) = false := by
    rw [hX, hRaw]
    exact bne_self_eq_false (BitVec.ofNat 128 (i + 1))
  dsimp only [evalBinOp]
  rw [ite_bool_false (b := BinOp.addWithOverflow.isShift) rfl,
    ite_bool_false (b := !(IntWidth.beq IntWidth.isize IntWidth.isize &&
      (false == false))) rfl,
    decode_usz hi, decode_usz h1]
  dsimp only [evalArithOp]
  have hSum : Int.ofNat i + Int.ofNat 1 = Int.ofNat (i + 1) := rfl
  rw [ite_bool_false (b := (false && _)) rfl,
    ite_bool_false (b := (false && false && _)) rfl,
    hSum, truncateScalar_unsigned_eq]
  dsimp only
  rw [hNeg, hBig, hLossy, hX]
  rfl

/-! ## States -/

/-- A frame of `count` at block `b`, statement `j`, with locals `l`, in a
single-frame state with caller memory `cm` and memory `m`. -/
abbrev st (cm : CallerMemory) (m : MemoryState) (b j : Nat)
    (l : List LocalSlot) : State :=
  stateV2 (frameV2 0 b j l) cm m

/-- The twelve locals of `count`. -/
abbrev ls12 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : LocalSlot) :
    List LocalSlot :=
  [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

/-- An initialized local. -/
abbrev iv (v : Val) : LocalSlot := .immediate (some v)

/-- An uninitialized live local. -/
abbrev un : LocalSlot := .immediate none

/-- The locals of the loop with bound `n`, index `i`, and slots `5`-`8`. -/
abbrev loopLocals (n i : Nat) (s5 s6 s7 s8 : LocalSlot) : List LocalSlot :=
  ls12 un (iv (usz n)) (iv (usz i)) (iv .unit) (iv .unit) s5 s6 s7 s8 un
    .dead un

/-- The locals at the loop head. -/
abbrev headLocals (n i : Nat) : List LocalSlot :=
  loopLocals n i .dead .dead .dead un

/-- The loop-head invariant with bound `n` and index `i`: the locals are
`headLocals n i` and both memories are unchanged. -/
@[expose] def CountHead (cm : CallerMemory) (m : MemoryState) (n i : Nat) :
    List LocalSlot → CallerMemory → MemoryState → Prop :=
  fun l cm' m' => l = headLocals n i ∧ cm' = cm ∧ m' = m

/-- The loop head `bb1` of `count`, structurally. -/
abbrev countLoopHead (cm : CallerMemory) (m : MemoryState) (n i : Nat) :
    State → Prop :=
  LoopHeadV2 [] (frameV2 0 0 0 []) 1 (CountHead cm m n i)

/-! ## Steps -/

section Steps

variable (cm : CallerMemory) (m : MemoryState)

theorem countBody_get : Trusted.MirSemantics.getElem? countProg.bodies 0 =
    some countBody := rfl

/-- `bb0`: the entry steps reach the loop head with index `0`. -/
theorem step_entry (n : Nat) :
    evalStepV2 countProg (st cm m 0 0 (ls12 un (iv (usz n)) .dead .dead
      (iv .unit) .dead .dead .dead un un .dead un)) =
    .step (st cm m 0 1 (ls12 un (iv (usz n)) un .dead (iv .unit) .dead
      .dead .dead un un .dead un)) := rfl

theorem step_entry_1 (n : Nat) :
    evalStepV2 countProg (st cm m 0 1 (ls12 un (iv (usz n)) un .dead
      (iv .unit) .dead .dead .dead un un .dead un)) =
    .step (st cm m 0 2 (ls12 un (iv (usz n)) (iv (usz 0)) .dead (iv .unit)
      .dead .dead .dead un un .dead un)) := rfl

theorem step_entry_2 (n : Nat) :
    evalStepV2 countProg (st cm m 0 2 (ls12 un (iv (usz n)) (iv (usz 0))
      .dead (iv .unit) .dead .dead .dead un un .dead un)) =
    .step (st cm m 0 3 (headLocals n 0)) := rfl

theorem step_entry_3 (n : Nat) :
    evalStepV2 countProg (st cm m 0 3 (headLocals n 0)) =
    .step (st cm m 1 0 (headLocals n 0)) := rfl

/-- `bb1`: `StorageLive(_5)`, `StorageLive(_6)`. -/
theorem step_h0 (n i : Nat) :
    evalStepV2 countProg (st cm m 1 0 (headLocals n i)) =
    .step (st cm m 1 1 (loopLocals n i un .dead .dead un)) := rfl

theorem step_h1 (n i : Nat) :
    evalStepV2 countProg (st cm m 1 1 (loopLocals n i un .dead .dead un)) =
    .step (st cm m 1 2 (loopLocals n i un un .dead un)) := rfl

/-- `bb1`: `_6 = copy _2`. -/
theorem step_h2 {n i : Nat} (hi : i < Nat.pow 2 64) :
    evalStepV2 countProg (st cm m 1 2 (loopLocals n i un un .dead un)) =
    .step (st cm m 1 3 (loopLocals n i un (iv (usz i)) .dead un)) :=
  evalStepV2_assign_local countBody_get rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (checkValV2_usz hi) rfl rfl)

/-- `bb1`: `StorageLive(_7)`. -/
theorem step_h3 (n i : Nat) :
    evalStepV2 countProg (st cm m 1 3 (loopLocals n i un (iv (usz i)) .dead
      un)) =
    .step (st cm m 1 4 (loopLocals n i un (iv (usz i)) un un)) := rfl

/-- `bb1`: `_7 = copy _1`. -/
theorem step_h4 {n i : Nat} (hn : n < Nat.pow 2 64) :
    evalStepV2 countProg (st cm m 1 4 (loopLocals n i un (iv (usz i)) un
      un)) =
    .step (st cm m 1 5 (loopLocals n i un (iv (usz i)) (iv (usz n)) un)) :=
  evalStepV2_assign_local countBody_get rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (checkValV2_usz hn) rfl rfl)

/-- `bb1`: `_5 = Lt(move _6, move _7)`. -/
theorem step_h5 {n i : Nat} {b : Bool}
    (hOp : evalBinOp .lt (usz i) (usz n) = .ok (.bool b)) :
    evalStepV2 countProg (st cm m 1 5 (loopLocals n i un (iv (usz i))
      (iv (usz n)) un)) =
    .step (st cm m 1 6 (loopLocals n i (iv (.bool b)) un un un)) := by
  refine evalStepV2_assign_local (l1 := loopLocals n i un un un un)
    countBody_get rfl rfl rfl ?_
    (writePlaceDestV2_immediate_ok (val := .bool b) rfl rfl rfl)
  unfold evalRvalueV2
  dsimp only
  rw [show evalPrimitiveOperandV2 countBody.locals
      (loopLocals n i un (iv (usz i)) (iv (usz n)) un) m (.move ⟨6, []⟩) =
      .ok (usz i, loopLocals n i un un (iv (usz n)) un, m) from rfl]
  dsimp only
  rw [show evalPrimitiveOperandV2 countBody.locals
      (loopLocals n i un un (iv (usz n)) un) m (.move ⟨7, []⟩) =
      .ok (usz n, loopLocals n i un un un un, m) from rfl]
  dsimp only
  rw [hOp]

/-- `bb1`: `switchInt(move _5)` on `true` enters the body. -/
theorem step_h6_true (n i : Nat) :
    evalStepV2 countProg (st cm m 1 6 (loopLocals n i (iv (.bool true)) un un
      un)) =
    .step (st cm m 2 0 (loopLocals n i un un un un)) := rfl

/-- `bb1`: `switchInt(move _5)` on `false` leaves the loop. -/
theorem step_h6_false (n i : Nat) :
    evalStepV2 countProg (st cm m 1 6 (loopLocals n i (iv (.bool false)) un
      un un)) =
    .step (st cm m 4 0 (loopLocals n i un un un un)) := rfl

/-- `bb2`: `StorageDead(_7)`, `StorageDead(_6)`. -/
theorem step_b0 (n i : Nat) :
    evalStepV2 countProg (st cm m 2 0 (loopLocals n i un un un un)) =
    .step (st cm m 2 1 (loopLocals n i un un .dead un)) := rfl

theorem step_b1 (n i : Nat) :
    evalStepV2 countProg (st cm m 2 1 (loopLocals n i un un .dead un)) =
    .step (st cm m 2 2 (loopLocals n i un .dead .dead un)) := rfl

/-- `bb2`: `_8 = AddWithOverflow(copy _2, const 1_usize)`. -/
theorem step_b2 {n i : Nat} (h : i + 1 < Nat.pow 2 64) :
    evalStepV2 countProg (st cm m 2 2 (loopLocals n i un .dead .dead un)) =
    .step (st cm m 2 3 (loopLocals n i un .dead .dead
      (iv (.tuple [usz (i + 1), .bool false])))) := by
  have hChk : checkValV2 (.tuple [usz (i + 1), .bool false])
      (.tuple [usizeTy, .bool]) = true := by
    change (checkValV2 (usz (i + 1)) usizeTy &&
      (checkValV2 (.bool false) .bool && checkValV2List [] [])) = true
    rw [checkValV2_usz h]
    rfl
  refine evalStepV2_assign_local (l1 := loopLocals n i un .dead .dead un)
    countBody_get rfl rfl rfl ?_
    (writePlaceDestV2_immediate_ok hChk rfl rfl)
  unfold evalRvalueV2
  dsimp only
  rw [show evalPrimitiveOperandV2 countBody.locals
      (loopLocals n i un .dead .dead un) m (.copy ⟨2, []⟩) =
      .ok (usz i, loopLocals n i un .dead .dead un, m) from rfl]
  dsimp only
  rw [show evalPrimitiveOperandV2 countBody.locals
      (loopLocals n i un .dead .dead un) m (usizeConst 1) =
      .ok (usz 1, loopLocals n i un .dead .dead un, m) from rfl]
  dsimp only
  rw [evalBinOp_addWithOverflow_usz h]

/-- `bb2`: `assert(!move (_8.1))` passes. -/
theorem step_b3 (n i : Nat) :
    evalStepV2 countProg (st cm m 2 3 (loopLocals n i un .dead .dead
      (iv (.tuple [usz (i + 1), .bool false])))) =
    .step (st cm m 3 0 (loopLocals n i un .dead .dead
      (.partialTuple [some (usz (i + 1)), none]))) := rfl

/-- `bb3`: `_2 = move (_8.0)`. -/
theorem step_c0 {n i : Nat} (h : i + 1 < Nat.pow 2 64) :
    evalStepV2 countProg (st cm m 3 0 (loopLocals n i un .dead .dead
      (.partialTuple [some (usz (i + 1)), none]))) =
    .step (st cm m 3 1 (loopLocals n (i + 1) un .dead .dead un)) :=
  evalStepV2_assign_local countBody_get rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (checkValV2_usz h) rfl rfl)

/-- `bb3`: `_4 = const ()`, `StorageDead(_5)`, `goto bb1`. -/
theorem step_c1 (n i : Nat) :
    evalStepV2 countProg (st cm m 3 1 (loopLocals n i un .dead .dead un)) =
    .step (st cm m 3 2 (loopLocals n i un .dead .dead un)) := rfl

theorem step_c2 (n i : Nat) :
    evalStepV2 countProg (st cm m 3 2 (loopLocals n i un .dead .dead un)) =
    .step (st cm m 3 3 (headLocals n i)) := rfl

theorem step_c3 (n i : Nat) :
    evalStepV2 countProg (st cm m 3 3 (headLocals n i)) =
    .step (st cm m 1 0 (headLocals n i)) := rfl

/-- `bb4`: the exit statements up to `_0 = copy _2`. -/
theorem step_x0 (n : Nat) :
    evalStepV2 countProg (st cm m 4 0 (loopLocals n n un un un un)) =
    .step (st cm m 4 1 (loopLocals n n un un .dead un)) := rfl

theorem step_x1 (n : Nat) :
    evalStepV2 countProg (st cm m 4 1 (loopLocals n n un un .dead un)) =
    .step (st cm m 4 2 (loopLocals n n un .dead .dead un)) := rfl

theorem step_x2 (n : Nat) :
    evalStepV2 countProg (st cm m 4 2 (loopLocals n n un .dead .dead un)) =
    .step (st cm m 4 3 (ls12 un (iv (usz n)) (iv (usz n)) (iv .unit)
      (iv .unit) un .dead .dead un un (iv .unit) un)) := rfl

theorem step_x3 (n : Nat) :
    evalStepV2 countProg (st cm m 4 3 (ls12 un (iv (usz n)) (iv (usz n))
      (iv .unit) (iv .unit) un .dead .dead un un (iv .unit) un)) =
    .step (st cm m 4 4 (ls12 un (iv (usz n)) (iv (usz n)) (iv .unit)
      (iv .unit) un .dead .dead un un (iv .unit) un)) := rfl

theorem step_x4 (n : Nat) :
    evalStepV2 countProg (st cm m 4 4 (ls12 un (iv (usz n)) (iv (usz n))
      (iv .unit) (iv .unit) un .dead .dead un un (iv .unit) un)) =
    .step (st cm m 4 5 (ls12 un (iv (usz n)) (iv (usz n)) (iv .unit)
      (iv .unit) un .dead .dead un un .dead un)) := rfl

theorem step_x5 (n : Nat) :
    evalStepV2 countProg (st cm m 4 5 (ls12 un (iv (usz n)) (iv (usz n))
      (iv .unit) (iv .unit) un .dead .dead un un .dead un)) =
    .step (st cm m 4 6 (ls12 un (iv (usz n)) (iv (usz n)) (iv .unit)
      (iv .unit) .dead .dead .dead un un .dead un)) := rfl

theorem step_x6 (n : Nat) :
    evalStepV2 countProg (st cm m 4 6 (ls12 un (iv (usz n)) (iv (usz n))
      (iv .unit) (iv .unit) .dead .dead .dead un un .dead un)) =
    .step (st cm m 4 7 (ls12 un (iv (usz n)) (iv (usz n)) .dead
      (iv .unit) .dead .dead .dead un un .dead un)) := rfl

theorem step_x7 {n : Nat} (hn : n < Nat.pow 2 64) :
    evalStepV2 countProg (st cm m 4 7 (ls12 un (iv (usz n)) (iv (usz n))
      .dead (iv .unit) .dead .dead .dead un un .dead un)) =
    .step (st cm m 4 8 (ls12 (iv (usz n)) (iv (usz n)) (iv (usz n)) .dead
      (iv .unit) .dead .dead .dead un un .dead un)) :=
  evalStepV2_assign_local countBody_get rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (checkValV2_usz hn) rfl rfl)

theorem step_x8 (n : Nat) :
    evalStepV2 countProg (st cm m 4 8 (ls12 (iv (usz n)) (iv (usz n))
      (iv (usz n)) .dead (iv .unit) .dead .dead .dead un un .dead un)) =
    .step (st cm m 4 9 (ls12 (iv (usz n)) (iv (usz n)) .dead .dead
      (iv .unit) .dead .dead .dead un un .dead un)) := rfl

/-- The final locals of `count`. -/
abbrev exitLocals (n : Nat) : List LocalSlot :=
  ls12 (iv (usz n)) (iv (usz n)) .dead .dead (iv .unit) .dead .dead .dead un
    un .dead un

/-- `bb4`: `return` yields `n`. -/
theorem step_x9 (n : Nat) :
    evalStepV2 countProg (st cm m 4 9 (exitLocals n)) =
    .done (.returned ⟨usz n, extractReturnMemoryV2 cm m (exitLocals n)⟩) :=
  evalStepV2_return_ok countBody_get rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl

end Steps

/-! ## The Loop -/

section Loop

variable (cm : CallerMemory) (m : MemoryState)

/-- A loop head is the single-frame state at `bb1` with `headLocals n i`. -/
theorem countLoopHead_eq {n i : Nat} {s : State}
    (h : countLoopHead cm m n i s) : s = st cm m 1 0 (headLocals n i) := by
  let ⟨l, cm', m', hs, hl, hcm, hm⟩ := LoopHeadV2.elim h
  subst hs hl hcm hm
  rfl

/-- Loop invariant with `k` iterations left: the loop head with index `i`,
where `i + k = n`. -/
@[expose] def CountInv (n k : Nat) (s : State) : Prop :=
  ∃ i, i + k = n ∧ countLoopHead cm m n i s

/-- With no iterations left, the invariant is the loop head with index `n`. -/
theorem countInv_zero {n : Nat} {s : State} (h : CountInv cm m n 0 s) :
    countLoopHead cm m n n s := by
  let ⟨i, hi, hHead⟩ := h
  rw [Nat.add_zero] at hi
  subst hi
  exact hHead

/-- One iteration: from the loop head with index `i < n`, fifteen steps reach
the loop head with index `i + 1`. -/
theorem countInv_iter {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {n : Nat} (hn : n < Nat.pow 2 64) (k : Nat)
    (s : State) (h : CountInv cm m n (k + 1) s) :
    ∃ f, wpUntilV2 countProg
      (fun s' => CountInv cm m n k s' ∨ countLoopHead cm m n n s')
      onDone onFault f s := by
  let ⟨i, hik, hHead⟩ := h
  have hs := countLoopHead_eq cm m hHead
  subst hs
  have hLt : i < n := by
    rw [← hik]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) i)
  have hi1 : i + 1 < Nat.pow 2 64 := Nat.lt_of_le_of_lt hLt hn
  have hi : i < Nat.pow 2 64 := Nat.lt_trans (Nat.lt_succ_self i) hi1
  have hOp : evalBinOp .lt (usz i) (usz n) = .ok (.bool true) := by
    rw [evalBinOp_lt_usz hi hn, decide_ofNat_lt_true hLt]
  have hNext : CountInv cm m n k (st cm m 1 0 (headLocals n (i + 1))) :=
    ⟨i + 1, by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hik,
      loopHeadV2_stateV2_iff.mpr ⟨rfl, rfl, rfl⟩⟩
  exact ⟨15,
    wpUntilV2_step_eq (step_h0 cm m n i)
    (wpUntilV2_step_eq (step_h1 cm m n i)
    (wpUntilV2_step_eq (step_h2 cm m hi)
    (wpUntilV2_step_eq (step_h3 cm m n i)
    (wpUntilV2_step_eq (step_h4 cm m hn)
    (wpUntilV2_step_eq (step_h5 cm m hOp)
    (wpUntilV2_step_eq (step_h6_true cm m n i)
    (wpUntilV2_step_eq (step_b0 cm m n i)
    (wpUntilV2_step_eq (step_b1 cm m n i)
    (wpUntilV2_step_eq (step_b2 cm m hi1)
    (wpUntilV2_step_eq (step_b3 cm m n i)
    (wpUntilV2_step_eq (step_c0 cm m hi1)
    (wpUntilV2_step_eq (step_c1 cm m n (i + 1))
    (wpUntilV2_step_eq (step_c2 cm m n (i + 1))
    (wpUntilV2_step_eq (step_c3 cm m n (i + 1))
    (wpUntilV2_stop (Or.inl hNext))))))))))))))))⟩

/-- Postcondition of `count`: it returns its argument. -/
@[expose] def countPost (v : Val) (out : TerminalOut) : Prop :=
  ∃ rm, out = .returned ⟨v, rm⟩

/-- From the loop head with index `n`, the loop exits and returns `n`. -/
theorem countExit {n : Nat} (hn : n < Nat.pow 2 64) (s : State)
    (h : countLoopHead cm m n n s) :
    RunsV2 countProg (countPost (usz n)) s := by
  have hs := countLoopHead_eq cm m h
  subst hs
  have hOp : evalBinOp .lt (usz n) (usz n) = .ok (.bool false) := by
    rw [evalBinOp_lt_usz hn hn, decide_ofNat_lt_self n]
  exact runsV2_step (step_h0 cm m n n)
    (runsV2_step (step_h1 cm m n n)
    (runsV2_step (step_h2 cm m hn)
    (runsV2_step (step_h3 cm m n n)
    (runsV2_step (step_h4 cm m hn)
    (runsV2_step (step_h5 cm m hOp)
    (runsV2_step (step_h6_false cm m n n)
    (runsV2_step (step_x0 cm m n)
    (runsV2_step (step_x1 cm m n)
    (runsV2_step (step_x2 cm m n)
    (runsV2_step (step_x3 cm m n)
    (runsV2_step (step_x4 cm m n)
    (runsV2_step (step_x5 cm m n)
    (runsV2_step (step_x6 cm m n)
    (runsV2_step (step_x7 cm m hn)
    (runsV2_step (step_x8 cm m n)
    (runsV2_done (step_x9 cm m n) ⟨_, rfl⟩))))))))))))))))

end Loop

/-! ## Specification -/

/-- `count` is statically admitted. -/
theorem count_admitted : BodyStaticAdmittedV2 countProg countBody = true :=
  rfl

/-- A valid query passes one `usize` argument `n < 2^64`. -/
theorem count_validArgs_inv {q : Query}
    (hValid : ValidEntryArgsV2 countBody q) :
    ∃ n, n < Nat.pow 2 64 ∧ q.args = [usz n] := by
  let ⟨_, hMatch, _, _⟩ := hValid
  let ⟨v0, hArgs, hChk⟩ := checkArgsMatchV2_singleton_inv
    (t0 := usizeTy) hMatch
  let ⟨bits, hv, hWf⟩ := checkValV2_isize_inv hChk
  have hTr : truncateBits .isize bits = bits := by
    unfold ScalarVal.wf at hWf
    dsimp only at hWf
    exact eq_of_beq hWf
  have hLt : bits.toNat < Nat.pow 2 64 := by
    rw [← hTr, toNat_truncateBits]
    exact Nat.mod_lt _ (intWidth_modulus_pos .isize)
  have hBits : bits = BitVec.ofNat 128 bits.toNat :=
    bitVec_eq_of_toNat_eq (usz_toNat hLt).symm
  refine ⟨bits.toNat, hLt, ?_⟩
  rw [hArgs, hv]
  exact congrArg (fun b => [Val.scalar ⟨.isize, false, b⟩]) hBits

/-- The entry state of `count` on argument `n`. -/
theorem count_initState {q : Query} {n : Nat}
    (hValid : ValidEntryArgsV2 countBody q) (hArgs : q.args = [usz n]) :
    initStateV2 countProg q = .ok (st q.callerMem
      (entryMemoryWithCaller q.callerMem) 0 0 (ls12 un (iv (usz n)) .dead
        .dead (iv .unit) .dead .dead .dead un un .dead un)) := by
  have h := BodyCtx.initStateV2_ok_frameV2 ⟨countProg, 0, countBody⟩ rfl
    count_admitted hValid
  rw [hArgs] at h
  exact h

/-- **Canary.** For every valid query, `count` returns its argument: it
satisfies `SatisfiesPostV2` (hence `WellFormedV2`), never diverges, and has a
terminating behavior that returns its argument. The trip count is the
symbolic argument `n`. -/
theorem count_spec (q : Query) (hValid : ValidEntryArgsV2 countBody q) :
    ∃ v, q.args = [v] ∧
      SatisfiesPostV2 countProg q (countPost v) ∧ ¬ DivergesV2 countProg q ∧
      ∃ out, BehaviorV2 countProg q out ∧ countPost v out := by
  let ⟨n, hn, hArgs⟩ := count_validArgs_inv hValid
  let cm := q.callerMem
  let m := entryMemoryWithCaller q.callerMem
  let ⟨F, hF⟩ := wpLoopV2_countdown (p := countProg) (Inv := CountInv cm m n)
    (Exit := countLoopHead cm m n n) (onDone := countPost (usz n))
    (onFault := fun _ => False) (fun _ h => countInv_zero cm m h)
    (countInv_iter cm m hn) n (st cm m 1 0 (headLocals n 0))
    ⟨0, Nat.zero_add n, loopHeadV2_stateV2_iff.mpr ⟨rfl, rfl, rfl⟩⟩
  exact ⟨usz n, hArgs, wellFormed_and_spec_of_wpUntilV2
    (count_initState hValid hArgs)
    (wpUntilV2_step_eq (step_entry cm m n)
      (wpUntilV2_step_eq (step_entry_1 cm m n)
        (wpUntilV2_step_eq (step_entry_2 cm m n)
          (wpUntilV2_step_eq (step_entry_3 cm m n) hF))))
    (countExit cm m hn)⟩

/-- **Non-vacuity.** The query passing `3` and no caller memory is valid, so
`count_spec` applies to it and `count` returns `3`. -/
theorem count_validArgs_three :
    ValidEntryArgsV2 countBody { args := [usz 3], callerMem := ⟨[]⟩ } :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem count_returns_three :
    ∃ out, BehaviorV2 countProg { args := [usz 3], callerMem := ⟨[]⟩ } out ∧
      countPost (usz 3) out :=
  let ⟨_, hArgs, _, _, hBeh⟩ := count_spec _ count_validArgs_three
  by
    injection hArgs with hv
    subst hv
    exact hBeh

/-! ## Partial Correctness -/

/-- **Partial-correctness canary.** Every terminal behavior of `count` returns
its argument, proved with the variant-free loop rule `wlpLoopV2` and
`behaviorV2_post_of_wlpV2`. -/
theorem count_behavior_wlp (q : Query) (hValid : ValidEntryArgsV2 countBody q) :
    ∃ v, q.args = [v] ∧
      ∀ out, BehaviorV2 countProg q out → countPost v out := by
  let ⟨n, hn, hArgs⟩ := count_validArgs_inv hValid
  let cm := q.callerMem
  let m := entryMemoryWithCaller q.callerMem
  have hLoop : ∀ s, (∃ i, i ≤ n ∧ countLoopHead cm m n i s) →
      countLoopHead cm m n n s ∨
      ∀ fuel, match evalStepV2 countProg s with
        | .step s' => wlpUntilV2 countProg
            (fun s'' => (∃ i, i ≤ n ∧ countLoopHead cm m n i s'') ∨
              countLoopHead cm m n n s'') (countPost (usz n)) fuel s'
        | .done out => countPost (usz n) out
        | .fault _ => True := by
    intro s ⟨i, hi, hHead⟩
    cases Nat.lt_or_ge i n with
    | inr hGe =>
      have hEq : i = n := Nat.le_antisymm hi hGe
      subst hEq
      exact Or.inl hHead
    | inl hLt =>
      refine Or.inr (fun fuel => ?_)
      have hs := countLoopHead_eq cm m hHead
      subst hs
      have hi1 : i + 1 < Nat.pow 2 64 := Nat.lt_of_le_of_lt hLt hn
      have hi0 : i < Nat.pow 2 64 := Nat.lt_trans (Nat.lt_succ_self i) hi1
      have hOp : evalBinOp .lt (usz i) (usz n) = .ok (.bool true) := by
        rw [evalBinOp_lt_usz hi0 hn, decide_ofNat_lt_true hLt]
      rw [step_h0 cm m n i]
      exact (WlpV2.step_eq (step_h1 cm m n i)
        (WlpV2.step_eq (step_h2 cm m hi0)
        (WlpV2.step_eq (step_h3 cm m n i)
        (WlpV2.step_eq (step_h4 cm m hn)
        (WlpV2.step_eq (step_h5 cm m hOp)
        (WlpV2.step_eq (step_h6_true cm m n i)
        (WlpV2.step_eq (step_b0 cm m n i)
        (WlpV2.step_eq (step_b1 cm m n i)
        (WlpV2.step_eq (step_b2 cm m hi1)
        (WlpV2.step_eq (step_b3 cm m n i)
        (WlpV2.step_eq (step_c0 cm m hi1)
        (WlpV2.step_eq (step_c1 cm m n (i + 1))
        (WlpV2.step_eq (step_c2 cm m n (i + 1))
        (WlpV2.step_eq (step_c3 cm m n (i + 1))
        (WlpV2.stop (Or.inl ⟨i + 1, hLt,
          loopHeadV2_stateV2_iff.mpr ⟨rfl, rfl, rfl⟩⟩)))))))))))))))) fuel
  have hExit : ∀ s, countLoopHead cm m n n s →
      WlpV2 countProg (fun _ => False) (countPost (usz n)) s := by
    intro s h
    have hs := countLoopHead_eq cm m h
    subst hs
    have hOp : evalBinOp .lt (usz n) (usz n) = .ok (.bool false) := by
      rw [evalBinOp_lt_usz hn hn, decide_ofNat_lt_self n]
    exact WlpV2.step_eq (step_h0 cm m n n)
      (WlpV2.step_eq (step_h1 cm m n n)
      (WlpV2.step_eq (step_h2 cm m hn)
      (WlpV2.step_eq (step_h3 cm m n n)
      (WlpV2.step_eq (step_h4 cm m hn)
      (WlpV2.step_eq (step_h5 cm m hOp)
      (WlpV2.step_eq (step_h6_false cm m n n)
      (WlpV2.step_eq (step_x0 cm m n)
      (WlpV2.step_eq (step_x1 cm m n)
      (WlpV2.step_eq (step_x2 cm m n)
      (WlpV2.step_eq (step_x3 cm m n)
      (WlpV2.step_eq (step_x4 cm m n)
      (WlpV2.step_eq (step_x5 cm m n)
      (WlpV2.step_eq (step_x6 cm m n)
      (WlpV2.step_eq (step_x7 cm m hn)
      (WlpV2.step_eq (step_x8 cm m n)
      (WlpV2.done_eq (step_x9 cm m n) ⟨_, rfl⟩))))))))))))))))
  refine ⟨usz n, hArgs, behaviorV2_post_of_wlpV2 (count_initState hValid hArgs)
    (WlpV2.step_eq (step_entry cm m n)
      (WlpV2.step_eq (step_entry_1 cm m n)
        (WlpV2.step_eq (step_entry_2 cm m n)
          (WlpV2.step_eq (step_entry_3 cm m n)
            (WlpV2.bind (wlpLoopV2 hLoop ⟨0, Nat.zero_le n,
              loopHeadV2_stateV2_iff.mpr ⟨rfl, rfl, rfl⟩⟩) hExit)))))⟩

end Anneal.LoopInvV2.CountCanary

end
