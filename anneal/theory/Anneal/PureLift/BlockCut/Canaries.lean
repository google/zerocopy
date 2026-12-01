-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirWp.V2StepShield
public import Anneal.StepBound.Core
public import Anneal.StepBound.V2Loop
public import Anneal.PureLift.BlockCfg
public import Anneal.PureLift.BlockCut
public import Anneal.MirSymExec.V2

public section

namespace Anneal.PureLift.BlockCut.Canaries

open Anneal.PureLift

/-!
# Canaries for `Anneal.PureLift.BlockCut`

Exercises:
1. 4-block guard-and-loop parser CFG (`bb0` header length guard with early
   return, `bb1` loop header, `bb2` variable-credit loop body consuming 1 or 2
   bytes, `bb3` exit return) verified linearly in $O(|B|)$ via `BlockCutTable`
   + `blockCut_compose_sound` and proved totally terminating via
   `loopCut_byte_credit_sound`.
2. Concrete Profile v2 `SymTreeV2` multi-block cutpoint composition via both
   `symTreeV2_loopCut_compose` (`BlockCutV2`) and `symTreeV2_chain_cutBlocks`.
3. Pole-B negative canaries showing that a non-decreasing loop rank and a
   violated block invariant are provably rejected by the cutpoint obligations.
-/

/-! ## Canary 1: 4-Block Guard-and-Loop Parser CFG -/

/-- Parser state tracking cursor `pos`, buffer length `len`, and decoded byte
count `acc`. -/
structure ParserState where
  pos : Nat
  len : Nat
  acc : Nat

/-- Parser return outcome: `.err` on truncated header, `.ok n` on decoded
payload length `n`. -/
inductive ParserOut where
  | err
  | ok (payloadBytes : Nat)

/-- 4-block parser CFG:
- `0`: header guard (`if len - pos < 4 then return .err else pos += 4; goto 1`)
- `1`: loop header (`if len - pos == 0 then goto 3 else goto 2`)
- `2`: variable-stride body (consumes 2 bytes when `len - pos >= 2`, else 1)
- `3`: exit return (`.ret (.ok acc)`) -/
@[expose] def parserStepBb (bb : Nat) (st : ParserState) :
    BlockStepResult ParserState ParserOut :=
  match bb with
  | 0 =>
    match Nat.blt (st.len - st.pos) 4 with
    | true => .ret .err
    | false => .jump 1 ⟨st.pos + 4, st.len, st.acc⟩
  | 1 =>
    match Nat.beq (st.len - st.pos) 0 with
    | true => .jump 3 st
    | false => .jump 2 st
  | 2 =>
    match Nat.ble 2 (st.len - st.pos) with
    | true => .jump 1 ⟨st.pos + 2, st.len, st.acc + 2⟩
    | false => .jump 1 ⟨st.pos + 1, st.len, st.acc + 1⟩
  | 3 => .ret (.ok st.acc)
  | _ => .fault

/-- Per-block cutpoint invariant for `parserStepBb` parameterized by initial
buffer length `len0`. -/
@[expose] def parserInv (len0 : Nat) : BlockCutInv ParserState
  | 0, st => st.len = len0 ∧ st.pos = 0 ∧ st.acc = 0
  | 1, st => st.len = len0 ∧ st.pos ≤ st.len ∧ 4 ≤ st.pos ∧ st.acc + 4 = st.pos
  | 2, st => st.len = len0 ∧ st.pos < st.len ∧ 4 ≤ st.pos ∧ st.acc + 4 = st.pos
  | 3, st => st.len = len0 ∧ st.pos = st.len ∧ 4 ≤ st.pos ∧ st.acc + 4 = st.pos
  | _, _ => False

/-- Functional postcondition for `parserStepBb` on buffer length `len0`. -/
@[expose] def parserPost (len0 : Nat) : ParserOut → Prop
  | .err => len0 < 4
  | .ok n => 4 ≤ len0 ∧ n + 4 = len0

private theorem nat_lt_of_blt_true {a b : Nat} (h : Nat.blt a b = true) :
    a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_ge_of_blt_false {a b : Nat} (h : Nat.blt a b = false) :
    b ≤ a :=
  Nat.le_of_not_lt (fun hLt => by
    have hT : Nat.blt a b = true := Nat.ble_eq_true_of_le hLt
    rw [hT] at h
    nomatch h)

private theorem parser_bb0_vc (len0 : Nat) :
    LocalBlockEdgeVC parserStepBb (parserInv len0) (parserPost len0) 0 := by
  intro st hInv
  let ⟨hLen, hPos, hAcc⟩ := hInv
  dsimp only [parserStepBb]
  cases hBlt : Nat.blt (st.len - st.pos) 4 with
  | true =>
    have hLt := nat_lt_of_blt_true hBlt
    rw [hLen, hPos, Nat.sub_zero] at hLt
    exact hLt
  | false =>
    have hGe := nat_ge_of_blt_false hBlt
    rw [hLen, hPos, Nat.sub_zero] at hGe
    refine ⟨hLen, ?_, ?_, ?_⟩
    · rw [hPos, Nat.zero_add, hLen]; exact hGe
    · rw [hPos, Nat.zero_add]; exact Nat.le_refl 4
    · rw [hAcc, hPos]

private theorem parser_bb1_vc (len0 : Nat) :
    LocalBlockEdgeVC parserStepBb (parserInv len0) (parserPost len0) 1 := by
  intro st hInv
  let ⟨hLen, hLe, hGe4, hAcc⟩ := hInv
  dsimp only [parserStepBb]
  cases hBeq : Nat.beq (st.len - st.pos) 0 with
  | true =>
    have hSub0 : st.len - st.pos = 0 := Nat.eq_of_beq_eq_true hBeq
    have hEq : st.pos = st.len := Nat.le_antisymm hLe (Nat.le_of_sub_eq_zero hSub0)
    exact ⟨hLen, hEq, hGe4, hAcc⟩
  | false =>
    have hNe : st.len - st.pos ≠ 0 := fun h0 => by
      have hT : Nat.beq (st.len - st.pos) 0 = true := by rw [h0]; rfl
      rw [hT] at hBeq
      nomatch hBeq
    have hPosSub : 0 < st.len - st.pos := Nat.pos_of_ne_zero hNe
    have hLt : st.pos < st.len := Nat.lt_of_sub_pos hPosSub
    exact ⟨hLen, hLt, hGe4, hAcc⟩

private theorem parser_bb2_vc (len0 : Nat) :
    LocalBlockEdgeVC parserStepBb (parserInv len0) (parserPost len0) 2 := by
  intro st hInv
  let ⟨hLen, hLt, hGe4, hAcc⟩ := hInv
  dsimp only [parserStepBb]
  cases hBle : Nat.ble 2 (st.len - st.pos) with
  | true =>
    have h2 : 2 ≤ st.len - st.pos := Nat.le_of_ble_eq_true hBle
    have hPos2 : st.pos + 2 ≤ st.len := by
      have h1 := Nat.add_le_add_left h2 st.pos
      rw [Nat.add_comm st.pos (st.len - st.pos),
        Nat.sub_add_cancel (Nat.le_of_lt hLt)] at h1
      exact h1
    refine ⟨hLen, hPos2, Nat.le_trans hGe4 (Nat.le_add_right st.pos 2), ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 2 4, ← Nat.add_assoc, hAcc]
  | false =>
    refine ⟨hLen, hLt, Nat.le_trans hGe4 (Nat.le_add_right st.pos 1), ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 1 4, ← Nat.add_assoc, hAcc]

private theorem parser_bb3_vc (len0 : Nat) :
    LocalBlockEdgeVC parserStepBb (parserInv len0) (parserPost len0) 3 := by
  intro st hInv
  let ⟨hLen, hEq, hGe4, hAcc⟩ := hInv
  dsimp only [parserStepBb, parserPost]
  rw [← hLen, ← hEq]
  exact ⟨hGe4, hAcc⟩

/-- Complete 4-block `BlockCutTable` for `parserStepBb`. -/
def parserCutTable (len0 : Nat) : BlockCutTable ParserState ParserOut where
  stepBb := parserStepBb
  inv := parserInv len0
  post := parserPost len0
  activeBlocks := [0, 1, 2, 3]
  closed := by
    intro bb st hInv
    cases bb with
    | zero => exact List.Mem.head _
    | succ b1 =>
      cases b1 with
      | zero => exact List.Mem.tail _ (List.Mem.head _)
      | succ b2 =>
        cases b2 with
        | zero => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | succ b3 =>
          cases b3 with
          | zero =>
            exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          | succ _ => exact False.elim hInv
  localChecks :=
    ⟨parser_bb0_vc len0,
      ⟨parser_bb1_vc len0,
        ⟨parser_bb2_vc len0,
          ⟨parser_bb3_vc len0, trivial⟩⟩⟩⟩

/-- $O(|B|)$ partial correctness of the 4-block parser CFG for all buffer
lengths `len0` and all fuel budgets. -/
theorem canary_parser_blockCut_partial (len0 fuel : Nat) :
    BlockCfgPartialSpec
      (runBlockCfg parserStepBb 0 ⟨0, len0, 0⟩ fuel) (parserPost len0) :=
  blockCut_compose_sound (parserCutTable len0) fuel 0 ⟨0, len0, 0⟩
    ⟨rfl, rfl, rfl⟩

private theorem nat_sub_sub_self {a b : Nat} (h : b ≤ a) :
    a - (a - b) = b := by
  have h1 : (a - (a - b)) + (a - b) = b + (a - b) := by
    rw [Nat.sub_add_cancel (Nat.sub_le a b), Nat.add_comm, Nat.sub_add_cancel h]
  exact Nat.add_right_cancel h1

/-- Total termination of the 4-block parser loop via `loopCut_byte_credit_sound`
(`K = 2`, `C = 2`, byte credit `st.len - st.pos`) when `4 ≤ len0`, proving
exact return value `.ok (len0 - 4)` within `1 + (2 * (len0 - 4) + 2)` CFG
steps. -/
theorem canary_parser_loopCut_total (len0 : Nat) (hGe4 : 4 ≤ len0) :
    ∃ v : ParserOut,
      runBlockCfg parserStepBb 0 ⟨0, len0, 0⟩
        (1 + (2 * (len0 - 4) + 2)) = .ret v ∧
      v = .ok (len0 - 4) := by
  have hStep0 :
      parserStepBb 0 ⟨0, len0, 0⟩ = .jump 1 ⟨4, len0, 0⟩ := by
    dsimp only [parserStepBb]
    have hNotLt : Nat.blt (len0 - 0) 4 = false := by
      cases hB : Nat.blt (len0 - 0) 4 with
      | false => rfl
      | true =>
        have hLt := nat_lt_of_blt_true hB
        rw [Nat.sub_zero] at hLt
        exact False.elim (Nat.not_le_of_gt hLt hGe4)
    rw [hNotLt]
    rfl
  have hLoop :=
    loopCut_byte_credit_sound parserStepBb 1 2 2
      (fun st => parserInv len0 1 st)
      (fun st => st.len - st.pos)
      (fun out => out = .ok (len0 - 4))
      (by
        intro st hInv
        let ⟨hLen, hLe, hGe, hAcc⟩ := hInv
        cases hBeq : Nat.beq (st.len - st.pos) 0 with
        | true =>
          left
          have hSub0 : st.len - st.pos = 0 := Nat.eq_of_beq_eq_true hBeq
          have hEq : st.pos = st.len :=
            Nat.le_antisymm hLe (Nat.le_of_sub_eq_zero hSub0)
          have hAccEq : st.acc = len0 - 4 := by
            have h1 : st.acc + 4 = len0 := by rw [hAcc, hEq, hLen]
            rw [← h1, Nat.add_sub_cancel]
          have hStep1Exit : parserStepBb 1 st = .jump 3 st := by
            dsimp only [parserStepBb]; rw [hBeq]; rfl
          refine ⟨.ok st.acc, ?_, congrArg ParserOut.ok hAccEq⟩
          rw [runBlockCfg_succ, hStep1Exit]
          dsimp only
          rw [runBlockCfg_succ]
          rfl
        | false =>
          right
          have hNe : st.len - st.pos ≠ 0 := fun h0 => by
            have hT : Nat.beq (st.len - st.pos) 0 = true := by rw [h0]; rfl
            rw [hT] at hBeq
            nomatch hBeq
          have hLt : st.pos < st.len := Nat.lt_of_sub_pos (Nat.pos_of_ne_zero hNe)
          have hStep1 : parserStepBb 1 st = .jump 2 st := by
            dsimp only [parserStepBb]; rw [hBeq]; rfl
          cases hBle : Nat.ble 2 (st.len - st.pos) with
          | true =>
            have h2 : 2 ≤ st.len - st.pos := Nat.le_of_ble_eq_true hBle
            have hPos2 : st.pos + 2 ≤ st.len := by
              have h1 := Nat.add_le_add_left h2 st.pos
              rw [Nat.add_comm st.pos (st.len - st.pos),
                Nat.sub_add_cancel (Nat.le_of_lt hLt)] at h1
              exact h1
            let st' : ParserState := ⟨st.pos + 2, st.len, st.acc + 2⟩
            have hStep2 : parserStepBb 2 st = .jump 1 st' := by
              dsimp only [parserStepBb, st']; rw [hBle]; rfl
            have hSubEq : st.len - st.pos - (st'.len - st'.pos) = 2 := by
              dsimp only [st']
              rw [Nat.sub_add_eq, nat_sub_sub_self h2]
            have hCredLt : st'.len - st'.pos < st.len - st.pos := by
              dsimp only [st']
              rw [Nat.sub_add_eq]
              have hPosRem : 0 < st.len - st.pos := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2
              exact Nat.sub_lt hPosRem (Nat.zero_lt_succ 1)
            refine ⟨2, st', hCredLt, ?_,
              CfgReachesBb.jump hStep1 (CfgReachesBb.jump hStep2 (CfgReachesBb.refl 1 st')),
              ⟨hLen, hPos2, Nat.le_trans hGe (Nat.le_add_right st.pos 2), ?_⟩⟩
            · rw [hSubEq]; exact Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)
            · dsimp only [st']
              rw [Nat.add_assoc, Nat.add_comm 2 4, ← Nat.add_assoc, hAcc]
          | false =>
            let st' : ParserState := ⟨st.pos + 1, st.len, st.acc + 1⟩
            have hStep2 : parserStepBb 2 st = .jump 1 st' := by
              dsimp only [parserStepBb, st']; rw [hBle]; rfl
            have h1Le : 1 ≤ st.len - st.pos := Nat.pos_of_ne_zero hNe
            have hSubEq : st.len - st.pos - (st'.len - st'.pos) = 1 := by
              dsimp only [st']
              rw [Nat.sub_add_eq, nat_sub_sub_self h1Le]
            have hCredLt : st'.len - st'.pos < st.len - st.pos := by
              dsimp only [st']
              rw [Nat.sub_add_eq]
              exact Nat.sub_lt h1Le (Nat.zero_lt_succ 0)
            refine ⟨2, st', hCredLt, ?_,
              CfgReachesBb.jump hStep1 (CfgReachesBb.jump hStep2 (CfgReachesBb.refl 1 st')),
              ⟨hLen, hLt, Nat.le_trans hGe (Nat.le_add_right st.pos 1), ?_⟩⟩
            · rw [hSubEq]; exact Nat.le_refl 2
            · dsimp only [st']
              rw [Nat.add_assoc, Nat.add_comm 1 4, ← Nat.add_assoc, hAcc])
      ⟨4, len0, 0⟩
      ⟨rfl, hGe4, Nat.le_refl 4, rfl⟩
  let ⟨v, hLoopRun, hPost⟩ := hLoop
  refine ⟨v, ?_, hPost⟩
  rw [Nat.add_comm 1 _, runBlockCfg_jump_step hStep0]
  exact hLoopRun

/-! ## Canary 2: Concrete Profile v2 `SymTreeV2` Cutpoint Composition -/

/-- 3-block Profile v2 MIR body:
- `bb0`: `_2 = !(_1); goto bb1`
- `bb1` (cutpoint): `_0 = move _2; goto bb2`
- `bb2`: `return` -/
@[expose] def v2CutNotBody : Trusted.MirAst.Body :=
  { identity := "canary::v2_block_cut_not"
    isUnsafe := false
    locals := [.bool, .bool, .bool]
    argumentCount := 1
    basicBlocks :=
      [ { statements :=
            [.assign ⟨2, []⟩ (.unaryOp .not (.copy ⟨1, []⟩))]
          terminator := .goto 1 }
      , { statements :=
            [.assign ⟨0, []⟩ (.use (.move ⟨2, []⟩))]
          terminator := .goto 2 }
      , { statements := []
          terminator := .return_ } ] }

/-- Single-body Profile v2 program wrapping `v2CutNotBody`. -/
@[expose] def v2CutNotProg : Trusted.MirAst.Program :=
  { bodies := [v2CutNotBody]
    pointerWidthBits := 64
    mirProfileVersion := 2
    scope := .unit }

private theorem v2CutNot_stage1_tree :
    Anneal.MirSymExec.V2.symExecTreeV2 v2CutNotBody
      (symCutConfig_of_cutList [1]) 10
      (Anneal.MirSymExec.V2.initSymFrameV2 0 v2CutNotBody) [] =
      .ok (.cutBlock 1
        { defId := 0
          blockIdx := 1
          stmtIdx := 0
          locals := [.uninit .bool, .val (.arg 0), .val (.boolNot (.arg 0))] }
        [ .checkVal (.arg 0) .bool
        , .checkVal (.boolNot (.arg 0)) .bool ]) := rfl

private theorem v2CutNot_stage2_tree :
    Anneal.MirSymExec.V2.symExecTreeV2 v2CutNotBody
      Anneal.MirSymExec.V2.SymCutConfigV2.empty 10
      { defId := 0
        blockIdx := 1
        stmtIdx := 0
        locals := [.uninit .bool, .val (.arg 0), .val (.boolNot (.arg 0))] } [] =
      .ok (.ret .bool (.boolNot (.arg 0))
        [.checkVal (.boolNot (.arg 0)) .bool]) := rfl

/-- End-to-end Profile v2 cutpoint verification via `symTreeV2_loopCut_compose`
and `BlockCutV2` (`bb1` -> `bb2` -> `.done`), discharging `WellFormedV2`,
`BehaviorV2`, and `SatisfiesPostV2` for all valid boolean entry arguments. -/
theorem canary_v2_blockCut_verified (q : Trusted.MirSemantics.Query)
    (hValid : Trusted.MirSemantics.ValidEntryArgsV2 v2CutNotBody q) :
    ∃ b : Bool, q.args = [.bool b] ∧
      Trusted.MirSemantics.WellFormedV2
        (Trusted.MirSemantics.entryProgForBody v2CutNotProg 0) q ∧
      Trusted.MirSemantics.BehaviorV2
        (Trusted.MirSemantics.entryProgForBody v2CutNotProg 0) q
        (.returned ⟨.bool (!b), q.callerMem⟩) ∧
      Trusted.MirSemantics.SatisfiesPostV2
        (Trusted.MirSemantics.entryProgForBody v2CutNotProg 0) q
        (fun o => o = .returned ⟨.bool (!b), q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ :=
    Anneal.MirWp.checkArgsMatchV2_singleton_inv hValid.2.1
  cases hV : v with
  | bool b =>
    rw [hV] at hArgs
    let pE := Trusted.MirSemantics.entryProgForBody v2CutNotProg 0
    let mem0 := Trusted.MirSemantics.entryMemoryWithCaller q.callerMem
    let s1 := Anneal.MirWp.stateV2
      (Anneal.MirWp.frameV2 0 1 0
        [ Trusted.MirSemantics.liveUninitSlot .bool
        , .immediate (some (.bool b))
        , .immediate (some (.bool (!b))) ])
      q.callerMem mem0
    let s1Mid := Anneal.MirWp.stateV2
      (Anneal.MirWp.frameV2 0 1 1
        [ .immediate (some (.bool (!b)))
        , .immediate (some (.bool b))
        , Trusted.MirSemantics.liveUninitSlot .bool ])
      q.callerMem mem0
    let s2 := Anneal.MirWp.stateV2
      (Anneal.MirWp.frameV2 0 2 0
        [ .immediate (some (.bool (!b)))
        , .immediate (some (.bool b))
        , Trusted.MirSemantics.liveUninitSlot .bool ])
      q.callerMem mem0
    have hStep1a : Trusted.MirSemantics.evalStepV2 pE s1 = .step s1Mid := by
      have hRv := Anneal.MirSymExec.V2.evalRvalueV2_use_move_ok
        (bodyLocals := v2CutNotBody.locals)
        (locals := [ Trusted.MirSemantics.liveUninitSlot .bool
                   , .immediate (some (.bool b))
                   , .immediate (some (.bool (!b))) ])
        (locals' := [ Trusted.MirSemantics.liveUninitSlot .bool
                    , .immediate (some (.bool b))
                    , Trusted.MirSemantics.liveUninitSlot .bool ])
        (mem := mem0) (lid := 2) (ty := .bool) (dstTy := .bool)
        (v := .bool (!b)) rfl rfl rfl rfl rfl
      exact Anneal.MirWp.evalStepV2_assign_local
        (p := pE) (body := v2CutNotBody) (bb :=
          { statements := [.assign ⟨0, []⟩ (.use (.move ⟨2, []⟩))]
            terminator := .goto 2 })
        rfl rfl rfl rfl hRv
        (Anneal.MirWp.writePlaceDestV2_immediate_ok rfl rfl rfl)
        rfl
    have hStep1b : Trusted.MirSemantics.evalStepV2 pE s1Mid = .step s2 :=
      Anneal.MirWp.evalStepV2_goto
        (p := pE) (body := v2CutNotBody) (bb :=
          { statements := [.assign ⟨0, []⟩ (.use (.move ⟨2, []⟩))]
            terminator := .goto 2 })
        rfl rfl rfl rfl rfl
    have hDone2 :
        Trusted.MirSemantics.evalStepV2 pE s2 =
          .done (.returned ⟨.bool (!b), q.callerMem⟩) :=
      Anneal.MirSymExec.V2.evalStepV2_return_entry_any
        (p := pE) (body := v2CutNotBody) (bb :=
          { statements := [], terminator := .return_ })
        hValid.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    let cut : BlockCutV2 pE (fun o => o = .returned ⟨.bool (!b), q.callerMem⟩) :=
      { inv := fun bb st =>
          (bb = 1 ∧ st = s1) ∨ (bb = 2 ∧ st = s2)
        rank := fun st =>
          match st.frames with
          | fr :: _ => if Nat.beq fr.blockIdx 1 then 1 else 0
          | [] => 0
        bodyBound := 2
        exitBound := 1
        stepOk := by
          intro bb st hInv
          cases hInv with
          | inl h1 =>
            right
            rw [h1.2]
            refine ⟨2, s2, Nat.le_refl 2, ?_, ⟨2, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
            · exact Anneal.StepBound.StepsToV2.step
                (Anneal.StepBound.stepV2_iff_evalStepV2.mpr hStep1a)
                (Anneal.StepBound.StepsToV2.step
                  (Anneal.StepBound.stepV2_iff_evalStepV2.mpr hStep1b)
                  (Anneal.StepBound.StepsToV2.refl s2))
            · exact Nat.zero_lt_succ 0
          | inr h2 =>
            left
            rw [h2.2]
            exact Or.inl ⟨.returned ⟨.bool (!b), q.callerMem⟩,
              Anneal.StepBound.stepV2_iff_evalStepV2.mpr hDone2, rfl⟩ }
    have hArgLen : ∀ k, k < v2CutNotBody.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      cases k with
      | zero => rw [hArgs]; exact ⟨.bool b, rfl⟩
      | succ k' =>
        exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
    have hEvB : (Anneal.MirSymExec.V2.SymValV2.arg 0).eval q.args =
        some (.bool b) := by
      dsimp only [Anneal.MirSymExec.V2.SymValV2.eval]; rw [hArgs]; rfl
    have hEvNot :
        (Anneal.MirSymExec.V2.SymValV2.boolNot (.arg 0)).eval q.args =
          some (.bool (!b)) := by
      dsimp only [Anneal.MirSymExec.V2.SymValV2.eval]; rw [hArgs]; rfl
    have hFrConc :
        ({ defId := 0, blockIdx := 1, stmtIdx := 0,
           locals := [.uninit .bool, .val (.arg 0), .val (.boolNot (.arg 0))] } :
          Anneal.MirSymExec.V2.SymFrameV2).concretize q.args =
          some (Anneal.MirWp.frameV2 0 1 0
            [ Trusted.MirSemantics.liveUninitSlot .bool
            , .immediate (some (.bool b))
            , .immediate (some (.bool (!b))) ]) := by
      dsimp only [Anneal.MirSymExec.V2.SymFrameV2.concretize,
        Anneal.MirSymExec.V2.concretizeLocalsV2,
        Anneal.MirSymExec.V2.SymSlotV2.concretize,
        Anneal.MirSymExec.V2.SymValV2.eval]
      rw [hArgs]; rfl
    have hRes := symTreeV2_loopCut_compose
      (p := v2CutNotProg) (defId := 0) (body := v2CutNotBody) (q := q)
      (cutBlocks := [1]) (fuel := 10)
      (out := .returned ⟨.bool (!b), q.callerMem⟩)
      cut rfl (by decide) hValid rfl hArgLen v2CutNot_stage1_tree
      ⟨⟨⟨.bool b, hEvB, rfl⟩, ⟨.bool (!b), hEvNot, rfl⟩, trivial⟩,
        Anneal.MirWp.frameV2 0 1 0
          [ Trusted.MirSemantics.liveUninitSlot .bool
          , .immediate (some (.bool b))
          , .immediate (some (.bool (!b))) ],
        hFrConc, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨b, hArgs, hRes⟩
  | optionVal o => rw [hV] at hCheck; cases o <;> cases hCheck
  | boxPtr _ o => rw [hV] at hCheck; cases o <;> cases hCheck
  | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | tuple _ | array _ | rangeTo _ | rangeFrom _
  | range _ _ | vec _ _ _ | bytes _ => rw [hV] at hCheck; cases hCheck

/-- Profile v2 two-stage symbolic tree chaining canary across cutpoint `bb1`
using `symTreeV2_chain_cutBlocks`. -/
theorem canary_v2_chain_cutBlocks_runs (q : Trusted.MirSemantics.Query)
    (hValid : Trusted.MirSemantics.ValidEntryArgsV2 v2CutNotBody q) :
    ∃ b : Bool, q.args = [.bool b] ∧
      Anneal.MirWp.RunsV2 (Trusted.MirSemantics.entryProgForBody v2CutNotProg 0)
        (fun o => o = .returned ⟨.bool (!b), q.callerMem⟩)
        (Anneal.MirWp.stateV2
          (Anneal.MirWp.frameV2 0 0 0
            (Trusted.MirSemantics.initLocalsLoop v2CutNotBody q.args 0
              v2CutNotBody.locals))
          q.callerMem
          (Trusted.MirSemantics.entryMemoryWithCaller q.callerMem)) := by
  let ⟨v, hArgs, hCheck⟩ :=
    Anneal.MirWp.checkArgsMatchV2_singleton_inv hValid.2.1
  cases hV : v with
  | bool b =>
    rw [hV] at hArgs
    have hArgLen : ∀ k, k < v2CutNotBody.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      cases k with
      | zero => rw [hArgs]; exact ⟨.bool b, rfl⟩
      | succ k' =>
        exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
    have hEvB : (Anneal.MirSymExec.V2.SymValV2.arg 0).eval q.args =
        some (.bool b) := by
      dsimp only [Anneal.MirSymExec.V2.SymValV2.eval]; rw [hArgs]; rfl
    have hEvNot :
        (Anneal.MirSymExec.V2.SymValV2.boolNot (.arg 0)).eval q.args =
          some (.bool (!b)) := by
      dsimp only [Anneal.MirSymExec.V2.SymValV2.eval]; rw [hArgs]; rfl
    have hCutLs :
        Anneal.MirSymExec.V2.concretizeLocalsV2 q.args
          [.uninit .bool, .val (.arg 0), .val (.boolNot (.arg 0))] =
          some [ Trusted.MirSemantics.liveUninitSlot .bool
               , .immediate (some (.bool b))
               , .immediate (some (.bool (!b))) ] := by
      dsimp only [Anneal.MirSymExec.V2.concretizeLocalsV2,
        Anneal.MirSymExec.V2.SymSlotV2.concretize,
        Anneal.MirSymExec.V2.SymValV2.eval]
      rw [hArgs]; rfl
    let cutFr : Anneal.MirSymExec.V2.SymFrameV2 :=
      { defId := 0
        blockIdx := 1
        stmtIdx := 0
        locals := [.uninit .bool, .val (.arg 0), .val (.boolNot (.arg 0))] }
    have hFrConc :
        cutFr.concretize q.args =
          some (Anneal.MirWp.frameV2 0 1 0
            [ Trusted.MirSemantics.liveUninitSlot .bool
            , .immediate (some (.bool b))
            , .immediate (some (.bool (!b))) ]) := by
      dsimp only [Anneal.MirSymExec.V2.SymFrameV2.concretize, cutFr]
      rw [hCutLs]
    have hRuns := symTreeV2_chain_cutBlocks
      (p := Trusted.MirSemantics.entryProgForBody v2CutNotProg 0)
      (defId := 0) (body := v2CutNotBody) (q := q)
      (post := fun o => o = .returned ⟨.bool (!b), q.callerMem⟩)
      (cutBb := 1) (cutFrame := cutFr)
      (onCutBlock2 := fun _ _ => False)
      hValid.1 rfl rfl hArgLen v2CutNot_stage1_tree v2CutNot_stage2_tree
      ⟨_, hCutLs⟩
      ⟨⟨⟨.bool b, hEvB, rfl⟩, ⟨.bool (!b), hEvNot, rfl⟩, trivial⟩,
        _, hFrConc, rfl, hFrConc⟩
      ⟨⟨⟨.bool (!b), hEvNot, rfl⟩, trivial⟩, .bool (!b), hEvNot, rfl, rfl, rfl⟩
      (fun _ _ h => False.elim h)
    exact ⟨b, hArgs, hRuns⟩
  | optionVal o => rw [hV] at hCheck; cases o <;> cases hCheck
  | boxPtr _ o => rw [hV] at hCheck; cases o <;> cases hCheck
  | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | tuple _ | array _ | rangeTo _ | rangeFrom _
  | range _ _ | vec _ _ _ | bytes _ => rw [hV] at hCheck; cases hCheck

/-! ## Canary 3: Pole-B Negative Canaries -/

/-- Spinning block stepper that never changes state (`bb 0 -> bb 0`). -/
@[expose] def spinStepBb (bb : Nat) (st : Nat) : BlockStepResult Nat Nat :=
  match bb with
  | 0 => .jump 0 st
  | _ => .fault

/-- Pole-B negative canary: a constant (non-decreasing) rank `fun _ => 5` on
`spinStepBb` makes the `LoopCut` strict-decrease hypothesis provably false. -/
theorem canary_neg_nondecreasing_rank :
    ¬ (∀ st : Nat,
      (st = 1) →
      ∃ st' : Nat,
        spinStepBb 0 st = .jump 0 st' ∧
        (fun _ : Nat => 5) st' < (fun _ : Nat => 5) st) := by
  intro h
  let ⟨st', _, hLt⟩ := h 1 rfl
  exact Nat.lt_irrefl 5 hLt

/-- Unguarded broken parser block stepper: jumps directly from `bb0` to `bb1`
without checking `len - pos >= 4`. -/
@[expose] def unguardedParserStepBb (bb : Nat) (st : ParserState) :
    BlockStepResult ParserState ParserOut :=
  match bb with
  | 0 => .jump 1 ⟨st.pos + 4, st.len, st.acc⟩
  | _ => parserStepBb bb st

/-- Pole-B negative canary: omitting the header length guard in `bb0` violates
`LocalBlockVC` on a 2-byte buffer (`len0 = 2`). -/
theorem canary_neg_violated_block_inv :
    ¬ LocalBlockVC unguardedParserStepBb (parserInv 2) (parserPost 2) := by
  intro hVC
  have h0 := hVC 0 ⟨0, 2, 0⟩ ⟨rfl, rfl, rfl⟩
  dsimp only [unguardedParserStepBb, parserInv] at h0
  have hBad : 4 ≤ 2 := h0.2.1
  have h1 := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hBad)
  nomatch h1

end Anneal.PureLift.BlockCut.Canaries

end
