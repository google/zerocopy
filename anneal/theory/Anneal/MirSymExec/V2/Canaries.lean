-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2

/-!
# Canaries for `Anneal.MirSymExec.V2`

Exercises:
1. Straight-line memory-copy aggregate construction (`(u8, u32)` tuple) with
   `StorageLive`/`StorageDead`/`Nop`/`Goto`/`Return`.
2. Shared reference reborrow (`Rvalue.ref .shared ⟨1, [.deref]⟩`) and
   `Rvalue.useRetag` over arbitrary `CallerMemory`.
3. Boolean control flow (`switchInt` -> `splitBool`, `unaryOp .not`, and
   `assert` -> `assertGuard`).
4. Modular block cutpoint (`SymCutConfigV2.cutBlocks := [1]`) composed with an
   independent `RunsV2` continuation.
5. Fail-closed negative canaries (`.outOfFuel`, `.unsupportedStmt`,
   `.unsupportedTerm`).
6. Pure wire-codec encoder (`encode_header`: three `u32::to_le_bytes` calls,
   twelve `.constantIndex` byte reads, and `.aggregateArray` `[u8; 12]`).
7. Pure wire-codec decoder and bit-packer (`.field` tuple projections,
   `u16::from_le_bytes`, `.cast .intToInt`, `.binaryOp .shl`/`.bitOr`).
8. Overflow-checked arithmetic (`.binaryOp .addWithOverflow`, single-level
   tuple `.field` moves via `SymSlotV2.partialTuple`, and `.assert`).
9. Fail-closed negative canaries for unsupported binary ops (`.offset`),
   casts (`.ptrToPtr`), core calls (`.sliceLen`), and out-of-bounds
   `.constantIndex` projections.
-/

public section

namespace Anneal.MirSymExec.V2.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp Anneal.MirSymExec.V2

@[expose] def mkCanaryBody (name : String) (locals : List MirTy)
    (argCount : Nat) (bbs : List BasicBlock) : Body :=
  { identity := name
    isUnsafe := false
    locals := locals
    argumentCount := argCount
    basicBlocks := bbs }

@[expose] def mkCanaryProg (b : Body) : Program :=
  { bodies := [b]
    pointerWidthBits := 64
    mirProfileVersion := 2
    scope := .unit }

/-! ## Canary 1: Straight-line Memory-Copy Aggregate Tuple `(u8, u32)` -/

@[expose] def tupleTy : MirTy := .tuple [.int .i8 false, .int .i32 false]

@[expose] def tupleBody : Body :=
  mkCanaryBody "canary::mk_pair"
    [tupleTy, .int .i8 false, .int .i32 false, .int .i8 false] 2
    [ { statements :=
          [ .storageLive 3
          , .nop
          , .assign ⟨3, []⟩ (.use (.copy ⟨1, []⟩))
          , .assign ⟨0, []⟩ (.aggregateTuple [.move ⟨3, []⟩, .copy ⟨2, []⟩])
          , .storageDead 3 ]
        terminator := .goto 1 }
    , { statements := []
        terminator := .return_ } ]

@[expose] def tupleProg : Program := mkCanaryProg tupleBody

private theorem canary_tuple_tree :
    symExecTreeV2 tupleBody SymCutConfigV2.empty 10 (initSymFrameV2 0 tupleBody) [] =
      .ok (.ret tupleTy (.tuple [.arg 0, .arg 1])
        [ .checkVal (.arg 0) (.int .i8 false)
        , .checkVal (.arg 0) (.int .i8 false)
        , .checkVal (.arg 1) (.int .i32 false)
        , .checkVal (.tuple [.arg 0, .arg 1]) tupleTy ]) := rfl

theorem canary_tuple_verified (q : Query) (hValid : ValidEntryArgsV2 tupleBody q) :
    ∃ a b : Val, q.args = [a, b] ∧
      WellFormedV2 (entryProgForBody tupleProg 0) q ∧
      BehaviorV2 (entryProgForBody tupleProg 0) q
        (.returned ⟨.tuple [a, b], q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody tupleProg 0) q
        (fun o => o = .returned ⟨.tuple [a, b], q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 q.args [.int .i8 false, .int .i32 false] = true :=
    hValid.2.1
  cases hArgs : q.args with
  | nil => rw [hArgs] at hMatch; cases hMatch
  | cons a rest =>
    rw [hArgs] at hMatch
    have hCa : checkValV2 a (.int .i8 false) = true :=
      ((Bool.and_eq_true _ _).mp hMatch).1
    have hMatchRest : checkArgsMatchV2 rest [.int .i32 false] = true :=
      ((Bool.and_eq_true _ _).mp hMatch).2
    let ⟨b, hRestEq, hCb⟩ := checkArgsMatchV2_singleton_inv hMatchRest
    rw [hRestEq] at hArgs
    have hCt : checkValV2 (.tuple [a, b]) tupleTy = true := by
      dsimp only [tupleTy, checkValV2, checkValV2List]
      rw [hCa, hCb]; rfl
    have hArgLen : ∀ k, k < tupleBody.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      cases k with
      | zero => rw [hArgs]; exact ⟨a, rfl⟩
      | succ k1 =>
        cases k1 with
        | zero => rw [hArgs]; exact ⟨b, rfl⟩
        | succ k2 =>
          exact False.elim (Nat.not_lt_zero k2
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
    have hEvA : (SymValV2.arg 0).eval q.args = some a := by
      dsimp only [SymValV2.eval]; rw [hArgs]; rfl
    have hEvB : (SymValV2.arg 1).eval q.args = some b := by
      dsimp only [SymValV2.eval]; rw [hArgs]; rfl
    have hEvT : (SymValV2.tuple [.arg 0, .arg 1]).eval q.args =
        some (.tuple [a, b]) := by
      dsimp only [SymValV2.eval]; rw [hArgs]; rfl
    have hRefT : refsValidInMem (entryMemoryWithCaller q.callerMem) tupleTy
        (.tuple [a, b]) = true := by
      cases a <;> cases b <;> rfl
    have hDisjT : spansPairwiseDisjoint
        (valueAccessSpans (entryMemoryWithCaller q.callerMem) tupleTy
          (.tuple [a, b])) = true := by
      cases a <;> cases b <;> rfl
    have hRes := symExecV2_exact_of_tree
      (p := tupleProg) (defId := 0) (body := tupleBody) (q := q)
      (onCutBlock := fun _ _ => False) (onCutCall := fun _ _ _ _ _ => False)
      rfl (by decide) hValid rfl hArgLen canary_tuple_tree
      (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
      ⟨⟨⟨a, hEvA, hCa⟩, ⟨a, hEvA, hCa⟩, ⟨b, hEvB, hCb⟩,
        ⟨.tuple [a, b], hEvT, hCt⟩, trivial⟩,
        .tuple [a, b], hEvT, hRefT, hDisjT, rfl⟩
    exact ⟨a, b, by rw [hRestEq], hRes⟩

/-! ## Canary 2: Reference Reborrow (`Rvalue.ref` deref) & `Rvalue.useRetag` -/

@[expose] def refU8Ty : MirTy := .ref .shared (.int .i8 false)

@[expose] def reborrowBody : Body :=
  mkCanaryBody "canary::reborrow_u8" [refU8Ty, refU8Ty, refU8Ty] 1
    [ { statements :=
          [ .assign ⟨2, []⟩ (.ref .shared ⟨1, [.deref]⟩)
          , .assign ⟨0, []⟩ (.useRetag (.move ⟨2, []⟩)) ]
        terminator := .return_ } ]

@[expose] def reborrowProg : Program := mkCanaryProg reborrowBody

private theorem canary_reborrow_tree :
    symExecTreeV2 reborrowBody SymCutConfigV2.empty 10 (initSymFrameV2 0 reborrowBody) [] =
      .ok (.ret refU8Ty (.arg 0)
        [ .reborrowValid .shared (.int .i8 false) (.arg 0)
        , .checkVal (.arg 0) refU8Ty
        , .refsValid (.arg 0) refU8Ty
        , .checkVal (.arg 0) refU8Ty ]) := rfl

theorem canary_reborrow_verified (q : Query) (hValid : ValidEntryArgsV2 reborrowBody q) :
    ∃ v : Val, q.args = [v] ∧
      WellFormedV2 (entryProgForBody reborrowProg 0) q ∧
      BehaviorV2 (entryProgForBody reborrowProg 0) q (.returned ⟨v, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody reborrowProg 0) q
        (fun o => o = .returned ⟨v, q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  have hRV : refsValidInMem (entryMemoryWithCaller q.callerMem) refU8Ty v = true := by
    have h := hValid.2.2.1
    rw [hArgs] at h
    exact ((Bool.and_eq_true _ _).mp h).1
  have hRefOk : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared (.int .i8 false) v = .ok () := by
    unfold refU8Ty refsValidInMem at hRV
    cases hR : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared (.int .i8 false) v with
    | ok u => cases u; rfl
    | error _ => rw [hR] at hRV; cases hRV
  have hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller q.callerMem) refU8Ty v) = true := by
    have h := hValid.2.2.2
    rw [hArgs] at h
    change spansPairwiseDisjoint (refAccessSpans refU8Ty v ++ []) = true at h
    rw [List.append_nil] at h
    exact h
  have hArgLen : ∀ k, k < reborrowBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨v, rfl⟩
    | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
  have hEv : (SymValV2.arg 0).eval q.args = some v := by
    dsimp only [SymValV2.eval]; rw [hArgs]; rfl
  have hRes := symExecV2_exact_of_tree
    (p := reborrowProg) (defId := 0) (body := reborrowBody) (q := q)
    (onCutBlock := fun _ _ => False) (onCutCall := fun _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_reborrow_tree
    (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨v, hEv, hRefOk⟩, ⟨v, hEv, hCheck⟩, ⟨v, hEv, hRV⟩,
      ⟨v, hEv, hCheck⟩, trivial⟩, v, hEv, hRV, hDisj, rfl⟩
  exact ⟨v, hArgs, hRes⟩

/-! ## Canary 3: Boolean `switchInt`, `unaryOp .not`, and `assert` -/

@[expose] def boolBranchBody : Body :=
  mkCanaryBody "canary::not_via_branch" [.bool, .bool, .bool] 1
    [ { statements := []
        terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, 1)], 2⟩ }
    , { statements := [.assign ⟨2, []⟩ (.unaryOp .not (.copy ⟨1, []⟩))]
        terminator := .assert (.copy ⟨2, []⟩) true .boundsCheck 3 .continue_ }
    , { statements := [.assign ⟨2, []⟩ (.unaryOp .not (.copy ⟨1, []⟩))]
        terminator := .assert (.copy ⟨2, []⟩) false .boundsCheck 3 .continue_ }
    , { statements := [.assign ⟨0, []⟩ (.use (.move ⟨2, []⟩))]
        terminator := .return_ } ]

@[expose] def boolBranchProg : Program := mkCanaryProg boolBranchBody

private theorem canary_bool_branch_tree :
    symExecTreeV2 boolBranchBody SymCutConfigV2.empty 10 (initSymFrameV2 0 boolBranchBody) [] =
      .ok (.splitBool (.arg 0) []
        (.assertGuard (.boolNot (.arg 0)) true
          [.checkVal (.arg 0) .bool, .checkVal (.boolNot (.arg 0)) .bool]
          (.ret .bool (.boolNot (.arg 0))
            [.checkVal (.boolNot (.arg 0)) .bool]))
        (.assertGuard (.boolNot (.arg 0)) false
          [.checkVal (.arg 0) .bool, .checkVal (.boolNot (.arg 0)) .bool]
          (.ret .bool (.boolNot (.arg 0))
            [.checkVal (.boolNot (.arg 0)) .bool]))) := rfl

theorem canary_bool_branch_verified (q : Query)
    (hValid : ValidEntryArgsV2 boolBranchBody q) :
    ∃ b : Bool, q.args = [.bool b] ∧
      WellFormedV2 (entryProgForBody boolBranchProg 0) q ∧
      BehaviorV2 (entryProgForBody boolBranchProg 0) q
        (.returned ⟨.bool (!b), q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody boolBranchProg 0) q
        (fun o => o = .returned ⟨.bool (!b), q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  cases hV : v with
  | bool b =>
    rw [hV] at hArgs
    have hArgLen : ∀ k, k < boolBranchBody.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      cases k with
      | zero => rw [hArgs]; exact ⟨.bool b, rfl⟩
      | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
    have hEvB : (SymValV2.arg 0).eval q.args = some (.bool b) := by
      dsimp only [SymValV2.eval]; rw [hArgs]; rfl
    have hEvNot : (SymValV2.boolNot (.arg 0)).eval q.args = some (.bool (!b)) := by
      dsimp only [SymValV2.eval]; rw [hArgs]; rfl
    have hRes := symExecV2_exact_of_tree
      (p := boolBranchProg) (defId := 0) (body := boolBranchBody) (q := q)
      (out := .returned ⟨.bool (!b), q.callerMem⟩)
      (onCutBlock := fun _ _ => False) (onCutCall := fun _ _ _ _ _ => False)
      rfl (by decide) hValid rfl hArgLen canary_bool_branch_tree
      (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
      ⟨trivial, b, hEvB,
        fun hF => by
          subst hF
          exact ⟨⟨⟨.bool false, hEvB, rfl⟩, ⟨.bool true, hEvNot, rfl⟩, trivial⟩,
            hEvNot, ⟨⟨.bool true, hEvNot, rfl⟩, trivial⟩,
            .bool true, hEvNot, rfl, rfl, rfl⟩,
        fun hT => by
          subst hT
          exact ⟨⟨⟨.bool true, hEvB, rfl⟩, ⟨.bool false, hEvNot, rfl⟩, trivial⟩,
            hEvNot, ⟨⟨.bool false, hEvNot, rfl⟩, trivial⟩,
            .bool false, hEvNot, rfl, rfl, rfl⟩⟩
    exact ⟨b, hArgs, hRes⟩
  | optionVal o => rw [hV] at hCheck; cases o <;> cases hCheck
  | boxPtr _ o => rw [hV] at hCheck; cases o <;> cases hCheck
  | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | tuple _ | array _ | rangeTo _ | rangeFrom _
  | range _ _ | vec _ _ _ | bytes _ => rw [hV] at hCheck; cases hCheck

/-! ## Canary 4: Modular Block Cutpoint Composition (`cutBlocks := [1]`) -/

@[expose] def cutBody : Body :=
  mkCanaryBody "canary::cut_id" [.bool, .bool] 1
    [ { statements := [.assign ⟨0, []⟩ (.use (.move ⟨1, []⟩))]
        terminator := .goto 1 }
    , { statements := []
        terminator := .return_ } ]

@[expose] def cutProg : Program := mkCanaryProg cutBody

private theorem canary_cut_tree :
    symExecTreeV2 cutBody { cutBlocks := [1] } 10 (initSymFrameV2 0 cutBody) [] =
      .ok (.cutBlock 1
        { defId := 0
          blockIdx := 1
          stmtIdx := 0
          locals := [.val (.arg 0), .uninit .bool] }
        [.checkVal (.arg 0) .bool]) := rfl

theorem canary_cut_verified (q : Query) (hValid : ValidEntryArgsV2 cutBody q) :
    ∃ v : Val, q.args = [v] ∧
      WellFormedV2 (entryProgForBody cutProg 0) q ∧
      BehaviorV2 (entryProgForBody cutProg 0) q (.returned ⟨v, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody cutProg 0) q
        (fun o => o = .returned ⟨v, q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  have hArgLen : ∀ k, k < cutBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨v, rfl⟩
    | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
  have hEv : (SymValV2.arg 0).eval q.args = some v := by
    dsimp only [SymValV2.eval]; rw [hArgs]; rfl
  have hRefV : refsValidInMem (entryMemoryWithCaller q.callerMem) .bool v = true := by
    have h := hValid.2.2.1; rw [hArgs] at h; exact ((Bool.and_eq_true _ _).mp h).1
  have hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller q.callerMem) .bool v) = true := by
    cases v <;> rfl
  have hCutCont : ∀ bb fr,
      (bb = 1 ∧ fr = frameV2 0 1 0 [.immediate (some v), liveUninitSlot .bool]) →
      RunsV2 (entryProgForBody cutProg 0) (fun o => o = .returned ⟨v, q.callerMem⟩)
        (stateV2 fr q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    intro bb fr ⟨hBb, hFr⟩
    subst hBb; subst hFr
    exact runsV2_done
      (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl rfl hRefV hDisj)
      rfl
  have hFrConc :
      ({ defId := 0, blockIdx := 1, stmtIdx := 0,
         locals := [.val (.arg 0), .uninit .bool] } : SymFrameV2).concretize q.args =
        some (frameV2 0 1 0 [.immediate (some v), liveUninitSlot .bool]) := by
    dsimp only [SymFrameV2.concretize, concretizeLocalsV2, SymSlotV2.concretize, SymValV2.eval]
    rw [hArgs]; rfl
  have hRes := symExecV2_exact_of_tree
    (p := cutProg) (defId := 0) (body := cutBody) (q := q)
    (onCutBlock := fun bb fr =>
      bb = 1 ∧ fr = frameV2 0 1 0 [.immediate (some v), liveUninitSlot .bool])
    (onCutCall := fun _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_cut_tree
    hCutCont (fun _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨v, hEv, hCheck⟩, trivial⟩,
      frameV2 0 1 0 [.immediate (some v), liveUninitSlot .bool], hFrConc, rfl, rfl⟩
  exact ⟨v, hArgs, hRes⟩

/-! ## Canary 5: Fail-Closed Negative Canaries -/

theorem canary_neg_outOfFuel :
    symExecTreeV2 tupleBody SymCutConfigV2.empty 0 (initSymFrameV2 0 tupleBody) [] =
      .error .outOfFuel := rfl

@[expose] def badStmtBody : Body :=
  mkCanaryBody "canary::bad_stmt" [.bool] 0
    [ { statements := [.unsupported]
        terminator := .return_ } ]

theorem canary_neg_unsupportedStmt :
    symExecTreeV2 badStmtBody SymCutConfigV2.empty 4 (initSymFrameV2 0 badStmtBody) [] =
      .error (.unsupportedStmt .unsupported) := rfl

@[expose] def badTermBody : Body :=
  mkCanaryBody "canary::bad_term" [.bool] 0
    [ { statements := []
        terminator := .unreachable } ]

theorem canary_neg_unsupportedTerm :
    symExecTreeV2 badTermBody SymCutConfigV2.empty 4 (initSymFrameV2 0 badTermBody) [] =
      .error (.unsupportedTerm .unreachable) := rfl

/-! ## Canary 6: Wire-Codec Header Encoder (`to_le_bytes` + `.constantIndex`) -/

@[expose] def u8Ty : MirTy := .int .i8 false
@[expose] def u16Ty : MirTy := .int .i16 false
@[expose] def u32Ty : MirTy := .int .i32 false
@[expose] def arr2Ty : MirTy := .array u8Ty 2
@[expose] def arr4Ty : MirTy := .array u8Ty 4
@[expose] def arr12Ty : MirTy := .array u8Ty 12

@[expose] def encodeHeaderBody : Body :=
  mkCanaryBody "canary::encode_header"
    [arr12Ty, u32Ty, u32Ty, u32Ty, arr4Ty, arr4Ty, arr4Ty] 3
    [ { statements := [.storageLive 4]
        terminator := .coreCall (.intToLeBytes .i32 false) [.copy ⟨1, []⟩]
          ⟨4, []⟩ (some 1) .continue_ }
    , { statements := [.storageLive 5]
        terminator := .coreCall (.intToLeBytes .i32 false) [.copy ⟨2, []⟩]
          ⟨5, []⟩ (some 2) .continue_ }
    , { statements := [.storageLive 6]
        terminator := .coreCall (.intToLeBytes .i32 false) [.copy ⟨3, []⟩]
          ⟨6, []⟩ (some 3) .continue_ }
    , { statements :=
          [ .assign ⟨0, []⟩ (.aggregateArray u8Ty
              [ .copy ⟨4, [.constantIndex 0 4 false]⟩
              , .copy ⟨4, [.constantIndex 1 4 false]⟩
              , .copy ⟨4, [.constantIndex 2 4 false]⟩
              , .copy ⟨4, [.constantIndex 3 4 false]⟩
              , .copy ⟨5, [.constantIndex 0 4 false]⟩
              , .copy ⟨5, [.constantIndex 1 4 false]⟩
              , .copy ⟨5, [.constantIndex 2 4 false]⟩
              , .copy ⟨5, [.constantIndex 3 4 false]⟩
              , .copy ⟨6, [.constantIndex 0 4 false]⟩
              , .copy ⟨6, [.constantIndex 1 4 false]⟩
              , .copy ⟨6, [.constantIndex 2 4 false]⟩
              , .copy ⟨6, [.constantIndex 3 4 false]⟩ ])
          , .storageDead 6
          , .storageDead 5
          , .storageDead 4 ]
        terminator := .return_ } ]

@[expose] def encodeHeaderProg : Program := mkCanaryProg encodeHeaderBody

@[expose] def hdrSvT : SymValV2 := .intToLeBytes .i32 false (.arg 0)
@[expose] def hdrSvL : SymValV2 := .intToLeBytes .i32 false (.arg 1)
@[expose] def hdrSvF : SymValV2 := .intToLeBytes .i32 false (.arg 2)

@[expose] def hdrBytesSym : List SymValV2 :=
  [ .projIndex 4 0 hdrSvT, .projIndex 4 1 hdrSvT
  , .projIndex 4 2 hdrSvT, .projIndex 4 3 hdrSvT
  , .projIndex 4 0 hdrSvL, .projIndex 4 1 hdrSvL
  , .projIndex 4 2 hdrSvL, .projIndex 4 3 hdrSvL
  , .projIndex 4 0 hdrSvF, .projIndex 4 1 hdrSvF
  , .projIndex 4 2 hdrSvF, .projIndex 4 3 hdrSvF ]

private theorem canary_encode_header_tree :
    symExecTreeV2 encodeHeaderBody SymCutConfigV2.empty 20
      (initSymFrameV2 0 encodeHeaderBody) [] =
      .ok (.ret arr12Ty (.array hdrBytesSym)
        ([ .checkVal hdrSvT arr4Ty
         , .checkVal hdrSvL arr4Ty
         , .checkVal hdrSvF arr4Ty ] ++
         hdrBytesSym.map (fun b => SymObligationV2.checkVal b u8Ty) ++
         [.checkVal (.array hdrBytesSym) arr12Ty])) := rfl

private theorem byteValOf (b : UInt8) :
    checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) u8Ty = true :=
  checkValV2_byte_scalar b

private theorem u32ToLeBytes_eval {args : List Val} {k : Nat} {sv : ScalarVal}
    (hGet : Trusted.MirSemantics.getElem? args k = some (.scalar sv))
    (hW : sv.width = .i32) (hS : sv.signed = false) (hWf : sv.wf = true) :
    (SymValV2.intToLeBytes .i32 false (.arg k)).eval args =
      some (.array ((leBytesOfNat 4 sv.bits.toNat).map
        (fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩))) := by
  rw [SymValV2.eval_intToLeBytes, SymValV2.eval_arg, hGet]
  dsimp only [valIntToLeBytes?]
  rw [hW, hS, hWf]
  rfl

private theorem u32ToLeBytes_proj {args : List Val} {k idx : Nat}
    {sv : ScalarVal}
    (hEv : (SymValV2.intToLeBytes .i32 false (.arg k)).eval args =
      some (.array ((leBytesOfNat 4 sv.bits.toNat).map
        (fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩))))
    {b : UInt8}
    (hB : Trusted.MirSemantics.getElem? (leBytesOfNat 4 sv.bits.toNat) idx =
      some b) :
    (SymValV2.projIndex 4 idx (.intToLeBytes .i32 false (.arg k))).eval args =
      some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) := by
  rw [SymValV2.eval_projIndex, hEv]
  dsimp only [valProjIndex?]
  cases idx with
  | zero => cases hB; rfl
  | succ i1 =>
    cases i1 with
    | zero => cases hB; rfl
    | succ i2 =>
      cases i2 with
      | zero => cases hB; rfl
      | succ i3 =>
        cases i3 with
        | zero => cases hB; rfl
        | succ _ => cases hB

theorem canary_encode_header_verified (q : Query)
    (hValid : ValidEntryArgsV2 encodeHeaderBody q) :
    ∃ t l f : ScalarVal,
      q.args = [.scalar t, .scalar l, .scalar f] ∧
      let outBytes :=
        (leBytesOfNat 4 t.bits.toNat ++
         leBytesOfNat 4 l.bits.toNat ++
         leBytesOfNat 4 f.bits.toNat).map
          (fun b => Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
      WellFormedV2 (entryProgForBody encodeHeaderProg 0) q ∧
      BehaviorV2 (entryProgForBody encodeHeaderProg 0) q
        (.returned ⟨.array outBytes, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody encodeHeaderProg 0) q
        (fun o => o = .returned ⟨.array outBytes, q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 q.args [u32Ty, u32Ty, u32Ty] = true :=
    hValid.2.1
  cases hArgs : q.args with
  | nil => rw [hArgs] at hMatch; cases hMatch
  | cons vt r1 =>
    rw [hArgs] at hMatch
    have hCt : checkValV2 vt u32Ty = true := ((Bool.and_eq_true _ _).mp hMatch).1
    have hM1 : checkArgsMatchV2 r1 [u32Ty, u32Ty] = true :=
      ((Bool.and_eq_true _ _).mp hMatch).2
    cases r1 with
    | nil => cases hM1
    | cons vl r2 =>
      have hCl : checkValV2 vl u32Ty = true := ((Bool.and_eq_true _ _).mp hM1).1
      have hM2 : checkArgsMatchV2 r2 [u32Ty] = true :=
        ((Bool.and_eq_true _ _).mp hM1).2
      let ⟨vf, hR2, hCf⟩ := checkArgsMatchV2_singleton_inv hM2
      subst hR2
      let ⟨t, hVt, hTw, hTs, hTwf⟩ := checkValV2_int_inv hCt
      let ⟨l, hVl, hLw, hLs, hLwf⟩ := checkValV2_int_inv hCl
      let ⟨f, hVf, hFw, hFs, hFwf⟩ := checkValV2_int_inv hCf
      subst hVt; subst hVl; subst hVf
      have hArgLen : ∀ k, k < encodeHeaderBody.argumentCount →
          ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
        intro k hk
        cases k with
        | zero => rw [hArgs]; exact ⟨.scalar t, rfl⟩
        | succ k1 =>
          cases k1 with
          | zero => rw [hArgs]; exact ⟨.scalar l, rfl⟩
          | succ k2 =>
            cases k2 with
            | zero => rw [hArgs]; exact ⟨.scalar f, rfl⟩
            | succ k3 =>
              exact False.elim (Nat.not_lt_zero k3
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                  (Nat.lt_of_succ_lt_succ hk))))
      have hEvT := u32ToLeBytes_eval (args := q.args) (k := 0)
        (by rw [hArgs]; rfl) hTw hTs hTwf
      have hEvL := u32ToLeBytes_eval (args := q.args) (k := 1)
        (by rw [hArgs]; rfl) hLw hLs hLwf
      have hEvF := u32ToLeBytes_eval (args := q.args) (k := 2)
        (by rw [hArgs]; rfl) hFw hFs hFwf
      let ⟨tb, hTb, hChkTb⟩ := checkValV2_valIntToLeBytes hCt
      let ⟨lb, hLb, hChkLb⟩ := checkValV2_valIntToLeBytes hCl
      let ⟨fb, hFb, hChkFb⟩ := checkValV2_valIntToLeBytes hCf
      have hTbEq : hdrSvT.eval q.args = some tb := by
        rw [hdrSvT, SymValV2.eval_intToLeBytes, SymValV2.eval_arg, hArgs]; exact hTb
      have hLbEq : hdrSvL.eval q.args = some lb := by
        rw [hdrSvL, SymValV2.eval_intToLeBytes, SymValV2.eval_arg, hArgs]; exact hLb
      have hFbEq : hdrSvF.eval q.args = some fb := by
        rw [hdrSvF, SymValV2.eval_intToLeBytes, SymValV2.eval_arg, hArgs]; exact hFb
      have hT0 := u32ToLeBytes_proj hEvT (idx := 0) rfl
      have hT1 := u32ToLeBytes_proj hEvT (idx := 1) rfl
      have hT2 := u32ToLeBytes_proj hEvT (idx := 2) rfl
      have hT3 := u32ToLeBytes_proj hEvT (idx := 3) rfl
      have hL0 := u32ToLeBytes_proj hEvL (idx := 0) rfl
      have hL1 := u32ToLeBytes_proj hEvL (idx := 1) rfl
      have hL2 := u32ToLeBytes_proj hEvL (idx := 2) rfl
      have hL3 := u32ToLeBytes_proj hEvL (idx := 3) rfl
      have hF0 := u32ToLeBytes_proj hEvF (idx := 0) rfl
      have hF1 := u32ToLeBytes_proj hEvF (idx := 1) rfl
      have hF2 := u32ToLeBytes_proj hEvF (idx := 2) rfl
      have hF3 := u32ToLeBytes_proj hEvF (idx := 3) rfl
      let outBytes :=
        (leBytesOfNat 4 t.bits.toNat ++
         leBytesOfNat 4 l.bits.toNat ++
         leBytesOfNat 4 f.bits.toNat).map
          (fun b => Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
      have hEvArr : (SymValV2.array hdrBytesSym).eval q.args =
          some (.array outBytes) := by
        rw [SymValV2.eval_array]
        dsimp only [hdrBytesSym, hdrSvT, hdrSvL, hdrSvF, evalSymValsV2, List.foldr]
        rw [hT0, hT1, hT2, hT3, hL0, hL1, hL2, hL3, hF0, hF1, hF2, hF3]
        rfl
      have hChkOut : checkValV2 (.array outBytes) arr12Ty = true := by
        dsimp only [outBytes, arr12Ty, checkValV2, checkValUniformV2, leBytesOfNat]
        change (true &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty && true))))))))))))) = true
        rw [byteValOf, byteValOf, byteValOf, byteValOf,
            byteValOf, byteValOf, byteValOf, byteValOf,
            byteValOf, byteValOf, byteValOf, byteValOf]
        rfl
      have hRes := symExecV2_exact_of_tree
        (p := encodeHeaderProg) (defId := 0) (body := encodeHeaderBody) (q := q)
        (out := .returned ⟨.array outBytes, q.callerMem⟩)
        (onCutBlock := fun _ _ => False) (onCutCall := fun _ _ _ _ _ => False)
        rfl (by decide) hValid rfl hArgLen canary_encode_header_tree
        (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
        ⟨⟨⟨tb, hTbEq, hChkTb⟩, ⟨lb, hLbEq, hChkLb⟩, ⟨fb, hFbEq, hChkFb⟩,
          ⟨_, hT0, byteValOf _⟩, ⟨_, hT1, byteValOf _⟩,
          ⟨_, hT2, byteValOf _⟩, ⟨_, hT3, byteValOf _⟩,
          ⟨_, hL0, byteValOf _⟩, ⟨_, hL1, byteValOf _⟩,
          ⟨_, hL2, byteValOf _⟩, ⟨_, hL3, byteValOf _⟩,
          ⟨_, hF0, byteValOf _⟩, ⟨_, hF1, byteValOf _⟩,
          ⟨_, hF2, byteValOf _⟩, ⟨_, hF3, byteValOf _⟩,
          ⟨.array outBytes, hEvArr, hChkOut⟩, trivial⟩,
          .array outBytes, hEvArr,
          refsValidInMem_array_int _ .i8 false 12 outBytes,
          spansPairwiseDisjoint_array_int _ .i8 false 12 outBytes, rfl⟩
      exact ⟨t, l, f, rfl, hRes⟩

/-! ## Canary 7: Decoder (`from_le_bytes`, `.field`, `.cast`, `.binaryOp`) -/

@[expose] def packPairTy : MirTy := .tuple [arr2Ty, u16Ty]

@[expose] def decodePackBody : Body :=
  mkCanaryBody "canary::decode_and_pack"
    [u32Ty, packPairTy, arr2Ty, u16Ty, u32Ty, u32Ty, u32Ty] 1
    [ { statements :=
          [ .storageLive 2
          , .assign ⟨2, []⟩ (.use (.copy ⟨1, [.field 0 arr2Ty]⟩))
          , .storageLive 3 ]
        terminator := .coreCall (.intFromLeBytes .i16 false) [.move ⟨2, []⟩]
          ⟨3, []⟩ (some 1) .continue_ }
    , { statements :=
          [ .storageDead 2
          , .storageLive 4
          , .assign ⟨4, []⟩ (.cast .intToInt (.move ⟨3, []⟩) u32Ty)
          , .storageDead 3
          , .storageLive 5
          , .assign ⟨5, []⟩ (.cast .intToInt (.copy ⟨1, [.field 1 u16Ty]⟩) u32Ty)
          , .storageLive 6
          , .assign ⟨6, []⟩ (.binaryOp .shl (.move ⟨5, []⟩)
              (.constant ⟨u32Ty, .scalar (BitVec.ofNat 128 16)⟩))
          , .storageDead 5
          , .assign ⟨0, []⟩ (.binaryOp .bitOr (.move ⟨6, []⟩) (.move ⟨4, []⟩))
          , .storageDead 6
          , .storageDead 4 ]
        terminator := .return_ } ]

@[expose] def decodePackProg : Program := mkCanaryProg decodePackBody

@[expose] def dpLoArr : SymValV2 := .projField 0 (.arg 0)
@[expose] def dpLoU16 : SymValV2 := .intFromLeBytes .i16 false dpLoArr
@[expose] def dpLoU32 : SymValV2 := .intCast u32Ty dpLoU16
@[expose] def dpHiU32 : SymValV2 := .intCast u32Ty (.projField 1 (.arg 0))
@[expose] def dpShl : SymValV2 :=
  .binOp .shl dpHiU32 (.conc (.scalar ⟨.i32, false, BitVec.ofNat 128 16⟩))
@[expose] def dpOut : SymValV2 := .binOp .bitOr dpShl dpLoU32

private theorem canary_decode_pack_tree :
    symExecTreeV2 decodePackBody SymCutConfigV2.empty 24
      (initSymFrameV2 0 decodePackBody) [] =
      .ok (.ret u32Ty dpOut
        [ .checkVal dpLoArr arr2Ty
        , .checkVal dpLoU16 u16Ty
        , .checkVal dpLoU32 u32Ty
        , .checkVal dpHiU32 u32Ty
        , .checkVal dpShl u32Ty
        , .checkVal dpOut u32Ty ]) := rfl

theorem canary_decode_pack_verified (q : Query)
    (hValid : ValidEntryArgsV2 decodePackBody q) :
    ∃ (arrV hiV outV : Val),
      q.args = [.tuple [arrV, hiV]] ∧
      dpOut.eval q.args = some outV ∧
      WellFormedV2 (entryProgForBody decodePackProg 0) q ∧
      BehaviorV2 (entryProgForBody decodePackProg 0) q
        (.returned ⟨outV, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody decodePackProg 0) q
        (fun o => o = .returned ⟨outV, q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  let ⟨arrV, hProj0, hChkArr⟩ :=
    checkValV2_valProjField (idx := 0) (elemTy := arr2Ty) hCheck rfl
  let ⟨hiV, hProj1, hChkHi⟩ :=
    checkValV2_valProjField (idx := 1) (elemTy := u16Ty) hCheck rfl
  cases v with
  | tuple vs =>
    cases vs with
    | nil => cases hProj0
    | cons a r1 =>
      cases r1 with
      | nil => cases hProj1
      | cons b r2 =>
        cases r2 with
        | cons _ _ =>
          dsimp only [packPairTy, checkValV2, checkValV2List] at hCheck
          rw [Bool.and_eq_true] at hCheck
          have h2 := hCheck.2
          rw [Bool.and_eq_true] at h2
          cases h2.2
        | nil =>
          dsimp only [valProjField?] at hProj0 hProj1
          cases hProj0; cases hProj1
          let ⟨loU16V, hFromLe, hChkLoU16⟩ :=
            checkValV2_valIntFromLeBytes (w := .i16) (s := false) hChkArr
          let ⟨loSv, hLoEq, hLoW, hLoS, hLoWf⟩ := checkValV2_int_inv hChkLoU16
          let ⟨hiSv, hHiEq, hHiW, hHiS, hHiWf⟩ := checkValV2_int_inv hChkHi
          subst hLoEq; subst hHiEq
          have hArgLen : ∀ k, k < decodePackBody.argumentCount →
              ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
            intro k hk
            cases k with
            | zero => rw [hArgs]; exact ⟨.tuple [arrV, .scalar hiSv], rfl⟩
            | succ k' =>
              exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
          have hEv0 : dpLoArr.eval q.args = some arrV := by
            rw [dpLoArr, SymValV2.eval_projField, SymValV2.eval_arg, hArgs]; rfl
          have hEvLo16 : dpLoU16.eval q.args = some (.scalar loSv) := by
            rw [dpLoU16, SymValV2.eval_intFromLeBytes, hEv0]; exact hFromLe
          have hEvHi16 : (SymValV2.projField 1 (.arg 0)).eval q.args =
              some (.scalar hiSv) := by
            rw [SymValV2.eval_projField, SymValV2.eval_arg, hArgs]; rfl
          let lo32Bits := truncateBits .i32 (BitVec.ofNat 128
            (truncateBits loSv.width loSv.bits).toNat)
          let hi32Bits := truncateBits .i32 (BitVec.ofNat 128
            (truncateBits hiSv.width hiSv.bits).toNat)
          have hEvLo32 : dpLoU32.eval q.args =
              some (.scalar ⟨.i32, false, lo32Bits⟩) := by
            rw [dpLoU32, SymValV2.eval_intCast, hEvLo16]
            dsimp only [valIntCast?, evalIntToIntCast, intLikeBits, u32Ty]
            rw [hLoS, ite_bool_false rfl]
          have hEvHi32 : dpHiU32.eval q.args =
              some (.scalar ⟨.i32, false, hi32Bits⟩) := by
            rw [dpHiU32, SymValV2.eval_intCast, hEvHi16]
            dsimp only [valIntCast?, evalIntToIntCast, intLikeBits, u32Ty]
            rw [hHiS, ite_bool_false rfl]
          have hChkLo32 : checkValV2 (.scalar ⟨.i32, false, lo32Bits⟩) u32Ty =
              true := by
            dsimp only [u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          have hChkHi32 : checkValV2 (.scalar ⟨.i32, false, hi32Bits⟩) u32Ty =
              true := by
            dsimp only [u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          let shlAmt := (intEmod (decodeScalar ⟨.i32, false, BitVec.ofNat 128 16⟩)
            (Int.ofNat IntWidth.i32.bitWidth)).toNat
          let shlBits := truncateBits .i32 (bvOfInt 128
            (intShiftLeft (decodeScalar ⟨.i32, false, hi32Bits⟩) shlAmt))
          have hEvShl : dpShl.eval q.args =
              some (.scalar ⟨.i32, false, shlBits⟩) := by
            rw [dpShl, SymValV2.eval_binOp, hEvHi32, SymValV2.eval_conc]
            dsimp only [valBinOp?, evalBinOp, evalShiftOp, truncateScalar,
              BinOp.isShift, BinOp.isUnchecked]
            rfl
          have hChkShl : checkValV2 (.scalar ⟨.i32, false, shlBits⟩) u32Ty =
              true := by
            dsimp only [u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          let outBits := truncateBits .i32 (bvOr
            (truncateBits .i32 shlBits) (truncateBits .i32 lo32Bits))
          let outV : Val := .scalar ⟨.i32, false, outBits⟩
          have hEvOut : dpOut.eval q.args = some outV := by
            rw [dpOut, SymValV2.eval_binOp, hEvShl, hEvLo32]
            dsimp only [valBinOp?, evalBinOp, BinOp.isShift, IntWidth.beq]
            rfl
          have hChkOut : checkValV2 outV u32Ty = true := by
            dsimp only [outV, u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          have hRes := symExecV2_exact_of_tree
            (p := decodePackProg) (defId := 0) (body := decodePackBody) (q := q)
            (out := .returned ⟨outV, q.callerMem⟩)
            (onCutBlock := fun _ _ => False) (onCutCall := fun _ _ _ _ _ => False)
            rfl (by decide) hValid rfl hArgLen canary_decode_pack_tree
            (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
            ⟨⟨⟨arrV, hEv0, hChkArr⟩, ⟨.scalar loSv, hEvLo16, hChkLoU16⟩,
              ⟨_, hEvLo32, hChkLo32⟩, ⟨_, hEvHi32, hChkHi32⟩,
              ⟨_, hEvShl, hChkShl⟩, ⟨outV, hEvOut, hChkOut⟩, trivial⟩,
              outV, hEvOut, rfl, rfl, rfl⟩
          exact ⟨arrV, .scalar hiSv, outV, hArgs, hEvOut, hRes⟩
  | optionVal o => cases o <;> cases hCheck
  | boxPtr _ o => cases o <;> cases hCheck
  | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _ | range _ _
  | vec _ _ _ | bytes _ => cases hCheck

/-! ## Canary 8: Checked Add (`addWithOverflow` + Partial-Tuple Moves) -/

@[expose] def addOvTy : MirTy := .tuple [u16Ty, .bool]

@[expose] def checkedAddBody : Body :=
  mkCanaryBody "canary::checked_add_u16"
    [u16Ty, u16Ty, u16Ty, addOvTy, .bool] 2
    [ { statements :=
          [ .storageLive 3
          , .assign ⟨3, []⟩ (.binaryOp .addWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
          , .storageLive 4
          , .assign ⟨4, []⟩ (.use (.move ⟨3, [.field 1 .bool]⟩)) ]
        terminator := .assert (.move ⟨4, []⟩) false (.overflow .add) 1 .continue_ }
    , { statements :=
          [ .storageDead 4
          , .assign ⟨0, []⟩ (.use (.move ⟨3, [.field 0 u16Ty]⟩))
          , .storageDead 3 ]
        terminator := .return_ } ]

@[expose] def checkedAddProg : Program := mkCanaryProg checkedAddBody

@[expose] def addOvSv : SymValV2 := .binOp .addWithOverflow (.arg 0) (.arg 1)

private theorem canary_checked_add_tree :
    symExecTreeV2 checkedAddBody SymCutConfigV2.empty 16
      (initSymFrameV2 0 checkedAddBody) [] =
      .ok (.assertGuard (.projField 1 addOvSv) false
        [ .checkVal addOvSv addOvTy
        , .checkVal addOvSv addOvTy
        , .checkVal (.projField 1 addOvSv) .bool ]
        (.ret u16Ty (.projField 0 addOvSv)
          [.checkVal (.projField 0 addOvSv) u16Ty])) := rfl

theorem canary_checked_add_verified (q : Query)
    (hValid : ValidEntryArgsV2 checkedAddBody q)
    (a b : ScalarVal)
    (hArgs : q.args = [.scalar a, .scalar b])
    (hNoOv : a.bits.toNat + b.bits.toNat < 65536) :
    let sumV : Val := .scalar ⟨.i16, false,
      truncateBits .i16 (BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat))⟩
    WellFormedV2 (entryProgForBody checkedAddProg 0) q ∧
    BehaviorV2 (entryProgForBody checkedAddProg 0) q
      (.returned ⟨sumV, q.callerMem⟩) ∧
    SatisfiesPostV2 (entryProgForBody checkedAddProg 0) q
      (fun o => o = .returned ⟨sumV, q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 [.scalar a, .scalar b] [u16Ty, u16Ty] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hCa : checkValV2 (.scalar a) u16Ty = true :=
    ((Bool.and_eq_true _ _).mp hMatch).1
  have hCb : checkValV2 (.scalar b) u16Ty = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).1
  let ⟨a', hAEq, hAw, hAs, hAwf⟩ := checkValV2_int_inv hCa
  let ⟨b', hBEq, hBw, hBs, hBwf⟩ := checkValV2_int_inv hCb
  cases hAEq; cases hBEq
  have hArgLen : ∀ k, k < checkedAddBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.scalar a, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.scalar b, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  let sumBits := truncateBits .i16 (BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat))
  let sumV : Val := .scalar ⟨.i16, false, sumBits⟩
  have hTruncA : truncateBits .i16 a.bits = a.bits := by
    unfold ScalarVal.wf at hAwf; rw [hAw] at hAwf; exact eq_of_beq hAwf
  have hTruncB : truncateBits .i16 b.bits = b.bits := by
    unfold ScalarVal.wf at hBwf; rw [hBw] at hBwf; exact eq_of_beq hBwf
  have hSumLt128 : a.bits.toNat + b.bits.toNat < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hNoOv (by decide)
  have hMod128 : (BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat)).toNat =
      a.bits.toNat + b.bits.toNat :=
    Nat.mod_eq_of_lt hSumLt128
  have hTruncSum : sumBits = BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat) := by
    apply truncateBits_of_toNat_lt
    rw [hMod128]
    exact hNoOv
  have hEvOv : addOvSv.eval q.args = some (.tuple [sumV, .bool false]) := by
    rw [addOvSv, SymValV2.eval_binOp, SymValV2.eval_arg, SymValV2.eval_arg, hArgs]
    dsimp only [Trusted.MirSemantics.getElem?, valBinOp?, evalBinOp,
      decodeScalar]
    rw [hAw, hBw, hAs, hBs]
    rw [ite_bool_false rfl, ite_bool_false rfl, hTruncA, hTruncB]
    have hGe0 : ¬ (Int.ofNat (a.bits.toNat + b.bits.toNat) < 0) :=
      fun h => by cases h
    have hLt128I : ¬ (Int.ofNat (a.bits.toNat + b.bits.toNat) ≥
        HPow.hPow (2 : Int) 128) := by
      intro hGe
      have hPos : 0 < Nat.pow 2 128 - (a.bits.toNat + b.bits.toNat) :=
        Nat.sub_pos_of_lt hSumLt128
      change Int.NonNeg (Int.subNatNat (a.bits.toNat + b.bits.toNat) (Nat.pow 2 128)) at hGe
      dsimp only [Int.subNatNat] at hGe
      cases hD : Nat.pow 2 128 - (a.bits.toNat + b.bits.toNat) with
      | zero => rw [hD] at hPos; exact Nat.not_lt_zero 0 hPos
      | succ k => rw [hD] at hGe; cases hGe
    have hBvNat : bvOfInt 128 (Int.ofNat (a.bits.toNat + b.bits.toNat)) =
        BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat) :=
      bitVec_eq_of_toNat_eq (bvOfInt_ofNat_toNat 128 _)
    have hNeqFalse : (sumBits != BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat)) =
        false := by
      rw [hTruncSum]; exact bne_self_eq_false _
    have hShift : BinOp.addWithOverflow.isShift = false := rfl
    have hTyBad : (!(IntWidth.beq .i16 .i16 && (false == false))) = false := rfl
    rw [ite_bool_false hShift, ite_bool_false hTyBad]
    dsimp only [evalArithOp, truncateScalar]
    have hDiv : (false && (Int.ofNat b.bits.toNat == 0)) = false := rfl
    have hMin : (false && false &&
        (Int.ofNat a.bits.toNat == signedMinInt .i16 &&
         Int.ofNat b.bits.toNat == Neg.neg 1)) = false := rfl
    rw [ite_bool_false hDiv, ite_bool_false hMin, ite_bool_false rfl]
    dsimp only
    have hAddInt :
        Int.ofNat a.bits.toNat + Int.ofNat b.bits.toNat =
          Int.ofNat (a.bits.toNat + b.bits.toNat) := rfl
    rw [hAddInt, hBvNat, decide_eq_false hGe0, decide_eq_false hLt128I]
    have hUnchk : BinOp.addWithOverflow.isUnchecked = false := rfl
    have hOv : BinOp.addWithOverflow.isOverflowing = true := rfl
    rw [hUnchk, Bool.and_false, ite_bool_false rfl, ite_bool_true hOv,
      ite_bool_false rfl]
    change some (Val.tuple [sumV, .bool ((false || false) ||
      (sumBits != BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat)))]) =
      some (Val.tuple [sumV, .bool false])
    rw [hNeqFalse]
    rfl
  have hChkSum : checkValV2 sumV u16Ty = true := by
    dsimp only [sumV, u16Ty, checkValV2, checkVal, Val.ty?]
    rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
  have hChkOv : checkValV2 (.tuple [sumV, .bool false]) addOvTy = true := by
    dsimp only [addOvTy, checkValV2, checkValV2List]
    rw [hChkSum]; rfl
  have hEvF1 : (SymValV2.projField 1 addOvSv).eval q.args = some (.bool false) := by
    rw [SymValV2.eval_projField, hEvOv]; rfl
  have hEvF0 : (SymValV2.projField 0 addOvSv).eval q.args = some sumV := by
    rw [SymValV2.eval_projField, hEvOv]; rfl
  exact symExecV2_exact_of_tree
    (p := checkedAddProg) (defId := 0) (body := checkedAddBody) (q := q)
    (out := .returned ⟨sumV, q.callerMem⟩)
    (onCutBlock := fun _ _ => False) (onCutCall := fun _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_checked_add_tree
    (fun _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨_, hEvOv, hChkOv⟩, ⟨_, hEvOv, hChkOv⟩, ⟨.bool false, hEvF1, rfl⟩, trivial⟩,
      hEvF1,
      ⟨⟨sumV, hEvF0, hChkSum⟩, trivial⟩,
      sumV, hEvF0, rfl, rfl, rfl⟩

/-! ## Canary 9: Fail-Closed Negative Canaries for New Ops -/

@[expose] def badOffsetBody : Body :=
  mkCanaryBody "canary::bad_offset" [u32Ty, u32Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨1, []⟩))]
        terminator := .return_ } ]

theorem canary_neg_binop_offset :
    symExecTreeV2 badOffsetBody SymCutConfigV2.empty 4 (initSymFrameV2 0 badOffsetBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨1, []⟩)))) := rfl

@[expose] def badCastBody : Body :=
  mkCanaryBody "canary::bad_cast" [u32Ty, u32Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) u32Ty)]
        terminator := .return_ } ]

theorem canary_neg_cast_ptrToPtr :
    symExecTreeV2 badCastBody SymCutConfigV2.empty 4 (initSymFrameV2 0 badCastBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) u32Ty))) := rfl

@[expose] def badCoreCallBody : Body :=
  mkCanaryBody "canary::bad_core_call" [.int .isize false, .ref .shared (.slice u8Ty)] 1
    [ { statements := []
        terminator := .coreCall .sliceLen [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ }
    , { statements := []
        terminator := .return_ } ]

theorem canary_neg_coreCall_sliceLen :
    symExecTreeV2 badCoreCallBody SymCutConfigV2.empty 4 (initSymFrameV2 0 badCoreCallBody) [] =
      .error (.unsupportedTerm
        (.coreCall .sliceLen [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_)) := rfl

@[expose] def badIndexOobBody : Body :=
  mkCanaryBody "canary::bad_index_oob" [u8Ty, arr4Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, [.constantIndex 4 4 false]⟩))]
        terminator := .return_ } ]

theorem canary_neg_constIndex_oob :
    symExecTreeV2 badIndexOobBody SymCutConfigV2.empty 4 (initSymFrameV2 0 badIndexOobBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.use (.copy ⟨1, [.constantIndex 4 4 false]⟩)))) := rfl

end Anneal.MirSymExec.V2.Canaries

end
