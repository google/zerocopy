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

end Anneal.MirSymExec.V2.Canaries

end
