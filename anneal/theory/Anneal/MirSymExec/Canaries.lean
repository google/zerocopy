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
public import Init.Data.Nat.Basic
public import Init.Data.BitVec.BasicAux
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.Framework.StepWp
public import Anneal.MirWp
public import Anneal.MirTotal.Ops
public import Anneal.MirSymExec
public import Anneal.MirSymExecCall
public import Anneal.MirSymExec.SymTree
public import Anneal.Generic.FuelCut
public import Anneal.LinearArith

@[expose] public section

namespace Anneal.MirSymExec.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.Framework.StepWp Anneal.MirWp
open Anneal.MirTotal Anneal.MirSymExec Anneal.MirSymExecCall
open Anneal.MirSymExec.SymTree Anneal.Generic

/-!
# Canaries for `Anneal.MirSymExec.SymTree`

Exercises two-stage lazy symbolic path-tree execution (`symProgExecTree`,
`symExecTree`, `symProgRunPaths`, `SymVal.norm`, `SymCallCut`,
`symProgStepSummary`, `SymTreeHolds.of_unsat`, `SymTreeHolds.of_certCut`, and
the `Anneal.Generic.StepWithinFuel` adequacy bridge):

1. **Multi-Frame Branching, Sysroot Calls, Literal-Bool Normalization, and
   Body Judgments (`checked_add_u32_if`, `gate_and`):** Combines `&&`
   short-circuiting (`const false` lowered to `SymVal.conc (.bool false)`),
   symbolic `<=`, and `u64::wrapping_add` (29 steps) in a single `rfl`, plus
   `symExecTree`, `SymPathTree.normLeaves`, `symVal_norm_checkTy`,
   `bodyVerified_of_symProgExecTree`, and
   `bodyContractSatisfied_of_symProgExecTree`.
2. **Compositional Callee Summaries (`SymCallCut` + `symProgStepSummary`):**
   Proves a 24-step two-sysroot-call helper (`add_two_u32`) once and reuses its
   `Behavior` theorem across three call sites in a branching caller (`57` or
   `81` dynamic MIR steps) in 9 tree steps per path (`1` `rfl`), plus
   standalone `symProgStepSummary_exec`.
3. **Multi-Way Scalar `switchInt`, Stage-B Leaf Pruning, and `StepWithinFuel`
   Bridge (`lease_step`):** Exercises multi-arm scalar `switchInt`, exact
   leaf-list verification for `pruneLeaves = false` vs `true`,
   `SymTreeHolds.of_unsat`, non-vacuous `Anneal.LinearArith`
   `SymTreeHolds.of_certCut`, and `StepWithinFuel`.
4. **Fail-Closed Negative Canaries:** Zero fuel, `.unreachable`, untruncated
   `switchInt` arms, literal `.assert` mismatches, missing callee bodies,
   `none`/ill-typed `SymCallCut` summaries, `findCallCut?` first-match
   precedence, and `collectSymProgLeaves` on cut nodes all fail closed.
-/

/-! ## Helpers for Concrete Scalar / Bool Entry Environments -/

private theorem checkVal_u64 (a : BitVec 64) :
    checkVal (.scalar ⟨.i64, false, BitVec.ofNat 128 a.toNat⟩)
      (.int .i64 false) = true := by
  have hBits : (BitVec.ofNat 128 a.toNat).toNat < intWidthModulus .i64 := by
    rw [Anneal.PureLift.BvLin.bv_toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt
  exact checkVal_scalar_of_toNat_lt hBits

private theorem checkVal_u32 (b : BitVec 32) :
    checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 b.toNat⟩)
      (.int .i32 false) = true := by
  have hBits : (BitVec.ofNat 128 b.toNat).toNat < intWidthModulus .i32 := by
    rw [Anneal.PureLift.BvLin.bv_toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt
  exact checkVal_scalar_of_toNat_lt hBits

private theorem checkVal_u16 (x : BitVec 16) :
    checkVal (.scalar ⟨.i16, false, BitVec.ofNat 128 x.toNat⟩)
      (.int .i16 false) = true := by
  have hBits : (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i16 := by
    rw [Anneal.PureLift.BvLin.bv_toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
  exact checkVal_scalar_of_toNat_lt hBits

private theorem checkVal_u8 (x : BitVec 8) :
    checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩)
      (.int .i8 false) = true := by
  have hBits : (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i8 := by
    rw [Anneal.PureLift.BvLin.bv_toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
  exact checkVal_scalar_of_toNat_lt hBits

private theorem trunc_u64 (a : BitVec 64) :
    truncateBitsComp .i64 (BitVec.ofNat 128 a.toNat) =
      BitVec.ofNat 128 a.toNat :=
  truncateBitsComp_bitVec_of_lt a (by decide)

private theorem trunc_u32 (b : BitVec 32) :
    truncateBitsComp .i32 (BitVec.ofNat 128 b.toNat) =
      BitVec.ofNat 128 b.toNat :=
  truncateBitsComp_bitVec_of_lt b (by decide)

private theorem trunc_u16 (x : BitVec 16) :
    truncateBitsComp .i16 (BitVec.ofNat 128 x.toNat) =
      BitVec.ofNat 128 x.toNat :=
  truncateBitsComp_bitVec_of_lt x (by decide)

private theorem trunc_u8 (x : BitVec 8) :
    truncateBitsComp .i8 (BitVec.ofNat 128 x.toNat) =
      BitVec.ofNat 128 x.toNat :=
  truncateBitsComp_bitVec_of_lt x (by decide)

/-! ## 1. Branching, Sysroot Calls, `const false` Normalization, & Body Rules
-/

/-- Captured MIR for:
```rust
pub fn checked_add_u32_if(
    enabled: bool, a: u64, b: u32, limit: u32,
) -> u64 {
    let ok = if enabled { b <= limit } else { false };
    if ok { a.wrapping_add(b as u64) } else { a }
}
```
Exercises 29 steps across boolean short-circuiting (`_5 = const false`),
symbolic `<=`, and `u64::wrapping_add`. -/
noncomputable def bodyCheckedAddU32If : Body :=
  { identity := "rust-path-v1::checked_add_u32_if"
    isUnsafe := false
    argumentCount := 4
    locals := [ .int .i64 false, -- _0: return u64
                .bool,           -- _1: enabled
                .int .i64 false, -- _2: a
                .int .i32 false, -- _3: b
                .int .i32 false, -- _4: limit
                .bool,           -- _5: ok
                .bool,           -- _6: copy enabled
                .int .i32 false, -- _7: copy b
                .int .i32 false, -- _8: copy limit
                .int .i64 false, -- _9: copy a
                .int .i64 false, -- _10: b as u64
                .int .i32 false  -- _11: copy b
              ]
    basicBlocks :=
      [ -- bb0: branch on `enabled`
        { statements :=
            [ .storageLive 5,
              .storageLive 6,
              .assign { localId := 6, projection := [] }
                (.use (.copy { localId := 1, projection := [] })) ]
          terminator := .switchInt (.move { localId := 6, projection := [] })
            { branches := [(BitVec.ofNat 128 0, 1)], otherwise := 2 }
          cleanup := false },
        -- bb1: `enabled == false` -> `_5 = const false`
        { statements :=
            [ .assign { localId := 5, projection := [] }
                (.use (.constant { ty := .bool, lit := .scalar 0 })) ]
          terminator := .goto 3
          cleanup := false },
        -- bb2: `enabled == true` -> `_5 = (b <= limit)`
        { statements :=
            [ .storageLive 7,
              .assign { localId := 7, projection := [] }
                (.use (.copy { localId := 3, projection := [] })),
              .storageLive 8,
              .assign { localId := 8, projection := [] }
                (.use (.copy { localId := 4, projection := [] })),
              .assign { localId := 5, projection := [] }
                (.binaryOp .le (.move { localId := 7, projection := [] })
                  (.move { localId := 8, projection := [] })),
              .storageDead 8,
              .storageDead 7 ]
          terminator := .goto 3
          cleanup := false },
        -- bb3: branch on `ok` (`_5`)
        { statements := [ .storageDead 6 ]
          terminator := .switchInt (.move { localId := 5, projection := [] })
            { branches := [(BitVec.ofNat 128 0, 4)], otherwise := 5 }
          cleanup := false },
        -- bb4: `ok == false` -> `_0 = copy a`
        { statements :=
            [ .assign { localId := 0, projection := [] }
                (.use (.copy { localId := 2, projection := [] })) ]
          terminator := .goto 7
          cleanup := false },
        -- bb5: `ok == true` -> `_0 = a.wrapping_add(b as u64)`
        { statements :=
            [ .storageLive 9,
              .assign { localId := 9, projection := [] }
                (.use (.copy { localId := 2, projection := [] })),
              .storageLive 10,
              .storageLive 11,
              .assign { localId := 11, projection := [] }
                (.use (.copy { localId := 3, projection := [] })),
              .assign { localId := 10, projection := [] }
                (.cast .intToInt (.move { localId := 11, projection := [] })
                  (.int .i64 false)),
              .storageDead 11 ]
          terminator := .sysrootCall ⟨.wrappingAdd, .i64, false⟩
            [ .move { localId := 9, projection := [] },
              .move { localId := 10, projection := [] } ]
            { localId := 0, projection := [] } (some 6) .unreachable
          cleanup := false },
        -- bb6: post-sysroot cleanup
        { statements := [ .storageDead 10, .storageDead 9 ]
          terminator := .goto 7
          cleanup := false },
        -- bb7: return
        { statements := [ .storageDead 5 ]
          terminator := .return_
          cleanup := false } ] }

noncomputable def progCheckedAddU32If : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .crate
    entryDefId := 0
    bodies := [bodyCheckedAddU32If]
    overflowChecks := false
    panicStrategy := .abort
    hasLocalPanicHandler := false }

noncomputable abbrev bEn : SymBool := .var 0
noncomputable abbrev sA : SymScalar := .var 1 .i64 false
noncomputable abbrev sB : SymScalar := .var 2 .i32 false
noncomputable abbrev sLim : SymScalar := .var 3 .i32 false
noncomputable abbrev sAddOut : SymScalar :=
  .binOp .add sA (.cast .i64 false sB)

/-- Full 29-step multi-frame symbolic path tree built in a single `rfl`
(`0` manual frame checkpoints, `0` intermediate `BvLin` calls; notice that
the `enabled = false` arm deterministically folds `_5 = const false` at `bb3`
without a redundant split). -/
theorem canary_checkedAddU32If_tree :
    symProgExecTree (entryProgForBody progCheckedAddU32If 0) [] 32
        (symProgEntry 0 bodyCheckedAddU32If
          [.bool bEn, .scalar sA, .scalar sB, .scalar sLim]) =
      some (.splitBool bEn
        (.ret (.scalar sA) [])
        (.splitBool (.cmp .le sB sLim)
          (.ret (.scalar sA) [])
          (.ret (.scalar sAddOut) []))) := rfl

/-- `symProgRunPaths` flattens `checked_add_u32_if` into its 3 feasible leaves
in one `rfl`. -/
theorem canary_checkedAddU32If_paths :
    symProgRunPaths (entryProgForBody progCheckedAddU32If 0) 32
        (symProgEntry 0 bodyCheckedAddU32If
          [.bool bEn, .scalar sA, .scalar sB, .scalar sLim]) =
      some [ ⟨.not bEn, .scalar sA, []⟩,
             ⟨.bin .bitAnd bEn (.not (.cmp .le sB sLim)), .scalar sA, []⟩,
             ⟨.bin .bitAnd bEn (.cmp .le sB sLim), .scalar sAddOut, []⟩ ] :=
  rfl

noncomputable def envCheckedAdd (en : Bool) (a : BitVec 64)
    (b lim : BitVec 32) : SymEnv :=
  fun i =>
    cond (Nat.beq i 0) (.bool en)
      (cond (Nat.beq i 1) (.scalar ⟨.i64, false, BitVec.ofNat 128 a.toNat⟩)
        (cond (Nat.beq i 2) (.scalar ⟨.i32, false, BitVec.ofNat 128 b.toNat⟩)
          (.scalar ⟨.i32, false, BitVec.ofNat 128 lim.toNat⟩)))

/-- End-to-end `Behavior` for `checked_add_u32_if` discharged from
`canary_checkedAddU32If_paths` (`["propext"]` only). -/
theorem canary_checkedAddU32If_behavior (en : Bool) (a : BitVec 64)
    (b lim : BitVec 32) :
    let ep := entryProgForBody progCheckedAddU32If 0
    let env := envCheckedAdd en a b lim
    let q : Query :=
      { args := [ .bool en,
                  .scalar ⟨.i64, false, BitVec.ofNat 128 a.toNat⟩,
                  .scalar ⟨.i32, false, BitVec.ofNat 128 b.toNat⟩,
                  .scalar ⟨.i32, false, BitVec.ofNat 128 lim.toNat⟩ ] }
    let leafList : List SymProgLeaf :=
      [ ⟨.not bEn, .scalar sA, []⟩,
        ⟨.bin .bitAnd bEn (.not (.cmp .le sB sLim)), .scalar sA, []⟩,
        ⟨.bin .bitAnd bEn (.cmp .le sB sLim), .scalar sAddOut, []⟩ ]
    WellFormed ep q ∧ ¬ Diverges ep q ∧
      ∃ lf, lf ∈ leafList ∧ lf.pathCond.eval env = true ∧
        Trusted.MirSemantics.Behavior ep q
          (.returned ⟨lf.retVal.eval env, ⟨[]⟩⟩) := by
  let env := envCheckedAdd en a b lim
  have hMap :
      ([.bool bEn, .scalar sA, .scalar sB, .scalar sLim] : List SymVal).map
        (SymVal.eval env) =
      [ .bool en,
        .scalar ⟨.i64, false, BitVec.ofNat 128 a.toNat⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 b.toNat⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 lim.toNat⟩ ] := by
    dsimp only [List.map, SymVal.eval, SymBool.eval, SymScalar.eval, env,
      envCheckedAdd, cond]
    rw [trunc_u64 a, trunc_u32 b, trunc_u32 lim]
  have hValid : ValidEntryArgs bodyCheckedAddU32If
      (([.bool bEn, .scalar sA, .scalar sB, .scalar sLim] : List SymVal).map
        (SymVal.eval env)) := by
    rw [hMap]
    change (checkVal (.bool en) .bool &&
      (checkVal (.scalar ⟨.i64, false, BitVec.ofNat 128 a.toNat⟩)
        (.int .i64 false) &&
      (checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 b.toNat⟩)
        (.int .i32 false) &&
      (checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 lim.toNat⟩)
        (.int .i32 false) && true)))) = true
    rw [checkVal_u64 a, checkVal_u32 b, checkVal_u32 lim]
    cases en <;> rfl
  have hRes := symProgRunPaths_entry_behavior (p := progCheckedAddU32If)
    (defId := 0) rfl rfl env hValid canary_checkedAddU32If_paths
    (fun lf hMem _ => by
      cases hMem with
      | head _ => rfl
      | tail _ h1 =>
        cases h1 with
        | head _ => rfl
        | tail _ h2 =>
          cases h2 with
          | head _ => rfl
          | tail _ h3 => cases h3)
  rw [hMap] at hRes
  exact hRes

/-- Literal-bool return normalization canary: `_0 = const false` lowers in
`symOperand` to `SymVal.conc (.bool false)`, which `symProgRunPaths` normalizes
to `SymVal.bool (.lit false)` so all boolean leaves share the `SymVal.bool`
constructor. -/
noncomputable def bodyGateAnd : Body :=
  { identity := "rust-path-v1::gate_and"
    isUnsafe := false
    argumentCount := 2
    locals := [.bool, .bool, .bool]
    basicBlocks :=
      [ { statements := []
          terminator := .switchInt (.copy { localId := 1, projection := [] })
            { branches := [(BitVec.ofNat 128 0, 1)], otherwise := 2 }
          cleanup := false },
        { statements :=
            [ .assign { localId := 0, projection := [] }
                (.use (.constant { ty := .bool, lit := .scalar 0 })) ]
          terminator := .return_
          cleanup := false },
        { statements :=
            [ .assign { localId := 0, projection := [] }
                (.use (.copy { localId := 2, projection := [] })) ]
          terminator := .return_
          cleanup := false } ] }

noncomputable def progGateAnd : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .unit
    entryDefId := 0
    bodies := [bodyGateAnd]
    overflowChecks := false
    panicStrategy := .unwind
    hasLocalPanicHandler := false }

theorem canary_gateAnd_norm_paths :
    symProgRunPaths (entryProgForBody progGateAnd 0) 8
        (symProgEntry 0 bodyGateAnd [.bool (.var 0), .bool (.var 1)]) =
      some [ ⟨.not (.var 0), .bool (.lit false), []⟩,
             ⟨.var 0, .bool (.var 1), []⟩ ] := rfl

/-- Single-frame `symExecTree` wrapper and `SymPathTree.normLeaves` /
`SymTreeHolds.normLeaves_iff` / `symVal_norm_checkTy` / `SymTreeHolds.of_false`
canaries on `bodyGateAnd`. -/
theorem canary_gateAnd_symExecTree :
    symExecTree bodyGateAnd 8
        { block := 0
          stmt := 0
          slots := [ .immediate none,
                     .immediate (some (.bool (.var 0))),
                     .immediate (some (.bool (.var 1))) ] } =
      some (.splitBool (.var 0)
        (.ret (.conc (.bool false)) [])
        (.ret (.bool (.var 1)) [])) := rfl

theorem canary_gateAnd_normLeaves :
    (SymPathTree.splitBool (.var 0)
      (.ret (.conc (.bool false)) [])
      (.ret (.bool (.var 1)) [])).normLeaves =
    .splitBool (.var 0)
      (.ret (.bool (.lit false)) [])
      (.ret (.bool (.var 1)) []) := rfl

theorem canary_gateAnd_normLeaves_iff (env : SymEnv) :
    SymTreeHolds (entryProgForBody progGateAnd 0) env (fun _ => True)
      (SymPathTree.splitBool (.var 0)
        (.ret (.conc (.bool false)) [])
        (.ret (.bool (.var 1)) [])).normLeaves →
    SymTreeHolds (entryProgForBody progGateAnd 0) env (fun _ => True)
      (.splitBool (.var 0)
        (.ret (.conc (.bool false)) [])
        (.ret (.bool (.var 1)) [])) :=
  (SymTreeHolds.normLeaves_iff _).mp

theorem canary_symVal_norm_checkTy :
    symValCheckTy (SymVal.norm (.conc (.bool false))) .bool = true :=
  symVal_norm_checkTy (v := .conc (.bool false)) (ty := .bool) rfl

theorem canary_splitBool_lit_of_false (env : SymEnv) :
    SymTreeHolds (entryProgForBody progGateAnd 0) env
      (fun v => v = .bool true)
      (.splitBool (.lit false)
        (.ret (.bool (.lit true)) [])
        (.ret (.bool (.lit false)) [])) := by
  change (SymBool.eval env (.lit false) = false →
      SymTreeHolds (entryProgForBody progGateAnd 0) env
        (fun v => v = .bool true) (.ret (.bool (.lit true)) [])) ∧
    (SymBool.eval env (.lit false) = true →
      SymTreeHolds (entryProgForBody progGateAnd 0) env
        (fun v => v = .bool true) (.ret (.bool (.lit false)) []))
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun hT => SymTreeHolds.of_false (by cases hT)⟩

theorem canary_gateAnd_tree :
    symProgExecTree (entryProgForBody progGateAnd 0) [] 8
        (symProgEntry 0 bodyGateAnd [.bool (.var 0), .bool (.var 1)]) =
      some (.splitBool (.var 0)
        (.ret (.conc (.bool false)) [])
        (.ret (.bool (.var 1)) [])) := rfl

private theorem gateAnd_args_inv {args : List Val}
    (h : ValidEntryArgs bodyGateAnd args) :
    ∃ x y : Bool, args = [.bool x, .bool y] := by
  have hM : checkArgsMatch args [.bool, .bool] = true := h
  let ⟨v0, r1, h1, hv0, hr1⟩ := checkArgsMatch_cons_iff.mp hM
  let ⟨v1, r2, h2, hv1, hr2⟩ := checkArgsMatch_cons_iff.mp hr1
  have h3 : r2 = [] := checkArgsMatch_nil_iff.mp hr2
  let ⟨x, hx⟩ := checkVal_bool_iff.mp hv0
  let ⟨y, hy⟩ := checkVal_bool_iff.mp hv1
  refine ⟨x, y, ?_⟩
  rw [h1, h2, h3, hx, hy]

/-- `bodyVerified_of_symProgExecTree` canary on `bodyGateAnd`. -/
theorem canary_gateAnd_bodyVerified :
    BodyVerified progGateAnd 0 bodyGateAnd (fun _ => True) := by
  refine bodyVerified_of_symProgExecTree rfl rfl canary_gateAnd_tree
    (fun args hValid _ => ?_)
  let ⟨x, y, hEq⟩ := gateAnd_args_inv hValid
  let env : SymEnv := fun i => cond (Nat.beq i 0) (.bool x) (.bool y)
  refine ⟨env, ?_, ?_⟩
  · subst hEq; rfl
  · change (_ → _) ∧ (_ → _)
    exact ⟨fun _ => ⟨rfl, trivial⟩, fun _ => ⟨rfl, trivial⟩⟩

noncomputable def gateAndContract : FnContract :=
  { postReturn := fun q out => q.args = [.bool true, .bool true] →
      out.ret = .bool true
    effects := EffectMask.totalNormal }

/-- `bodyContractSatisfied_of_symProgExecTree` canary on `bodyGateAnd`. -/
theorem canary_gateAnd_bodyContract :
    BodyContractSatisfied progGateAnd 0 bodyGateAnd gateAndContract := by
  refine bodyContractSatisfied_of_symProgExecTree rfl rfl canary_gateAnd_tree
    (fun args hValid _ => ?_) (fun args hValid _ => ?_)
  · let ⟨x, y, hEq⟩ := gateAnd_args_inv hValid
    let env : SymEnv := fun i => cond (Nat.beq i 0) (.bool x) (.bool y)
    refine ⟨env, ?_, ?_⟩
    · subst hEq; rfl
    · change (_ → _) ∧ (_ → _)
      exact ⟨fun _ => ⟨rfl, trivial⟩, fun _ => ⟨rfl, trivial⟩⟩
  · let ⟨x, y, hEq⟩ := gateAnd_args_inv hValid
    let env : SymEnv := fun i => cond (Nat.beq i 0) (.bool x) (.bool y)
    refine ⟨env, ?_, ?_⟩
    · subst hEq; rfl
    · subst hEq
      change (SymBool.eval env (.var 0) = false →
          condsHold env [] = true ∧
            ([Val.bool x, Val.bool y] = [.bool true, .bool true] →
              Val.bool false = .bool true)) ∧
        (SymBool.eval env (.var 0) = true →
          condsHold env [] = true ∧
            ([Val.bool x, Val.bool y] = [.bool true, .bool true] →
              Val.bool y = .bool true))
      refine ⟨fun hX0 => ⟨rfl, fun hArgs => ?_⟩,
              fun _ => ⟨rfl, fun hArgs => ?_⟩⟩
      · have hxF : x = false := hX0
        subst hxF; cases hArgs
      · cases hArgs; rfl

/-! ## 2. Compositional Callee Summaries (`SymCallCut` & `symProgStepSummary`)
-/

/-- Body `1`: 3-argument helper `add_two_u32(acc: u64, x: u32, y: u32) -> u64`
performing two `u64::wrapping_add` sysroot calls (24 MIR steps). -/
noncomputable def bodyAddTwoU32 : Body :=
  { identity := "rust-path-v1::add_two_u32"
    isUnsafe := false
    argumentCount := 3
    locals := [ .int .i64 false, -- _0: return u64
                .int .i64 false, -- _1: acc
                .int .i32 false, -- _2: x
                .int .i32 false, -- _3: y
                .int .i64 false, -- _4: acc + (x as u64)
                .int .i64 false, -- _5: copy acc
                .int .i64 false, -- _6: x as u64
                .int .i32 false, -- _7: copy x
                .int .i64 false, -- _8: y as u64
                .int .i32 false  -- _9: copy y
              ]
    basicBlocks :=
      [ { statements :=
            [ .storageLive 4,
              .storageLive 5,
              .assign { localId := 5, projection := [] }
                (.use (.copy { localId := 1, projection := [] })),
              .storageLive 6,
              .storageLive 7,
              .assign { localId := 7, projection := [] }
                (.use (.copy { localId := 2, projection := [] })),
              .assign { localId := 6, projection := [] }
                (.cast .intToInt (.move { localId := 7, projection := [] })
                  (.int .i64 false)),
              .storageDead 7 ]
          terminator := .sysrootCall ⟨.wrappingAdd, .i64, false⟩
            [ .move { localId := 5, projection := [] },
              .move { localId := 6, projection := [] } ]
            { localId := 4, projection := [] } (some 1) .unreachable
          cleanup := false },
        { statements :=
            [ .storageDead 6,
              .storageDead 5,
              .storageLive 8,
              .storageLive 9,
              .assign { localId := 9, projection := [] }
                (.use (.copy { localId := 3, projection := [] })),
              .assign { localId := 8, projection := [] }
                (.cast .intToInt (.move { localId := 9, projection := [] })
                  (.int .i64 false)),
              .storageDead 9 ]
          terminator := .sysrootCall ⟨.wrappingAdd, .i64, false⟩
            [ .move { localId := 4, projection := [] },
              .move { localId := 8, projection := [] } ]
            { localId := 0, projection := [] } (some 2) .unreachable
          cleanup := false },
        { statements := [ .storageDead 8, .storageDead 4 ]
          terminator := .return_
          cleanup := false } ] }

/-- Body `0`: branching caller `accum_three_if(gate, seed, x, y)` invoking
`add_two_u32` (Body `1`) two or three times (`57` or `81` dynamic MIR steps). -/
noncomputable def bodyAccumThreeIf : Body :=
  { identity := "rust-path-v1::accum_three_if"
    isUnsafe := false
    argumentCount := 4
    locals := [ .int .i64 false, -- _0: return u64
                .bool,           -- _1: gate
                .int .i64 false, -- _2: seed
                .int .i32 false, -- _3: x
                .int .i32 false, -- _4: y
                .int .i64 false, -- _5: r1
                .int .i64 false  -- _6: r2
              ]
    basicBlocks :=
      [ { statements := [ .storageLive 5 ]
          terminator := .call 1
            [ .copy { localId := 2, projection := [] },
              .copy { localId := 3, projection := [] },
              .copy { localId := 4, projection := [] } ]
            { localId := 5, projection := [] } (some 1) .continue_
          cleanup := false },
        { statements := [ .storageLive 6 ]
          terminator := .call 1
            [ .copy { localId := 5, projection := [] },
              .copy { localId := 3, projection := [] },
              .copy { localId := 4, projection := [] } ]
            { localId := 6, projection := [] } (some 2) .continue_
          cleanup := false },
        { statements := []
          terminator := .switchInt (.copy { localId := 1, projection := [] })
            { branches := [(BitVec.ofNat 128 0, 3)], otherwise := 4 }
          cleanup := false },
        { statements :=
            [ .assign { localId := 0, projection := [] }
                (.use (.copy { localId := 6, projection := [] })),
              .storageDead 6,
              .storageDead 5 ]
          terminator := .return_
          cleanup := false },
        { statements := []
          terminator := .call 1
            [ .copy { localId := 6, projection := [] },
              .copy { localId := 3, projection := [] },
              .copy { localId := 4, projection := [] } ]
            { localId := 0, projection := [] } (some 5) .continue_
          cleanup := false },
        { statements := [ .storageDead 6, .storageDead 5 ]
          terminator := .return_
          cleanup := false } ] }

/-- Body `2`: single-call wrapper `call_add_two_once(seed, x, y)` exercising
standalone `symProgStepSummary` + `symProgStepSummary_exec`. -/
noncomputable def bodyCallOnce : Body :=
  { identity := "rust-path-v1::call_add_two_once"
    isUnsafe := false
    argumentCount := 3
    locals := [ .int .i64 false,
                .int .i64 false,
                .int .i32 false,
                .int .i32 false ]
    basicBlocks :=
      [ { statements := []
          terminator := .call 1
            [ .copy { localId := 1, projection := [] },
              .copy { localId := 2, projection := [] },
              .copy { localId := 3, projection := [] } ]
            { localId := 0, projection := [] } (some 1) .continue_
          cleanup := false },
        { statements := []
          terminator := .return_
          cleanup := false } ] }

noncomputable def progAccumThree : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .crate
    entryDefId := 0
    bodies := [bodyAccumThreeIf, bodyAddTwoU32, bodyCallOnce]
    overflowChecks := false
    panicStrategy := .unwind
    hasLocalPanicHandler := false }

noncomputable def addTwoSym (acc x y : SymScalar) : SymScalar :=
  .binOp .add (.binOp .add acc (.cast .i64 false x)) (.cast .i64 false y)

/-- Body `1` (`add_two_u32`, 24 steps) proved once in a single `rfl`. -/
theorem canary_addTwoU32_tree :
    symProgExecTree (entryProgForBody progAccumThree 1) [] 26
        (symProgEntry 1 bodyAddTwoU32
          [ .scalar (.var 0 .i64 false),
            .scalar (.var 1 .i32 false),
            .scalar (.var 2 .i32 false) ]) =
      some (.ret (.scalar (addTwoSym (.var 0 .i64 false) (.var 1 .i32 false)
        (.var 2 .i32 false))) []) := rfl

private theorem symScalar_cast_eval_eq {e₁ e₂ : SymEnv} {x₁ x₂ : SymScalar}
    (w : IntWidth) (s : Bool) (h : x₁.eval e₁ = x₂.eval e₂) :
    (SymScalar.cast w s x₁).eval e₁ = (SymScalar.cast w s x₂).eval e₂ := by
  dsimp only [SymScalar.eval]; rw [h]

private theorem symScalar_binOp_eval_eq {e₁ e₂ : SymEnv}
    {a₁ a₂ b₁ b₂ : SymScalar} (op : BinOp)
    (hW : a₁.width = a₂.width) (hS : a₁.signed = a₂.signed)
    (ha : a₁.eval e₁ = a₂.eval e₂) (hb : b₁.eval e₁ = b₂.eval e₂) :
    (SymScalar.binOp op a₁ b₁).eval e₁ =
      (SymScalar.binOp op a₂ b₂).eval e₂ := by
  dsimp only [SymScalar.eval]; rw [ha, hb, hW, hS]

/-- Reusable `Behavior` summary for `add_two_u32` on any well-typed symbolic
expressions `(acc, x, y)` evaluated in `env`. -/
theorem canary_addTwoU32_behavior (env : SymEnv) (acc x y : SymScalar)
    (hAcc : acc.wf = true) (hAccW : acc.width = .i64)
    (hAccS : acc.signed = false)
    (hX : x.wf = true) (hXW : x.width = .i32) (hXS : x.signed = false)
    (hY : y.wf = true) (hYW : y.width = .i32) (hYS : y.signed = false) :
    Trusted.MirSemantics.Behavior
      (entryProgForBody (entryProgForBody progAccumThree 0) 1)
      { args := ([.scalar acc, .scalar x, .scalar y] : List SymVal).map
          (SymVal.eval env) }
      (.returned ⟨(SymVal.scalar (addTwoSym acc x y)).eval env, ⟨[]⟩⟩) := by
  let subEnv : SymEnv :=
    fun i =>
      cond (Nat.beq i 0) (.scalar (acc.eval env))
        (cond (Nat.beq i 1) (.scalar (x.eval env))
          (.scalar (y.eval env)))
  have hMA := symScalar_eval_meta env acc hAcc
  have hMX := symScalar_eval_meta env x hX
  have hMY := symScalar_eval_meta env y hY
  have hEv0 : (SymScalar.var 0 .i64 false).eval subEnv = acc.eval env := by
    cases hSv : acc.eval env with
    | mk w s bits =>
      rw [hSv] at hMA; repeat dsimp only at hMA
      have hw : w = .i64 := hMA.1.trans hAccW
      have hs : s = false := hMA.2.1.trans hAccS
      subst hw; subst hs
      have hTr : truncateBits .i64 bits = bits := beq_iff_eq.mp hMA.2.2
      dsimp only [SymScalar.eval, subEnv, cond]
      rw [hSv]; dsimp only
      rw [truncateBitsComp_eq, hTr]
  have hEv1 : (SymScalar.var 1 .i32 false).eval subEnv = x.eval env := by
    cases hSv : x.eval env with
    | mk w s bits =>
      rw [hSv] at hMX; repeat dsimp only at hMX
      have hw : w = .i32 := hMX.1.trans hXW
      have hs : s = false := hMX.2.1.trans hXS
      subst hw; subst hs
      have hTr : truncateBits .i32 bits = bits := beq_iff_eq.mp hMX.2.2
      dsimp only [SymScalar.eval, subEnv, cond]
      rw [hSv]; dsimp only
      rw [truncateBitsComp_eq, hTr]
  have hEv2 : (SymScalar.var 2 .i32 false).eval subEnv = y.eval env := by
    cases hSv : y.eval env with
    | mk w s bits =>
      rw [hSv] at hMY; repeat dsimp only at hMY
      have hw : w = .i32 := hMY.1.trans hYW
      have hs : s = false := hMY.2.1.trans hYS
      subst hw; subst hs
      have hTr : truncateBits .i32 bits = bits := beq_iff_eq.mp hMY.2.2
      dsimp only [SymScalar.eval, subEnv, cond]
      rw [hSv]; dsimp only
      rw [truncateBitsComp_eq, hTr]
  have hArgsEq :
      ([ .scalar (.var 0 .i64 false),
         .scalar (.var 1 .i32 false),
         .scalar (.var 2 .i32 false) ] : List SymVal).map
        (SymVal.eval subEnv) =
      ([.scalar acc, .scalar x, .scalar y] : List SymVal).map
        (SymVal.eval env) := by
    dsimp only [List.map, SymVal.eval]
    rw [hEv0, hEv1, hEv2]
  have hValid : ValidEntryArgs bodyAddTwoU32
      (([ .scalar (.var 0 .i64 false),
          .scalar (.var 1 .i32 false),
          .scalar (.var 2 .i32 false) ] : List SymVal).map
        (SymVal.eval subEnv)) := by
    rw [hArgsEq]
    dsimp only [List.map, SymVal.eval]
    change (checkVal (.scalar (acc.eval env)) (.int .i64 false) &&
      (checkVal (.scalar (x.eval env)) (.int .i32 false) &&
      (checkVal (.scalar (y.eval env)) (.int .i32 false) && true))) = true
    have hCA : checkVal (.scalar (acc.eval env)) (.int .i64 false) = true := by
      cases hSv : acc.eval env with
      | mk w s bits =>
        rw [hSv] at hMA; repeat dsimp only at hMA
        have hw : w = .i64 := hMA.1.trans hAccW
        have hs : s = false := hMA.2.1.trans hAccS
        subst hw; subst hs
        have hTr : truncateBits .i64 bits = bits := beq_iff_eq.mp hMA.2.2
        have hChk := checkVal_scalar_truncateBits .i64 false bits
        rw [hTr] at hChk
        exact hChk
    have hCX : checkVal (.scalar (x.eval env)) (.int .i32 false) = true := by
      cases hSv : x.eval env with
      | mk w s bits =>
        rw [hSv] at hMX; repeat dsimp only at hMX
        have hw : w = .i32 := hMX.1.trans hXW
        have hs : s = false := hMX.2.1.trans hXS
        subst hw; subst hs
        have hTr : truncateBits .i32 bits = bits := beq_iff_eq.mp hMX.2.2
        have hChk := checkVal_scalar_truncateBits .i32 false bits
        rw [hTr] at hChk
        exact hChk
    have hCY : checkVal (.scalar (y.eval env)) (.int .i32 false) = true := by
      cases hSv : y.eval env with
      | mk w s bits =>
        rw [hSv] at hMY; repeat dsimp only at hMY
        have hw : w = .i32 := hMY.1.trans hYW
        have hs : s = false := hMY.2.1.trans hYS
        subst hw; subst hs
        have hTr : truncateBits .i32 bits = bits := beq_iff_eq.mp hMY.2.2
        have hChk := checkVal_scalar_truncateBits .i32 false bits
        rw [hTr] at hChk
        exact hChk
    rw [hCA, hCX, hCY]; rfl
  have hOutEq :
      (SymVal.scalar (addTwoSym (.var 0 .i64 false) (.var 1 .i32 false)
        (.var 2 .i32 false))).eval subEnv =
      (SymVal.scalar (addTwoSym acc x y)).eval env :=
    congrArg Val.scalar
      (symScalar_binOp_eval_eq .add hAccW.symm hAccS.symm
        (symScalar_binOp_eval_eq .add hAccW.symm hAccS.symm hEv0
          (symScalar_cast_eval_eq .i64 false hEv1))
        (symScalar_cast_eval_eq .i64 false hEv2))
  have hHolds : SymTreeHolds (entryProgForBody progAccumThree 1) subEnv
      (fun v => v = (SymVal.scalar (addTwoSym acc x y)).eval env)
      (.ret (.scalar (addTwoSym (.var 0 .i64 false) (.var 1 .i32 false)
        (.var 2 .i32 false))) []) :=
    ⟨rfl, hOutEq⟩
  have hRes := symProgExecTree_entry_eq_behavior (p := progAccumThree)
    (defId := 1) rfl rfl subEnv hValid canary_addTwoU32_tree hHolds
  rw [hArgsEq] at hRes
  exact hRes.2.1

/-- `SymCallCut` summarizing `add_two_u32` (Body `1`) for any caller. -/
noncomputable def addTwoCallCut : SymCallCut :=
  { callee := 1
    summary := fun args =>
      match args with
      | [] => none
      | a0 :: r0 =>
        match r0 with
        | [] => none
        | x0 :: r1 =>
          match r1 with
          | [] => none
          | y0 :: r2 =>
            match r2 with
            | _ :: _ => none
            | [] =>
              match a0.asScalar?, x0.asScalar?, y0.asScalar? with
              | some acc, some x, some y =>
                some (.scalar (addTwoSym acc x y), [])
              | some _, some _, none => none
              | some _, none, _ => none
              | none, _, _ => none }

noncomputable abbrev r1Sym : SymScalar := addTwoSym sA sB sLim
noncomputable abbrev r2Sym : SymScalar := addTwoSym r1Sym sB sLim
noncomputable abbrev r3Sym : SymScalar := addTwoSym r2Sym sB sLim

/-- Caller `accum_three_if` summarized in 9 tree steps per path (`fuel = 14`)
via `addTwoCallCut` instead of re-stepping `add_two_u32` (`57` or `81` dynamic
MIR steps). -/
theorem canary_accumThreeIf_cutTree :
    symProgExecTree (entryProgForBody progAccumThree 0) [addTwoCallCut] 14
        (symProgEntry 0 bodyAccumThreeIf
          [.bool bEn, .scalar sA, .scalar sB, .scalar sLim]) =
      some (.callCut 1 [.scalar sA, .scalar sB, .scalar sLim] (.scalar r1Sym)
        (.callCut 1 [.scalar r1Sym, .scalar sB, .scalar sLim] (.scalar r2Sym)
          (.splitBool bEn
            (.ret (.scalar r2Sym) [])
            (.callCut 1 [.scalar r2Sym, .scalar sB, .scalar sLim]
              (.scalar r3Sym)
              (.ret (.scalar r3Sym) []))))) := rfl

/-- End-to-end compositional `Behavior` for `accum_three_if` proved by plugging
`canary_addTwoU32_behavior` into the three `callCut` nodes (`0` callee MIR
re-stepping). -/
theorem canary_accumThreeIf_behavior (gate : Bool) (seed : BitVec 64)
    (x y : BitVec 32) :
    let ep := entryProgForBody progAccumThree 0
    let env := envCheckedAdd gate seed x y
    let expected :=
      if gate then (SymVal.scalar r3Sym).eval env
      else (SymVal.scalar r2Sym).eval env
    Trusted.MirSemantics.Behavior ep
      { args := [ .bool gate,
                  .scalar ⟨.i64, false, BitVec.ofNat 128 seed.toNat⟩,
                  .scalar ⟨.i32, false, BitVec.ofNat 128 x.toNat⟩,
                  .scalar ⟨.i32, false, BitVec.ofNat 128 y.toNat⟩ ] }
      (.returned ⟨expected, ⟨[]⟩⟩) := by
  let env := envCheckedAdd gate seed x y
  let expected :=
    if gate then (SymVal.scalar r3Sym).eval env
    else (SymVal.scalar r2Sym).eval env
  have hMap :
      ([.bool bEn, .scalar sA, .scalar sB, .scalar sLim] : List SymVal).map
        (SymVal.eval env) =
      [ .bool gate,
        .scalar ⟨.i64, false, BitVec.ofNat 128 seed.toNat⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 x.toNat⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 y.toNat⟩ ] := by
    dsimp only [List.map, SymVal.eval, SymBool.eval, SymScalar.eval, env,
      envCheckedAdd, cond]
    rw [trunc_u64 seed, trunc_u32 x, trunc_u32 y]
  have hValid : ValidEntryArgs bodyAccumThreeIf
      (([.bool bEn, .scalar sA, .scalar sB, .scalar sLim] : List SymVal).map
        (SymVal.eval env)) := by
    rw [hMap]
    change (checkVal (.bool gate) .bool &&
      (checkVal (.scalar ⟨.i64, false, BitVec.ofNat 128 seed.toNat⟩)
        (.int .i64 false) &&
      (checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 x.toNat⟩)
        (.int .i32 false) &&
      (checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 y.toNat⟩)
        (.int .i32 false) && true)))) = true
    rw [checkVal_u64 seed, checkVal_u32 x, checkVal_u32 y]
    cases gate <;> rfl
  have hC1 := canary_addTwoU32_behavior env sA sB sLim
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hC2 := canary_addTwoU32_behavior env r1Sym sB sLim
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hC3 := canary_addTwoU32_behavior env r2Sym sB sLim
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hHolds : SymTreeHolds (entryProgForBody progAccumThree 0) env
      (fun v => v = expected)
      (.callCut 1 [.scalar sA, .scalar sB, .scalar sLim] (.scalar r1Sym)
        (.callCut 1 [.scalar r1Sym, .scalar sB, .scalar sLim] (.scalar r2Sym)
          (.splitBool bEn
            (.ret (.scalar r2Sym) [])
            (.callCut 1 [.scalar r2Sym, .scalar sB, .scalar sLim]
              (.scalar r3Sym)
              (.ret (.scalar r3Sym) []))))) := by
    change _ ∧ _ ∧ ((bEn.eval env = false → _) ∧ (bEn.eval env = true → _))
    refine ⟨hC1, hC2, fun hF => ⟨rfl, ?_⟩, fun hT => ⟨hC3, rfl, ?_⟩⟩
    · have hGateF : gate = false := hF
      subst hGateF; rfl
    · have hGateT : gate = true := hT
      subst hGateT; rfl
  have hRes := symProgExecTree_entry_eq_behavior (p := progAccumThree)
    (defId := 0) rfl rfl env hValid canary_accumThreeIf_cutTree hHolds
  rw [hMap] at hRes
  exact hRes.2.1

/-- Standalone `symProgStepSummary` + `symProgStepSummary_exec` canaries
stepping past a `.call 1` terminator in a checkpointed `symProgRunSteps`
chain on Body `2` (`bodyCallOnce`) of `progAccumThree`. -/
noncomputable def sAfterCallOnce : SymProg :=
  { frames :=
      [ { core :=
            { block := 1
              stmt := 0
              slots := [ .immediate (some (.scalar r1Sym)),
                         .immediate (some (.scalar sA)),
                         .immediate (some (.scalar sB)),
                         .immediate (some (.scalar sLim)) ] }
          hdr := ⟨2, none, none, none⟩ } ]
    conds := [] }

theorem canary_symProgStepSummary :
    symProgStepSummary (entryProgForBody progAccumThree 2) (.scalar r1Sym) []
      (symProgEntry 2 bodyCallOnce [.scalar sA, .scalar sB, .scalar sLim]) =
      some (1, [.scalar sA, .scalar sB, .scalar sLim], sAfterCallOnce) := rfl

theorem canary_symProgStepSummary_exec (seed : BitVec 64) (x y : BitVec 32) :
    let p := entryProgForBody progAccumThree 2
    let env := envCheckedAdd true seed x y
    ∃ kTot : Nat,
      execOutcomeState p
        (fun o => o = .returned ⟨(SymVal.scalar r1Sym).eval env, ⟨[]⟩⟩)
        (fun _ => False) kTot
        ((symProgEntry 2 bodyCallOnce
            [.scalar sA, .scalar sB, .scalar sLim]).toState env) := by
  let p := entryProgForBody progAccumThree 2
  let env := envCheckedAdd true seed x y
  have hBeh : Trusted.MirSemantics.Behavior (entryProgForBody p 1)
      { args := ([.scalar sA, .scalar sB, .scalar sLim] : List SymVal).map
          (SymVal.eval env) }
      (.returned ⟨(SymVal.scalar r1Sym).eval env, ⟨[]⟩⟩) :=
    canary_addTwoU32_behavior env sA sB sLim rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hRetStep : symProgStep p sAfterCallOnce = .ret (.scalar r1Sym) [] := rfl
  have hEvRet := (symProgStep_ret hRetStep env).2
  have hCont : execOutcomeState p
      (fun o => o = .returned ⟨(SymVal.scalar r1Sym).eval env, ⟨[]⟩⟩)
      (fun _ => False) 1 (sAfterCallOnce.toState env) := by
    dsimp only [execOutcomeState, execStepOutcome]
    rw [execStepPred_succ_iff, hEvRet]
  exact (symProgStepSummary_exec canary_symProgStepSummary env hBeh hCont).2

/-! ## 3. Multi-Way Scalar `switchInt`, Leaf Pruning, & `StepWithinFuel` -/

/-- Protocol transition `lease_step(op: u8, epoch: u16) -> u16` with a 3-way
scalar `switchInt` on `op` (`0 => 1`, `1 => ...`, `_ => epoch`) and a nested
scalar `switchInt` on `diff = ((epoch + 1) - 1) - epoch` (`0 => epoch | 1`,
`_ => 999`). Stage A builds the tree with `0` `BvLin` calls (`4` syntactic
leaves), and Stage B runs `BvLin` only at the leaves to prune the infeasible
`diff != 0` leaf (`3` feasible leaves). -/
noncomputable def bodyLeaseStep : Body :=
  { identity := "rust-path-v1::lease_step"
    isUnsafe := false
    argumentCount := 2
    locals := [ .int .i16 false, -- _0: return u16
                .int .i8 false,  -- _1: op
                .int .i16 false, -- _2: epoch
                .int .i16 false, -- _3: epoch + 1
                .int .i16 false, -- _4: (epoch + 1) - 1
                .int .i16 false  -- _5: ((epoch + 1) - 1) - epoch
              ]
    basicBlocks :=
      [ -- bb0: multi-way scalar switchInt on `op : u8`
        { statements := []
          terminator := .switchInt (.copy { localId := 1, projection := [] })
            { branches := [(BitVec.ofNat 128 0, 1), (BitVec.ofNat 128 1, 2)],
              otherwise := 5 }
          cleanup := false },
        -- bb1: op == 0 -> return 1
        { statements :=
            [ .assign { localId := 0, projection := [] }
                (.use (.constant { ty := .int .i16 false, lit := .scalar 1 })) ]
          terminator := .return_
          cleanup := false },
        -- bb2: op == 1 -> compute `diff = ((epoch + 1) - 1) - epoch`
        { statements :=
            [ .storageLive 3,
              .assign { localId := 3, projection := [] }
                (.binaryOp .add (.copy { localId := 2, projection := [] })
                  (.constant { ty := .int .i16 false, lit := .scalar 1 })),
              .storageLive 4,
              .assign { localId := 4, projection := [] }
                (.binaryOp .sub (.move { localId := 3, projection := [] })
                  (.constant { ty := .int .i16 false, lit := .scalar 1 })),
              .storageDead 3,
              .storageLive 5,
              .assign { localId := 5, projection := [] }
                (.binaryOp .sub (.move { localId := 4, projection := [] })
                  (.copy { localId := 2, projection := [] })),
              .storageDead 4 ]
          terminator := .switchInt (.move { localId := 5, projection := [] })
            { branches := [(BitVec.ofNat 128 0, 4)], otherwise := 3 }
          cleanup := false },
        -- bb3: dead branch (`diff != 0`) -> return 999
        { statements :=
            [ .storageDead 5,
              .assign { localId := 0, projection := [] }
                (.use (.constant
                  { ty := .int .i16 false, lit := .scalar 999 })) ]
          terminator := .return_
          cleanup := false },
        -- bb4: feasible op == 1 branch (`diff == 0`) -> return `epoch | 1`
        { statements :=
            [ .storageDead 5,
              .assign { localId := 0, projection := [] }
                (.binaryOp .bitOr (.copy { localId := 2, projection := [] })
                  (.constant { ty := .int .i16 false, lit := .scalar 1 })) ]
          terminator := .return_
          cleanup := false },
        -- bb5: otherwise -> return `epoch`
        { statements :=
            [ .assign { localId := 0, projection := [] }
                (.use (.copy { localId := 2, projection := [] })) ]
          terminator := .return_
          cleanup := false } ] }

noncomputable def progLeaseStep : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .unit
    entryDefId := 0
    bodies := [bodyLeaseStep]
    overflowChecks := false
    panicStrategy := .unwind
    hasLocalPanicHandler := false }

noncomputable abbrev sOp : SymScalar := .var 0 .i8 false
noncomputable abbrev sEp : SymScalar := .var 1 .i16 false
noncomputable abbrev sDiffLease : SymScalar :=
  .binOp .sub
    (.binOp .sub (.binOp .add sEp (.lit ⟨.i16, false, BitVec.ofNat 128 1⟩))
      (.lit ⟨.i16, false, BitVec.ofNat 128 1⟩))
    sEp

noncomputable abbrev pcOp0 : SymBool :=
  .cmp .eq sOp (.lit ⟨.i8, false, BitVec.ofNat 128 0⟩)
noncomputable abbrev pcOpNe0 : SymBool :=
  .cmp .ne sOp (.lit ⟨.i8, false, BitVec.ofNat 128 0⟩)
noncomputable abbrev pcOp1 : SymBool :=
  .cmp .eq sOp (.lit ⟨.i8, false, BitVec.ofNat 128 1⟩)
noncomputable abbrev pcOpNe1 : SymBool :=
  .cmp .ne sOp (.lit ⟨.i8, false, BitVec.ofNat 128 1⟩)
noncomputable abbrev pcDiff0 : SymBool :=
  .cmp .eq sDiffLease (.lit ⟨.i16, false, BitVec.ofNat 128 0⟩)
noncomputable abbrev pcDiffNe0 : SymBool :=
  .cmp .ne sDiffLease (.lit ⟨.i16, false, BitVec.ofNat 128 0⟩)

noncomputable abbrev leafLease0 : SymProgLeaf :=
  ⟨pcOp0, .scalar (.lit ⟨.i16, false, BitVec.ofNat 128 1⟩), []⟩
noncomputable abbrev leafLease1Or : SymProgLeaf :=
  ⟨.bin .bitAnd (.bin .bitAnd pcOpNe0 pcOp1) pcDiff0,
   .scalar (.binOp .bitOr sEp (.lit ⟨.i16, false, BitVec.ofNat 128 1⟩)), []⟩
noncomputable abbrev leafLease1Dead999 : SymProgLeaf :=
  ⟨.bin .bitAnd (.bin .bitAnd pcOpNe0 pcOp1) pcDiffNe0,
   .scalar (.lit ⟨.i16, false, BitVec.ofNat 128 999⟩), []⟩
noncomputable abbrev leafLeaseOth : SymProgLeaf :=
  ⟨.bin .bitAnd pcOpNe0 pcOpNe1, .scalar sEp, []⟩

/-- Without Stage-B leaf pruning (`pruneLeaves := false`), all 4 syntactic
leaves (including the dead `999` leaf `leafLease1Dead999`) are retained. -/
theorem canary_leaseStep_unpruned_exact :
    symProgRunPaths (entryProgForBody progLeaseStep 0) 20
        (symProgEntry 0 bodyLeaseStep [.scalar sOp, .scalar sEp]) false =
      some [leafLease0, leafLease1Or, leafLease1Dead999, leafLeaseOth] := rfl

/-- With Stage-B leaf pruning (`pruneLeaves := true`), `BvLin` runs only at the
leaves and prunes `leafLease1Dead999` (`999`), leaving the exact 3 feasible
leaves `[leafLease0, leafLease1Or, leafLeaseOth]`. -/
theorem canary_leaseStep_pruned_exact :
    symProgRunPaths (entryProgForBody progLeaseStep 0) 20
        (symProgEntry 0 bodyLeaseStep [.scalar sOp, .scalar sEp]) true =
      some [leafLease0, leafLease1Or, leafLeaseOth] := rfl

/-- Non-vacuous `SymTreeHolds.of_unsat` canary over all `ep : BitVec 16`:
the infeasible `sDiffLease != 0` branch returns `.bool false`, while the
overall postcondition requires `v = .bool true`. -/
theorem canary_splitScalar_pruned_by_unsat (ep : BitVec 16) :
    let env : SymEnv := fun _ =>
      .scalar ⟨.i16, false, BitVec.ofNat 128 ep.toNat⟩
    SymTreeHolds (entryProgForBody progLeaseStep 0) env
      (fun v => v = .bool true)
      (.splitScalar sDiffLease (BitVec.ofNat 128 0)
        (.ret (.bool (.lit true)) [])
        (.ret (.bool (.lit false)) [])) := by
  let env : SymEnv := fun _ =>
    .scalar ⟨.i16, false, BitVec.ofNat 128 ep.toNat⟩
  let hit :=
    (truncateBits (sDiffLease.eval env).width (sDiffLease.eval env).bits ==
      BitVec.ofNat 128 0)
  change (hit = true →
      SymTreeHolds (entryProgForBody progLeaseStep 0) env
        (fun v => v = .bool true) (.ret (.bool (.lit true)) [])) ∧
    (hit = false →
      SymTreeHolds (entryProgForBody progLeaseStep 0) env
        (fun v => v = .bool true) (.ret (.bool (.lit false)) []))
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun hMiss => ?_⟩
  have hCmp0 : pcDiffNe0.eval env = !hit :=
    (scalar_cmp_eq_bits (sc := sDiffLease) (caseBits := BitVec.ofNat 128 0)
      rfl rfl env).2
  have hEv : pcDiffNe0.eval env = true := by
    rw [hCmp0, hMiss]; rfl
  exact SymTreeHolds.of_unsat _ rfl hEv rfl

/-- Farkas goal & certificate (`ep ≤ 9` and `21 ≤ ep` -> `1 ≤ 0`) checked by
`Anneal.LinearArith.checkNatCutGoal`. -/
def deadIntervalGoal : Anneal.LinearArith.NatCutGoal :=
  { hyps := [ ⟨.var 0, .cst 9⟩, ⟨.cst 21, .var 0⟩ ]
    concl := ⟨.cst 1, .cst 0⟩ }

def deadIntervalCert : List Anneal.LinearArith.CutStep :=
  [ .hyp 0, .hyp 1, .comb 0 1 1 1 ]

/-- Non-vacuous `SymTreeHolds.of_certCut` canary over all `ep : BitVec 16`:
seals `deadIntervalCert` via `BoolCertCut.seal` (`rfl`) and refutes the
infeasible `ep ≤ 9 ∧ 21 ≤ ep` branch (whose leaf returns `.bool false` against
postcondition `v = .bool true`) via `checkNatCutGoal_sound`. -/
theorem canary_splitBool_pruned_by_linearArith_certCut (ep : BitVec 16) :
    let env : SymEnv := fun _ =>
      .scalar ⟨.i16, false, BitVec.ofNat 128 ep.toNat⟩
    SymTreeHolds (entryProgForBody progLeaseStep 0) env
      (fun v => v = .bool true)
      (.splitBool (.lit (Nat.ble ep.toNat 9))
        (.ret (.bool (.lit true)) [])
        (.splitBool (.lit (Nat.ble 21 ep.toNat))
          (.ret (.bool (.lit true)) [])
          (.ret (.bool (.lit false)) []))) := by
  let env : SymEnv := fun _ =>
    .scalar ⟨.i16, false, BitVec.ofNat 128 ep.toNat⟩
  let post : Val → Prop := fun v => v = .bool true
  let t2 : SymPathTree :=
    .splitBool (.lit (Nat.ble 21 ep.toNat))
      (.ret (.bool (.lit true)) [])
      (.ret (.bool (.lit false)) [])
  change (SymBool.eval env (.lit (Nat.ble ep.toNat 9)) = false →
      SymTreeHolds (entryProgForBody progLeaseStep 0) env post
        (.ret (.bool (.lit true)) [])) ∧
    (SymBool.eval env (.lit (Nat.ble ep.toNat 9)) = true →
      SymTreeHolds (entryProgForBody progLeaseStep 0) env post t2)
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun hLe9 => ?_⟩
  change (SymBool.eval env (.lit (Nat.ble 21 ep.toNat)) = false →
      SymTreeHolds (entryProgForBody progLeaseStep 0) env post
        (.ret (.bool (.lit true)) [])) ∧
    (SymBool.eval env (.lit (Nat.ble 21 ep.toNat)) = true →
      SymTreeHolds (entryProgForBody progLeaseStep 0) env post
        (.ret (.bool (.lit false)) []))
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun hGe21 => ?_⟩
  have hCut :
      BoolCertCut (Anneal.LinearArith.checkNatCutGoal deadIntervalGoal)
        deadIntervalCert :=
    BoolCertCut.seal _ _ rfl
  exact SymTreeHolds.of_certCut _
    (fun hChk =>
      nomatch Anneal.LinearArith.checkNatCutGoal_sound deadIntervalGoal
        deadIntervalCert hChk [ep.toNat]
        (Nat.le_of_ble_eq_true hLe9)
        (Nat.le_of_ble_eq_true hGe21))
    hCut

private theorem execOutcomeState_to_stepWithinFuel {p : Program}
    {onDone : TerminalOut → Prop} :
    ∀ {k : Nat} {s : State},
      execOutcomeState p onDone (fun _ => False) k s →
      StepWithinFuel (evalStep p 0) (fun _ => False) onDone s
  | 0, _, h => False.elim h
  | k + 1, s, h => by
    dsimp only [execOutcomeState, execStepOutcome] at h
    rw [execStepPred_succ_iff] at h
    cases hEv : evalStep p 0 s with
    | step s' =>
      rw [hEv] at h
      exact StepWithinFuel.det_step hEv (execOutcomeState_to_stepWithinFuel h)
    | done out =>
      rw [hEv] at h
      exact StepWithinFuel.det_done hEv h
    | fault fk =>
      rw [hEv] at h
      exact False.elim h

/-- Bridge from `symProgExecTree` + `SymTreeHolds` into
`Anneal.Generic.StepWithinFuel` (`FuelCut`). -/
theorem symProgExecTree_stepWithinFuel {p : Program} {cuts : List SymCallCut}
    {fuel : Nat} {s : SymProg} {t : SymPathTree} {post : Val → Prop}
    (hTree : symProgExecTree p cuts fuel s = some t)
    (env : SymEnv) (hHolds : SymTreeHolds p env post t) :
    StepWithinFuel (evalStep p 0) (fun _ => False)
      (fun o => ∃ v : Val, o = .returned ⟨v, ⟨[]⟩⟩ ∧ post v)
      (s.toState env) := by
  let ⟨_, hExec⟩ := symProgExecTree_sound hTree env hHolds
  exact execOutcomeState_to_stepWithinFuel hExec

/-- Instantiates `symProgExecTree_stepWithinFuel` on `lease_step` (`op = 0`
returns `1 : u16`). -/
theorem canary_leaseStep_stepWithinFuel (ep : BitVec 16) :
    let p := entryProgForBody progLeaseStep 0
    let env : SymEnv := fun i =>
      cond (Nat.beq i 0) (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩)
        (.scalar ⟨.i16, false, BitVec.ofNat 128 ep.toNat⟩)
    StepWithinFuel (evalStep p 0) (fun _ => False)
      (fun o => ∃ v : Val, o = .returned ⟨v, ⟨[]⟩⟩ ∧
        v = .scalar ⟨.i16, false, BitVec.ofNat 128 1⟩)
      ((symProgEntry 0 bodyLeaseStep [.scalar sOp, .scalar sEp]).toState
        env) := by
  let p := entryProgForBody progLeaseStep 0
  let env : SymEnv := fun i =>
    cond (Nat.beq i 0) (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩)
      (.scalar ⟨.i16, false, BitVec.ofNat 128 ep.toNat⟩)
  let sDiff : SymScalar :=
    .binOp .sub
      (.binOp .sub (.binOp .add sEp (.lit ⟨.i16, false, BitVec.ofNat 128 1⟩))
        (.lit ⟨.i16, false, BitVec.ofNat 128 1⟩))
      sEp
  let vOne : SymVal := .conc (.scalar ⟨.i16, false, BitVec.ofNat 128 1⟩)
  let v999 : SymVal := .conc (.scalar ⟨.i16, false, BitVec.ofNat 128 999⟩)
  let vOr1 : SymVal :=
    .scalar (.binOp .bitOr sEp (.lit ⟨.i16, false, BitVec.ofNat 128 1⟩))
  let tLease : SymPathTree :=
    .splitScalar sOp (BitVec.ofNat 128 0)
      (.ret vOne [])
      (.splitScalar sOp (BitVec.ofNat 128 1)
        (.splitScalar sDiff (BitVec.ofNat 128 0)
          (.ret vOr1 []) (.ret v999 []))
        (.ret (.scalar sEp) []))
  have hTree : symProgExecTree p [] 20
      (symProgEntry 0 bodyLeaseStep [.scalar sOp, .scalar sEp]) =
      some tLease := rfl
  have hHolds : SymTreeHolds p env
      (fun v => v = .scalar ⟨.i16, false, BitVec.ofNat 128 1⟩) tLease := by
    change ((_ = true → _) ∧ (_ = false → _))
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun hMiss => ?_⟩
    have hHit :
        (truncateBits (sOp.eval env).width (sOp.eval env).bits ==
          BitVec.ofNat 128 0) = true := rfl
    rw [hHit] at hMiss
    cases hMiss
  exact symProgExecTree_stepWithinFuel hTree env hHolds

/-! ## 4. Negative / Fail-Closed Canaries -/

/-- `fuel = 0` fails closed (`none`). -/
theorem canary_zero_fuel_none :
    symProgExecTree (entryProgForBody progGateAnd 0) [] 0
      (symProgEntry 0 bodyGateAnd [.bool (.var 0), .bool (.var 1)]) =
      none := rfl

noncomputable def bodyUnreachable : Body :=
  { identity := "rust-path-v1::unreachable_canary"
    isUnsafe := false
    argumentCount := 0
    locals := [.unit]
    basicBlocks :=
      [ { statements := []
          terminator := .unreachable
          cleanup := false } ] }

noncomputable def progUnreachable : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .unit
    entryDefId := 0
    bodies := [bodyUnreachable]
    overflowChecks := false
    panicStrategy := .unwind
    hasLocalPanicHandler := false }

/-- `.unreachable` fails closed (`none`). -/
theorem canary_unreachable_none :
    symProgExecTree (entryProgForBody progUnreachable 0) [] 4
      (symProgEntry 0 bodyUnreachable []) = none := rfl

/-- A `SymCallCut` returning an ill-typed `SymVal` (`bool` for a `u64`
destination local) fails closed (`symValCheckTy = false` -> `none`). -/
noncomputable def illTypedCallCut : SymCallCut :=
  { callee := 1
    summary := fun _ => some (.bool (.lit true), []) }

theorem canary_bad_callCut_ty_none :
    symProgExecTree (entryProgForBody progAccumThree 0) [illTypedCallCut] 14
      (symProgEntry 0 bodyAccumThreeIf
        [.bool bEn, .scalar sA, .scalar sB, .scalar sLim]) = none := rfl

/-- `collectSymProgLeaves` fails closed (`none`) on `.callCut` and
`.assertGuard` trees. -/
theorem canary_collectLeaves_callCut_none :
    collectSymProgLeaves true
      (.callCut 1 [] (.conc .unit) (.ret (.conc .unit) [])) (.lit true) =
      none := rfl

theorem canary_collectLeaves_assertGuard_none :
    collectSymProgLeaves true
      (.assertGuard (.var 0) true (.ret (.conc .unit) [])) (.lit true) =
      none := rfl

/-- Untruncated `switchInt` arm (`256` on `u8`) fails closed (`none`) in both
`symProgExecTree` and `collectSymProgLeaves`. -/
noncomputable def bodyUntruncSwitch : Body :=
  { identity := "rust-path-v1::untrunc_switch"
    isUnsafe := false
    argumentCount := 1
    locals := [.unit, .int .i8 false]
    basicBlocks :=
      [ { statements := []
          terminator := .switchInt (.copy { localId := 1, projection := [] })
            { branches := [(BitVec.ofNat 128 256, 1)], otherwise := 1 }
          cleanup := false },
        { statements := []
          terminator := .return_
          cleanup := false } ] }

noncomputable def progUntruncSwitch : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .unit
    entryDefId := 0
    bodies := [bodyUntruncSwitch]
    overflowChecks := false
    panicStrategy := .unwind
    hasLocalPanicHandler := false }

theorem canary_untruncSwitch_execTree_none :
    symProgExecTree (entryProgForBody progUntruncSwitch 0) [] 6
      (symProgEntry 0 bodyUntruncSwitch [.scalar (.var 0 .i8 false)]) =
      none := rfl

theorem canary_untruncSwitch_collectLeaves_none :
    collectSymProgLeaves true
      (.splitScalar (.var 0 .i8 false) (BitVec.ofNat 128 256)
        (.ret (.conc .unit) []) (.ret (.conc .unit) []))
      (.lit true) = none := rfl

/-- Literal `.assert` mismatch (`const false == true`) fails closed (`none`). -/
noncomputable def bodyAssertMismatch : Body :=
  { identity := "rust-path-v1::assert_mismatch"
    isUnsafe := false
    argumentCount := 0
    locals := [.unit]
    basicBlocks :=
      [ { statements := []
          terminator := .assert
            (.constant { ty := .bool, lit := .scalar 0 })
            true .boundsCheck 1 .continue_
          cleanup := false },
        { statements := []
          terminator := .return_
          cleanup := false } ] }

noncomputable def progAssertMismatch : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .unit
    entryDefId := 0
    bodies := [bodyAssertMismatch]
    overflowChecks := false
    panicStrategy := .unwind
    hasLocalPanicHandler := false }

theorem canary_literalAssertMismatch_none :
    symProgExecTree (entryProgForBody progAssertMismatch 0) [] 6
      (symProgEntry 0 bodyAssertMismatch []) = none := rfl

/-- Literal `.assert` match (`const true == true`) continues to `.ret`. -/
noncomputable def bodyAssertLiteralMatch : Body :=
  { identity := "rust-path-v1::assert_literal_match"
    isUnsafe := false
    argumentCount := 0
    locals := [.unit]
    basicBlocks :=
      [ { statements := []
          terminator := .assert
            (.constant { ty := .bool, lit := .scalar 1 })
            true .boundsCheck 1 .continue_
          cleanup := false },
        { statements := []
          terminator := .return_
          cleanup := false } ] }

noncomputable def progAssertLiteralMatch : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .unit
    entryDefId := 0
    bodies := [bodyAssertLiteralMatch]
    overflowChecks := false
    panicStrategy := .unwind
    hasLocalPanicHandler := false }

theorem canary_literalAssertMatch_ret :
    symProgExecTree (entryProgForBody progAssertLiteralMatch 0) [] 6
      (symProgEntry 0 bodyAssertLiteralMatch []) =
      some (.ret (.conc .unit) []) := rfl

/-- Symbolic `.assert` produces an `.assertGuard` node discharged via
`SymTreeHolds` into end-to-end `Behavior`. -/
noncomputable def bodyAssertSymbolic : Body :=
  { identity := "rust-path-v1::assert_symbolic"
    isUnsafe := false
    argumentCount := 1
    locals := [.unit, .bool]
    basicBlocks :=
      [ { statements := []
          terminator := .assert
            (.copy { localId := 1, projection := [] })
            true .boundsCheck 1 .continue_
          cleanup := false },
        { statements := []
          terminator := .return_
          cleanup := false } ] }

noncomputable def progAssertSymbolic : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .unit
    entryDefId := 0
    bodies := [bodyAssertSymbolic]
    overflowChecks := false
    panicStrategy := .unwind
    hasLocalPanicHandler := false }

theorem canary_symbolicAssert_tree :
    symProgExecTree (entryProgForBody progAssertSymbolic 0) [] 6
      (symProgEntry 0 bodyAssertSymbolic [.bool (.var 0)]) =
      some (.assertGuard (.var 0) true (.ret (.conc .unit) [])) := rfl

theorem canary_symbolicAssert_behavior (en : Bool) (hEn : en = true) :
    let ep := entryProgForBody progAssertSymbolic 0
    let q : Query := { args := [.bool en] }
    WellFormed ep q ∧
      Trusted.MirSemantics.Behavior ep q (.returned ⟨.unit, ⟨[]⟩⟩) ∧
      ¬ Diverges ep q := by
  let env : SymEnv := fun _ => .bool en
  have hMap : ([.bool (.var 0)] : List SymVal).map (SymVal.eval env) =
      [.bool en] := rfl
  have hValid : ValidEntryArgs bodyAssertSymbolic
      (([.bool (.var 0)] : List SymVal).map (SymVal.eval env)) := by
    rw [hMap]
    cases en <;> rfl
  have hHolds : SymTreeHolds (entryProgForBody progAssertSymbolic 0) env
      (fun v => v = .unit)
      (.assertGuard (.var 0) true (.ret (.conc .unit) [])) := by
    refine ⟨?_, rfl, rfl⟩
    change (en == true) = true
    rw [hEn]
    rfl
  have hRes := symProgExecTree_entry_eq_behavior (p := progAssertSymbolic)
    (defId := 0) rfl rfl env hValid canary_symbolicAssert_tree hHolds
  rw [hMap] at hRes
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.1⟩

/-- `SymCallCut` targeting an out-of-bounds callee `DefId` (`99`) fails closed
(`none`). -/
noncomputable def bodyMissingCallee : Body :=
  { identity := "rust-path-v1::missing_callee"
    isUnsafe := false
    argumentCount := 0
    locals := [.unit]
    basicBlocks :=
      [ { statements := []
          terminator := .call 99 [] { localId := 0, projection := [] }
            (some 1) .continue_
          cleanup := false },
        { statements := []
          terminator := .return_
          cleanup := false } ] }

noncomputable def progMissingCallee : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .crate
    entryDefId := 0
    bodies := [bodyMissingCallee]
    overflowChecks := false
    panicStrategy := .unwind
    hasLocalPanicHandler := false }

noncomputable def missingCalleeCut : SymCallCut :=
  { callee := 99
    summary := fun _ => some (.conc .unit, []) }

theorem canary_missingCallee_cut_none :
    symProgExecTree (entryProgForBody progMissingCallee 0) [missingCalleeCut] 6
      (symProgEntry 0 bodyMissingCallee []) = none := rfl

/-- `SymCallCut` whose summary returns `none` fails closed (`none`). -/
noncomputable def noneSummaryCallCut : SymCallCut :=
  { callee := 1
    summary := fun _ => none }

theorem canary_noneSummary_cut_none :
    symProgExecTree (entryProgForBody progAccumThree 0) [noneSummaryCallCut] 14
      (symProgEntry 0 bodyAccumThreeIf
        [.bool bEn, .scalar sA, .scalar sB, .scalar sLim]) = none := rfl

/-- `findCallCut?` selects the first matching `SymCallCut` in list order. -/
theorem canary_findCallCut_first_match :
    match findCallCut? [addTwoCallCut, noneSummaryCallCut] 1 with
    | some fn =>
      fn [.scalar sA, .scalar sB, .scalar sLim] = some (.scalar r1Sym, [])
    | none => False := rfl

end Anneal.MirSymExec.Canaries

end
