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
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.Framework
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.PTree
public import Anneal.Framework.StepWp
public import Anneal.Hybrid
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.CongruenceDagCtx
public import Anneal.Backend.PassRefines
public import Anneal.Backend.TreeCert.Data

public section

/-!
# Log-Depth Two-Polarity E-Graph Certificate Checker (`Anneal.Backend.TreeCert`)

Scales `Anneal.Backend`'s two-polarity (`RelKind.eqExact` + `RelKind.refines`)
offline e-graph certificate checker past the `List` `maxRecDepth = 512` ceiling
without modifying `anneal/trusted/`:

1. **Topological `IdxTrie DagNode` Evaluation (`evalTreeNode`):** Evaluates DAG
   nodes along strictly decreasing child edges (`child < nid`), preserving
   values below `srcBound` when candidates append synthesized target nodes at
   indices `≥ srcBound`.
2. **Composable Node Matchers (`checkTreeBin1`, `checkTreeUn1`,
   `checkTreeLit`):** Factor pattern matching over `IdxTrie DagNode` into flat
   reusable combinators calling `Anneal.Backend.Rules` directly, plus
   `addZeroLeft` and `negShl2Mask3Zero` (`((0 -_w (x <<< 2)) & 3) ⊑_poison 0`).
3. **Candidate-Filtering `treeBlockOptGate`:** Verifies `O(log srcBound)` prefix
   agreement, `TrustTier.proven` guard discharge, and `O(log S)` `BinSeq` proof
   replay to establish `SemRefinesUnder (TreeSourceEntryPre src)`.
-/

namespace Anneal.Backend

open Trusted.Framework Anneal.InitLemmas Anneal.PTree Anneal.Hybrid

/-! ## 1. Topological `IdxTrie DagNode` Evaluation & Prefix Agreement -/

@[expose] def evalTreeNodeFuel (env : Nat → Nat) (arena : IdxTrie DagNode)
    (fuel0 : Nat) : Nat → PoisonOr Nat :=
  @Nat.rec (fun _ => Nat → PoisonOr Nat)
    (fun _ => .poison)
    (fun _ ih nid =>
      match idxTrieGet arena nid with
      | none => .poison
      | some d =>
        match d.args with
        | [] => evalSsaOp env d.op []
        | a0 :: r1 =>
          match r1 with
          | [] =>
            match Nat.blt a0 nid with
            | true => evalSsaOp env d.op [ih a0]
            | false => .poison
          | a1 :: r2 =>
            match r2 with
            | [] =>
              match Nat.blt a0 nid && Nat.blt a1 nid with
              | true => evalSsaOp env d.op [ih a0, ih a1]
              | false => .poison
            | _ :: _ => .poison)
    fuel0

theorem evalTreeNodeFuel_step (env : Nat → Nat) (arena : IdxTrie DagNode)
    (f nid : Nat) :
    evalTreeNodeFuel env arena (f + 1) nid =
      match idxTrieGet arena nid with
      | none => .poison
      | some d =>
        match d.args with
        | [] => evalSsaOp env d.op []
        | a0 :: r1 =>
          match r1 with
          | [] =>
            match Nat.blt a0 nid with
            | true => evalSsaOp env d.op [evalTreeNodeFuel env arena f a0]
            | false => .poison
          | a1 :: r2 =>
            match r2 with
            | [] =>
              match Nat.blt a0 nid && Nat.blt a1 nid with
              | true =>
                evalSsaOp env d.op
                  [evalTreeNodeFuel env arena f a0,
                   evalTreeNodeFuel env arena f a1]
              | false => .poison
            | _ :: _ => .poison :=
  rfl

theorem evalTreeNodeFuel_irrel (env : Nat → Nat) (arena : IdxTrie DagNode) :
    ∀ (f1 f2 nid : Nat), nid < f1 → nid < f2 →
      evalTreeNodeFuel env arena f1 nid = evalTreeNodeFuel env arena f2 nid :=
  @Nat.rec
    (fun f1 => ∀ (f2 nid : Nat), nid < f1 → nid < f2 →
      evalTreeNodeFuel env arena f1 nid = evalTreeNodeFuel env arena f2 nid)
    (fun _ _ h1 _ => absurd h1 (Nat.not_lt_zero _))
    (fun f1' ih f2 nid h1 h2 =>
      match f2 with
      | 0 => absurd h2 (Nat.not_lt_zero _)
      | f2' + 1 => by
        rw [evalTreeNodeFuel_step, evalTreeNodeFuel_step]
        cases idxTrieGet arena nid with
        | none => rfl
        | some d =>
          dsimp only
          cases d.args with
          | nil => rfl
          | cons a0 r1 =>
            dsimp only
            cases r1 with
            | nil =>
              dsimp only
              cases h0 : Nat.blt a0 nid with
              | false => rfl
              | true =>
                have ha0 : a0 < nid := (nat_blt_iff a0 nid).1 h0
                dsimp only
                rw [ih f2' a0
                      (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ h1))
                      (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ h2))]
            | cons a1 r2 =>
              dsimp only
              cases r2 with
              | cons _ _ => rfl
              | nil =>
                dsimp only
                cases h01 : (Nat.blt a0 nid && Nat.blt a1 nid) with
                | false => rfl
                | true =>
                  have ha0 := (nat_blt_iff a0 nid).1 (bool_and_left h01)
                  have ha1 := (nat_blt_iff a1 nid).1 (bool_and_right h01)
                  dsimp only
                  rw [ih f2' a0
                        (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ h1))
                        (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ h2)),
                      ih f2' a1
                        (Nat.lt_of_lt_of_le ha1 (Nat.le_of_lt_succ h1))
                        (Nat.lt_of_lt_of_le ha1 (Nat.le_of_lt_succ h2))])

/-- Denotational value of node `nid` in `arena`. -/
@[expose] def evalTreeNode (env : Nat → Nat) (arena : IdxTrie DagNode)
    (nid : Nat) : PoisonOr Nat :=
  evalTreeNodeFuel env arena (nid + 1) nid

theorem evalTreeNode_wellTyped (env : Nat → Nat) (arena : IdxTrie DagNode)
    (nid : Nat) : WellTypedVal (evalTreeNode env arena nid) := by
  dsimp only [evalTreeNode]; rw [evalTreeNodeFuel_step]
  cases idxTrieGet arena nid with
  | none => exact True.intro
  | some d =>
    dsimp only
    cases d.args with
    | nil => exact evalSsaOp_wellTyped env d.op []
    | cons a0 r1 =>
      dsimp only
      cases r1 with
      | nil =>
        dsimp only
        cases Nat.blt a0 nid with
        | false => exact True.intro
        | true => exact evalSsaOp_wellTyped env d.op _
      | cons a1 r2 =>
        dsimp only
        cases r2 with
        | cons _ _ => exact True.intro
        | nil =>
          dsimp only
          cases Nat.blt a0 nid && Nat.blt a1 nid with
          | false => exact True.intro
          | true => exact evalSsaOp_wellTyped env d.op _

private theorem evalTreeNodeFuel_prefix_eq (env : Nat → Nat)
    (a1 a2 : IdxTrie DagNode) {bound : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k) :
    ∀ (f nid : Nat), nid < bound →
      evalTreeNodeFuel env a1 f nid = evalTreeNodeFuel env a2 f nid :=
  @Nat.rec
    (fun f => ∀ nid, nid < bound →
      evalTreeNodeFuel env a1 f nid = evalTreeNodeFuel env a2 f nid)
    (fun _ _ => rfl)
    (fun f' ih nid hBnd => by
      rw [evalTreeNodeFuel_step, evalTreeNodeFuel_step, hAgree nid hBnd]
      cases idxTrieGet a2 nid with
      | none => rfl
      | some d =>
        dsimp only
        cases d.args with
        | nil => rfl
        | cons a0 r1 =>
          dsimp only
          cases r1 with
          | nil =>
            dsimp only
            cases h0 : Nat.blt a0 nid with
            | false => rfl
            | true =>
              dsimp only
              rw [ih a0 (Nat.lt_trans ((nat_blt_iff a0 nid).1 h0) hBnd)]
          | cons a1 r2 =>
            dsimp only
            cases r2 with
            | cons _ _ => rfl
            | nil =>
              dsimp only
              cases h01 : (Nat.blt a0 nid && Nat.blt a1 nid) with
              | false => rfl
              | true =>
                dsimp only
                rw [ih a0 (Nat.lt_trans
                      ((nat_blt_iff a0 nid).1 (bool_and_left h01)) hBnd),
                    ih a1 (Nat.lt_trans
                      ((nat_blt_iff a1 nid).1 (bool_and_right h01)) hBnd)])

theorem evalTreeNode_prefix_eq (env : Nat → Nat) (a1 a2 : IdxTrie DagNode)
    {bound nid : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k)
    (hLt : nid < bound) :
    evalTreeNode env a1 nid = evalTreeNode env a2 nid :=
  evalTreeNodeFuel_prefix_eq env a1 a2 hAgree (nid + 1) nid hLt

/-! ## 2. Composable Node Matchers & Extended First-Customer Rules -/

@[expose] def getTreeLitVal (arena : IdxTrie DagNode) (nid : Nat) :
    Option Nat :=
  match idxTrieGet arena nid with
  | none => none
  | some d =>
    match d.args with
    | _ :: _ => none
    | [] =>
      match d.op with
      | .lit v => some v
      | .var _ => none | .addWrap => none | .addNuw => none
      | .subWrap => none | .subNuw => none | .mulWrap => none
      | .land => none | .lor => none | .lshr => none
      | .shl => none | .bitNot => none | .freeze _ => none

@[expose] def getTreeUnOp (arena : IdxTrie DagNode) (nid : Nat) :
    Option (SsaOp × Nat) :=
  match idxTrieGet arena nid with
  | none => none
  | some d =>
    match d.args with
    | [] => none
    | a0 :: rest =>
      match rest with
      | _ :: _ => none
      | [] =>
        match Nat.blt a0 nid with
        | true => some (d.op, a0)
        | false => none

@[expose] def getTreeBinOp (arena : IdxTrie DagNode) (nid : Nat) :
    Option (SsaOp × Nat × Nat) :=
  match idxTrieGet arena nid with
  | none => none
  | some d =>
    match d.args with
    | [] => none
    | a0 :: r1 =>
      match r1 with
      | [] => none
      | a1 :: r2 =>
        match r2 with
        | _ :: _ => none
        | [] =>
          match Nat.blt a0 nid && Nat.blt a1 nid with
          | true => some (d.op, a0, a1)
          | false => none

theorem getTreeLitVal_eval (env : Nat → Nat) (arena : IdxTrie DagNode)
    {nid v : Nat} (h : getTreeLitVal arena nid = some v) :
    evalTreeNode env arena nid = .val (word64 v) := by
  dsimp only [getTreeLitVal] at h
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [evalTreeNode]; rw [evalTreeNodeFuel_step, hG]
    cases d with
    | mk dOp dArgs =>
      cases dArgs with
      | cons _ _ => nomatch h
      | nil =>
        cases dOp with
        | lit w => injection h with hw; rw [hw]; rfl
        | var _ | addWrap | addNuw | subWrap | subNuw | mulWrap
        | land | lor | lshr | shl | bitNot | freeze _ => nomatch h

theorem getTreeUnOp_eval (env : Nat → Nat) (arena : IdxTrie DagNode)
    {nid a0 : Nat} {op : SsaOp}
    (h : getTreeUnOp arena nid = some (op, a0)) :
    evalTreeNode env arena nid =
      evalSsaOp env op [evalTreeNode env arena a0] := by
  dsimp only [getTreeUnOp] at h
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [evalTreeNode]; rw [evalTreeNodeFuel_step, hG]
    cases d with
    | mk dOp dArgs =>
      cases dArgs with
      | nil => nomatch h
      | cons c0 rest =>
        cases rest with
        | cons _ _ => nomatch h
        | nil =>
          dsimp only at h
          dsimp only
          cases hLt : Nat.blt c0 nid with
          | false => rw [hLt] at h; nomatch h
          | true =>
            rw [hLt] at h; injection h with hp; injection hp with hOp hC0
            dsimp only; rw [hOp, hC0]
            have ha0 : a0 < nid := by
              rw [← hC0]; exact (nat_blt_iff c0 nid).1 hLt
            rw [evalTreeNodeFuel_irrel env arena nid (a0 + 1) a0 ha0
                  (Nat.lt_succ_self a0)]

theorem getTreeBinOp_eval (env : Nat → Nat) (arena : IdxTrie DagNode)
    {nid a0 a1 : Nat} {op : SsaOp}
    (h : getTreeBinOp arena nid = some (op, a0, a1)) :
    evalTreeNode env arena nid =
      evalSsaOp env op
        [evalTreeNode env arena a0, evalTreeNode env arena a1] := by
  dsimp only [getTreeBinOp] at h
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [evalTreeNode]; rw [evalTreeNodeFuel_step, hG]
    cases d with
    | mk dOp dArgs =>
      cases dArgs with
      | nil => nomatch h
      | cons c0 r1 =>
        cases r1 with
        | nil => nomatch h
        | cons c1 r2 =>
          cases r2 with
          | cons _ _ => nomatch h
          | nil =>
            dsimp only at h
            dsimp only
            cases hLt : (Nat.blt c0 nid && Nat.blt c1 nid) with
            | false => rw [hLt] at h; nomatch h
            | true =>
              rw [hLt] at h; injection h with hp; injection hp with hOp hPair
              injection hPair with hC0 hC1
              dsimp only; rw [hOp, hC0, hC1]
              have ha0 : a0 < nid := by
                rw [← hC0]; exact (nat_blt_iff c0 nid).1 (bool_and_left hLt)
              have ha1 : a1 < nid := by
                rw [← hC1]; exact (nat_blt_iff c1 nid).1 (bool_and_right hLt)
              rw [evalTreeNodeFuel_irrel env arena nid (a0 + 1) a0 ha0
                    (Nat.lt_succ_self a0),
                  evalTreeNodeFuel_irrel env arena nid (a1 + 1) a1 ha1
                    (Nat.lt_succ_self a1)]

@[expose] def checkTreeLit (arena : IdxTrie DagNode) (nid v : Nat) : Bool :=
  match getTreeLitVal arena nid with
  | none => false
  | some w => Nat.beq w v

@[expose] def checkTreeUn1 (arena : IdxTrie DagNode) (nid : Nat)
    (expOp : SsaOp) (x0 : Nat) : Bool :=
  match getTreeUnOp arena nid with
  | none => false
  | some (op, a0) => SsaOp.beq op expOp && Nat.beq a0 x0

@[expose] def checkTreeBin1 (arena : IdxTrie DagNode) (nid : Nat)
    (expOp : SsaOp) (x0 x1 : Nat) : Bool :=
  match getTreeBinOp arena nid with
  | none => false
  | some (op, a0, a1) =>
    SsaOp.beq op expOp && Nat.beq a0 x0 && Nat.beq a1 x1

theorem checkTreeLit_eval (env : Nat → Nat) (arena : IdxTrie DagNode)
    {nid v : Nat} (h : checkTreeLit arena nid v = true) :
    evalTreeNode env arena nid = .val (word64 v) := by
  dsimp only [checkTreeLit] at h
  cases hL : getTreeLitVal arena nid with
  | none => rw [hL] at h; nomatch h
  | some w =>
    rw [hL] at h
    rw [getTreeLitVal_eval env arena hL, nat_eq_of_beq h]

theorem checkTreeUn1_eval (env : Nat → Nat) (arena : IdxTrie DagNode)
    {nid x0 : Nat} {expOp : SsaOp}
    (h : checkTreeUn1 arena nid expOp x0 = true) :
    evalTreeNode env arena nid =
      evalSsaOp env expOp [evalTreeNode env arena x0] := by
  dsimp only [checkTreeUn1] at h
  cases hU : getTreeUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some p =>
    cases p with
    | mk op a0 =>
      rw [hU] at h
      rw [getTreeUnOp_eval env arena hU, ssaOp_eq_of_beq (bool_and_left h),
          nat_eq_of_beq (bool_and_right h)]

theorem checkTreeBin1_eval (env : Nat → Nat) (arena : IdxTrie DagNode)
    {nid x0 x1 : Nat} {expOp : SsaOp}
    (h : checkTreeBin1 arena nid expOp x0 x1 = true) :
    evalTreeNode env arena nid =
      evalSsaOp env expOp
        [evalTreeNode env arena x0, evalTreeNode env arena x1] := by
  dsimp only [checkTreeBin1] at h
  cases hB : getTreeBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some p =>
    cases p with
    | mk op aa =>
      cases aa with
      | mk a0 a1 =>
        rw [hB] at h
        have ha1 := nat_eq_of_beq (bool_and_right h); have c1 := bool_and_left h
        rw [getTreeBinOp_eval env arena hB, ssaOp_eq_of_beq (bool_and_left c1),
            nat_eq_of_beq (bool_and_right c1), ha1]

/-- Bidirectional rules over `IdxTrie DagNode` (`BiEqRule` + `addZeroLeft`). -/
inductive TreeBiRule where
  | addZero (xId zId : Nat)
  | addZeroLeft (zId xId : Nat)
  | addComm (aId bId : Nat)
  | andComm (aId bId : Nat)
  | mul4ToShl2 (xId fourId twoId : Nat)
  | shrShrAdd (xId inId k1Id k2Id kSumId : Nat)
  | notSubOneToNeg (xId sub1Id oneId zeroId : Nat)
  | maskPow2Elide (factIdx exp xId maskId : Nat)
  | promoteAddNuw (factIdx aId bId : Nat)
  | promoteSubNuw (factIdx aId bId : Nat)

/-- Directional rules over `IdxTrie DagNode` (`DirRefineRule` +
`negShl2Mask3Zero` for 4-byte aligned slice byte sizing). -/
inductive TreeDirRule where
  | landZero (xId zId : Nat)
  | mulZero (xId zId : Nat)
  | dropAddNuw (aId bId : Nat)
  | dropSubNuw (aId bId : Nat)
  | negShl2Mask3Zero (xId shlId negId twoId threeId z0Id : Nat)

/-- Fixed-arity certificate step consumed by `verifyTreeDagGoal`. -/
inductive TreeStep where
  | refl (nid : Nat)
  | symm (pIdx : Nat)
  | trans (p1 p2 : Nat)
  | congUn (lhs rhs p0 : Nat)
  | congBin (lhs rhs p0 p1 : Nat)
  | biRule (r : TreeBiRule) (lhs rhs : Nat)
  | dirRule (r : TreeDirRule) (lhs rhs : Nat)

theorem biEq_addZeroLeft_sound (env : Nat → Nat) (x : PoisonOr Nat)
    (hWx : WellTypedVal x) :
    evalSsaOp env .addWrap [.val 0, x] = x := by
  rw [biEq_addComm_sound env (.val 0) x]
  exact biEq_addZero_sound env x hWx

private theorem tc_div_add_mod (a b : Nat) :
    b * Nat.div a b + Nat.mod a b = a :=
  Nat.div_add_mod a b

private theorem tc_mul_add_mod_self_left (a b c : Nat) :
    Nat.mod (a * b + c) a = Nat.mod c a :=
  Nat.mul_add_mod_self_left a b c

private theorem tc_mul_mod_left (a b : Nat) :
    Nat.mod (a * b) b = 0 :=
  Nat.mul_mod_left a b

private theorem tc_mul_mod_right (a b : Nat) :
    Nat.mod (a * b) a = 0 :=
  Nat.mul_mod_right a b

private theorem tc_shiftLeft_eq (a b : Nat) :
    Nat.shiftLeft a b = a * Nat.pow 2 b :=
  Nat.shiftLeft_eq a b

private theorem mod_four_of_mod_four_mul (a m : Nat) :
    Nat.mod (Nat.mod a (4 * m)) 4 = Nat.mod a 4 := by
  have hDiv := tc_div_add_mod a (4 * m)
  let q := Nat.div a (4 * m); let r := Nat.mod a (4 * m)
  have ha : (4 * m) * q + r = a := hDiv
  rw [Nat.mul_assoc 4 m q] at ha
  exact Eq.trans (tc_mul_add_mod_self_left 4 (m * q) r).symm
    (congrArg (fun z => Nat.mod z 4) ha)

private theorem mod4_four_mul_sub_shl2 (m v : Nat) :
    Nat.mod
      (Nat.mod (4 * m - Nat.mod (Nat.shiftLeft (Nat.mod v (4 * m)) 2) (4 * m))
        (4 * m))
      4 = 0 := by
  rw [mod_four_of_mod_four_mul]
  let w := Nat.mod (Nat.shiftLeft (Nat.mod v (4 * m)) 2) (4 * m)
  change Nat.mod (4 * m - w) 4 = 0
  have hwMod4 : Nat.mod w 4 = 0 := by
    dsimp only [w]; rw [mod_four_of_mod_four_mul, tc_shiftLeft_eq]
    change Nat.mod (Nat.mod v (4 * m) * 4) 4 = 0
    exact tc_mul_mod_left (Nat.mod v (4 * m)) 4
  have hwDiv : 4 * Nat.div w 4 = w := by
    have hd := tc_div_add_mod w 4; rw [hwMod4, Nat.add_zero] at hd; exact hd
  rw [← hwDiv, ← Nat.mul_sub_left_distrib 4 m (Nat.div w 4), tc_mul_mod_right]

theorem dirRefine_negShl2Mask3Zero_sound (env : Nat → Nat) (x : PoisonOr Nat) :
    refinesPoison
      (evalSsaOp env .land
        [evalSsaOp env .subWrap [.val 0, evalSsaOp env .shl [x, .val 2]],
         .val 3])
      (.val 0) := by
  cases x with
  | poison => exact True.intro
  | val v =>
    dsimp only [evalSsaOp, evalBinaryPoison, refinesPoison]
    have h2 : Nat.mod (word64 2) 64 = 2 := rfl
    have h0 : word64 0 = 0 := rfl
    have h3 : word64 3 = Nat.pow 2 2 - 1 := rfl
    have h4 : Nat.pow 2 2 = 4 := rfl
    rw [h2, h0, Nat.add_zero, word64_idem (Nat.shiftLeft (word64 v) 2),
        word64_idem (u64Mod - word64 (Nat.shiftLeft (word64 v) 2)),
        h3, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod, h4]
    have hU64 : u64Mod = 4 * 4611686018427387904 := rfl
    dsimp only [word64]; rw [hU64]
    exact mod4_four_mul_sub_shl2 4611686018427387904 v

/-! ## 3. Log-Depth Checker (`verifyTreeDagGoal`) & Soundness -/

@[expose] def TreeCtxFactHolds (env : Nat → Nat) (arena : IdxTrie DagNode) :
    CtxFact → Prop
  | .ltPow2 nid exp =>
    ∀ v, evalTreeNode env arena nid = .val v → v < Nat.pow 2 exp
  | .addNoOverflow lid rid =>
    ∀ a b, evalTreeNode env arena lid = .val a →
      evalTreeNode env arena rid = .val b → a + b < u64Mod
  | .subNoUnderflow lid rid =>
    ∀ a b, evalTreeNode env arena lid = .val a →
      evalTreeNode env arena rid = .val b → b ≤ a

@[expose] def TreeCtxTrieHolds (env : Nat → Nat) (arena : IdxTrie DagNode)
    (ctx : IdxTrie CtxFact) : Prop :=
  ∀ p f, rawTreeGetFuel 17 ctx p = some f → TreeCtxFactHolds env arena f

theorem treeCtxLeaf_holds (env : Nat → Nat) (arena : IdxTrie DagNode) :
    TreeCtxTrieHolds env arena .leaf :=
  fun p _ h => by rw [rawTreeGetFuel_leaf 17 p] at h; nomatch h

@[expose] def checkTreeBiRule (arena : IdxTrie DagNode) (ctx : IdxTrie CtxFact)
    (rule : TreeBiRule) (lhs rhs : Nat) : Bool :=
  match rule with
  | .addZero xId zId =>
    checkTreeBin1 arena lhs .addWrap xId zId &&
    checkTreeLit arena zId 0 && Nat.beq rhs xId
  | .addZeroLeft zId xId =>
    checkTreeBin1 arena lhs .addWrap zId xId &&
    checkTreeLit arena zId 0 && Nat.beq rhs xId
  | .addComm aId bId =>
    checkTreeBin1 arena lhs .addWrap aId bId &&
    checkTreeBin1 arena rhs .addWrap bId aId
  | .andComm aId bId =>
    checkTreeBin1 arena lhs .land aId bId &&
    checkTreeBin1 arena rhs .land bId aId
  | .mul4ToShl2 xId fourId twoId =>
    checkTreeBin1 arena lhs .mulWrap xId fourId &&
    checkTreeBin1 arena rhs .shl xId twoId &&
    checkTreeLit arena fourId 4 && checkTreeLit arena twoId 2
  | .shrShrAdd xId inId k1Id k2Id kSumId =>
    match getTreeLitVal arena k1Id with
    | none => false
    | some k1 =>
      match getTreeLitVal arena k2Id with
      | none => false
      | some k2 =>
        checkTreeBin1 arena inId .lshr xId k1Id &&
        checkTreeBin1 arena lhs .lshr inId k2Id &&
        checkTreeBin1 arena rhs .lshr xId kSumId &&
        Nat.ble (k1 + k2) 63 && checkTreeLit arena kSumId (k1 + k2)
  | .notSubOneToNeg xId sub1Id oneId zeroId =>
    checkTreeBin1 arena sub1Id .subWrap xId oneId &&
    checkTreeUn1 arena lhs .bitNot sub1Id &&
    checkTreeBin1 arena rhs .subWrap zeroId xId &&
    checkTreeLit arena oneId 1 && checkTreeLit arena zeroId 0
  | .maskPow2Elide fIdx exp xId maskId =>
    match idxTrieGet ctx fIdx with
    | none => false
    | some fc =>
      match fc with
      | .ltPow2 gid fExp =>
        Nat.ble exp 64 && Nat.beq fExp exp && Nat.beq gid xId &&
        checkTreeBin1 arena lhs .land xId maskId &&
        checkTreeLit arena maskId (Nat.pow 2 exp - 1) && Nat.beq rhs xId
      | .addNoOverflow _ _ => false
      | .subNoUnderflow _ _ => false
  | .promoteAddNuw fIdx aId bId =>
    match idxTrieGet ctx fIdx with
    | none => false
    | some fc =>
      match fc with
      | .ltPow2 _ _ => false
      | .addNoOverflow ga gb =>
        Nat.beq ga aId && Nat.beq gb bId &&
        checkTreeBin1 arena lhs .addWrap aId bId &&
        checkTreeBin1 arena rhs .addNuw aId bId
      | .subNoUnderflow _ _ => false
  | .promoteSubNuw fIdx aId bId =>
    match idxTrieGet ctx fIdx with
    | none => false
    | some fc =>
      match fc with
      | .ltPow2 _ _ => false
      | .addNoOverflow _ _ => false
      | .subNoUnderflow ga gb =>
        Nat.beq ga aId && Nat.beq gb bId &&
        checkTreeBin1 arena lhs .subWrap aId bId &&
        checkTreeBin1 arena rhs .subNuw aId bId

@[expose] def checkTreeDirRule (arena : IdxTrie DagNode)
    (rule : TreeDirRule) (lhs rhs : Nat) : Bool :=
  match rule with
  | .landZero xId zId =>
    checkTreeBin1 arena lhs .land xId zId &&
    checkTreeLit arena zId 0 && Nat.beq rhs zId
  | .mulZero xId zId =>
    checkTreeBin1 arena lhs .mulWrap xId zId &&
    checkTreeLit arena zId 0 && Nat.beq rhs zId
  | .dropAddNuw aId bId =>
    checkTreeBin1 arena lhs .addNuw aId bId &&
    checkTreeBin1 arena rhs .addWrap aId bId
  | .dropSubNuw aId bId =>
    checkTreeBin1 arena lhs .subNuw aId bId &&
    checkTreeBin1 arena rhs .subWrap aId bId
  | .negShl2Mask3Zero xId shlId negId twoId threeId z0Id =>
    checkTreeBin1 arena shlId .shl xId twoId &&
    checkTreeBin1 arena negId .subWrap z0Id shlId &&
    checkTreeBin1 arena lhs .land negId threeId &&
    checkTreeLit arena twoId 2 && checkTreeLit arena threeId 3 &&
    checkTreeLit arena z0Id 0 && checkTreeLit arena rhs 0

theorem checkTreeBiRule_sound (env : Nat → Nat) (arena : IdxTrie DagNode)
    (ctx : IdxTrie CtxFact) (hCtx : TreeCtxTrieHolds env arena ctx)
    (rule : TreeBiRule) (lhs rhs : Nat)
    (hOk : checkTreeBiRule arena ctx rule lhs rhs = true) :
    evalTreeNode env arena lhs = evalTreeNode env arena rhs := by
  revert hOk
  cases rule with
  | addZero xId zId =>
    intro h
    have hR := nat_eq_of_beq (bool_and_right h); have c1 := bool_and_left h
    rw [checkTreeBin1_eval env arena (bool_and_left c1),
        checkTreeLit_eval env arena (bool_and_right c1), hR]
    exact biEq_addZero_sound env _ (evalTreeNode_wellTyped env arena xId)
  | addZeroLeft zId xId =>
    intro h
    have hR := nat_eq_of_beq (bool_and_right h); have c1 := bool_and_left h
    rw [checkTreeBin1_eval env arena (bool_and_left c1),
        checkTreeLit_eval env arena (bool_and_right c1), hR]
    exact biEq_addZeroLeft_sound env _ (evalTreeNode_wellTyped env arena xId)
  | addComm aId bId =>
    intro h
    rw [checkTreeBin1_eval env arena (bool_and_left h),
        checkTreeBin1_eval env arena (bool_and_right h)]
    exact biEq_addComm_sound env _ _
  | andComm aId bId =>
    intro h
    rw [checkTreeBin1_eval env arena (bool_and_left h),
        checkTreeBin1_eval env arena (bool_and_right h)]
    exact biEq_andComm_sound env _ _
  | mul4ToShl2 xId fourId twoId =>
    intro h
    have h2 := checkTreeLit_eval env arena (bool_and_right h)
    have c1 := bool_and_left h
    have h4 := checkTreeLit_eval env arena (bool_and_right c1)
    have c2 := bool_and_left c1
    rw [checkTreeBin1_eval env arena (bool_and_left c2),
        checkTreeBin1_eval env arena (bool_and_right c2), h4, h2]
    exact biEq_mul4ToShl2_sound env _
  | shrShrAdd xId inId k1Id k2Id kSumId =>
    dsimp only [checkTreeBiRule]
    cases hK1 : getTreeLitVal arena k1Id with
    | none => intro h; cases h
    | some k1 =>
      dsimp only
      cases hK2 : getTreeLitVal arena k2Id with
      | none => intro h; cases h
      | some k2 =>
        dsimp only
        intro h
        have hKS := checkTreeLit_eval env arena (bool_and_right h)
        have c1 := bool_and_left h
        have hBle := (nat_ble_iff _ _).1 (bool_and_right c1)
        have c2 := bool_and_left c1
        have hR := checkTreeBin1_eval env arena (bool_and_right c2)
        have c3 := bool_and_left c2
        have hL := checkTreeBin1_eval env arena (bool_and_right c3)
        have hIn := checkTreeBin1_eval env arena (bool_and_left c3)
        have hSumLt : k1 + k2 < u64Mod :=
          Nat.lt_trans (Nat.lt_of_le_of_lt hBle (by decide : 63 < 64))
            (by decide : 64 < u64Mod)
        have hk1Lt : k1 < u64Mod :=
          Nat.lt_of_le_of_lt (Nat.le_add_right k1 k2) hSumLt
        have hk2Lt : k2 < u64Mod :=
          Nat.lt_of_le_of_lt (Nat.le_add_left k2 k1) hSumLt
        rw [hL, hIn, hR, getTreeLitVal_eval env arena hK1,
            getTreeLitVal_eval env arena hK2, hKS,
            word64_of_lt hk1Lt, word64_of_lt hk2Lt, word64_of_lt hSumLt]
        exact biEq_shrShrAdd_sound env _ k1 k2 hBle
  | notSubOneToNeg xId sub1Id oneId zeroId =>
    intro h
    have h0 := checkTreeLit_eval env arena (bool_and_right h)
    have c1 := bool_and_left h
    have h1 := checkTreeLit_eval env arena (bool_and_right c1)
    have c2 := bool_and_left c1
    have hR := checkTreeBin1_eval env arena (bool_and_right c2)
    have c3 := bool_and_left c2
    rw [checkTreeUn1_eval env arena (bool_and_right c3),
        checkTreeBin1_eval env arena (bool_and_left c3), hR, h1, h0]
    exact biEq_notSubOneToNeg_sound env _
  | maskPow2Elide fIdx exp xId maskId =>
    dsimp only [checkTreeBiRule]
    cases hF : idxTrieGet ctx fIdx with
    | none => intro h; cases h
    | some fc =>
      dsimp only
      have hFH := hCtx (idxToPos16 fIdx) fc hF
      cases fc with
      | addNoOverflow _ _ => intro h; cases h
      | subNoUnderflow _ _ => intro h; cases h
      | ltPow2 gid fExp =>
        dsimp only [TreeCtxFactHolds] at hFH; dsimp only
        intro h
        have hRhs := nat_eq_of_beq (bool_and_right h)
        have c1 := bool_and_left h
        have hM := checkTreeLit_eval env arena (bool_and_right c1)
        have c2 := bool_and_left c1
        have hL := checkTreeBin1_eval env arena (bool_and_right c2)
        have c3 := bool_and_left c2
        have hGid := nat_eq_of_beq (bool_and_right c3)
        have c4 := bool_and_left c3
        have hfE := nat_eq_of_beq (bool_and_right c4)
        have hBle := (nat_ble_iff _ _).1 (bool_and_left c4)
        rw [hGid, hfE] at hFH
        have hMaskLt : Nat.pow 2 exp - 1 < u64Mod :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (nat_two_pow_pos exp) (by decide))
            (by rw [u64Mod_eq_pow]; exact nat_two_pow_le_of_le hBle)
        rw [hL, hM, hRhs, word64_of_lt hMaskLt]
        exact biEq_maskPow2Elide_sound env _ exp hBle
          (evalTreeNode_wellTyped env arena xId) hFH
  | promoteAddNuw fIdx aId bId =>
    dsimp only [checkTreeBiRule]
    cases hF : idxTrieGet ctx fIdx with
    | none => intro h; cases h
    | some fc =>
      dsimp only
      have hFH := hCtx (idxToPos16 fIdx) fc hF
      cases fc with
      | ltPow2 _ _ => intro h; cases h
      | subNoUnderflow _ _ => intro h; cases h
      | addNoOverflow ga gb =>
        dsimp only [TreeCtxFactHolds] at hFH; dsimp only
        intro h
        have hR := checkTreeBin1_eval env arena (bool_and_right h)
        have c1 := bool_and_left h
        have hL := checkTreeBin1_eval env arena (bool_and_right c1)
        have c2 := bool_and_left c1
        rw [nat_eq_of_beq (bool_and_left c2),
            nat_eq_of_beq (bool_and_right c2)] at hFH
        rw [hL, hR]
        exact biEq_promoteAddNuw_sound env _ _
          (evalTreeNode_wellTyped env arena aId)
          (evalTreeNode_wellTyped env arena bId) hFH
  | promoteSubNuw fIdx aId bId =>
    dsimp only [checkTreeBiRule]
    cases hF : idxTrieGet ctx fIdx with
    | none => intro h; cases h
    | some fc =>
      dsimp only
      have hFH := hCtx (idxToPos16 fIdx) fc hF
      cases fc with
      | ltPow2 _ _ => intro h; cases h
      | addNoOverflow _ _ => intro h; cases h
      | subNoUnderflow ga gb =>
        dsimp only [TreeCtxFactHolds] at hFH; dsimp only
        intro h
        have hR := checkTreeBin1_eval env arena (bool_and_right h)
        have c1 := bool_and_left h
        have hL := checkTreeBin1_eval env arena (bool_and_right c1)
        have c2 := bool_and_left c1
        rw [nat_eq_of_beq (bool_and_left c2),
            nat_eq_of_beq (bool_and_right c2)] at hFH
        rw [hL, hR]
        exact biEq_promoteSubNuw_sound env _ _
          (evalTreeNode_wellTyped env arena aId)
          (evalTreeNode_wellTyped env arena bId) hFH

theorem checkTreeDirRule_sound (env : Nat → Nat) (arena : IdxTrie DagNode)
    (rule : TreeDirRule) (lhs rhs : Nat)
    (hOk : checkTreeDirRule arena rule lhs rhs = true) :
    refinesPoison (evalTreeNode env arena lhs)
      (evalTreeNode env arena rhs) := by
  revert hOk
  cases rule with
  | landZero xId zId =>
    intro h
    have hR := nat_eq_of_beq (bool_and_right h); have c1 := bool_and_left h
    have hZ := checkTreeLit_eval env arena (bool_and_right c1)
    rw [checkTreeBin1_eval env arena (bool_and_left c1), hR, hZ]
    exact dirRefine_landZero_sound env _
  | mulZero xId zId =>
    intro h
    have hR := nat_eq_of_beq (bool_and_right h); have c1 := bool_and_left h
    have hZ := checkTreeLit_eval env arena (bool_and_right c1)
    rw [checkTreeBin1_eval env arena (bool_and_left c1), hR, hZ]
    exact dirRefine_mulZero_sound env _
  | dropAddNuw aId bId =>
    intro h
    rw [checkTreeBin1_eval env arena (bool_and_left h),
        checkTreeBin1_eval env arena (bool_and_right h)]
    exact dirRefine_dropAddNuw_sound env _ _
  | dropSubNuw aId bId =>
    intro h
    rw [checkTreeBin1_eval env arena (bool_and_left h),
        checkTreeBin1_eval env arena (bool_and_right h)]
    exact dirRefine_dropSubNuw_sound env _ _
  | negShl2Mask3Zero xId shlId negId twoId threeId z0Id =>
    intro h
    have hR := checkTreeLit_eval env arena (bool_and_right h)
    have c1 := bool_and_left h
    have hz0 := checkTreeLit_eval env arena (bool_and_right c1)
    have c2 := bool_and_left c1
    have h3 := checkTreeLit_eval env arena (bool_and_right c2)
    have c3 := bool_and_left c2
    have h2 := checkTreeLit_eval env arena (bool_and_right c3)
    have c4 := bool_and_left c3
    have hAnd := checkTreeBin1_eval env arena (bool_and_right c4)
    have c5 := bool_and_left c4
    rw [hAnd, checkTreeBin1_eval env arena (bool_and_right c5),
        checkTreeBin1_eval env arena (bool_and_left c5), h2, h3, hz0, hR]
    exact dirRefine_negShl2Mask3Zero_sound env _

@[expose] def checkTreeStep (arena : IdxTrie DagNode) (ctx : IdxTrie CtxFact)
    (prv : IdxTrie ProvedClaim) (step : TreeStep) : Option ProvedClaim :=
  match step with
  | .refl nid => some ⟨.eqExact, nid, nid⟩
  | .symm pIdx =>
    match idxTrieGet prv pIdx with
    | none => none
    | some c =>
      match c.rel with
      | .eqExact => some ⟨.eqExact, c.rhs, c.lhs⟩
      | .refines => none
  | .trans p1 p2 =>
    match idxTrieGet prv p1 with
    | none => none
    | some c1 =>
      match idxTrieGet prv p2 with
      | none => none
      | some c2 =>
        match Nat.beq c1.rhs c2.lhs with
        | false => none
        | true => some ⟨RelKind.join c1.rel c2.rel, c1.lhs, c2.rhs⟩
  | .congUn lhs rhs p0 =>
    match getTreeUnOp arena lhs with
    | none => none
    | some (op1, a0) =>
      match idxTrieGet prv p0 with
      | none => none
      | some c0 =>
        match checkTreeUn1 arena rhs op1 c0.rhs && Nat.beq c0.lhs a0 with
        | false => none
        | true =>
          match c0.rel with
          | .eqExact => some ⟨.eqExact, lhs, rhs⟩
          | .refines =>
            match SsaOp.isPoisonMonotone op1 with
            | true => some ⟨.refines, lhs, rhs⟩
            | false => none
  | .congBin lhs rhs p0 p1 =>
    match getTreeBinOp arena lhs with
    | none => none
    | some (op1, a0, a1) =>
      match idxTrieGet prv p0 with
      | none => none
      | some c0 =>
        match idxTrieGet prv p1 with
        | none => none
        | some c1 =>
          match checkTreeBin1 arena rhs op1 c0.rhs c1.rhs &&
                Nat.beq c0.lhs a0 && Nat.beq c1.lhs a1 with
          | false => none
          | true =>
            match RelKind.join c0.rel c1.rel with
            | .eqExact => some ⟨.eqExact, lhs, rhs⟩
            | .refines =>
              match SsaOp.isPoisonMonotone op1 with
              | true => some ⟨.refines, lhs, rhs⟩
              | false => none
  | .biRule r lhs rhs =>
    match checkTreeBiRule arena ctx r lhs rhs with
    | true => some ⟨.eqExact, lhs, rhs⟩
    | false => none
  | .dirRule r lhs rhs =>
    match checkTreeDirRule arena r lhs rhs with
    | true => some ⟨.refines, lhs, rhs⟩
    | false => none

/-- Verify a balanced `BinSeq (Nat × TreeStep)` certificate in `O(log S)` stack
depth. -/
@[expose] def verifyTreeDagGoal (arena : IdxTrie DagNode)
    (ctx : IdxTrie CtxFact) (steps : BinSeq (Nat × TreeStep))
    (lhsId rhsId : Nat) (reqRel : RelKind) : Bool :=
  match
    binSeqFoldOpt
      (fun (st : IdxTrie ProvedClaim × Option ProvedClaim) item =>
        match checkTreeStep arena ctx st.1 item.2 with
        | none => none
        | some cl => some (idxTrieSet st.1 item.1 cl, some cl))
      steps (.leaf, none)
  with
  | none => false
  | some (_, lastOpt) =>
    match lastOpt with
    | none => false
    | some cl =>
      Nat.beq cl.lhs lhsId && Nat.beq cl.rhs rhsId &&
      RelKind.satisfies cl.rel reqRel

@[expose] def TreeClaimHolds (env : Nat → Nat) (arena : IdxTrie DagNode)
    (cl : ProvedClaim) : Prop :=
  evalRel cl.rel (evalTreeNode env arena cl.lhs)
    (evalTreeNode env arena cl.rhs)

@[expose] def TreePrvInv (env : Nat → Nat) (arena : IdxTrie DagNode)
    (st : IdxTrie ProvedClaim × Option ProvedClaim) : Prop :=
  (∀ p c, rawTreeGetFuel 17 st.1 p = some c → TreeClaimHolds env arena c) ∧
  (∀ c, st.2 = some c → TreeClaimHolds env arena c)

theorem checkTreeStep_sound (env : Nat → Nat) (arena : IdxTrie DagNode)
    (ctx : IdxTrie CtxFact) (hCtx : TreeCtxTrieHolds env arena ctx)
    (prv : IdxTrie ProvedClaim)
    (hPrv : ∀ p c, rawTreeGetFuel 17 prv p = some c →
      TreeClaimHolds env arena c)
    (step : TreeStep) {cl : ProvedClaim}
    (hOk : checkTreeStep arena ctx prv step = some cl) :
    TreeClaimHolds env arena cl := by
  revert hOk
  cases step with
  | refl _ => intro h; injection h with hEq; rw [← hEq]; rfl
  | symm pIdx =>
    dsimp only [checkTreeStep]
    cases hP : idxTrieGet prv pIdx with
    | none => intro h; cases h
    | some cp =>
      dsimp only
      have hH := hPrv (idxToPos16 pIdx) cp hP
      cases hR : cp.rel with
      | refines => intro h; cases h
      | eqExact =>
        dsimp only [TreeClaimHolds] at hH; rw [hR] at hH; dsimp only
        intro h; injection h with hEq; rw [← hEq]; exact evalRel_symm hH
  | trans p1 p2 =>
    dsimp only [checkTreeStep]
    cases hP1 : idxTrieGet prv p1 with
    | none => intro h; cases h
    | some c1 =>
      dsimp only
      cases hP2 : idxTrieGet prv p2 with
      | none => intro h; cases h
      | some c2 =>
        dsimp only
        cases hM : Nat.beq c1.rhs c2.lhs with
        | false => intro h; cases h
        | true =>
          dsimp only; intro h; injection h with hEq; rw [← hEq]
          have h1 := hPrv (idxToPos16 p1) c1 hP1
          have h2 := hPrv (idxToPos16 p2) c2 hP2
          dsimp only [TreeClaimHolds] at h1 h2
          dsimp only [TreeClaimHolds]
          rw [nat_eq_of_beq hM] at h1; exact evalRel_trans h1 h2
  | congUn lhs rhs p0 =>
    dsimp only [checkTreeStep]
    cases hU1 : getTreeUnOp arena lhs with
    | none => intro h; cases h
    | some u1 =>
      cases u1 with
      | mk op1 a0 =>
        dsimp only
        cases hP0 : idxTrieGet prv p0 with
        | none => intro h; cases h
        | some c0 =>
          dsimp only
          cases hChk : (checkTreeUn1 arena rhs op1 c0.rhs &&
                        Nat.beq c0.lhs a0) with
          | false => intro h; cases h
          | true =>
            dsimp only
            have hRhs := checkTreeUn1_eval env arena (bool_and_left hChk)
            have hc0 := hPrv (idxToPos16 p0) c0 hP0
            dsimp only [TreeClaimHolds] at hc0
            rw [nat_eq_of_beq (bool_and_right hChk)] at hc0
            cases hR0 : c0.rel with
            | eqExact =>
              rw [hR0] at hc0; dsimp only
              intro h; injection h with hEq; rw [← hEq]
              dsimp only [TreeClaimHolds]
              rw [getTreeUnOp_eval env arena hU1, hRhs]
              exact evalSsaOp_cong_eqExact env op1 (congrArg (· :: []) hc0)
            | refines =>
              rw [hR0] at hc0; dsimp only
              cases hMono : SsaOp.isPoisonMonotone op1 with
              | false => intro h; cases h
              | true =>
                dsimp only; intro h; injection h with hEq; rw [← hEq]
                dsimp only [TreeClaimHolds, evalRel]
                rw [getTreeUnOp_eval env arena hU1, hRhs]
                exact evalSsaOp_cong_refines env op1 hMono ⟨hc0, rfl⟩
  | congBin lhs rhs p0 p1 =>
    dsimp only [checkTreeStep]
    cases hB1 : getTreeBinOp arena lhs with
    | none => intro h; cases h
    | some u1 =>
      cases u1 with
      | mk op1 aa =>
        cases aa with
        | mk a0 a1 =>
          dsimp only
          cases hP0 : idxTrieGet prv p0 with
          | none => intro h; cases h
          | some c0 =>
            dsimp only
            cases hP1 : idxTrieGet prv p1 with
            | none => intro h; cases h
            | some c1 =>
              dsimp only
              cases hChk :
                (checkTreeBin1 arena rhs op1 c0.rhs c1.rhs &&
                 Nat.beq c0.lhs a0 && Nat.beq c1.lhs a1) with
              | false => intro h; cases h
              | true =>
                dsimp only
                have ha1 := nat_eq_of_beq (bool_and_right hChk)
                have q1 := bool_and_left hChk
                have ha0 := nat_eq_of_beq (bool_and_right q1)
                have hRhs := checkTreeBin1_eval env arena (bool_and_left q1)
                have hc0 := hPrv (idxToPos16 p0) c0 hP0
                have hc1 := hPrv (idxToPos16 p1) c1 hP1
                dsimp only [TreeClaimHolds] at hc0 hc1
                rw [ha0] at hc0; rw [ha1] at hc1
                cases hJ : RelKind.join c0.rel c1.rel with
                | eqExact =>
                  dsimp only; intro h; injection h with hEq; rw [← hEq]
                  have hEqs :
                      evalTreeNode env arena a0 =
                        evalTreeNode env arena c0.rhs ∧
                      evalTreeNode env arena a1 =
                        evalTreeNode env arena c1.rhs := by
                    cases hR0 : c0.rel with
                    | refines => rw [hR0] at hJ; cases c1.rel <;> nomatch hJ
                    | eqExact =>
                      cases hR1 : c1.rel with
                      | refines => rw [hR0, hR1] at hJ; nomatch hJ
                      | eqExact =>
                        rw [hR0] at hc0; rw [hR1] at hc1; exact ⟨hc0, hc1⟩
                  dsimp only [TreeClaimHolds]
                  rw [getTreeBinOp_eval env arena hB1, hRhs, hEqs.1, hEqs.2]
                  rfl
                | refines =>
                  dsimp only
                  cases hMono : SsaOp.isPoisonMonotone op1 with
                  | false => intro h; cases h
                  | true =>
                    dsimp only; intro h; injection h with hEq; rw [← hEq]
                    dsimp only [TreeClaimHolds, evalRel]
                    rw [getTreeBinOp_eval env arena hB1, hRhs]
                    exact evalSsaOp_cong_refines env op1 hMono
                      ⟨evalRel_upgrade (r2 := .refines)
                         (by cases c0.rel <;> rfl) hc0,
                       evalRel_upgrade (r2 := .refines)
                         (by cases c1.rel <;> rfl) hc1, rfl⟩
  | biRule r lhs rhs =>
    dsimp only [checkTreeStep]
    cases hB : checkTreeBiRule arena ctx r lhs rhs with
    | false => intro h; cases h
    | true =>
      dsimp only; intro h; injection h with hEq; rw [← hEq]
      exact checkTreeBiRule_sound env arena ctx hCtx r lhs rhs hB
  | dirRule r lhs rhs =>
    dsimp only [checkTreeStep]
    cases hD : checkTreeDirRule arena r lhs rhs with
    | false => intro h; cases h
    | true =>
      dsimp only; intro h; injection h with hEq; rw [← hEq]
      exact checkTreeDirRule_sound env arena r lhs rhs hD

/-- Master soundness theorem for `verifyTreeDagGoal`. -/
theorem verifyTreeDagGoal_sound (env : Nat → Nat) (arena : IdxTrie DagNode)
    (ctx : IdxTrie CtxFact) (steps : BinSeq (Nat × TreeStep))
    (lhsId rhsId : Nat) (reqRel : RelKind)
    (hCtx : TreeCtxTrieHolds env arena ctx)
    (hGoal : verifyTreeDagGoal arena ctx steps lhsId rhsId reqRel = true) :
    evalRel reqRel (evalTreeNode env arena lhsId)
      (evalTreeNode env arena rhsId) := by
  dsimp only [verifyTreeDagGoal] at hGoal
  have hStepInv :
      ∀ (st : IdxTrie ProvedClaim × Option ProvedClaim) (item : Nat × TreeStep)
        (st' : IdxTrie ProvedClaim × Option ProvedClaim),
        TreePrvInv env arena st →
        (match checkTreeStep arena ctx st.1 item.2 with
         | none => none
         | some cl => some (idxTrieSet st.1 item.1 cl, some cl)) = some st' →
        TreePrvInv env arena st' := by
    intro st item st' hI hS
    cases hCk : checkTreeStep arena ctx st.1 item.2 with
    | none => rw [hCk] at hS; nomatch hS
    | some cl =>
      rw [hCk] at hS; injection hS with hStEq; rw [← hStEq]
      have hCl := checkTreeStep_sound env arena ctx hCtx st.1 hI.1 item.2 hCk
      exact
        ⟨(fun p c hGet => by
          cases rawTreeGetFuel_set_cases 17 st.1 (idxToPos16 item.1) p cl c
              hGet with
          | inl hEq => rw [hEq]; exact hCl
          | inr hOld => exact hI.1 p c hOld),
         (fun c hSome => by injection hSome with hEq; rw [← hEq]; exact hCl)⟩
  have hInit : TreePrvInv env arena (.leaf, none) :=
    ⟨(fun p _ h => by rw [rawTreeGetFuel_leaf 17 p] at h; nomatch h),
     (fun _ h => by nomatch h)⟩
  cases hFold :
    binSeqFoldOpt
      (fun (st : IdxTrie ProvedClaim × Option ProvedClaim) item =>
        match checkTreeStep arena ctx st.1 item.2 with
        | none => none
        | some cl => some (idxTrieSet st.1 item.1 cl, some cl))
      steps (.leaf, none) with
  | none => rw [hFold] at hGoal; nomatch hGoal
  | some stOut =>
    rw [hFold] at hGoal
    have hOut := binSeqFoldOptFuel_inv hStepInv 17 steps (.leaf, none) stOut
      hInit hFold
    cases stOut with
    | mk prvOut lastOpt =>
      cases lastOpt with
      | none => nomatch hGoal
      | some cl =>
        dsimp only at hGoal
        have hSat := bool_and_right hGoal; have c1 := bool_and_left hGoal
        have hCl := hOut.2 cl rfl
        dsimp only [TreeClaimHolds] at hCl
        rw [nat_eq_of_beq (bool_and_left c1),
            nat_eq_of_beq (bool_and_right c1)] at hCl
        exact evalRel_upgrade hSat hCl

/-- Shielded `.refines` corollary returning `RefinesProp`. -/
theorem verifyTreeDagGoal_sound_refines (env : Nat → Nat)
    (arena : IdxTrie DagNode) (ctx : IdxTrie CtxFact)
    (steps : BinSeq (Nat × TreeStep)) (lhsId rhsId : Nat)
    (hCtx : TreeCtxTrieHolds env arena ctx)
    (hGoal : verifyTreeDagGoal arena ctx steps lhsId rhsId .refines = true) :
    RefinesProp (evalTreeNode env arena lhsId)
      (evalTreeNode env arena rhsId) :=
  ⟨verifyTreeDagGoal_sound env arena ctx steps lhsId rhsId .refines hCtx hGoal⟩

/-! ## 4. Guarded Block `CertifiedGate` with `srcBound` Prefix Extension -/

structure TreeSourceBlockUnit where
  guards     : List GuardCond
  arena      : IdxTrie DagNode
  srcBound   : Nat
  srcRetId   : Nat
  candidates : List CandidateFact

structure TreeCompiledBlockUnit where
  guardsOut : List GuardCond
  arenaOut  : IdxTrie DagNode
  retId     : Nat

@[expose] def valsOfPrefixAux (env : Nat → Nat) (arena : IdxTrie DagNode)
    (n : Nat) : Nat → List (PoisonOr Nat) :=
  @Nat.rec (fun _ => Nat → List (PoisonOr Nat))
    (fun _ => [])
    (fun _ ih base => evalTreeNode env arena base :: ih (base + 1))
    n

@[expose] def valsOfPrefix (env : Nat → Nat) (arena : IdxTrie DagNode)
    (srcBound : Nat) : List (PoisonOr Nat) :=
  valsOfPrefixAux env arena srcBound 0

private theorem valsOfPrefixAux_step (env : Nat → Nat)
    (arena : IdxTrie DagNode) (m base : Nat) :
    valsOfPrefixAux env arena (m + 1) base =
      evalTreeNode env arena base :: valsOfPrefixAux env arena m (base + 1) :=
  rfl

theorem listNthOpt_valsOfPrefixAux (env : Nat → Nat)
    (arena : IdxTrie DagNode) :
    ∀ (n base k : Nat), k < n →
      listNthOpt (valsOfPrefixAux env arena n base) k =
        some (evalTreeNode env arena (base + k))
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, base, 0, _ => by
    rw [valsOfPrefixAux_step]
    change some (evalTreeNode env arena base) =
      some (evalTreeNode env arena (base + 0))
    rw [Nat.add_zero]
  | m + 1, base, k + 1, hk => by
    rw [valsOfPrefixAux_step]
    change listNthOpt (valsOfPrefixAux env arena m (base + 1)) k =
      some (evalTreeNode env arena (base + (k + 1)))
    rw [listNthOpt_valsOfPrefixAux env arena m (base + 1) k
          (Nat.lt_of_succ_lt_succ hk),
        Nat.add_assoc, Nat.add_comm 1 k]

theorem listNthOpt_valsOfPrefix (env : Nat → Nat) (arena : IdxTrie DagNode)
    {srcBound k : Nat} (hk : k < srcBound) :
    listNthOpt (valsOfPrefix env arena srcBound) k =
      some (evalTreeNode env arena k) := by
  have h := listNthOpt_valsOfPrefixAux env arena srcBound 0 k hk
  rw [Nat.zero_add] at h; exact h

private theorem valsOfPrefixAux_eq_of_agree (env : Nat → Nat)
    (a1 a2 : IdxTrie DagNode) {bound : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k) :
    ∀ (n base : Nat), base + n ≤ bound →
      valsOfPrefixAux env a1 n base = valsOfPrefixAux env a2 n base
  | 0, _, _ => rfl
  | m + 1, base, hLe => by
    rw [valsOfPrefixAux_step, valsOfPrefixAux_step]
    have hBaseLt : base < bound :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos m)) hLe
    have hRestLe : (base + 1) + m ≤ bound := by
      rw [Nat.add_assoc, Nat.add_comm 1 m]; exact hLe
    rw [evalTreeNode_prefix_eq env a1 a2 hAgree hBaseLt,
        valsOfPrefixAux_eq_of_agree env a1 a2 hAgree m (base + 1) hRestLe]

@[expose] def evalTreeBlockWithGuards (guards : List GuardCond)
    (arena : IdxTrie DagNode) (srcBound retId : Nat) (env : Nat → Nat)
    (out : ExecOutcome Nat Unit) : Prop :=
  match evalGuards (valsOfPrefix env arena srcBound) guards with
  | none => out = .faultUB
  | some false => out = .aborted ()
  | some true =>
    match evalTreeNode env arena retId with
    | .poison => out = .faultUB
    | .val v => out = .returned v ()

@[expose] def evalTreeSourceBlock (src : TreeSourceBlockUnit) :
    (Nat → Nat) → ExecOutcome Nat Unit → Prop :=
  evalTreeBlockWithGuards src.guards src.arena src.srcBound src.srcRetId

@[expose] def evalTreeCompiledBlock (srcBound : Nat)
    (u : TreeCompiledBlockUnit) :
    (Nat → Nat) → ExecOutcome Nat Unit → Prop :=
  evalTreeBlockWithGuards u.guardsOut u.arenaOut srcBound u.retId

@[expose] def TreeSourceEntryPre (src : TreeSourceBlockUnit)
    (env : Nat → Nat) : Prop :=
  AllCtxFactsHold (valsOfPrefix env src.arena src.srcBound)
    (extractProvenFacts src.candidates)

@[expose] def optDagNodeBeq (o1 o2 : Option DagNode) : Bool :=
  match o1 with
  | none =>
    match o2 with
    | none => true
    | some _ => false
  | some d1 =>
    match o2 with
    | none => false
    | some d2 => SsaOp.beq d1.op d2.op && natListBeq d1.args d2.args

private theorem eq_of_optDagNodeBeq {o1 o2 : Option DagNode}
    (h : optDagNodeBeq o1 o2 = true) : o1 = o2 := by
  cases o1 with
  | none => cases o2 with | none => rfl | some _ => nomatch h
  | some d1 =>
    cases o2 with
    | none => nomatch h
    | some d2 =>
      cases d1 with
      | mk op1 args1 =>
        cases d2 with
        | mk op2 args2 =>
          dsimp only [optDagNodeBeq] at h
          rw [ssaOp_eq_of_beq (bool_and_left h),
              eq_of_natListBeq (bool_and_right h)]

@[expose] def checkCtxFactBounded (bound : Nat) : CtxFact → Bool
  | .ltPow2 nid _ => Nat.blt nid bound
  | .addNoOverflow lid rid => Nat.blt lid bound && Nat.blt rid bound
  | .subNoUnderflow lid rid => Nat.blt lid bound && Nat.blt rid bound

@[expose] def checkAllCtxFactsBounded (bound : Nat)
    (cs : List CtxFact) : Bool :=
  List.foldr (fun f acc => checkCtxFactBounded bound f && acc) true cs

@[expose] def buildCtxTrieAux (cs0 : List CtxFact) (idx0 : Nat)
    (t0 : IdxTrie CtxFact) : IdxTrie CtxFact :=
  List.foldr (fun f ih idx t => ih (idx + 1) (idxTrieSet t idx f))
    (fun _ t => t) cs0 idx0 t0

@[expose] def buildCtxTrie (cs : List CtxFact) : IdxTrie CtxFact :=
  buildCtxTrieAux cs 0 .leaf

private theorem treeCtxFact_of_prefix (env : Nat → Nat)
    (arena : IdxTrie DagNode) {bound : Nat} {f : CtxFact}
    (hBnd : checkCtxFactBounded bound f = true)
    (hVal : CtxFactHolds (valsOfPrefix env arena bound) f) :
    TreeCtxFactHolds env arena f := by
  cases f with
  | ltPow2 nid _ =>
    have hLt := (nat_blt_iff nid bound).1 hBnd
    intro v hv
    have hNth := listNthOpt_valsOfPrefix env arena hLt
    rw [hv] at hNth; exact hVal v hNth
  | addNoOverflow lid rid =>
    have hL := (nat_blt_iff lid bound).1 (bool_and_left hBnd)
    have hR := (nat_blt_iff rid bound).1 (bool_and_right hBnd)
    intro a b ha hb
    have hNL := listNthOpt_valsOfPrefix env arena hL
    have hNR := listNthOpt_valsOfPrefix env arena hR
    rw [ha] at hNL; rw [hb] at hNR; exact hVal a b hNL hNR
  | subNoUnderflow lid rid =>
    have hL := (nat_blt_iff lid bound).1 (bool_and_left hBnd)
    have hR := (nat_blt_iff rid bound).1 (bool_and_right hBnd)
    intro a b ha hb
    have hNL := listNthOpt_valsOfPrefix env arena hL
    have hNR := listNthOpt_valsOfPrefix env arena hR
    rw [ha] at hNL; rw [hb] at hNR; exact hVal a b hNL hNR

private theorem buildCtxTrieAux_holds (env : Nat → Nat)
    (arena : IdxTrie DagNode) (bound : Nat) :
    ∀ (cs : List CtxFact) (idx : Nat) (t : IdxTrie CtxFact),
      AllCtxFactsHold (valsOfPrefix env arena bound) cs →
      checkAllCtxFactsBounded bound cs = true →
      TreeCtxTrieHolds env arena t →
      TreeCtxTrieHolds env arena (buildCtxTrieAux cs idx t)
  | [], _, _, _, _, hT => hT
  | f :: fs, idx, t, hAll, hBnd, hT => by
    have hF : TreeCtxFactHolds env arena f :=
      treeCtxFact_of_prefix env arena (bool_and_left hBnd) (hAll 0 f rfl)
    have hT' : TreeCtxTrieHolds env arena (idxTrieSet t idx f) :=
      fun p c hGet => by
        cases rawTreeGetFuel_set_cases 17 t (idxToPos16 idx) p f c hGet with
        | inl hEq => rw [hEq]; exact hF
        | inr hOld => exact hT p c hOld
    exact buildCtxTrieAux_holds env arena bound fs (idx + 1)
      (idxTrieSet t idx f) (fun i fc hi => hAll (i + 1) fc hi)
      (bool_and_right hBnd) hT'

/-- `CertifiedGate` over `IdxTrie DagNode` and `BinSeq (Nat × TreeStep)`
permitting candidate arenas to synthesize new target nodes at `≥ srcBound`.
`wSize := binSeqSize` counts `.single` step leaves while total traversal work is
bounded by `binSeqFoldOpt`'s `fuel = 17` cap (`depth ≤ 16`). -/
@[expose] def treeBlockOptGate (maxStepsPerNode : Nat) :
    CertifiedGate TreeSourceBlockUnit TreeCompiledBlockUnit
      (BinSeq (Nat × TreeStep))
      (fun _ => True)
      (fun src out =>
        SemRefinesUnder (TreeSourceEntryPre src)
          (evalTreeSourceBlock src)
          (evalTreeCompiledBlock src.srcBound out)) where
  maxWitness := fun src => maxStepsPerNode * (src.srcBound + 1)
  wSize := binSeqSize
  check := fun src out steps =>
    let ctxList := extractProvenFacts src.candidates
    guardListBeq out.guardsOut [] &&
    Nat.blt src.srcRetId src.srcBound &&
    checkRange16
      (fun k => optDagNodeBeq (idxTrieGet out.arenaOut k)
                              (idxTrieGet src.arena k))
      src.srcBound &&
    checkAllCtxFactsBounded src.srcBound ctxList &&
    checkGuardsDischarged src.guards ctxList &&
    verifyTreeDagGoal out.arenaOut (buildCtxTrie ctxList) steps
      src.srcRetId out.retId .refines
  sound := by
    intro src out steps _ _ hChk
    have hDag := bool_and_right hChk; have c4 := bool_and_left hChk
    have hGds := bool_and_right c4; have c3 := bool_and_left c4
    have hBnd := bool_and_right c3; have c2 := bool_and_left c3
    have hRng := bool_and_right c2; have c1 := bool_and_left c2
    have hRetLt := (nat_blt_iff _ _).1 (bool_and_right c1)
    have hEmptyG := eq_of_guardListBeq out.guardsOut [] (bool_and_left c1)
    have hAgree : ∀ k, k < src.srcBound →
        idxTrieGet out.arenaOut k = idxTrieGet src.arena k :=
      fun k hk => eq_of_optDagNodeBeq (checkRange16_sound _ hRng k hk)
    intro env hPre hNoUbSrc
    have hValsEq :
        valsOfPrefix env out.arenaOut src.srcBound =
          valsOfPrefix env src.arena src.srcBound :=
      valsOfPrefixAux_eq_of_agree env out.arenaOut src.arena hAgree
        src.srcBound 0 (by rw [Nat.zero_add]; exact Nat.le_refl _)
    have hNotFalse := checkGuardsDischarged_ne_false _ _ hPre src.guards hGds
    cases hEvG :
        evalGuards (valsOfPrefix env src.arena src.srcBound) src.guards with
    | none =>
      exact False.elim (hNoUbSrc (by
        dsimp only [evalTreeSourceBlock, evalTreeBlockWithGuards]; rw [hEvG]))
    | some b =>
      cases b with
      | false => exact False.elim (hNotFalse hEvG)
      | true =>
        have hOutCtxAll :
            AllCtxFactsHold (valsOfPrefix env out.arenaOut src.srcBound)
              (extractProvenFacts src.candidates) := by
          rw [hValsEq]; exact hPre
        have hCtxTrie :=
          buildCtxTrieAux_holds env out.arenaOut src.srcBound
            (extractProvenFacts src.candidates) 0 .leaf hOutCtxAll hBnd
            (treeCtxLeaf_holds env out.arenaOut)
        have hRef :=
          verifyTreeDagGoal_sound env out.arenaOut _ steps
            src.srcRetId out.retId .refines hCtxTrie hDag
        rw [evalTreeNode_prefix_eq env out.arenaOut src.arena hAgree hRetLt]
          at hRef
        cases hSrcVal : evalTreeNode env src.arena src.srcRetId with
        | poison =>
          exact False.elim (hNoUbSrc (by
            dsimp only [evalTreeSourceBlock, evalTreeBlockWithGuards]
            rw [hEvG, hSrcVal]))
        | val vs =>
          rw [hSrcVal] at hRef
          cases hOptVal : evalTreeNode env out.arenaOut out.retId with
          | poison => rw [hOptVal] at hRef; exact False.elim hRef
          | val vo =>
            rw [hOptVal] at hRef
            have hVsVo : vs = vo := hRef
            refine ⟨fun hUbTgt => ?_, fun res hResTgt => ?_⟩
            · dsimp only [evalTreeCompiledBlock, evalTreeBlockWithGuards]
                at hUbTgt
              rw [hEmptyG] at hUbTgt
              dsimp only [evalGuards, List.foldr] at hUbTgt
              rw [hOptVal] at hUbTgt; nomatch hUbTgt
            · dsimp only [evalTreeCompiledBlock, evalTreeBlockWithGuards]
                at hResTgt
              rw [hEmptyG] at hResTgt
              dsimp only [evalGuards, List.foldr] at hResTgt
              rw [hOptVal] at hResTgt
              dsimp only [evalTreeSourceBlock, evalTreeBlockWithGuards]
              rw [hEvG, hSrcVal, hVsVo]; exact hResTgt

end Anneal.Backend

end
