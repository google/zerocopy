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
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.Framework
public import Anneal.InitLemmas
public import Anneal.PTree
public import Anneal.Framework.StepWp
public import Anneal.Hybrid
public import Anneal.Backend
public import Anneal.Backend.TreeCert

public section

/-!
# Log-Depth Certificate Proofs & First-Customer Canaries (`TreeCert.Canaries`)

Exercises `Anneal.Backend.TreeCert` across standalone 64-bit `PoisonOr Nat`
expression-block models anchored on `zerocopy/src/` arithmetic, six paired
negative soundness refutations, and a `262`-node / `515`-step scaling canary:

1. **Six Negative Soundness Refutations (`neg1`..`neg6`):** Rejects `.symm` on
   `.refines`, `.refines` congruence under `SsaOp.freeze`, non-topological child
   edges (`child ≥ nid`), candidate mutation of source nodes `< srcBound`,
   unproven `.fuzz`/`.sorryStub` invariants, and oversized `BinSeq` witnesses.
2. **Expression-Block Canaries (`zerocopy`-Anchored & Synthetic):**
   - `paddingNeededFor` (`zerocopy/src/util/mod.rs` `padding_needed_for`):
     synthesizes target nodes at `≥ srcBound`, discharges `align - 1` underflow
     via `.proven` `CtxFact`, proves `∃ env, TreeSourceEntryPre`, and lifts a
     `SimpleContract` via `liftContractAlongRefinement`.
   - `sizeForElems` (synthetic `[u32]` slice-rounding block derived from
     `padding_needed_for(elems * 4, 4)` using wrapping `*`/`+` and an outer
     `0 +_w`, rather than `TrailingSliceLayout::padding_for_elems`'s
     modular-remainder path or `unchecked_mul`/`unchecked_add` in
     `zerocopy/src/layout.rs`): interleaves `.eqExact` (`addZeroLeft`,
     `mul4ToShl2`, `notSubOneToNeg`), `.refines` (`negShl2Mask3Zero`), and
     `.eqExact` (`addZero`) to collapse to `elems <<< 2`.
   - `splitAtRightBase` and `splitAtRightLen` (separate right-half byte-offset
     and remaining-length blocks modeled on `zerocopy/src/pointer/inner.rs`
     `PtrInner::split_at_unchecked` for `[u32]`): certified via `BoolCertCut`.
3. **`262`-Node / `515`-Step Scaling Canary (`scale262_515_sound`):** Validates
   a `256`-stage interleaved `.eqExact` + `.refines` DAG certificate
   (`515 > 512` steps, `2.5x` past `CongruenceDagCtx`'s `104`-node `List`
   recursion cliff) by `rfl`.
-/

namespace Anneal.Backend.TreeCert.Canaries

open Trusted.Framework Anneal.InitLemmas Anneal.PTree Anneal.Hybrid
  Anneal.Backend

/-- Build an `IdxTrie` from a small `(index, value)` list for test fixtures. -/
@[expose] def trieOfList {α : Type} (xs : List (Nat × α)) : IdxTrie α :=
  List.foldl (fun t p => idxTrieSet t p.1 p.2) .leaf xs

/-- Build a balanced `BinSeq` over `[lo, lo + count)` with depth `≤ fuel0`. -/
@[expose] def buildSeqRangeFuel {α : Type} (f : Nat → α) (fuel0 : Nat) :
    Nat → Nat → BinSeq α :=
  @Nat.rec (fun _ => Nat → Nat → BinSeq α)
    (fun _ _ => .empty)
    (fun _ ih lo count =>
      match count with
      | 0 => .empty
      | c' + 1 =>
        match c' with
        | 0 => .single (f lo)
        | _ + 1 =>
          let half := Nat.div count 2
          .branch (ih lo half) (ih (lo + half) (count - half)))
    fuel0

/-! ## 1. Negative Soundness Refutations (`neg1`..`neg6`) -/

@[expose] def refutationArena : IdxTrie DagNode :=
  trieOfList
    [ (0, { op := .var 0, args := [] }),       -- 0: x
      (1, { op := .lit 0, args := [] }),       -- 1: 0
      (2, { op := .lit 4, args := [] }),       -- 2: 4
      (3, { op := .lit 2, args := [] }),       -- 3: 2
      (4, { op := .land, args := [0, 1] }),    -- 4: x & 0
      (5, { op := .mulWrap, args := [0, 2] }), -- 5: x * 4
      (6, { op := .shl, args := [0, 3] }),     -- 6: x <<< 2
      (7, { op := .freeze 7, args := [4] }),   -- 7: freeze 7 (x & 0)
      (8, { op := .freeze 7, args := [1] }),   -- 8: freeze 7 0
      (9, { op := .freeze 7, args := [5] }),   -- 9: freeze 7 (x * 4)
      (10, { op := .freeze 7, args := [6] }),  -- 10: freeze 7 (x <<< 2)
      (11, { op := .bitNot, args := [11] }) ]  -- 11: non-topological self-loop

/-- Refutation 1: `.symm` on directional `.refines` (`x & 0 ⊑ 0`) is rejected.
-/
theorem neg1_symm_on_dirRefine_rejected :
    verifyTreeDagGoal refutationArena .leaf
      (.branch
        (.single (0, .dirRule (.landZero 0 1) 4 1))
        (.single (1, .symm 0)))
      1 4 .refines = false :=
  rfl

/-- Refutation 2: Lifting `.refines` (`x & 0 ⊑ 0`) under `.freeze 7` is
rejected, while `.eqExact` (`x * 4 = x <<< 2`) under `.freeze 7` succeeds. -/
theorem neg2_freeze_barrier_and_pos_control :
    verifyTreeDagGoal refutationArena .leaf
      (.branch
        (.single (0, .dirRule (.landZero 0 1) 4 1))
        (.single (1, .congUn 7 8 0)))
      7 8 .refines = false ∧
    verifyTreeDagGoal refutationArena .leaf
      (.branch
        (.single (0, .biRule (.mul4ToShl2 0 2 3) 5 6))
        (.single (1, .congUn 9 10 0)))
      9 10 .eqExact = true :=
  ⟨rfl, rfl⟩

/-- Refutation 3: Non-topological node `11` (`child 11 ≥ 11`) is rejected by
`congUn`. -/
theorem neg3_nonTopo_selfLoop_rejected :
    verifyTreeDagGoal refutationArena .leaf
      (.branch (.single (0, .refl 11)) (.single (1, .congUn 11 11 0)))
      11 11 .eqExact = false :=
  rfl

/-! ## 2. `zerocopy` Model 1: `padding_needed_for` with `srcBound` Synthesis -/

/-- Source block (`srcBound = 8`, nodes `0..7` only) modeling
`zerocopy/src/util/mod.rs` `padding_needed_for(len, align)`:
`!(len -_w 1) & (align -_w 1)` guarded by `1 ≤ align`. -/
@[expose] def paddingSrc : TreeSourceBlockUnit :=
  { guards := [.subNoUnderflow 1 2]
    arena :=
      trieOfList
        [ (0, { op := .var 0, args := [] }),       -- 0: len
          (1, { op := .var 1, args := [] }),       -- 1: align
          (2, { op := .lit 1, args := [] }),       -- 2: 1
          (3, { op := .lit 0, args := [] }),       -- 3: 0
          (4, { op := .subWrap, args := [0, 2] }), -- 4: len -_w 1
          (5, { op := .bitNot, args := [4] }),     -- 5: !(len -_w 1)
          (6, { op := .subWrap, args := [1, 2] }), -- 6: align -_w 1
          (7, { op := .land, args := [5, 6] }) ]   -- 7: src
    srcBound := 8
    srcRetId := 7
    candidates :=
      [ { tier := .fuzz, fact := .ltPow2 0 8 },
        { tier := .proven, fact := .subNoUnderflow 1 2 },
        { tier := .sorryStub, fact := .addNoOverflow 0 1 } ] }

/-- Candidate output extending `paddingSrc.arena` with synthesized target nodes
`8..10` above `srcBound = 8`: `(align -_w 1) & (0 -_w len)`. -/
@[expose] def paddingOpt : TreeCompiledBlockUnit :=
  { guardsOut := []
    arenaOut :=
      idxTrieSet
        (idxTrieSet
          (idxTrieSet paddingSrc.arena
            8 { op := .subWrap, args := [3, 0] }) -- 8: 0 -_w len
          9 { op := .land, args := [8, 6] })      -- 9: (-len) & (align -_w 1)
        10 { op := .land, args := [6, 8] }        -- 10: opt
    retId := 10 }

@[expose] def paddingSteps : BinSeq (Nat × TreeStep) :=
  .branch
    (.branch
      (.single (0, .biRule (.notSubOneToNeg 0 4 2 3) 5 8))
      (.single (1, .refl 6)))
    (.branch
      (.branch
        (.single (2, .congBin 7 9 0 1))
        (.single (3, .biRule (.andComm 8 6) 9 10)))
      (.single (4, .trans 2 3)))

theorem padding_entry_satisfiable :
    ∃ env : Nat → Nat, TreeSourceEntryPre paddingSrc env :=
  ⟨fun i => match i with | 0 => 13 | _ => 8,
   allCtxFactsHold_of_evalConcrete _ _ rfl⟩

/-- Refutation 4: Isolates `treeBlockOptGate`'s `checkRange16` prefix guard by
overwriting `node 7` (`< srcBound = 8`) with `lit 0` and proving `7 ≡ 7`: every
other gate conjunct passes (`= true`), yet `evalGate` rejects. -/
theorem neg4_mutated_srcPrefix_rejected :
    let tampered : TreeCompiledBlockUnit :=
      { guardsOut := []
        arenaOut :=
          idxTrieSet paddingSrc.arena 7 { op := .lit 0, args := [] }
        retId := 7 }
    let tamperedSteps : BinSeq (Nat × TreeStep) := .single (0, .refl 7)
    let ctxList := extractProvenFacts paddingSrc.candidates
    (guardListBeq tampered.guardsOut [] &&
     Nat.blt paddingSrc.srcRetId paddingSrc.srcBound &&
     checkAllCtxFactsBounded paddingSrc.srcBound ctxList &&
     checkGuardsDischarged paddingSrc.guards ctxList &&
     verifyTreeDagGoal tampered.arenaOut (buildCtxTrie ctxList)
       tamperedSteps paddingSrc.srcRetId tampered.retId .refines) = true ∧
    evalGate (E := Unit) (treeBlockOptGate 2) paddingSrc
      (.candidate tampered tamperedSteps) = .error .rejectedByChecker :=
  ⟨rfl, rfl⟩

/-- Refutation 5: Replacing `.proven` with `.fuzz` / `.sorryStub` candidates
causes `treeBlockOptGate` to reject guard elision. -/
theorem neg5_unproven_candidates_rejected :
    let unprovenSrc : TreeSourceBlockUnit :=
      { paddingSrc with
        candidates :=
          [ { tier := .fuzz, fact := .subNoUnderflow 1 2 },
            { tier := .sorryStub, fact := .subNoUnderflow 1 2 } ] }
    evalGate (E := Unit) (treeBlockOptGate 2) unprovenSrc
      (.candidate paddingOpt paddingSteps) = .error .rejectedByChecker :=
  rfl

/-- Refutation 6: A `19`-step `BinSeq` exceeds `treeBlockOptGate 2`'s cap
(`2 * (8 + 1) = 18`) and is rejected with `.witnessOversized 19 18`. -/
theorem neg6_witnessOversized_rejected :
    let bomb := buildSeqRangeFuel (fun i => (i, TreeStep.refl 0)) 6 0 19
    evalGate (E := Unit) (treeBlockOptGate 2) paddingSrc
      (.candidate paddingOpt bomb) = .error (.witnessOversized 19 18) :=
  rfl

theorem padding_refines :
    SemRefinesUnder (TreeSourceEntryPre paddingSrc)
      (evalTreeSourceBlock paddingSrc)
      (evalTreeCompiledBlock paddingSrc.srcBound paddingOpt) :=
  certGateCut_sound (treeBlockOptGate 2)
    (x := paddingSrc) (y := paddingOpt) (w := paddingSteps) True.intro
    (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)

@[expose] def paddingContract : SimpleContract (Nat → Nat) Nat Unit :=
  { pre := TreeSourceEntryPre paddingSrc
    effects := { terminates := true, noUnwind := true, noAbort := true }
    postReturn := fun env ret _ =>
      evalTreeNode env paddingSrc.arena 7 = .val ret }

theorem padding_contract_lifted :
    SatisfiesContract (evalTreeCompiledBlock paddingSrc.srcBound paddingOpt)
      paddingContract := by
  refine liftContractAlongRefinement (fun _ h => h) ?_ padding_refines
  intro env hPre
  have hNotF :=
    checkGuardsDischarged_ne_false
      (valsOfPrefix env paddingSrc.arena paddingSrc.srcBound)
      (extractProvenFacts paddingSrc.candidates) hPre paddingSrc.guards rfl
  have hEv1 :
      listNthOpt (valsOfPrefix env paddingSrc.arena 8) 1 =
        some (.val (word64 (env 1))) := rfl
  have hEv2 :
      listNthOpt (valsOfPrefix env paddingSrc.arena 8) 2 =
        some (.val (word64 1)) := rfl
  have hG :
      evalGuards (valsOfPrefix env paddingSrc.arena 8)
        [.subNoUnderflow 1 2] =
        some (Nat.ble (word64 1) (word64 (env 1))) := by
    dsimp only [evalGuards, List.foldr, evalGuard]
    rw [hEv1, hEv2]
    dsimp only
    cases Nat.ble (word64 1) (word64 (env 1)) <;> rfl
  have hBleTrue : Nat.ble (word64 1) (word64 (env 1)) = true := by
    cases hB : Nat.ble (word64 1) (word64 (env 1)) with
    | true => rfl
    | false => rw [hB] at hG; exact False.elim (hNotF hG)
  have hGTrue :
      evalGuards (valsOfPrefix env paddingSrc.arena paddingSrc.srcBound)
        paddingSrc.guards = some true := by
    change evalGuards (valsOfPrefix env paddingSrc.arena 8)
      [.subNoUnderflow 1 2] = some true
    rw [hG, hBleTrue]
  have hNode7Val :
      ∃ v7, evalTreeNode env paddingSrc.arena paddingSrc.srcRetId = .val v7 :=
    ⟨Nat.land (u64Max - word64 (u64Mod + word64 (env 0) - 1))
       (word64 (u64Mod + word64 (env 1) - 1)), by
      change evalSsaOp env .land
        [evalSsaOp env .bitNot
          [evalSsaOp env .subWrap [.val (word64 (env 0)), .val (word64 1)]],
         evalSsaOp env .subWrap [.val (word64 (env 1)), .val (word64 1)]] = _
      dsimp only [evalSsaOp, evalBinaryPoison, evalUnaryPoison]
      have h1 : word64 (word64 1) = 1 := rfl
      rw [h1, word64_idem (env 0), word64_idem (env 1),
          word64_idem (u64Mod + word64 (env 0) - 1),
          word64_idem (u64Mod + word64 (env 1) - 1)]
      have hSubLt : u64Max - word64 (u64Mod + word64 (env 0) - 1) < u64Mod :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) u64Max_lt
      rw [word64_of_lt hSubLt]⟩
  cases hNode7Val with
  | intro v7 hv7 =>
    refine ⟨fun hUb => ?_, fun _ hDv => ?_, fun _ hAb => ?_, fun v _ hRt => ?_⟩
    · dsimp only [evalTreeSourceBlock, evalTreeBlockWithGuards] at hUb
      rw [hGTrue, hv7] at hUb; nomatch hUb
    · dsimp only [evalTreeSourceBlock, evalTreeBlockWithGuards] at hDv
      rw [hGTrue, hv7] at hDv; nomatch hDv
    · dsimp only [evalTreeSourceBlock, evalTreeBlockWithGuards] at hAb
      rw [hGTrue, hv7] at hAb; nomatch hAb
    · dsimp only [evalTreeSourceBlock, evalTreeBlockWithGuards] at hRt
      rw [hGTrue, hv7] at hRt; injection hRt with hEq
      change evalTreeNode env paddingSrc.arena 7 = .val v
      rw [hEq]; exact hv7

/-! ## 3. Slice-Rounding & `PtrInner::split_at_unchecked` Canaries -/

/-- Synthetic `[u32]` slice-rounding expression block derived from
`padding_needed_for(elems * 4, 4)`
(`0 +_w ((elems * 4) +_w (!((elems * 4) -_w 1) & 3))`, using wrapping `*`/`+`
rather than `zerocopy/src/layout.rs`'s `unchecked_mul`/`unchecked_add` and
`padding_for_elems` remainder path): collapses to `elems <<< 2` via `.eqExact`
-> `negShl2Mask3Zero` -> `addZero`. -/
@[expose] def sizeForElemsArena : IdxTrie DagNode :=
  trieOfList
    [ (0, { op := .var 0, args := [] }),          -- 0: elems
      (1, { op := .lit 0, args := [] }),          -- 1: 0
      (2, { op := .lit 1, args := [] }),          -- 2: 1
      (3, { op := .lit 2, args := [] }),          -- 3: 2
      (4, { op := .lit 3, args := [] }),          -- 4: 3
      (5, { op := .lit 4, args := [] }),          -- 5: 4
      (6, { op := .mulWrap, args := [0, 5] }),    -- 6: elems * 4
      (7, { op := .subWrap, args := [6, 2] }),    -- 7: (elems * 4) -_w 1
      (8, { op := .bitNot, args := [7] }),        -- 8: !((elems * 4) -_w 1)
      (9, { op := .land, args := [8, 4] }),       -- 9: pad
      (10, { op := .addWrap, args := [6, 9] }),   -- 10: (elems * 4) +_w pad
      (11, { op := .addWrap, args := [1, 10] }),  -- 11: src
      (12, { op := .shl, args := [0, 3] }),       -- 12: opt = elems <<< 2
      (13, { op := .subWrap, args := [1, 6] }),   -- 13: 0 -_w (elems * 4)
      (14, { op := .subWrap, args := [1, 12] }),  -- 14: 0 -_w (elems <<< 2)
      (15, { op := .land, args := [14, 4] }),     -- 15: (-(elems <<< 2)) & 3
      (16, { op := .addWrap, args := [12, 15] }), -- 16: (elems <<< 2) +_w mask
      (17, { op := .addWrap, args := [12, 1] }) ] -- 17: (elems <<< 2) +_w 0

@[expose] def sizeForElemsSteps : BinSeq (Nat × TreeStep) :=
  .branch
    (.branch
      (.branch
        (.branch
          (.single (0, .biRule (.addZeroLeft 1 10) 11 10))
          (.single (1, .biRule (.mul4ToShl2 0 5 3) 6 12)))
        (.branch
          (.single (2, .biRule (.notSubOneToNeg 6 7 2 1) 8 13))
          (.single (3, .refl 1))))
      (.branch
        (.branch
          (.single (4, .congBin 13 14 3 1))
          (.single (5, .trans 2 4)))
        (.branch
          (.single (6, .refl 4))
          (.single (7, .congBin 9 15 5 6)))))
    (.branch
      (.branch
        (.branch
          (.single (8, .congBin 10 16 1 7))
          (.single (9, .trans 0 8)))
        (.branch
          (.single (10, .dirRule (.negShl2Mask3Zero 0 12 14 3 4 1) 15 1))
          (.single (11, .refl 12))))
      (.branch
        (.branch
          (.single (12, .congBin 16 17 11 10))
          (.single (13, .trans 9 12)))
        (.branch
          (.single (14, .biRule (.addZero 12 1) 17 12))
          (.single (15, .trans 13 14)))))

theorem sizeForElems_check :
    verifyTreeDagGoal sizeForElemsArena .leaf sizeForElemsSteps 11 12
      .refines = true :=
  rfl

theorem sizeForElems_sound (env : Nat → Nat) :
    RefinesProp (evalTreeNode env sizeForElemsArena 11)
      (evalTreeNode env sizeForElemsArena 12) :=
  verifyTreeDagGoal_sound_refines env sizeForElemsArena .leaf
    sizeForElemsSteps 11 12 (treeCtxLeaf_holds env _) sizeForElems_check

/-- Right-half byte-offset block modeled on `zerocopy/src/pointer/inner.rs`
`PtrInner::split_at_unchecked` for `[u32]`: `(base +_w 0) +_w (m * 4)` ->
`(m <<< 2) +_w base`. -/
@[expose] def splitAtRightBaseSrc : TreeSourceBlockUnit :=
  { guards := []
    arena :=
      trieOfList
        [ (0, { op := .var 0, args := [] }),       -- 0: base
          (1, { op := .var 1, args := [] }),       -- 1: m
          (2, { op := .lit 0, args := [] }),       -- 2: 0
          (3, { op := .lit 4, args := [] }),       -- 3: 4
          (4, { op := .lit 2, args := [] }),       -- 4: 2
          (5, { op := .addWrap, args := [0, 2] }), -- 5: base +_w 0
          (6, { op := .mulWrap, args := [1, 3] }), -- 6: m * 4
          (7, { op := .addWrap, args := [5, 6] }) ] -- 7: right_base
    srcBound := 8
    srcRetId := 7
    candidates := [] }

@[expose] def splitAtRightBaseOpt : TreeCompiledBlockUnit :=
  { guardsOut := []
    arenaOut :=
      idxTrieSet
        (idxTrieSet
          (idxTrieSet splitAtRightBaseSrc.arena
            8 { op := .shl, args := [1, 4] })     -- 8: m <<< 2
          9 { op := .addWrap, args := [0, 8] })   -- 9: base +_w (m <<< 2)
        10 { op := .addWrap, args := [8, 0] }     -- 10: (m <<< 2) +_w base
    retId := 10 }

@[expose] def splitAtRightBaseSteps : BinSeq (Nat × TreeStep) :=
  .branch
    (.branch
      (.single (0, .biRule (.addZero 0 2) 5 0))
      (.single (1, .biRule (.mul4ToShl2 1 3 4) 6 8)))
    (.branch
      (.single (2, .congBin 7 9 0 1))
      (.branch
        (.single (3, .biRule (.addComm 0 8) 9 10))
        (.single (4, .trans 2 3))))

theorem splitAtRightBase_refines :
    SemRefinesUnder (TreeSourceEntryPre splitAtRightBaseSrc)
      (evalTreeSourceBlock splitAtRightBaseSrc)
      (evalTreeCompiledBlock splitAtRightBaseSrc.srcBound
        splitAtRightBaseOpt) :=
  certGateCut_sound (treeBlockOptGate 2)
    (x := splitAtRightBaseSrc) (y := splitAtRightBaseOpt)
    (w := splitAtRightBaseSteps) True.intro
    (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)

/-- Right-half remaining-length block modeled on `zerocopy/src/pointer/inner.rs`
`PtrInner::split_at_unchecked` (`unchecked_sub(len, mid)`): `n -_nuw m` ->
`n -_w m` via `.dropSubNuw`. -/
@[expose] def splitAtRightLenSrc : TreeSourceBlockUnit :=
  { guards := []
    arena :=
      trieOfList
        [ (0, { op := .var 0, args := [] }),       -- 0: n
          (1, { op := .var 1, args := [] }),       -- 1: m
          (2, { op := .subNuw, args := [0, 1] }) ] -- 2: n -_nuw m
    srcBound := 3
    srcRetId := 2
    candidates := [] }

@[expose] def splitAtRightLenOpt : TreeCompiledBlockUnit :=
  { guardsOut := []
    arenaOut :=
      idxTrieSet splitAtRightLenSrc.arena
        3 { op := .subWrap, args := [0, 1] } -- 3: n -_w m
    retId := 3 }

@[expose] def splitAtRightLenSteps : BinSeq (Nat × TreeStep) :=
  .single (0, .dirRule (.dropSubNuw 0 1) 2 3)

theorem splitAtRightLen_refines :
    SemRefinesUnder (TreeSourceEntryPre splitAtRightLenSrc)
      (evalTreeSourceBlock splitAtRightLenSrc)
      (evalTreeCompiledBlock splitAtRightLenSrc.srcBound splitAtRightLenOpt) :=
  certGateCut_sound (treeBlockOptGate 2)
    (x := splitAtRightLenSrc) (y := splitAtRightLenOpt)
    (w := splitAtRightLenSteps) True.intro
    (Anneal.Framework.StepWp.BoolCertCut.seal _ _ rfl)

/-! ## 4. `262`-Node / `515`-Step Scaling Canary (`> 512` `maxRecDepth`) -/

@[expose] def scale262NodeFn (nid : Nat) : Option DagNode :=
  match nid with
  | 0 => some { op := .var 0, args := [] }
  | 1 => some { op := .lit 0, args := [] }
  | 2 => some { op := .lit 1, args := [] }
  | 3 => some { op := .addNuw, args := [0, 2] }
  | 4 => some { op := .land, args := [3, 1] }
  | 5 => some { op := .addWrap, args := [0, 1] }
  | 6 => some { op := .addWrap, args := [0, 4] }
  | k + 7 =>
    cond (Nat.blt k 255)
      (some { op := .addWrap, args := [k + 6, 4] })
      none

/-- `262`-node `IdxTrie DagNode` tabulated top-down (`depth = 9`, `0` linear
`trieSet` chain). -/
@[expose] def scale262Arena : IdxTrie DagNode :=
  RawTree.tabulateGo 9 0 1 scale262NodeFn

@[expose] def scale515StepFn (sIdx : Nat) : Nat × TreeStep :=
  match sIdx with
  | 0 => (0, .dirRule (.landZero 3 1) 4 1)
  | 1 => (1, .refl 0)
  | 2 => (2, .biRule (.addZero 0 1) 5 0)
  | rel + 3 =>
    let stage := Nat.div rel 2
    cond (Nat.beq (Nat.mod rel 2) 0)
      (rel + 3,
       .congBin (6 + stage) 5 (cond (Nat.beq stage 0) 1 (2 + 2 * stage)) 0)
      (rel + 3, .trans (3 + 2 * stage) 2)

/-- `515`-step balanced `BinSeq` (`depth = 10`, exceeding Lean's default
`maxRecDepth = 512` ceiling where `List`-based checkers fail at `104` nodes). -/
@[expose] def scale515Steps : BinSeq (Nat × TreeStep) :=
  buildSeqRangeFuel scale515StepFn 11 0 515

theorem scale262_515_check :
    verifyTreeDagGoal scale262Arena .leaf scale515Steps 261 0 .refines = true :=
  rfl

theorem scale262_515_sound (env : Nat → Nat) :
    RefinesProp (evalTreeNode env scale262Arena 261)
      (evalTreeNode env scale262Arena 0) :=
  verifyTreeDagGoal_sound_refines env scale262Arena .leaf scale515Steps
    261 0 (treeCtxLeaf_holds env _) scale262_515_check

end Anneal.Backend.TreeCert.Canaries

end
