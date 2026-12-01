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
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirWp.V2StepShield
public import Anneal.StepBound.Core
public import Anneal.StepBound.V2Loop
public import Anneal.PureLift.BlockCfg
public import Anneal.PureLift.MirBridge
public import Anneal.MirSymExec.V2

public section

namespace Anneal.PureLift

/-!
# Multi-Block Cutpoint and Loop Combinators (`Anneal.PureLift.BlockCut`)

Compositional $O(|B|)$ multi-block and loop verification combinators built atop
`Anneal.PureLift.BlockCfg`, `Anneal.PureLift.MirBridge`,
`Anneal.MirSymExec.V2`, and `Anneal.StepBound.V2Loop`:

1. **Multi-Block Cutpoint Combinators (`BlockCutInv`, `BlockCutEdge`,
   `BlockCutTable`):** Verify arbitrary multi-block CFGs by discharging one
   local obligation per active block (`LocalBlockEdgeVC`), composing sequential
   blocks (`blockCut_seq_compose`), diamond branch/joins
   (`blockCut_branch_join_compose`), and guard-with-early-return exits
   (`blockCut_early_return_compose`) linearly without path explosion, and
   connecting directly to `modular_block_cfg_sound`.
2. **Loop Cutpoint Combinators (`LoopCutSpec`):** Combine an inductive loop
   invariant `inv`, a strictly decreasing `rank` (or byte-credit measure
   `credit`), normal exit, and optional early-return guard to prove total
   termination with explicit CFG fuel bounds (`loopCut_sound`,
   `loopCut_early_return_sound`, `loopCut_byte_credit_sound`), bridged to
   `runWhileFlowSteps_cutpoint_sound` and `cfg_certificate_while_sound`.
3. **Profile v2 `SymTreeV2` Cutpoint Composition Bridge (`BlockCutV2`):**
   Provides `symCutConfig_of_cutList`, `blockCutV2_compose_sound`,
   `blockCutV2_byteCredit_compose_sound`, `symTreeV2_chain_cutBlocks`, and
   `symTreeV2_loopCut_compose` over `Trusted.MirSemantics.evalStepV2` and
   `Anneal.StepBound.V2Loop` without modifying `Anneal.MirSymExec.V2`.
-/

/-! ## 1. Multi-Block Cutpoint Combinators (`BlockCut`) -/

/-- Per-block cutpoint invariant map indexed by basic-block ID. -/
abbrev BlockCutInv (CfgState : Type) : Type := Nat → CfgState → Prop

/-- Declarative cutpoint edge specification from source block `src` to target
block `dst` guarded by `guard`. -/
structure BlockCutEdge (CfgState : Type) where
  src : Nat
  guard : CfgState → Prop
  dst : Nat

/-- Per-block slice of `LocalBlockVC` at a single basic block `bb`. Checking
`LocalBlockEdgeVC` once per active block yields $O(|B|)$ total proof work. -/
@[expose] def LocalBlockEdgeVC {CfgState Ret : Type}
    (stepBb : Nat → CfgState → BlockStepResult CfgState Ret)
    (inv : BlockCutInv CfgState) (post : Ret → Prop) (bb : Nat) : Prop :=
  ∀ st : CfgState,
    inv bb st →
    match stepBb bb st with
    | .fault => False
    | .ret v => post v
    | .jump nextBb st' => inv nextBb st'
    | .jumpWrapped wrapRet nextBb st' =>
      inv nextBb st' ∧
      (∀ v, post v →
        match wrapRet v with
        | some v' => post v'
        | none => False)
    | .convergedJump _ wrapRet nextBb st' =>
      inv nextBb st' ∧
      (∀ v, post v →
        match wrapRet v with
        | some v' => post v'
        | none => False)
    | .branchJump mergeRet thenBb elseBb st' =>
      inv thenBb st' ∧ inv elseBb st' ∧
      (∀ vt vf, post vt → post vf →
        match mergeRet vt vf with
        | some v => post v
        | none => False)

/-- Conjunction of `LocalBlockEdgeVC` over a finite list of active blocks
(`List.foldr`, zero `._unsafe_rec`). -/
@[expose] def AllBlocksEdgeVC {CfgState Ret : Type}
    (stepBb : Nat → CfgState → BlockStepResult CfgState Ret)
    (inv : BlockCutInv CfgState) (post : Ret → Prop)
    (blocks : List Nat) : Prop :=
  blocks.foldr
    (fun bb acc => LocalBlockEdgeVC stepBb inv post bb ∧ acc)
    True

/-- Extract `LocalBlockEdgeVC` for any member block of an `AllBlocksEdgeVC`
conjunction. -/
theorem localBlockEdgeVC_of_all {CfgState Ret : Type}
    {stepBb : Nat → CfgState → BlockStepResult CfgState Ret}
    {inv : BlockCutInv CfgState} {post : Ret → Prop} :
    ∀ {blocks : List Nat} {bb : Nat},
      AllBlocksEdgeVC stepBb inv post blocks →
      bb ∈ blocks →
      LocalBlockEdgeVC stepBb inv post bb
  | [], _, _, hMem => nomatch hMem
  | _ :: rest, bb, hAll, hMem => by
    cases hMem with
    | head => exact hAll.1
    | tail _ hTail => exact localBlockEdgeVC_of_all hAll.2 hTail

/-- Multi-block cutpoint table bundling a block stepper, per-block invariant
map, postcondition, active block roster, invariant closure over `activeBlocks`,
and one local verification condition per active block. -/
structure BlockCutTable (CfgState Ret : Type) where
  stepBb : Nat → CfgState → BlockStepResult CfgState Ret
  inv : BlockCutInv CfgState
  post : Ret → Prop
  activeBlocks : List Nat
  closed : ∀ bb st, inv bb st → bb ∈ activeBlocks
  localChecks : AllBlocksEdgeVC stepBb inv post activeBlocks

/-- Every `BlockCutTable` implies `LocalBlockVC` globally across all block
IDs. -/
theorem blockCutTable_localBlockVC {CfgState Ret : Type}
    (tbl : BlockCutTable CfgState Ret) :
    LocalBlockVC tbl.stepBb tbl.inv tbl.post := by
  intro bb st hInv
  have hMem : bb ∈ tbl.activeBlocks := tbl.closed bb st hInv
  exact localBlockEdgeVC_of_all tbl.localChecks hMem st hInv

/-- Compositional $O(|B|)$ soundness of `BlockCutTable`: checking each active
block locally once discharges `BlockCfgPartialSpec` for every fuel budget via
`modular_block_cfg_sound`. -/
theorem blockCut_compose_sound {CfgState Ret : Type}
    (tbl : BlockCutTable CfgState Ret) :
    ∀ (fuel : Nat) (bb : Nat) (st : CfgState),
      tbl.inv bb st →
      BlockCfgPartialSpec (runBlockCfg tbl.stepBb bb st fuel) tbl.post :=
  modular_block_cfg_sound tbl.stepBb tbl.inv tbl.post
    (blockCutTable_localBlockVC tbl)

/-- Sequential cutpoint composition (`blockCut_seq_compose`): if block `b1`
always jumps to `b2` establishing `inv b2 st'`, and `b2` satisfies its local
edge VC, then both `b1` and `b2` satisfy `LocalBlockEdgeVC`. -/
theorem blockCut_seq_compose {CfgState Ret : Type}
    {stepBb : Nat → CfgState → BlockStepResult CfgState Ret}
    {inv : BlockCutInv CfgState} {post : Ret → Prop} {b1 b2 : Nat}
    (hJump : ∀ st, inv b1 st →
      ∃ st', stepBb b1 st = .jump b2 st' ∧ inv b2 st')
    (hNext : LocalBlockEdgeVC stepBb inv post b2) :
    LocalBlockEdgeVC stepBb inv post b1 ∧
    LocalBlockEdgeVC stepBb inv post b2 := by
  refine ⟨?_, hNext⟩
  intro st hInv
  let ⟨st', hStep, hInv'⟩ := hJump st hInv
  rw [hStep]
  exact hInv'

/-- Two-stage concrete/abstract `runBlockCfg` step chaining: if block `b1`
jumps to `b2` in `st'`, one fuel unit advances `runBlockCfg` from `b1` to `b2`.
-/
theorem runBlockCfg_jump_step {CfgState Ret : Type}
    {stepBb : Nat → CfgState → BlockStepResult CfgState Ret}
    {b1 b2 fuel : Nat} {st st' : CfgState}
    (hJump : stepBb b1 st = .jump b2 st') :
    runBlockCfg stepBb b1 st (fuel + 1) = runBlockCfg stepBb b2 st' fuel := by
  rw [runBlockCfg_succ, hJump]

/-- Early-return / guard-block composition (`blockCut_early_return_compose`):
models parser length or header guards (`if len < k { return Err(...) }`) where
block `bGuard` either returns an early outcome satisfying `post` or jumps to
`bCont` satisfying `inv bCont st'`. -/
theorem blockCut_early_return_compose {CfgState Ret : Type}
    {stepBb : Nat → CfgState → BlockStepResult CfgState Ret}
    {inv : BlockCutInv CfgState} {post : Ret → Prop} {bGuard bCont : Nat}
    (hGuard : ∀ st, inv bGuard st →
      (∃ v, stepBb bGuard st = .ret v ∧ post v) ∨
      (∃ st', stepBb bGuard st = .jump bCont st' ∧ inv bCont st'))
    (hCont : LocalBlockEdgeVC stepBb inv post bCont) :
    LocalBlockEdgeVC stepBb inv post bGuard ∧
    LocalBlockEdgeVC stepBb inv post bCont := by
  refine ⟨?_, hCont⟩
  intro st hInv
  cases hGuard st hInv with
  | inl hRet =>
    let ⟨v, hStep, hPost⟩ := hRet
    rw [hStep]
    exact hPost
  | inr hJmp =>
    let ⟨st', hStep, hInv'⟩ := hJmp
    rw [hStep]
    exact hInv'

/-- Diamond branch-and-join cutpoint composition
(`blockCut_branch_join_compose`): verifies a branching block `bHead`, both arm
blocks `bThen` and `bElse` converging into `bJoin`, and `bJoin` itself in four
linear local obligations without duplicating `bJoin`'s tail. Supports concrete
jumps, early returns from either arm, and symbolic `.branchJump` merges. -/
theorem blockCut_branch_join_compose {CfgState Ret : Type}
    {stepBb : Nat → CfgState → BlockStepResult CfgState Ret}
    {inv : BlockCutInv CfgState} {post : Ret → Prop}
    {bHead bThen bElse bJoin : Nat}
    (hHead : ∀ st, inv bHead st →
      (∃ st', stepBb bHead st = .jump bThen st' ∧ inv bThen st') ∨
      (∃ st', stepBb bHead st = .jump bElse st' ∧ inv bElse st') ∨
      (∃ mergeRet st',
        stepBb bHead st = .branchJump mergeRet bThen bElse st' ∧
        inv bThen st' ∧ inv bElse st' ∧
        (∀ vt vf, post vt → post vf →
          match mergeRet vt vf with
          | some v => post v
          | none => False)))
    (hThen : ∀ st, inv bThen st →
      (∃ v, stepBb bThen st = .ret v ∧ post v) ∨
      (∃ st', stepBb bThen st = .jump bJoin st' ∧ inv bJoin st'))
    (hElse : ∀ st, inv bElse st →
      (∃ v, stepBb bElse st = .ret v ∧ post v) ∨
      (∃ st', stepBb bElse st = .jump bJoin st' ∧ inv bJoin st'))
    (hJoin : LocalBlockEdgeVC stepBb inv post bJoin) :
    LocalBlockEdgeVC stepBb inv post bHead ∧
    LocalBlockEdgeVC stepBb inv post bThen ∧
    LocalBlockEdgeVC stepBb inv post bElse ∧
    LocalBlockEdgeVC stepBb inv post bJoin := by
  have hHeadVC : LocalBlockEdgeVC stepBb inv post bHead := by
    intro st hInv
    cases hHead st hInv with
    | inl hT =>
      let ⟨st', hStep, hInv'⟩ := hT
      rw [hStep]; exact hInv'
    | inr hRest =>
      cases hRest with
      | inl hE =>
        let ⟨st', hStep, hInv'⟩ := hE
        rw [hStep]; exact hInv'
      | inr hSym =>
        let ⟨mergeRet, st', hStep, hIT, hIE, hMerge⟩ := hSym
        rw [hStep]; exact ⟨hIT, hIE, hMerge⟩
  have hThenVC : LocalBlockEdgeVC stepBb inv post bThen :=
    (blockCut_early_return_compose hThen hJoin).1
  have hElseVC : LocalBlockEdgeVC stepBb inv post bElse :=
    (blockCut_early_return_compose hElse hJoin).1
  exact ⟨hHeadVC, hThenVC, hElseVC, hJoin⟩

/-- Helper lemma for chaining `runBlockCfg` through a multi-step block path of
length `k` (`CfgReachesBb`). -/
inductive CfgReachesBb {CfgState Ret : Type}
    (stepBb : Nat → CfgState → BlockStepResult CfgState Ret) :
    Nat → Nat → CfgState → Nat → CfgState → Prop where
  | refl (bb : Nat) (st : CfgState) :
      CfgReachesBb stepBb 0 bb st bb st
  | jump {k bb mid tgt : Nat} {st stMid stEnd : CfgState} :
      stepBb bb st = .jump mid stMid →
      CfgReachesBb stepBb k mid stMid tgt stEnd →
      CfgReachesBb stepBb (k + 1) bb st tgt stEnd

/-- Exact `k`-step `CfgReachesBb` shifts `runBlockCfg` fuel by `k`. -/
theorem runBlockCfg_of_reachesBb {CfgState Ret : Type}
    {stepBb : Nat → CfgState → BlockStepResult CfgState Ret} :
    ∀ {k bb tgt fuel : Nat} {st stEnd : CfgState},
      CfgReachesBb stepBb k bb st tgt stEnd →
      runBlockCfg stepBb bb st (k + fuel) = runBlockCfg stepBb tgt stEnd fuel
  | 0, _, _, _, _, _, .refl _ _ => by rw [Nat.zero_add]
  | k' + 1, _, _, fuel, _, _, .jump hJmp hRest => by
    rw [Nat.succ_add, runBlockCfg_jump_step hJmp]
    exact runBlockCfg_of_reachesBb hRest

/-- Monotonicity of `runBlockCfg` on returning runs: if `runBlockCfg` returns
`v` within `fuel` steps, it returns `v` with any larger fuel `fuel' ≥ fuel`. -/
private theorem runBlockCfgLoop_ret_mono {CfgState Ret : Type}
    (stepBb : Nat → CfgState → BlockStepResult CfgState Ret) :
    ∀ (fuel fuel' wait bb : Nat) (st : CfgState) (v : Ret),
      fuel ≤ fuel' →
      runBlockCfgLoop stepBb fuel wait bb st = .ret v →
      runBlockCfgLoop stepBb fuel' wait bb st = .ret v
  | 0, _, _, _, _, _, _, hRet => nomatch hRet
  | _ + 1, 0, _, _, _, _, hLe, _ => nomatch hLe
  | f + 1, f' + 1, wait + 1, bb, st, v, hLe, hRet => by
    rw [runBlockCfgLoop_succ_wait] at hRet
    rw [runBlockCfgLoop_succ_wait]
    exact runBlockCfgLoop_ret_mono stepBb f f' wait bb st v
      (Nat.le_of_succ_le_succ hLe) hRet
  | f + 1, f' + 1, 0, bb, st, v, hLe, hRet => by
    have hLe' : f ≤ f' := Nat.le_of_succ_le_succ hLe
    change runBlockCfg stepBb bb st (f + 1) = .ret v at hRet
    change runBlockCfg stepBb bb st (f' + 1) = .ret v
    rw [runBlockCfg_succ] at hRet
    rw [runBlockCfg_succ]
    cases hStep : stepBb bb st with
    | fault => rw [hStep] at hRet; nomatch hRet
    | ret r => rw [hStep] at hRet; exact hRet
    | jump nextBb st' =>
      rw [hStep] at hRet
      exact runBlockCfgLoop_ret_mono stepBb f f' 0 nextBb st' v hLe' hRet
    | jumpWrapped wrapRet nextBb st' =>
      rw [hStep] at hRet
      dsimp only at hRet
      dsimp only
      cases hSub : runBlockCfg stepBb nextBb st' f with
      | diverged => rw [hSub] at hRet; nomatch hRet
      | fault => rw [hSub] at hRet; nomatch hRet
      | ret r =>
        rw [hSub] at hRet
        have hSub' := runBlockCfgLoop_ret_mono stepBb f f' 0 nextBb st' r hLe' hSub
        change runBlockCfg stepBb nextBb st' f' = .ret r at hSub'
        rw [hSub']
        exact hRet
    | convergedJump armSteps wrapRet nextBb st' =>
      rw [hStep] at hRet
      dsimp only at hRet
      dsimp only
      cases hSub : runBlockCfgLoop stepBb f armSteps nextBb st' with
      | diverged => rw [hSub] at hRet; nomatch hRet
      | fault => rw [hSub] at hRet; nomatch hRet
      | ret r =>
        rw [hSub] at hRet
        have hSub' := runBlockCfgLoop_ret_mono stepBb f f' armSteps nextBb st' r hLe' hSub
        rw [hSub']
        exact hRet
    | branchJump mergeRet thenBb elseBb st' =>
      rw [hStep] at hRet
      dsimp only at hRet
      dsimp only
      cases hT : runBlockCfg stepBb thenBb st' f with
      | diverged =>
        rw [hT] at hRet
        cases hF : runBlockCfg stepBb elseBb st' f with
        | ret _ | diverged | fault => rw [hF] at hRet; nomatch hRet
      | fault => rw [hT] at hRet; nomatch hRet
      | ret rt =>
        rw [hT] at hRet
        cases hF : runBlockCfg stepBb elseBb st' f with
        | diverged => rw [hF] at hRet; nomatch hRet
        | fault => rw [hF] at hRet; nomatch hRet
        | ret rf =>
          rw [hF] at hRet
          have hT' := runBlockCfgLoop_ret_mono stepBb f f' 0 thenBb st' rt hLe' hT
          have hF' := runBlockCfgLoop_ret_mono stepBb f f' 0 elseBb st' rf hLe' hF
          change runBlockCfg stepBb thenBb st' f' = .ret rt at hT'
          change runBlockCfg stepBb elseBb st' f' = .ret rf at hF'
          rw [hT', hF']
          exact hRet

/-- Monotonicity of `runBlockCfg` on returning runs. -/
theorem runBlockCfg_ret_mono {CfgState Ret : Type}
    {stepBb : Nat → CfgState → BlockStepResult CfgState Ret}
    {fuel fuel' bb : Nat} {st : CfgState} {v : Ret}
    (hLe : fuel ≤ fuel')
    (hRet : runBlockCfg stepBb bb st fuel = .ret v) :
    runBlockCfg stepBb bb st fuel' = .ret v :=
  runBlockCfgLoop_ret_mono stepBb fuel fuel' 0 bb st v hLe hRet

/-! ## 2. Loop Cutpoint Combinators (`LoopCut`) -/

/-- Specification of a loop cutpoint at header block `headerBb` with inductive
invariant `inv`, strictly decreasing measure `rank`, normal exit condition
`exitCond`, and return postcondition `post`. -/
structure LoopCutSpec (CfgState Ret : Type) where
  stepBb : Nat → CfgState → BlockStepResult CfgState Ret
  headerBb : Nat
  inv : CfgState → Prop
  rank : CfgState → Nat
  exitCond : CfgState → Prop
  post : Ret → Prop
  iterBound : Nat
  exitBound : Nat

private theorem loopCut_cap_aux {CfgState Ret : Type}
    (spec : LoopCutSpec CfgState Ret)
    (hExit : ∀ st, spec.inv st → spec.exitCond st →
      ∃ v, runBlockCfg spec.stepBb spec.headerBb st spec.exitBound = .ret v ∧
        spec.post v)
    (hBody : ∀ st, spec.inv st →
      spec.exitCond st ∨
      (∃ v, runBlockCfg spec.stepBb spec.headerBb st spec.exitBound = .ret v ∧
        spec.post v) ∨
      (∃ k st',
        k ≤ spec.iterBound ∧
        CfgReachesBb spec.stepBb k spec.headerBb st spec.headerBb st' ∧
        spec.inv st' ∧ spec.rank st' < spec.rank st)) :
    ∀ (cap : Nat) (st : CfgState),
      spec.inv st → spec.rank st ≤ cap →
      ∃ v,
        runBlockCfg spec.stepBb spec.headerBb st
          (cap * spec.iterBound + spec.exitBound) = .ret v ∧
        spec.post v
  | 0, st, hInv, hRank => by
    rw [Nat.zero_mul, Nat.zero_add]
    cases hBody st hInv with
    | inl hEx => exact hExit st hInv hEx
    | inr hRest =>
      cases hRest with
      | inl hEarly => exact hEarly
      | inr hIter =>
        let ⟨_, _, _, _, _, hLt⟩ := hIter
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hLt hRank))
  | cap + 1, st, hInv, hRank => by
    have hExitMono : spec.exitBound ≤ (cap + 1) * spec.iterBound + spec.exitBound :=
      Nat.le_add_left spec.exitBound ((cap + 1) * spec.iterBound)
    cases hBody st hInv with
    | inl hEx =>
      let ⟨v, hRet, hPost⟩ := hExit st hInv hEx
      exact ⟨v, runBlockCfg_ret_mono hExitMono hRet, hPost⟩
    | inr hRest =>
      cases hRest with
      | inl hEarly =>
        let ⟨v, hRet, hPost⟩ := hEarly
        exact ⟨v, runBlockCfg_ret_mono hExitMono hRet, hPost⟩
      | inr hIter =>
        let ⟨k, st', hkLe, hReach, hInv', hLt⟩ := hIter
        have hCap : spec.rank st' ≤ cap :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hRank)
        let ⟨v, hSubRet, hPost⟩ := loopCut_cap_aux spec hExit hBody cap st' hInv' hCap
        have hStepRet :
            runBlockCfg spec.stepBb spec.headerBb st
              (k + (cap * spec.iterBound + spec.exitBound)) = .ret v := by
          rw [runBlockCfg_of_reachesBb hReach]
          exact hSubRet
        have hFuelLe :
            k + (cap * spec.iterBound + spec.exitBound) ≤
              (cap + 1) * spec.iterBound + spec.exitBound := by
          have h1 := Nat.add_le_add_right hkLe (cap * spec.iterBound + spec.exitBound)
          have h2 : spec.iterBound + (cap * spec.iterBound + spec.exitBound) =
              (cap + 1) * spec.iterBound + spec.exitBound := by
            rw [Nat.succ_mul, Nat.add_comm (cap * spec.iterBound) spec.iterBound,
              Nat.add_assoc]
          rw [h2] at h1
          exact h1
        exact ⟨v, runBlockCfg_ret_mono hFuelLe hStepRet, hPost⟩

/-- Loop cutpoint termination with early-return support
(`loopCut_early_return_sound`): from any `spec.inv st`, either the normal exit
or an early return discharges `spec.post` within `spec.exitBound` CFG steps, or
the body advances in `k ≤ spec.iterBound` steps back to `spec.headerBb` with
strictly smaller `spec.rank`. Total CFG fuel is bounded by
`spec.rank st * spec.iterBound + spec.exitBound`. -/
theorem loopCut_early_return_sound {CfgState Ret : Type}
    (spec : LoopCutSpec CfgState Ret)
    (hExit : ∀ st, spec.inv st → spec.exitCond st →
      ∃ v, runBlockCfg spec.stepBb spec.headerBb st spec.exitBound = .ret v ∧
        spec.post v)
    (hBody : ∀ st, spec.inv st →
      spec.exitCond st ∨
      (∃ v, runBlockCfg spec.stepBb spec.headerBb st spec.exitBound = .ret v ∧
        spec.post v) ∨
      (∃ k st',
        k ≤ spec.iterBound ∧
        CfgReachesBb spec.stepBb k spec.headerBb st spec.headerBb st' ∧
        spec.inv st' ∧ spec.rank st' < spec.rank st)) :
    ∀ (st : CfgState), spec.inv st →
      ∃ v,
        runBlockCfg spec.stepBb spec.headerBb st
          (spec.rank st * spec.iterBound + spec.exitBound) = .ret v ∧
        spec.post v :=
  fun st hInv =>
    loopCut_cap_aux spec hExit hBody (spec.rank st) st hInv (Nat.le_refl _)

/-- Standard loop cutpoint termination (`loopCut_sound`) when the loop body
either exits via `exitCond` or decreases `rank` without mid-body early returns.
-/
theorem loopCut_sound {CfgState Ret : Type}
    (spec : LoopCutSpec CfgState Ret)
    (hExit : ∀ st, spec.inv st → spec.exitCond st →
      ∃ v, runBlockCfg spec.stepBb spec.headerBb st spec.exitBound = .ret v ∧
        spec.post v)
    (hStep : ∀ st, spec.inv st →
      spec.exitCond st ∨
      (∃ k st',
        k ≤ spec.iterBound ∧
        CfgReachesBb spec.stepBb k spec.headerBb st spec.headerBb st' ∧
        spec.inv st' ∧ spec.rank st' < spec.rank st)) :
    ∀ (st : CfgState), spec.inv st →
      ∃ v,
        runBlockCfg spec.stepBb spec.headerBb st
          (spec.rank st * spec.iterBound + spec.exitBound) = .ret v ∧
        spec.post v :=
  loopCut_early_return_sound spec hExit (fun st hInv =>
    match hStep st hInv with
    | Or.inl hEx => Or.inl hEx
    | Or.inr hIt => Or.inr (Or.inr hIt))

private theorem credit_step_bound_le (k m m' K C : Nat)
    (hLt : m' < m) (hk : k ≤ K * (m - m')) :
    k + (K * m' + C) ≤ K * m + C := by
  have h1 : k + (K * m' + C) ≤ K * (m - m') + (K * m' + C) :=
    Nat.add_le_add_right hk (K * m' + C)
  have h2 : K * (m - m') + (K * m' + C) = (K * (m - m') + K * m') + C := by
    rw [Nat.add_assoc]
  have h3 : K * (m - m') + K * m' = K * ((m - m') + m') := by
    rw [← Nat.mul_add]
  have h4 : (m - m') + m' = m := Nat.sub_add_cancel (Nat.le_of_lt hLt)
  rw [h2, h3, h4] at h1
  exact h1

private theorem loopCut_byte_credit_cap_aux {CfgState Ret : Type}
    (stepBb : Nat → CfgState → BlockStepResult CfgState Ret)
    (headerBb K C : Nat) (inv : CfgState → Prop) (credit : CfgState → Nat)
    (post : Ret → Prop)
    (hStep : ∀ st, inv st →
      (∃ v, runBlockCfg stepBb headerBb st C = .ret v ∧ post v) ∨
      (∃ k st',
        credit st' < credit st ∧
        k ≤ K * (credit st - credit st') ∧
        CfgReachesBb stepBb k headerBb st headerBb st' ∧
        inv st')) :
    ∀ (cap : Nat) (st : CfgState),
      inv st → credit st ≤ cap →
      ∃ v, runBlockCfg stepBb headerBb st (K * credit st + C) = .ret v ∧ post v
  | 0, st, hInv, hCred => by
    have h0 : credit st = 0 := Nat.eq_zero_of_le_zero hCred
    rw [h0, Nat.mul_zero, Nat.zero_add]
    cases hStep st hInv with
    | inl hRet => exact hRet
    | inr hIter =>
      let ⟨_, _, hLt, _, _, _⟩ := hIter
      rw [h0] at hLt
      exact False.elim (Nat.not_lt_zero _ hLt)
  | cap + 1, st, hInv, hCred => by
    cases hStep st hInv with
    | inl hRet =>
      let ⟨v, hRun, hPost⟩ := hRet
      exact ⟨v, runBlockCfg_ret_mono (Nat.le_add_left C (K * credit st)) hRun, hPost⟩
    | inr hIter =>
      let ⟨k, st', hLt, hkLe, hReach, hInv'⟩ := hIter
      have hCap : credit st' ≤ cap :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hCred)
      let ⟨v, hSubRet, hPost⟩ :=
        loopCut_byte_credit_cap_aux stepBb headerBb K C inv credit post hStep
          cap st' hInv' hCap
      have hRun :
          runBlockCfg stepBb headerBb st (k + (K * credit st' + C)) = .ret v := by
        rw [runBlockCfg_of_reachesBb hReach]
        exact hSubRet
      exact ⟨v,
        runBlockCfg_ret_mono
          (credit_step_bound_le k (credit st) (credit st') K C hLt hkLe) hRun,
        hPost⟩

/-- Byte-credit / progress-weighted loop cutpoint soundness
(`loopCut_byte_credit_sound`): when each iteration from `inv st` either exits
(or early-returns) within `C` CFG steps with `post v` or consumes
`credit st - credit st' > 0` credit in `k ≤ K * (credit st - credit st')` CFG
steps back to `headerBb`, total CFG execution returns a `post`-satisfying value
within `K * credit st + C` steps. -/
theorem loopCut_byte_credit_sound {CfgState Ret : Type}
    (stepBb : Nat → CfgState → BlockStepResult CfgState Ret)
    (headerBb K C : Nat) (inv : CfgState → Prop) (credit : CfgState → Nat)
    (post : Ret → Prop)
    (hStep : ∀ st, inv st →
      (∃ v, runBlockCfg stepBb headerBb st C = .ret v ∧ post v) ∨
      (∃ k st',
        credit st' < credit st ∧
        k ≤ K * (credit st - credit st') ∧
        CfgReachesBb stepBb k headerBb st headerBb st' ∧
        inv st')) :
    ∀ (st : CfgState), inv st →
      ∃ v, runBlockCfg stepBb headerBb st (K * credit st + C) = .ret v ∧ post v :=
  fun st hInv =>
    loopCut_byte_credit_cap_aux stepBb headerBb K C inv credit post hStep
      (credit st) st hInv (Nat.le_refl _)

/-- Direct bridge to `Anneal.PureLift.BlockCfg.runWhileFlowSteps_cutpoint_sound`
and `cfg_certificate_while_sound`: a `FlowPlan` while-loop with inductive
invariant `Inv` and decreasing `rank` terminates in `runWhileFlowSteps`, and
its 3-block CFG returns a `PostRet`-satisfying `FuncOut` within
`2 * rank s + 2` basic-block transitions. -/
theorem loopCut_whileFlow_sound {Val : Type} (alg : ValAlgebra Val)
    (cond : RvalOp Val) (body : FlowPlan Val) (retExpr : RvalOp Val)
    (Inv : SymState Val → Prop) (rank : SymState Val → Nat)
    (PostRet : FuncOut Val → Prop)
    (hStep : ∀ s, Inv s →
      Exists fun cv => evalRval alg cond s = some cv ∧
        (alg.asBool cv = some false ∨
         (alg.asBool cv = some true ∧
          Exists fun s' =>
            evalPlan alg body s = .ok (.continuing s') ∧
            Inv s' ∧ rank s' < rank s)))
    (hExitRet : ∀ sFinal, Inv sFinal →
      (Exists fun cv =>
        evalRval alg cond sFinal = some cv ∧ alg.asBool cv = some false) →
      stateCleanAtReturn sFinal = true ∧
      Exists fun retVal =>
        evalRval alg retExpr sFinal = some retVal ∧
        handleFreeOut alg ⟨retVal, collectRootMutVals sFinal.loans⟩ = true ∧
        PostRet ⟨retVal, collectRootMutVals sFinal.loans⟩) :
    ∀ (s : SymState Val), Inv s →
      Exists fun out =>
        runBlockCfg
          (stepBasicBlock alg
            [⟨.skip, .branch cond 1 2⟩,
             ⟨body, .goto 0⟩,
             ⟨.skip, .ret retExpr⟩])
          0 s (2 * rank s + 2) = .ret out ∧
        PostRet out := by
  intro s hInv
  let ⟨sFinal, hWhile, hInvF, hCondF⟩ :=
    runWhileFlowSteps_cutpoint_sound alg cond (evalPlan alg body) Inv rank hStep
      (rank s) s hInv (Nat.le_refl _)
  let ⟨hClean, retVal, hRet, hFree, hPost⟩ := hExitRet sFinal hInvF hCondF
  have hCfg :=
    cfg_certificate_while_sound alg cond body retExpr (rank s) s sFinal retVal
      hWhile hClean hRet hFree
  exact ⟨⟨retVal, collectRootMutVals sFinal.loans⟩, hCfg, hPost⟩

/-- `MirBridge` specialization of `loopCut_whileFlow_sound` over
`Anneal.PureLift.mirValAlg`, proving both termination with `PostRet` and
handle-freedom (`handleFreeOut mirValAlg out = true`). -/
theorem loopCut_mirValAlg_sound
    (cond : RvalOp Trusted.MirSemantics.Val)
    (body : FlowPlan Trusted.MirSemantics.Val)
    (retExpr : RvalOp Trusted.MirSemantics.Val)
    (Inv : SymState Trusted.MirSemantics.Val → Prop)
    (rank : SymState Trusted.MirSemantics.Val → Nat)
    (PostRet : FuncOut Trusted.MirSemantics.Val → Prop)
    (hStep : ∀ s, Inv s →
      Exists fun cv => evalRval mirValAlg cond s = some cv ∧
        (mirValAlg.asBool cv = some false ∨
         (mirValAlg.asBool cv = some true ∧
          Exists fun s' =>
            evalPlan mirValAlg body s = .ok (.continuing s') ∧
            Inv s' ∧ rank s' < rank s)))
    (hExitRet : ∀ sFinal, Inv sFinal →
      (Exists fun cv =>
        evalRval mirValAlg cond sFinal = some cv ∧
        mirValAlg.asBool cv = some false) →
      stateCleanAtReturn sFinal = true ∧
      Exists fun retVal =>
        evalRval mirValAlg retExpr sFinal = some retVal ∧
        handleFreeOut mirValAlg ⟨retVal, collectRootMutVals sFinal.loans⟩ = true ∧
        PostRet ⟨retVal, collectRootMutVals sFinal.loans⟩) :
    ∀ (s : SymState Trusted.MirSemantics.Val), Inv s →
      Exists fun out =>
        runBlockCfg
          (stepBasicBlock mirValAlg
            [⟨.skip, .branch cond 1 2⟩,
             ⟨body, .goto 0⟩,
             ⟨.skip, .ret retExpr⟩])
          0 s (2 * rank s + 2) = .ret out ∧
        handleFreeOut mirValAlg out = true ∧
        PostRet out := by
  intro s hInv
  let ⟨out, hRun, hPost⟩ :=
    loopCut_whileFlow_sound mirValAlg cond body retExpr Inv rank PostRet
      hStep hExitRet s hInv
  exact ⟨out, hRun,
    runBlockCfg_stepBasicBlock_handleFree mirValAlg _ _ _ _ _ hRun, hPost⟩

/-- Combine a `BlockCutTable` (partial correctness via
`modular_block_cfg_sound` at all fuels) with a `LoopCut` prefix-to-header run
reaching `.ret v` at a concrete fuel budget. -/
theorem loopCut_modular_cfg_sound {CfgState Ret : Type}
    (tbl : BlockCutTable CfgState Ret)
    (entryBb headerBb prefixSteps : Nat)
    (st0 stHeader : CfgState)
    (spec : LoopCutSpec CfgState Ret)
    (hStepEq : spec.stepBb = tbl.stepBb)
    (hHdrEq : spec.headerBb = headerBb)
    (hPostEq : spec.post = tbl.post)
    (hEntryInv : tbl.inv entryBb st0)
    (hPrefix : CfgReachesBb tbl.stepBb prefixSteps entryBb st0 headerBb stHeader)
    (hHdrInv : spec.inv stHeader)
    (hExit : ∀ st, spec.inv st → spec.exitCond st →
      ∃ v, runBlockCfg spec.stepBb spec.headerBb st spec.exitBound = .ret v ∧
        spec.post v)
    (hBody : ∀ st, spec.inv st →
      spec.exitCond st ∨
      (∃ v, runBlockCfg spec.stepBb spec.headerBb st spec.exitBound = .ret v ∧
        spec.post v) ∨
      (∃ k st',
        k ≤ spec.iterBound ∧
        CfgReachesBb spec.stepBb k spec.headerBb st spec.headerBb st' ∧
        spec.inv st' ∧ spec.rank st' < spec.rank st)) :
    (∀ fuel, BlockCfgPartialSpec (runBlockCfg tbl.stepBb entryBb st0 fuel) tbl.post) ∧
    (∃ v,
      runBlockCfg tbl.stepBb entryBb st0
        (prefixSteps + (spec.rank stHeader * spec.iterBound + spec.exitBound)) =
        .ret v ∧
      tbl.post v) := by
  refine ⟨fun fuel => blockCut_compose_sound tbl fuel entryBb st0 hEntryInv, ?_⟩
  let ⟨v, hLoopRet, hPost⟩ :=
    loopCut_early_return_sound spec hExit hBody stHeader hHdrInv
  rw [hStepEq, hHdrEq] at hLoopRet
  rw [hPostEq] at hPost
  refine ⟨v, ?_, hPost⟩
  rw [runBlockCfg_of_reachesBb hPrefix]
  exact hLoopRet

/-! ## 3. Profile v2 `SymTreeV2` Cutpoint Composition Bridge (`BlockCutV2`) -/

/-- Build a `SymCutConfigV2` pausing symbolic execution at the listed block
cutpoints and optional callee cutpoints. -/
@[expose] def symCutConfig_of_cutList
    (cutBlocks : List Trusted.MirAst.BasicBlockId)
    (cutCalls : List Trusted.MirAst.DefId := []) :
    Anneal.MirSymExec.V2.SymCutConfigV2 :=
  ⟨cutBlocks, cutCalls⟩

/-- Lift any quantitative `Anneal.StepBound.ReachesDoneWithinV2` witness to
`Anneal.MirWp.RunsV2` for seamless composition with `symExecTreeV2_sound`. -/
theorem runsV2_of_reachesDoneWithinV2 {p : Trusted.MirAst.Program}
    {post : Trusted.MirSemantics.TerminalOut → Prop}
    {bound : Nat} {s : Trusted.MirSemantics.State}
    (h : Anneal.StepBound.ReachesDoneWithinV2 p post bound s) :
    Anneal.MirWp.RunsV2 p post s :=
  ⟨bound, Anneal.StepBound.reachesDoneWithinV2_iff_execStateV2.mp h⟩

/-- Multi-block cutpoint descriptor for Profile v2 `evalStepV2` with per-block
invariant `inv`, decreasing cutpoint `rank`, and bounded inter-cutpoint
stepping. -/
structure BlockCutV2 (p : Trusted.MirAst.Program)
    (post : Trusted.MirSemantics.TerminalOut → Prop) where
  inv : Trusted.MirAst.BasicBlockId → Trusted.MirSemantics.State → Prop
  rank : Trusted.MirSemantics.State → Nat
  bodyBound : Nat
  exitBound : Nat
  stepOk :
    ∀ (bb : Trusted.MirAst.BasicBlockId) (s : Trusted.MirSemantics.State),
      inv bb s →
      Anneal.StepBound.ReachesDoneWithinV2 p post exitBound s ∨
      Anneal.StepBound.BoundedReachV2 p
        (fun s' => (∃ bb', inv bb' s') ∧ rank s' < rank s)
        bodyBound s

/-- Compositional soundness for `BlockCutV2`: discharges both
`ReachesDoneWithinV2` (via `Anneal.StepBound.v2_loop_rank_const_bound`) and
`RunsV2` from any cutpoint `(bb, s)` satisfying `cut.inv bb s`. -/
theorem blockCutV2_compose_sound {p : Trusted.MirAst.Program}
    {post : Trusted.MirSemantics.TerminalOut → Prop}
    (cut : BlockCutV2 p post)
    {bb : Trusted.MirAst.BasicBlockId} {s : Trusted.MirSemantics.State}
    (hInv : cut.inv bb s) :
    Anneal.StepBound.ReachesDoneWithinV2 p post
      (cut.rank s * cut.bodyBound + cut.exitBound) s ∧
    Anneal.MirWp.RunsV2 p post s := by
  have hReach :
      Anneal.StepBound.ReachesDoneWithinV2 p post
        (cut.rank s * cut.bodyBound + cut.exitBound) s :=
    Anneal.StepBound.v2_loop_rank_const_bound
      (fun st => ∃ b, cut.inv b st) cut.rank cut.bodyBound cut.exitBound
      (fun st ⟨b, hb⟩ => cut.stepOk b st hb) s ⟨bb, hInv⟩
  exact ⟨hReach, runsV2_of_reachesDoneWithinV2 hReach⟩

/-- Byte-credit multi-block cutpoint soundness for Profile v2 `evalStepV2`,
discharging `ReachesDoneWithinV2` (with linear `K * m + C` bound via
`Anneal.StepBound.v2_loop_byte_credit`) and `RunsV2`. -/
theorem blockCutV2_byteCredit_compose_sound {p : Trusted.MirAst.Program}
    {post : Trusted.MirSemantics.TerminalOut → Prop}
    (inv : Nat → Trusted.MirAst.BasicBlockId → Trusted.MirSemantics.State → Prop)
    (K C : Nat)
    (hExit : ∀ bb s, inv 0 bb s →
      Anneal.StepBound.ReachesDoneWithinV2 p post C s)
    (hStep : ∀ m bb s, 0 < m → inv m bb s →
      Anneal.StepBound.ReachesDoneWithinV2 p post C s ∨
      ∃ m' k bb' s',
        m' < m ∧ k ≤ K * (m - m') ∧
        Anneal.StepBound.StepsToV2 p k s s' ∧
        inv m' bb' s')
    {m : Nat} {bb : Trusted.MirAst.BasicBlockId}
    {s : Trusted.MirSemantics.State}
    (hInv : inv m bb s) :
    Anneal.StepBound.ReachesDoneWithinV2 p post (K * m + C) s ∧
    Anneal.MirWp.RunsV2 p post s := by
  have hReach : Anneal.StepBound.ReachesDoneWithinV2 p post (K * m + C) s :=
    Anneal.StepBound.v2_loop_byte_credit
      (fun n st => ∃ b, inv n b st) K C
      (fun st ⟨b, hb⟩ => hExit b st hb)
      (fun n st hPos ⟨b, hb⟩ =>
        match hStep n b st hPos hb with
        | Or.inl hDone => Or.inl hDone
        | Or.inr ⟨m', k, bb', s', hLt, hk, hSteps, hInv'⟩ =>
          Or.inr ⟨m', k, s', hLt, hk, hSteps, ⟨bb', hInv'⟩⟩)
      m s ⟨bb, hInv⟩
  exact ⟨hReach, runsV2_of_reachesDoneWithinV2 hReach⟩

/-- Composes a `symExecTreeV2` entry symbolic tree (pausing at declared
`cutBlocks`) with a `BlockCutV2` cutpoint handler, discharging `WellFormedV2`,
exact `BehaviorV2`, and `SatisfiesPostV2` via `symExecV2_exact_of_tree` without
modifying `Anneal.MirSymExec.V2`. -/
theorem symTreeV2_loopCut_compose {p : Trusted.MirAst.Program}
    {defId : Trusted.MirAst.DefId} {body : Trusted.MirAst.Body}
    {q : Trusted.MirSemantics.Query}
    {cutBlocks : List Trusted.MirAst.BasicBlockId}
    {fuel : Nat} {tree : Anneal.MirSymExec.V2.SymTreeV2}
    {out : Trusted.MirSemantics.TerminalOut}
    (cut : BlockCutV2 (Trusted.MirSemantics.entryProgForBody p defId) (fun o => o = out))
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : Trusted.MirSemantics.BodyStaticAdmittedV2 p body = true)
    (hValid : Trusted.MirSemantics.ValidEntryArgsV2 body q)
    (hNoRaw : Trusted.MirSemantics.tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExec : Anneal.MirSymExec.V2.symExecTreeV2 body
      (symCutConfig_of_cutList cutBlocks) fuel
      (Anneal.MirSymExec.V2.initSymFrameV2 defId body) [] = .ok tree)
    (hHolds : Anneal.MirSymExec.V2.SymTreeHoldsV2
      (Trusted.MirSemantics.entryProgForBody p defId) q (fun o => o = out)
      (fun bb fr =>
        cut.inv bb
          (Anneal.MirWp.stateV2 fr q.callerMem
            (Trusted.MirSemantics.entryMemoryWithCaller q.callerMem)))
      (fun _ _ _ _ _ => False) tree) :
    Trusted.MirSemantics.WellFormedV2
      (Trusted.MirSemantics.entryProgForBody p defId) q ∧
    Trusted.MirSemantics.BehaviorV2
      (Trusted.MirSemantics.entryProgForBody p defId) q out ∧
    Trusted.MirSemantics.SatisfiesPostV2
      (Trusted.MirSemantics.entryProgForBody p defId) q (fun o => o = out) :=
  Anneal.MirSymExec.V2.symExecV2_exact_of_tree
    hBody hAdm hValid hNoRaw hArgLen hExec
    (fun _ _ hInv => (blockCutV2_compose_sound cut hInv).2)
    (fun _ _ _ _ _ h => False.elim h)
    hHolds

/-- Chains two `symExecTreeV2` symbolic executions across a cutpoint block
`cutBb`: an entry symbolic tree pausing at `cutBlocks := [cutBb]` and a
continuation symbolic tree resuming from a symbolic frame at `cutBb` (with
empty cutpoints or a further cutpoint handler). Discharges `RunsV2`
compositionally without flattening both stages into one monolithic tree. -/
theorem symTreeV2_chain_cutBlocks {p : Trusted.MirAst.Program}
    {defId : Trusted.MirAst.DefId} {body : Trusted.MirAst.Body}
    {q : Trusted.MirSemantics.Query}
    {post : Trusted.MirSemantics.TerminalOut → Prop}
    {fuel1 fuel2 : Nat} {cutBb : Trusted.MirAst.BasicBlockId}
    {cutFrame : Anneal.MirSymExec.V2.SymFrameV2}
    {tree1 tree2 : Anneal.MirSymExec.V2.SymTreeV2}
    {onCutBlock2 :
      Trusted.MirAst.BasicBlockId → Trusted.MirSemantics.FrameState → Prop}
    (hCM : Trusted.MirSemantics.validCallerMemory q.callerMem = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hCutDef : cutFrame.defId = defId)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExec1 : Anneal.MirSymExec.V2.symExecTreeV2 body
      (symCutConfig_of_cutList [cutBb]) fuel1
      (Anneal.MirSymExec.V2.initSymFrameV2 defId body) [] = .ok tree1)
    (hExec2 : Anneal.MirSymExec.V2.symExecTreeV2 body
      Anneal.MirSymExec.V2.SymCutConfigV2.empty fuel2 cutFrame [] = .ok tree2)
    (hCutConc : ∃ lsCut,
      Anneal.MirSymExec.V2.concretizeLocalsV2 q.args cutFrame.locals =
        some lsCut)
    (hHolds1 : Anneal.MirSymExec.V2.SymTreeHoldsV2 p q post
      (fun bb fr =>
        bb = cutBb ∧ cutFrame.concretize q.args = some fr)
      (fun _ _ _ _ _ => False) tree1)
    (hHolds2 : Anneal.MirSymExec.V2.SymTreeHoldsV2 p q post
      onCutBlock2 (fun _ _ _ _ _ => False) tree2)
    (hCut2 : ∀ bb fr, onCutBlock2 bb fr →
      Anneal.MirWp.RunsV2 p post
        (Anneal.MirWp.stateV2 fr q.callerMem
          (Trusted.MirSemantics.entryMemoryWithCaller q.callerMem))) :
    Anneal.MirWp.RunsV2 p post
      (Anneal.MirWp.stateV2
        (Anneal.MirWp.frameV2 defId 0 0
          (Trusted.MirSemantics.initLocalsLoop body q.args 0 body.locals))
        q.callerMem
        (Trusted.MirSemantics.entryMemoryWithCaller q.callerMem)) := by
  have hConc0 := Anneal.MirSymExec.V2.initSymFrameV2_concretize
    (defId := defId) hArgLen
  refine Anneal.MirSymExec.V2.symExecTreeV2_sound hCM ?_
    (fun _ _ _ _ _ h => False.elim h) hBody hConc0 hExec1 hHolds1
  intro _ fr ⟨_, hFrEq⟩
  let ⟨lsCut, hLsCut⟩ := hCutConc
  dsimp only [Anneal.MirSymExec.V2.SymFrameV2.concretize] at hFrEq
  rw [hLsCut] at hFrEq
  injection hFrEq with hEq
  rw [← hEq]
  have hBodyCut : Trusted.MirSemantics.getElem? p.bodies cutFrame.defId = some body := by
    rw [hCutDef]; exact hBody
  exact Anneal.MirSymExec.V2.symExecTreeV2_sound hCM hCut2
    (fun _ _ _ _ _ h => False.elim h) hBodyCut hLsCut hExec2 hHolds2

end Anneal.PureLift

end
