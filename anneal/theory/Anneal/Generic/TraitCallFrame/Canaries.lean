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
public import Init.Data.Nat.Div.Basic
public import Init.Data.Int.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Step
public import Anneal.InitLemmas
public import Anneal.Generic.MemFrameExt
public import Anneal.Generic.TraitCallFrame
public import Anneal.Generic.FuelCut

@[expose] public section

/-!
# Open-Generic Trait-Call Framing & Fuel-Cut Canaries
(`Anneal.Generic.TraitCallFrame.Canaries`)

Positive and negative kernel-checked canaries (`0` `._unsafe_rec`, `0`
`sorryAx`, axioms `⊆ [propext]`) exercising
`Anneal.Generic.MemFrameExt`, `Anneal.Generic.TraitCallFrame`, and
`Anneal.Generic.FuelCut`:

1. **Positive Arity-Generic Framing Canaries:**
   - `[&P]` unary shared open reference across stack local promotion,
     `evalOpenRefReborrow`, read-only trait-call merge, and fresh `StorageDead`.
   - `[&P, u64, usize, usize, usize]` 5-argument mixed open-reference + scalar
     signature discharged by the same list-generic theorems with zero per-arity
     duplication (plus aliasing `[&P, &P]` shared references).
   - `[&mut H, &[u8]]` mutable-head + shared-slice signature with arbitrary
     window write-back preserving unprojected caller allocations and post-call
     validity of both `&mut H` and `&[u8]`.
2. **Synthetic Loop & Overflow-Check Insertion Canary (`ZcScanStep`):**
   - Defines a hand-written abstract 8-constructor state machine
     (`ZcScanState` / `ZcScanStep`, not captured `zerocopy` MIR or any
     production `zerocopy` item) with a read-only
     `[sharedParamRef, closedSliceRef, closedScalar]` call transition leaving
     projected caller memory unchanged (`callCm → callCm`), and proves identical
     `UniformWpWithinFuel` / `TerminatesWithinFuel` loop specifications whether
     `subWithOverflow` + `assert(!ovf)` guard steps are absent or inserted.
3. **Negative Non-Vacuity Canaries:**
   - Rejects aliasing `[&mut H, &[u8]]`, flags `UnsafeCell` vs. read-only
     overlap, rejects read-only span mutation and out-of-window `&mut H`
     mutation in `mergeTraitCallMem`, refutes `MemFrameExt` on kept mutations
     or deallocations, and refutes non-aborting termination on unsigned
     `subWithOverflow` underflow.
-/

namespace Anneal.Generic.TraitCallFrame.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.Generic

/-! ## 1. Shared Test Fixtures -/

noncomputable def sampleInitBytes (n : Nat) (fill : UInt8) : List AllocByte :=
  List.replicate n (.init fill none)

noncomputable def callerParamAlloc : Allocation :=
  { allocId := 10
  , alignLog2 := 3
  , mutability := .shared
  , bytes := sampleInitBytes 16 0xAA
  , live := true }

noncomputable def callerSliceAlloc : Allocation :=
  { allocId := 11
  , alignLog2 := 0
  , mutability := .shared
  , bytes := sampleInitBytes 32 0x55
  , live := true }

noncomputable def callerHasherAlloc : Allocation :=
  { allocId := 12
  , alignLog2 := 3
  , mutability := .mut
  , bytes := sampleInitBytes 24 0x11
  , live := true }

noncomputable def callerUnprojectedAlloc : Allocation :=
  { allocId := 13
  , alignLog2 := 2
  , mutability := .mut
  , bytes := sampleInitBytes 8 0xEE
  , live := true }

noncomputable def demoCallerMem : CallerMemory :=
  ⟨[callerParamAlloc, callerSliceAlloc, callerHasherAlloc,
    callerUnprojectedAlloc]⟩

theorem demoCallerMem_valid : validCallerMemory demoCallerMem = true := rfl

noncomputable def ptrParamP : PtrVal := ⟨some 10, 0, .isize⟩
noncomputable def ptrSliceB : PtrVal := ⟨some 11, 4, .isize⟩
noncomputable def ptrMutH : PtrVal := ⟨some 12, 8, .isize⟩

/-! ## 2. Positive Canaries: `[&P]`, `[&P, u64, usize, usize, usize]`, &
`[&mut H, &[u8]]` -/

/-- Positive Canary 1: `[&P]` unary shared open trait call composed with local
stack promotion (`promoteStackBytes`), open reborrow (`evalOpenRefReborrow`),
read-only `mergeTraitCallMem` identity, and fresh `StorageDead`
(`deallocateLocal`), preserving `MemFrameExt (keepBelow m₀.nextAllocId)` and
caller memory end-to-end. -/
theorem canary_unary_shared_ref_frame_lifecycle :
    let m₀ := entryMemoryWithCaller demoCallerMem
    let (m₁, placeTmp) := promoteStackBytes m₀ 3 (sampleInitBytes 8 0x01)
    let ds1 : List OpenCallArgDesc :=
      [.sharedParamRef 16 3 false ptrParamP]
    let spans := descListSpans ds1
    let callCm := projectTraitCallMem m₁ spans
    let retLen : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 64⟩
    evalOpenRefReborrow m₁ false 16 3 (.ptr ptrParamP) =
      .ok (.ptr ptrParamP) ∧
      extractDescListSpans m₁ ds1 = .ok spans ∧
      openTraitSpansCompatible spans = true ∧
      openTraitSpansHasWrRoOverlap spans = false ∧
      findAllocation 13 callCm.allocations = none ∧
      mergeTraitCallMem m₁ spans callCm callCm retLen =
        .ok (m₁, callCm, retLen) ∧
      ∃ m₂,
        deallocateLocal m₁ (.indirect placeTmp) = .ok m₂ ∧
        MemFrameExt (keepBelow m₀.nextAllocId) m₀ m₂ ∧
        extractCallerMemory demoCallerMem m₂ = demoCallerMem ∧
        descListValidInMem m₂ ds1 = true := by
  intro m₀
  have hCan₀ : CanonicalMem m₀ :=
    canonicalMem_entryMemoryWithCaller demoCallerMem_valid
  have ⟨hPlace, hExt₀₁, _⟩ :=
    promoteStackBytes_memFrameExt (keepBelow m₀.nextAllocId)
      (alignLog2 := 3) (bs := sampleInitBytes 8 0x01)
      hCan₀ ((nat_blt_iff _ _).mp rfl) (by decide)
  let m₁ := (promoteStackBytes m₀ 3 (sampleInitBytes 8 0x01)).1
  let placeTmp := (promoteStackBytes m₀ 3 (sampleInitBytes 8 0x01)).2
  let ds1 : List OpenCallArgDesc := [.sharedParamRef 16 3 false ptrParamP]
  have hValidP₀ : SizedRefValidInMem m₀ false 16 3 (.ptr ptrParamP) = true :=
    rfl
  have hKeepP :
      ∀ p aid, Val.ptr ptrParamP = .ptr p → p.allocId = some aid →
        keepBelow m₀.nextAllocId aid = true := by
    intro p aid hEq hAid
    injection hEq with hp
    subst hp
    change ptrParamP.allocId = some aid at hAid
    dsimp only [ptrParamP] at hAid
    injection hAid with hId
    subst hId
    rfl
  have ⟨hReb, hValidP₁⟩ :=
    evalOpenRefReborrow_ok_of_memFrameExt hExt₀₁ hKeepP (fun h => h) hValidP₀
  have hValidDs1 : descListValidInMem m₁ ds1 = true := by
    dsimp only [ds1, m₁, descListValidInMem, OpenCallArgDesc.validInMem]
    rw [hValidP₁]
    rfl
  have hExtract := extractDescListSpans_eq_of_valid hValidDs1
  have ⟨hCompat, hWrRo⟩ := descList_readOnly_compatible (ds := ds1) rfl
  have hHide13 :
      findAllocation 13
        (projectTraitCallMem m₁ (descListSpans ds1)).allocations = none :=
    findAllocation_projectTraitCallMem_none rfl
  have ⟨hMerge, _, _⟩ :=
    mergeTraitCallMem_unchanged_of_descList
      (.scalar ⟨.isize, false, BitVec.ofNat 128 64⟩) hExt₀₁.canonRight
      hValidDs1
  let m₂ : MemoryState :=
    { m₁ with
      allocations :=
        replaceAllocation
          { allocId := m₀.nextAllocId
          , alignLog2 := 3
          , mutability := .mut
          , bytes := sampleInitBytes 8 0x01
          , live := false }
          m₁.allocations }
  have hDealloc : deallocateLocal m₁ (.indirect placeTmp) = .ok m₂ := rfl
  have hFreshTmp : m₀.nextAllocId ≤ placeTmp.allocId := by
    dsimp only [placeTmp]
    rw [hPlace]
    exact Nat.le_refl m₀.nextAllocId
  have hExt₁₂ : MemFrameExt (keepBelow m₀.nextAllocId) m₁ m₂ :=
    deallocateLocal_fresh_memFrameExt hExt₀₁.canonRight hFreshTmp hDealloc
  have hExt₀₂ : MemFrameExt (keepBelow m₀.nextAllocId) m₀ m₂ :=
    hExt₀₁.trans hExt₁₂
  have hKeptDemo :
      ∀ a, a ∈ demoCallerMem.allocations →
        keepBelow m₀.nextAllocId a.allocId = true ∧
          (findAllocation a.allocId m₀.allocations).isSome = true := by
    intro a ha
    cases ha with
    | head _ => exact ⟨rfl, rfl⟩
    | tail _ h1 =>
      cases h1 with
      | head _ => exact ⟨rfl, rfl⟩
      | tail _ h2 =>
        cases h2 with
        | head _ => exact ⟨rfl, rfl⟩
        | tail _ h3 =>
          cases h3 with
          | head _ => exact ⟨rfl, rfl⟩
          | tail _ h4 => nomatch h4
  have hExtractCm :
      extractCallerMemory demoCallerMem m₂ = demoCallerMem := by
    have hEq₀ : extractCallerMemory demoCallerMem m₀ = demoCallerMem := rfl
    rw [hExt₀₂.extractCallerMemory_eq hKeptDemo, hEq₀]
  have hValidDs2 : descListValidInMem m₂ ds1 = true :=
    descListValidInMem_mono_memFrameExt hExt₁₂
      (fun aid hIn => by
        cases hIn with
        | head _ => rfl
        | tail _ ht => nomatch ht)
      hValidDs1
  exact ⟨hReb, hExtract, hCompat, hWrRo, hHide13, hMerge,
         m₂, hDealloc, hExt₀₂, hExtractCm, hValidDs2⟩

/-- Positive Canary 2: 5-argument signature `[&P, u64, usize, usize, usize]`
and aliasing shared `[&P, &P]` discharged directly via the list-generic
framing theorems with zero per-arity proof duplication. -/
theorem canary_five_arg_and_aliasing_shared_signatures :
    let m₀ := entryMemoryWithCaller demoCallerMem
    let ds5 : List OpenCallArgDesc :=
      [ .sharedParamRef 16 3 false ptrParamP
      , .closedScalar (.int .i64 false)
          (.scalar ⟨.i64, false, BitVec.ofNat 128 7⟩)
      , .closedScalar (.int .isize false)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩)
      , .closedScalar (.int .isize false)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 512⟩)
      , .closedScalar (.int .isize false)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 1024⟩) ]
    let dsAlias : List OpenCallArgDesc :=
      [ .sharedParamRef 16 3 false ptrParamP
      , .sharedParamRef 8 3 false ptrParamP ]
    extractDescListSpans m₀ ds5 = .ok (descListSpans ds5) ∧
      openTraitSpansCompatible (descListSpans ds5) = true ∧
      openTraitSpansHasWrRoOverlap (descListSpans ds5) = false ∧
      mergeTraitCallMem m₀ (descListSpans ds5)
          (projectTraitCallMem m₀ (descListSpans ds5))
          (projectTraitCallMem m₀ (descListSpans ds5)) .unit =
        .ok (m₀, projectTraitCallMem m₀ (descListSpans ds5), .unit) ∧
      openTraitSpansCompatible (descListSpans dsAlias) = true ∧
      mergeTraitCallMem m₀ (descListSpans dsAlias)
          (projectTraitCallMem m₀ (descListSpans dsAlias))
          (projectTraitCallMem m₀ (descListSpans dsAlias)) .unit =
        .ok (m₀, projectTraitCallMem m₀ (descListSpans dsAlias), .unit) := by
  intro m₀ ds5 dsAlias
  have hCan₀ : CanonicalMem m₀ :=
    canonicalMem_entryMemoryWithCaller demoCallerMem_valid
  have hValid5 : descListValidInMem m₀ ds5 = true := rfl
  have hValidAlias : descListValidInMem m₀ dsAlias = true := rfl
  have ⟨hCompat5, hWrRo5⟩ := descList_readOnly_compatible (ds := ds5) rfl
  have ⟨hCompatAl, _⟩ := descList_readOnly_compatible (ds := dsAlias) rfl
  exact ⟨extractDescListSpans_eq_of_valid hValid5,
         hCompat5, hWrRo5,
         (mergeTraitCallMem_unchanged_of_descList .unit hCan₀ hValid5).1,
         hCompatAl,
         (mergeTraitCallMem_unchanged_of_descList .unit hCan₀ hValidAlias).1⟩

/-- Positive Canary 3: `[&mut H, &[u8]]` (`Hasher::update`-shaped) mutable
window write-back for an arbitrary symbolic `newWindow`
(`newWindow.length = 16`, pure data bytes), preserving
`MemFrameExt (keepExcept 12)`, unprojected allocation `13`, shared slice `11`,
and post-call `descListValidInMem`. -/
theorem canary_mut_hasher_and_slice_window_splice
    (newWindow : List AllocByte)
    (hWinLen : newWindow.length = 16)
    (hWinProv : bytesProvInTraitAllocs [] newWindow = true) :
    let m₀ := entryMemoryWithCaller demoCallerMem
    let dsMut : List OpenCallArgDesc :=
      [ .mutParamRef 16 3 ptrMutH
      , .closedSliceRef false .i8 false ptrSliceB 16 ]
    let spans := descListSpans dsMut
    let callCm := projectTraitCallMem m₀ spans
    let cm' := updateCallerAllocWindow callCm 12 8 newWindow
    openTraitSpansCompatible spans = true ∧
      openTraitSpansHasWrRoOverlap spans = false ∧
      ∃ m₂,
        mergeTraitCallMem m₀ spans callCm cm' .unit = .ok (m₂, cm', .unit) ∧
        MemFrameExt (keepExcept 12) m₀ m₂ ∧
        findAllocation 13 m₂.allocations = some callerUnprojectedAlloc ∧
        descListValidInMem m₂ dsMut = true ∧
        ∃ aH₂,
          findAllocation 12 m₂.allocations = some aH₂ ∧
          ((aH₂.bytes.drop 8).take 16) = newWindow := by
  intro m₀ dsMut spans callCm cm'
  have hCan₀ : CanonicalMem m₀ :=
    canonicalMem_entryMemoryWithCaller demoCallerMem_valid
  have hValid : descListValidInMem m₀ dsMut = true := rfl
  have ⟨hCompat, hWrRo⟩ :=
    descList_mut_head_compatible
      (szH := 16) (alH := 3) (ptrH := ptrMutH)
      (dsRo := [.closedSliceRef false .i8 false ptrSliceB 16])
      rfl
      (fun sp hsp => by
        cases hsp with
        | head _ =>
          left
          intro hEq
          nomatch hEq
        | tail _ ht => nomatch ht)
  have ⟨m₂, aOrig, hFindOrig, hMerge, hExt, hFindM2, hValid2⟩ :=
    mergeTraitCallMem_mut_head_splice .unit hCan₀ (aidH := 12) rfl
      (fun aid hIn => by
        cases hIn with
        | head _ => intro hEq; nomatch hEq
        | tail _ ht => nomatch ht)
      hValid hWinLen hWinProv
  have hOrigEq : aOrig = callerHasherAlloc := by
    have hF12 : findAllocation 12 m₀.allocations = some callerHasherAlloc := rfl
    rw [hF12] at hFindOrig
    injection hFindOrig with hE
    exact hE.symm
  have hFind13 : findAllocation 13 m₂.allocations =
      some callerUnprojectedAlloc :=
    hExt.findAllocation_eq rfl rfl
  have hWinRead :
      ((spliceWindowBytes aOrig.bytes 8 newWindow).drop 8).take 16 =
        newWindow := by
    have h16 : 16 = newWindow.length := hWinLen.symm
    rw [h16]
    apply spliceWindowBytes_drop_take 8 aOrig.bytes newWindow
    rw [hOrigEq, hWinLen]
    exact (nat_ble_iff _ _).mp rfl
  exact ⟨hCompat, hWrRo, m₂, hMerge, hExt, hFind13, hValid2,
         _, hFindM2, hWinRead⟩

/-! ## 3. Synthetic Slice-Scan Loop & `FuelCut` Overflow-Check Canary -/

/-- Control-point tag for the hand-written synthetic loop state machine
`ZcScanStep` (a toy model testing `FuelCut` and `TraitCallFrame`, not captured
`zerocopy` MIR). -/
inductive ZcScanPc where
  | loopHead
  | afterSub (sv : ScalarVal) (ovf : Bool)
  | atTraitCall (nextRem : Nat)
  | doneOk

structure ZcScanState where
  pc : ZcScanPc
  remElems : Nat
  mem : MemoryState

/-- Hand-written synthetic 8-constructor step relation parameterized by
`overflowChecks : Bool` (toy model, not captured MIR or production `zerocopy`
code):
- When `overflowChecks = false`, `.loopHead` transitions directly to
  `.atTraitCall (rem - 1)` in 1 step.
- When `overflowChecks = true`, `.loopHead` executes
  `evalArithOp .subWithOverflow .isize false` into `.afterSub sv ovf` and then
  `assert(!ovf)` into `.atTraitCall sv.bits.toNat` (2 steps per iteration).
- At `.atTraitCall`, a synthetic read-only call transition projects
  `[sharedParamRef, closedSliceRef, closedScalar]`, merges unchanged projected
  caller memory (`callCm → callCm`), and nondeterministically either returns
  early (`.returned (.bool false)`) or continues to `.loopHead`. -/
inductive ZcScanStep (overflowChecks : Bool) :
    ZcScanState → StepResult ZcScanState TerminalOut → Prop where
  | done_zero {m : MemoryState} :
      ZcScanStep overflowChecks ⟨.loopHead, 0, m⟩
        (.step ⟨.doneOk, 0, m⟩)
  | return_true {m : MemoryState} :
      ZcScanStep overflowChecks ⟨.doneOk, 0, m⟩
        (.done (.returned ⟨.bool true, extractCallerMemory demoCallerMem m⟩))
  | unchecked_dec {k : Nat} {m : MemoryState}
      (hUnchecked : overflowChecks = false) :
      ZcScanStep overflowChecks ⟨.loopHead, k + 1, m⟩
        (.step ⟨.atTraitCall k, k + 1, m⟩)
  | checked_sub {rem : Nat} {m : MemoryState} {sv : ScalarVal} {ovf : Bool}
      (hChecked : overflowChecks = true)
      (hPos : 0 < rem)
      (hArith :
        evalArithOp .subWithOverflow .isize false
            (Int.ofNat rem) (Int.ofNat 1) =
          .ok (.tuple [.scalar sv, .bool ovf])) :
      ZcScanStep overflowChecks ⟨.loopHead, rem, m⟩
        (.step ⟨.afterSub sv ovf, rem, m⟩)
  | checked_assert_ok {rem : Nat} {m : MemoryState} {sv : ScalarVal} :
      ZcScanStep overflowChecks ⟨.afterSub sv false, rem, m⟩
        (.step ⟨.atTraitCall sv.bits.toNat, rem, m⟩)
  | checked_assert_abort {rem : Nat} {m : MemoryState} {sv : ScalarVal} :
      ZcScanStep overflowChecks ⟨.afterSub sv true, rem, m⟩
        (.done (.aborted (extractCallerMemory demoCallerMem m)))
  | trait_is_bit_valid_pass {nextRem rem : Nat} {m m' : MemoryState}
      {cmOut : CallerMemory} {retV : Val}
      (hMerge :
        let ds : List OpenCallArgDesc :=
          [ .sharedParamRef 16 3 false ptrParamP
          , .closedSliceRef false .i8 false ptrSliceB 16
          , .closedScalar (.int .isize false)
              (.scalar ⟨.isize, false, BitVec.ofNat 128 nextRem⟩) ]
        let spans := descListSpans ds
        let callCm := projectTraitCallMem m spans
        mergeTraitCallMem m spans callCm callCm (.bool true) =
          .ok (m', cmOut, retV)) :
      ZcScanStep overflowChecks ⟨.atTraitCall nextRem, rem, m⟩
        (.step ⟨.loopHead, nextRem, m'⟩)
  | trait_is_bit_valid_reject {nextRem rem : Nat} {m : MemoryState} :
      ZcScanStep overflowChecks ⟨.atTraitCall nextRem, rem, m⟩
        (.done (.returned ⟨.bool false, extractCallerMemory demoCallerMem m⟩))

def zcLoopInv (n : Nat) (s : ZcScanState) : Prop :=
  s.pc = .loopHead ∧
    s.remElems = n ∧
    n < Nat.pow 2 64 ∧
    s.mem = entryMemoryWithCaller demoCallerMem

def zcDoneInv (s : ZcScanState) : Prop :=
  s.pc = .doneOk ∧
    s.remElems = 0 ∧
    s.mem = entryMemoryWithCaller demoCallerMem

def zcPost (out : TerminalOut) : Prop :=
  (∃ b : Bool, out = .returned ⟨.bool b, demoCallerMem⟩) ∨
    out = .aborted demoCallerMem

/-- Synthetic `FuelCut` + `TraitCallFrame` loop canary over the hand-written
`ZcScanStep` state machine (retained `zerocopy_try_from_bytes` identifier for
stability; exercises no captured `zerocopy` MIR or production `zerocopy` item):
both `overflowChecks = false` (2 steps/iteration) and `overflowChecks = true`
(3 steps/iteration via `evalArithOp .subWithOverflow` + `assert`) satisfy the
same fuel-free `UniformWpWithinFuel` and `TerminatesWithinFuel` statement. -/
theorem canary_zerocopy_try_from_bytes_overflow_insertion_invariance
    (overflowChecks : Bool) :
    (∀ n, UniformWpWithinFuel (ZcScanStep overflowChecks)
            (zcLoopInv n) zcDoneInv zcPost) ∧
      ∀ n, n < Nat.pow 2 64 →
        TerminatesWithinFuel (ZcScanStep overflowChecks) zcPost
          ⟨.loopHead, n, entryMemoryWithCaller demoCallerMem⟩ := by
  let m₀ := entryMemoryWithCaller demoCallerMem
  have hCan₀ : CanonicalMem m₀ :=
    canonicalMem_entryMemoryWithCaller demoCallerMem_valid
  have hExtCm₀ : extractCallerMemory demoCallerMem m₀ = demoCallerMem := rfl
  have hBase :
      UniformWpWithinFuel (ZcScanStep overflowChecks)
        (zcLoopInv 0) zcDoneInv zcPost := by
    refine ⟨1, fun s ⟨hPc, hRem, _, hMem⟩ => ?_⟩
    cases s with
    | mk pc rem mem =>
      dsimp only at hPc hRem hMem
      subst hPc hRem hMem
      refine .inr ⟨⟨_, .done_zero⟩, fun r hr => ?_⟩
      cases hr with
      | done_zero => exact ⟨rfl, rfl, rfl⟩
      | checked_sub _ hPos _ => nomatch hPos
  have hAtCall :
      ∀ k, k < Nat.pow 2 64 →
        WpUntilFuel (ZcScanStep overflowChecks)
          (fun s' => zcLoopInv k s' ∨ zcDoneInv s') zcPost 1
          ⟨.atTraitCall k, k + 1, m₀⟩ := by
    intro k hkLt
    let ds : List OpenCallArgDesc :=
      [ .sharedParamRef 16 3 false ptrParamP
      , .closedSliceRef false .i8 false ptrSliceB 16
      , .closedScalar (.int .isize false)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 k⟩) ]
    have hKw :
        truncateBits .isize (BitVec.ofNat 128 k) = BitVec.ofNat 128 k :=
      truncateBits_ofNat_lt_width .isize hkLt
    have hValidK : descListValidInMem m₀ ds = true := by
      have hWf : ScalarVal.wf ⟨.isize, false, BitVec.ofNat 128 k⟩ = true := by
        unfold ScalarVal.wf
        rw [hKw]
        exact beq_self_eq_true (BitVec.ofNat 128 k)
      have hV3 :
          checkVal (.scalar ⟨.isize, false, BitVec.ofNat 128 k⟩)
            (.int .isize false) = true := by
        dsimp only [checkVal, Val.ty?]
        rw [hWf]
        rfl
      change
        (SizedRefValidInMem m₀ false 16 3 (.ptr ptrParamP) &&
          ((OpenCallArgDesc.closedSliceRef false .i8 false ptrSliceB
              16).validInMem m₀ &&
            (checkVal (.scalar ⟨.isize, false, BitVec.ofNat 128 k⟩)
                (.int .isize false) && true))) = true
      rw [hV3]
      rfl
    have ⟨hMergeSelf, _, _⟩ :=
      mergeTraitCallMem_unchanged_of_descList (.bool true) hCan₀ hValidK
    refine .inr ⟨⟨_, .trait_is_bit_valid_pass hMergeSelf⟩, fun r hr => ?_⟩
    cases hr with
    | trait_is_bit_valid_pass hM =>
      dsimp only at hM
      rw [hMergeSelf] at hM
      injection hM with hTup
      injection hTup with hMemEq _
      rw [← hMemEq]
      exact .inl ⟨rfl, rfl, hkLt, rfl⟩
    | trait_is_bit_valid_reject =>
      rw [hExtCm₀]
      exact .inl ⟨false, rfl⟩
  have hLoopAll :
      ∀ n, UniformWpWithinFuel (ZcScanStep overflowChecks)
        (zcLoopInv n) zcDoneInv zcPost := by
    apply UniformWpWithinFuel.loop_nat hBase
    cases overflowChecks with
    | false =>
      refine ⟨2, fun k s ⟨hPc, hRem, hLt, hMem⟩ => ?_⟩
      cases s with
      | mk pc rem mem =>
        dsimp only at hPc hRem hMem
        subst hPc hRem hMem
        have hkLt : k < Nat.pow 2 64 :=
          Nat.lt_trans (Nat.lt_succ_self k) hLt
        refine .inr ⟨⟨_, .unchecked_dec rfl⟩, fun r hr => ?_⟩
        cases hr with
        | unchecked_dec _ => exact hAtCall k hkLt
        | checked_sub hC _ _ => nomatch hC
    | true =>
      refine ⟨3, fun k s ⟨hPc, hRem, hLt, hMem⟩ => ?_⟩
      cases s with
      | mk pc rem mem =>
        dsimp only at hPc hRem hMem
        subst hPc hRem hMem
        have hkLt : k < Nat.pow 2 64 :=
          Nat.lt_trans (Nat.lt_succ_self k) hLt
        have hSubOk :=
          evalArithOp_subWithOverflow_unsigned_ok .isize
            (Nat.succ_le_succ (Nat.zero_le k)) hLt
        have hSubSimp : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
        rw [hSubSimp] at hSubOk
        have hToNatK : (BitVec.ofNat 128 k).toNat = k :=
          Nat.mod_eq_of_lt (Nat.lt_trans hkLt (by decide))
        refine .inr ⟨⟨_, .checked_sub rfl (Nat.zero_lt_succ k) hSubOk⟩,
          fun r hr => ?_⟩
        cases hr with
        | unchecked_dec hU => nomatch hU
        | checked_sub _ _ hA =>
          rw [hSubOk] at hA
          injection hA with hValEq
          injection hValEq with hListEq
          injection hListEq with hSvEq hTailEq
          injection hTailEq with hBoolEq _
          injection hSvEq with hSv
          injection hBoolEq with hOvf
          subst hSv hOvf
          refine .inr ⟨⟨_, .checked_assert_ok⟩, fun r2 hr2 => ?_⟩
          cases hr2 with
          | checked_assert_ok =>
            rw [hToNatK]
            exact hAtCall k hkLt
  refine ⟨hLoopAll, fun n hnLt => ?_⟩
  have hDoneToRet :
      UniformWpWithinFuel (ZcScanStep overflowChecks)
        zcDoneInv (fun _ => False) zcPost := by
    refine ⟨1, fun s ⟨hPc, hRem, hMem⟩ => ?_⟩
    cases s with
    | mk pc rem mem =>
      dsimp only at hPc hRem hMem
      subst hPc hRem hMem
      refine .inr ⟨⟨_, .return_true⟩, fun r hr => ?_⟩
      cases hr with
      | return_true =>
        rw [hExtCm₀]
        exact .inl ⟨true, rfl⟩
  have ⟨fTotal, hfTotal⟩ := (hLoopAll n).bind_block hDoneToRet
  exact (terminatesWithinFuel_iff _ _ _).mpr
    ⟨fTotal, hfTotal _ ⟨rfl, rfl, hnLt, rfl⟩⟩

/-! ## 4. Negative Non-Vacuity Canaries (Guard Refutations) -/

/-- Negative Canary 1: Passing `[&mut H, &[u8]]` with overlapping non-empty byte
ranges on the same allocation `12` (`[8, 24)` vs. `[16, 20)`) is rejected by
`openTraitSpansCompatible`. -/
theorem neg_aliasing_mut_and_slice_rejected :
    let dsBad : List OpenCallArgDesc :=
      [ .mutParamRef 16 3 ⟨some 12, 8, .isize⟩
      , .closedSliceRef false .i8 false ⟨some 12, 16, .isize⟩ 4 ]
    openTraitSpansCompatible (descListSpans dsBad) = false := rfl

/-- Negative Canary 2: Overlapping a shared interior-mutable `&CellP`
(`hasUnsafeCell = true`) with a read-only `&[u8]` on the same allocation sets
`openTraitSpansHasWrRoOverlap = true`. -/
theorem neg_shared_unsafeCell_and_ro_overlap_flagged :
    let dsWrRo : List OpenCallArgDesc :=
      [ .sharedParamRef 16 3 true ⟨some 10, 0, .isize⟩
      , .closedSliceRef false .i8 false ⟨some 10, 8, .isize⟩ 4 ]
    openTraitSpansHasWrRoOverlap (descListSpans dsWrRo) = true := rfl

/-- Negative Canary 3: Mutating a byte inside a read-only `&P`
(`hasUnsafeCell = false`) span in `cm'` causes `mergeTraitCallMem` to reject
the post-state with `.error .undefined`. -/
theorem neg_mutating_readonly_span_rejected_by_merge :
    let m₀ := entryMemoryWithCaller demoCallerMem
    let dsRo : List OpenCallArgDesc := [.sharedParamRef 16 3 false ptrParamP]
    let spans := descListSpans dsRo
    let callCm := projectTraitCallMem m₀ spans
    let cmBad := updateCallerAllocWindow callCm 10 0 [.init 0xFF none]
    mergeTraitCallMem m₀ spans callCm cmBad .unit = .error .undefined := rfl

/-- Negative Canary 4: Mutating a byte of `aidH = 12` *outside* the `[8, 24)`
window of `&mut H` (at offset `0`) causes `mergeTraitCallMem` to reject the
post-state with `.error .undefined`. -/
theorem neg_mutating_outside_mut_window_rejected_by_merge :
    let m₀ := entryMemoryWithCaller demoCallerMem
    let dsMut : List OpenCallArgDesc := [.mutParamRef 16 3 ptrMutH]
    let spans := descListSpans dsMut
    let callCm := projectTraitCallMem m₀ spans
    let cmOutOfWindow := updateCallerAllocWindow callCm 12 0 [.init 0x99 none]
    mergeTraitCallMem m₀ spans callCm cmOutOfWindow .unit =
      .error .undefined := rfl

/-- Negative Canary 5: Mutating or deallocating an allocation kept by `keepAll`
refutes `MemFrameExt keepAll`. -/
theorem neg_memFrameExt_refuted_on_kept_mutation_or_dealloc :
    let m₀ := entryMemoryWithCaller demoCallerMem
    (∃ mWrite,
      writeBytes m₀ ⟨12, 0⟩ 0 [.init 0x77 none] = .ok mWrite ∧
        ¬ MemFrameExt keepAll m₀ mWrite) ∧
    (∃ mDead,
      deallocateStack m₀ ⟨12, 0⟩ = .ok mDead ∧
        ¬ MemFrameExt keepAll m₀ mDead) := by
  intro m₀
  let mWrite : MemoryState :=
    { m₀ with
      allocations :=
        replaceAllocation
          { callerHasherAlloc with
            bytes := [.init 0x77 none] ++
              callerHasherAlloc.bytes.drop 1 }
          m₀.allocations }
  let mDead : MemoryState :=
    { m₀ with
      allocations :=
        replaceAllocation { callerHasherAlloc with live := false }
          m₀.allocations }
  refine ⟨⟨mWrite, rfl, fun hExt => ?_⟩, ⟨mDead, rfl, fun hExt => ?_⟩⟩
  · have hEq := hExt.findAllocation_eq rfl
      (rfl : findAllocation 12 m₀.allocations = some callerHasherAlloc)
    have hFindW :
        findAllocation 12 mWrite.allocations =
          some { callerHasherAlloc with
                 bytes := [.init 0x77 none] ++
                   callerHasherAlloc.bytes.drop 1 } := rfl
    rw [hFindW] at hEq
    injection hEq with hAllocEq
    have hHeadEq :
        (callerHasherAlloc.bytes.head?) =
          (([AllocByte.init 0x77 none] ++
            callerHasherAlloc.bytes.drop 1).head?) :=
      congrArg (fun a => a.bytes.head?) hAllocEq.symm
    nomatch hHeadEq
  · have hEq := hExt.findAllocation_eq rfl
      (rfl : findAllocation 12 m₀.allocations = some callerHasherAlloc)
    have hFindD :
        findAllocation 12 mDead.allocations =
          some { callerHasherAlloc with live := false } := rfl
    rw [hFindD] at hEq
    injection hEq with hAllocEq
    have hLiveEq : callerHasherAlloc.live = false :=
      congrArg Allocation.live hAllocEq.symm
    nomatch hLiveEq

/-- Negative Canary 6: When `rem = 0`, an underflowing checked subtraction step
sets `overflow = true` (`evalArithOp .subWithOverflow .isize false 0 1`) and
refutes `TerminatesWithinFuel` against any postcondition forbidding `.aborted`.
-/
theorem neg_subWithOverflow_underflow_refutes_non_abort_post :
    (∃ wrapped,
      evalArithOp .subWithOverflow .isize false (Int.ofNat 0) (Int.ofNat 1) =
        .ok (.tuple [.scalar wrapped, .bool true])) ∧
    ∀ sv : ScalarVal,
      ¬ TerminatesWithinFuel (ZcScanStep true)
          (fun out => ∃ v cm, out = .returned ⟨v, cm⟩)
          ⟨.afterSub sv true, 0, entryMemoryWithCaller demoCallerMem⟩ := by
  refine ⟨evalArithOp_subWithOverflow_unsigned_underflow .isize
            (by decide : 0 < 1),
          fun sv ⟨fuel, hFuel⟩ => ?_⟩
  cases fuel with
  | zero => nomatch hFuel
  | succ n =>
    have hAb := hFuel.2 _ .checked_assert_abort
    cases hAb with
    | intro v hv =>
      cases hv with
      | intro cm hEq => nomatch hEq

end Anneal.Generic.TraitCallFrame.Canaries

end
