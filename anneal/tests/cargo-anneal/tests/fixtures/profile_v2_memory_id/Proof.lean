-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected

namespace Proof

open Trusted.MirAst Trusted.MirSemantics

/-! ## Types -/

local notation "u64T" => MirTy.int IntWidth.i64 false

/-- `Namespace`, a fieldless enum with an `i8` tag. -/
local notation "nsT" => MirTy.enum (EnumTy.mk 1408945367 IntWidth.isize true
  (EnumTagRepr.scalar IntWidth.i8 false) [0, 1, 2])

/-- The one-step definition of `MemoryId`: fields `[namespace, id, parent]` at
offsets `[16, 0, 8]`, with `parent: Option<Box<Self>>` as a `recSelf` back
edge. -/
local notation "memDefnT" => MirTy.struct_ (StructLayout.mk 2159889692 24 3 [16, 0, 8])
  [nsT, u64T, MirTy.option (MirTy.box (MirTy.recSelf 2159889692))]

/-- The self-recursive `MemoryId`. -/
local notation "memT" => MirTy.recAdt 2159889692 memDefnT

private theorem layoutOfTyV2_mem : layoutOfTyV2 memT = some ⟨24, 3⟩ := rfl
private theorem layoutOfTyV2_u64 : layoutOfTyV2 u64T = some ⟨8, 3⟩ := rfl

/-! ## Boolean, List, and Arithmetic Helpers -/

private theorem ib_false {α : Type} (c : Bool) {a b : α} (h : c = false) :
    (if c = true then a else b) = b := by
  rw [h]; rfl

private theorem ib_true {α : Type} (c : Bool) {a b : α} (h : c = true) :
    (if c = true then a else b) = a := by
  rw [h]; rfl

private theorem tk_tk : ∀ (l : List AllocByte) (a b : Nat), a ≤ b →
    (l.take b).take a = l.take a
  | [], a, b, _ => by cases a <;> cases b <;> rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: xs, a + 1, b + 1, h => by
    show x :: (xs.take b).take a = x :: xs.take a
    rw [tk_tk xs a b (Nat.le_of_succ_le_succ h)]

private theorem dr_nil : ∀ (n : Nat), ([] : List AllocByte).drop n = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem tk_nil : ∀ (n : Nat), ([] : List AllocByte).take n = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem dr_tk : ∀ (l : List AllocByte) (a b : Nat),
    (l.take (a + b)).drop a = (l.drop a).take b
  | l, 0, b => by rw [Nat.zero_add]; rfl
  | [], a + 1, b => by rw [tk_nil, dr_nil, tk_nil]
  | x :: xs, a + 1, b => by
    rw [Nat.add_right_comm]
    exact dr_tk xs a b

private theorem dr_dr : ∀ (l : List AllocByte) (a b : Nat),
    (l.drop a).drop b = l.drop (a + b)
  | l, 0, b => by rw [Nat.zero_add]; rfl
  | [], a + 1, b => by rw [dr_nil, dr_nil, dr_nil]
  | _ :: xs, a + 1, b => by
    rw [Nat.add_right_comm]
    exact dr_dr xs a b

/-- The field window `[k, k + n)` of the `s`-byte window at `off`. -/
private theorem field_window (l : List AllocByte) (off k n s : Nat)
    (h : k + n ≤ s) :
    (((l.drop off).take s).drop k).take n = (l.drop (off + k)).take n := by
  have hs : s = k + (s - k) := (Nat.add_sub_of_le
    (Nat.le_trans (Nat.le_add_right k n) h)).symm
  rw [hs, dr_tk, tk_tk _ n (s - k)
    (by rw [hs] at h; exact Nat.le_of_add_le_add_left h), dr_dr]

/-! ## Caller Memory -/

private theorem natNotElem_forall_ne {x : AllocId} :
    ∀ {l : List AllocId}, natNotElem x l = true → ∀ s ∈ l, x ≠ s
  | [], _, _, hs => by cases hs
  | l0 :: ls, hn, s, hs => by
    dsimp only [natNotElem] at hn
    cases hEq : Nat.beq x l0 with
    | true => rw [hEq] at hn; cases hn
    | false =>
      rw [hEq] at hn
      cases hs with
      | head _ => exact fun h => by rw [h, Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact natNotElem_forall_ne hn s hIn

private theorem findAllocation_in_valid_prefix {ext : List Allocation} :
    ∀ (seen : List AllocId) (pref : List Allocation),
      (∀ s ∈ seen, ∀ a ∈ pref, s ≠ a.allocId) →
      allocIdsValid seen pref = true →
      ∀ a ∈ pref, findAllocation a.allocId (pref ++ ext) = some a := by
  intro seen pref hSeen hVal a ha
  induction pref generalizing seen with
  | nil => cases ha
  | cons x xs ih =>
    dsimp only [allocIdsValid] at hVal
    cases h0 : Nat.beq x.allocId 0 with
    | true => rw [h0] at hVal; cases hVal
    | false =>
      rw [h0] at hVal
      cases hN : natNotElem x.allocId seen with
      | false => rw [hN] at hVal; cases hVal
      | true =>
        rw [hN] at hVal
        cases hB : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hB] at hVal; cases hVal
        | true =>
          rw [hB] at hVal
          cases hA : Nat.ble x.alignLog2 29 with
          | false => rw [hA] at hVal; cases hVal
          | true =>
            rw [hA] at hVal
            have hValidNotTail : ∀ y ∈ xs, x.allocId ≠ y.allocId := by
              have hAux : ∀ (sL : List AllocId) (ys : List Allocation),
                  x.allocId ∈ sL → allocIdsValid sL ys = true →
                  ∀ y ∈ ys, x.allocId ≠ y.allocId := by
                intro sL ys hInSL hV y hy hXY
                induction ys generalizing sL with
                | nil => cases hy
                | cons z zs ihZ =>
                  dsimp only [allocIdsValid] at hV
                  cases hz0 : Nat.beq z.allocId 0 with
                  | true => rw [hz0] at hV; cases hV
                  | false =>
                    rw [hz0] at hV
                    cases hzn : natNotElem z.allocId sL with
                    | false => rw [hzn] at hV; cases hV
                    | true =>
                      rw [hzn] at hV
                      cases hy with
                      | head _ =>
                        exact natNotElem_forall_ne hzn x.allocId hInSL hXY.symm
                      | tail _ hInZs =>
                        cases hzb : Nat.blt z.bytes.length isizeMaxBytes with
                        | false => rw [hzb] at hV; cases hV
                        | true =>
                          rw [hzb] at hV
                          cases hza : Nat.ble z.alignLog2 29 with
                          | false => rw [hza] at hV; cases hV
                          | true =>
                            rw [hza] at hV
                            exact ihZ (z.allocId :: sL)
                              (.tail z.allocId hInSL) hV hInZs
              exact hAux (x.allocId :: seen) xs (.head _) hVal
            cases ha with
            | head _ =>
              change (if Nat.beq a.allocId a.allocId then some a
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [Nat.beq_refl]
              rfl
            | tail _ hInXs =>
              have hXNeA : Nat.beq x.allocId a.allocId = false := by
                cases hEq : Nat.beq x.allocId a.allocId with
                | false => rfl
                | true =>
                  exact absurd (Nat.eq_of_beq_eq_true hEq)
                    (hValidNotTail a hInXs)
              change (if Nat.beq x.allocId a.allocId then some x
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [hXNeA]
              exact ih (x.allocId :: seen)
                (fun s hs y hy => by
                  cases hs with
                  | head _ => exact hValidNotTail y hy
                  | tail _ hInS => exact hSeen s hInS y (.tail x hy))
                hVal hInXs

private theorem extractCallerMemory_append_eq {cm : CallerMemory}
    {nid' : Nat} {ext : List Allocation}
    (hCM : validCallerMemory cm = true) :
    extractCallerMemory cm ⟨nid', cm.allocations ++ ext⟩ = cm := by
  cases cm with
  | mk allocs =>
    have hFind := findAllocation_in_valid_prefix (ext := ext) [] allocs
      (fun _ hs => by cases hs) hCM
    have hLoop : ∀ xs : List Allocation,
        (∀ a ∈ xs, findAllocation a.allocId (allocs ++ ext) = some a) →
        extractCallerAllocations ⟨nid', allocs ++ ext⟩ xs = xs := by
      intro xs hF
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        dsimp only [extractCallerAllocations]
        rw [hF y (.head ys)]
        exact congrArg (y :: ·) (ih (fun a ha => hF a (.tail y ha)))
    dsimp only [extractCallerMemory]
    rw [hLoop allocs hFind]

private theorem natNotElem_false_of_mem {x : AllocId} :
    ∀ {l : List AllocId}, x ∈ l → natNotElem x l = false
  | [], h => by cases h
  | l0 :: ls, h => by
    dsimp only [natNotElem]
    cases hEq : Nat.beq x l0 with
    | true => rfl
    | false =>
      cases h with
      | head _ => rw [Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact natNotElem_false_of_mem hIn

private theorem allocId_mem_allocIdsOf {a : Allocation} :
    ∀ {l : List Allocation}, a ∈ l → a.allocId ∈ allocIdsOf l
  | [], h => by cases h
  | _ :: _, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hIn => exact .tail _ (allocId_mem_allocIdsOf hIn)

private theorem calleeLive_caller (fIds : List AllocId)
    (cm : List Allocation) :
    ∀ l : List Allocation, (∀ a ∈ l, a ∈ cm) →
      calleeLiveAllocations (allocIdsOf cm) fIds l = []
  | [], _ => rfl
  | a :: rest, h => by
    change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId (allocIdsOf cm) &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations (allocIdsOf cm) fIds rest
      else calleeLiveAllocations (allocIdsOf cm) fIds rest) = []
    rw [natNotElem_false_of_mem (allocId_mem_allocIdsOf (h a (.head rest)))]
    rw [Bool.and_false, Bool.false_and]
    exact calleeLive_caller fIds cm rest (fun b hb => h b (.tail a hb))

/-- A body that allocates nothing returns exactly the caller's memory. -/
private theorem returnMem_entry {cm : CallerMemory} (locals : List LocalSlot)
    (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals = cm := by
  unfold extractReturnMemoryV2
  have hE : extractCallerMemory cm (entryMemoryWithCaller cm) = cm := by
    have h := extractCallerMemory_append_eq (cm := cm)
      (nid' := (entryMemoryWithCaller cm).nextAllocId) (ext := []) hCM
    rw [List.append_nil] at h
    exact h
  have hC : calleeLiveAllocations (allocIdsOf cm.allocations)
      (frameLocalAllocIds locals) (entryMemoryWithCaller cm).allocations = [] :=
    calleeLive_caller _ cm.allocations cm.allocations (fun _ h => h)
  rw [hE, hC, List.append_nil]

private theorem findAllocation_mem {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a → a ∈ allocs
  | [], _, h => by cases h
  | x :: xs, a, h => by
    change (if Nat.beq x.allocId aid then some x else findAllocation aid xs) =
      some a at h
    cases hEq : Nat.beq x.allocId aid with
    | true => rw [hEq] at h; cases h; exact .head _
    | false => rw [hEq] at h; exact .tail _ (findAllocation_mem h)

private theorem allocIdsValid_bytes_lt :
    ∀ (seen : List AllocId) (allocs : List Allocation),
      allocIdsValid seen allocs = true →
      ∀ a, a ∈ allocs → a.bytes.length < isizeMaxBytes
  | _, [], _, _, ha => by cases ha
  | seen, x :: xs, hValid, a, ha => by
    unfold allocIdsValid at hValid
    cases hNz : !Nat.beq x.allocId 0 with
    | false => rw [hNz] at hValid; cases hValid
    | true =>
      rw [hNz] at hValid
      cases hNotElem : natNotElem x.allocId seen with
      | false => rw [hNotElem] at hValid; cases hValid
      | true =>
        rw [hNotElem] at hValid
        cases hLen : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hLen] at hValid; cases hValid
        | true =>
          rw [hLen] at hValid
          cases hAl : Nat.ble x.alignLog2 29 with
          | false => rw [hAl] at hValid; cases hValid
          | true =>
            rw [hAl] at hValid
            cases ha with
            | head _ => exact Nat.le_of_ble_eq_true hLen
            | tail _ hIn =>
              exact allocIdsValid_bytes_lt (x.allocId :: seen) xs hValid a hIn

/-- An offset inside an entry allocation stays below `2^64`. -/
private theorem entry_offset_blt_pow64 {cm : CallerMemory} {aid : AllocId}
    {a : Allocation} {n : Nat} (hValid : validCallerMemory cm = true)
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLe : n ≤ a.bytes.length) : Nat.blt n (Nat.pow 2 64) = true := by
  have hLt : a.bytes.length < isizeMaxBytes :=
    allocIdsValid_bytes_lt [] cm.allocations hValid a (findAllocation_mem hFind)
  exact Nat.blt_eq.mpr (Nat.lt_trans (Nat.lt_of_le_of_lt hLe hLt) (by decide))

/-! ## Execution Chains -/

private inductive ChainStepV2 (p : Program) :
    State → StepResult State TerminalOut → Prop where
  | base {s : State} {r : StepResult State TerminalOut}
      (h : evalStepV2 p s = r) : ChainStepV2 p s r
  | step {s s' : State} {r : StepResult State TerminalOut}
      (h : evalStepV2 p s = .step s')
      (rest : ChainStepV2 p s' r) : ChainStepV2 p s r

private def isStepResult : StepResult State TerminalOut → Bool
  | .step _ => true
  | _ => false

private theorem reachesV2_chainStepV2 {p : Program} {s₀ s : State}
    {r : StepResult State TerminalOut}
    (hNonStep : isStepResult r = false)
    (hChain : ChainStepV2 p s₀ r) (hReach : ReachesV2 p s₀ s) :
    ChainStepV2 p s r := by
  induction hReach with
  | refl => exact hChain
  | tail _ hStep ih =>
    cases ih with
    | base hEnd =>
      let ⟨_, _, hEval⟩ := hStep
      have hEval' : evalStepV2 p _ = .step _ := hEval
      rw [hEnd] at hEval'
      rw [hEval'] at hNonStep
      cases hNonStep
    | step hNext rest =>
      let ⟨_, _, hEval⟩ := hStep
      have hEval' : evalStepV2 p _ = .step _ := hEval
      rw [hNext] at hEval'
      injection hEval' with hEq
      subst hEq
      exact rest

private theorem reachesV2_head {p : Program} {s s' t : State}
    (h : StepV2 p s (.step s')) (hR : ReachesV2 p s' t) : ReachesV2 p s t := by
  induction hR with
  | refl => exact .tail (.refl _) h
  | tail _ hStep ih => exact .tail ih hStep

private theorem chainStepV2_reachesResultV2 {p : Program} {s : State}
    {r : StepResult State TerminalOut}
    (hChain : ChainStepV2 p s r) :
    ∃ sEnd, ReachesV2 p s sEnd ∧ StepV2 p sEnd r := by
  induction hChain with
  | @base sEnd r h => exact ⟨sEnd, .refl sEnd, ⟨0, rfl, h⟩⟩
  | @step s s' r h _ ih =>
    let ⟨sEnd, hRest, hEnd⟩ := ih
    exact ⟨sEnd, reachesV2_head ⟨0, rfl, h⟩ hRest, hEnd⟩

private theorem spec_and_behaviorV2_of_chainStep {p : Program} {q : Query}
    {s₀ : State} {out : TerminalOut}
    (hInit : initStateV2 p q = .ok s₀)
    (hChain : ChainStepV2 p s₀ (.done out)) :
    WellFormedV2 p q ∧ BehaviorV2 p q out := by
  have hNon : isStepResult (.done out) = false := rfl
  refine ⟨⟨⟨s₀, hInit, fun _ _ => ⟨0, rfl⟩⟩, ?_⟩, ?_⟩
  · intro k hFault
    unfold ReachesResultV2 at hFault
    rw [hInit] at hFault
    let ⟨s, hReach, _, _, hEval⟩ := hFault
    have hEval' : evalStepV2 p s = .fault k := hEval
    cases reachesV2_chainStepV2 hNon hChain hReach with
    | base hDone => rw [hDone] at hEval'; cases hEval'
    | step hStep _ => rw [hStep] at hEval'; cases hEval'
  · unfold BehaviorV2 ReachesResultV2
    rw [hInit]
    exact chainStepV2_reachesResultV2 hChain

/-! ## Small-Step Helpers -/

private theorem getElem_statements_length_none {α : Type} :
    ∀ xs : List α, Trusted.MirSemantics.getElem? xs xs.length = none
  | [] => rfl
  | _ :: rest => getElem_statements_length_none rest

private theorem evalStepV2_stmt {p : Program} {s : State} {frame : FrameState}
    {body : Body} {bb : BasicBlock} {stmt : StatementKind}
    (hF : s.frames = [frame])
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt :
      Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = some stmt) :
    evalStepV2 p s = evalStatementV2 body frame s.mem s.callerMem stmt := by
  unfold evalStepV2; rw [hF]; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hSt]; rfl

private theorem evalStepV2_term {p : Program} {s : State} {frame : FrameState}
    {body : Body} {bb : BasicBlock}
    (hF : s.frames = [frame])
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hNC : (match bb.terminator with
      | .call _ _ _ _ _ | .callNe _ _ _ _ _ => false
      | _ => true) = true) :
    evalStepV2 p s =
      evalTerminatorV2 body bb frame s.mem s.callerMem p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
  unfold evalStepV2; rw [hF]; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hEnd, getElem_statements_length_none]
  simp only [Nat.beq_refl]
  cases hT : bb.terminator <;> rw [hT] at hNC <;>
    first | rfl | (simp at hNC)

private theorem writePlaceV2_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {val : Val} :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val =
      writePlaceDestV2 locals mem (.local lid) ty val := rfl

private theorem writePlaceDestV2_imm_ok {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {val : Val}
    {oldOpt : Option Val}
    (hChk : checkValV2 val ty = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid
      (.immediate (some val)) = some locals') :
    writePlaceDestV2 locals mem (.local lid) ty val = .ok (locals', mem) := by
  unfold writePlaceDestV2
  rw [ib_false (!checkValV2 val ty) (by rw [hChk]; rfl)]
  dsimp only; rw [hGet]; dsimp only; rw [hSet]

private theorem writePlaceV2_imm_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState}
    {lid : LocalId} {ty : MirTy} {val : Val} {oldOpt : Option Val}
    (hChk : checkValV2 val ty = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid
      (.immediate (some val)) = some locals') :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val = .ok (locals', mem) :=
  writePlaceV2_local.trans (writePlaceDestV2_imm_ok hChk hGet hSet)

private theorem evalStepV2_return_imm {p : Program} {frame : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {body : Body} {bb : BasicBlock}
    {retTy : MirTy} {retVal : Val}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .return_)
    (hNoClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hRefs : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hNoRodata : hasEscapingRodataPtr cm mem retTy retVal = false := by rfl) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .done (.returned
        ⟨retVal, extractReturnMemoryV2 cm mem frame.locals⟩) := by
  rw [evalStepV2_term rfl hB hBB hEnd (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [ib_false bb.cleanup hNoClean]
  rw [hRetTy, hRetSlot]; dsimp only
  rw [ib_false _ hNoRodata]
  rw [ib_false (!refsStayInCallerMem cm retTy retVal ||
      !refsValidInMem mem retTy retVal ||
      !spansPairwiseDisjoint (valueAccessSpans mem retTy retVal))
    (by rw [hStay, hRefs, hDisj]; rfl)]

private theorem initStateV2_ok_of {p : Program} {body : Body} {q : Query}
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hStatic : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2 ((body.locals.drop 1).take body.argumentCount) =
      false) :
    initStateV2 p q =
      .ok ⟨[⟨p.entryDefId, 0, 0, initLocalsLoop body q.args 0 body.locals,
          none, none, none⟩],
        q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
  have hStatic' := hStatic
  unfold BodyStaticAdmittedV2 at hStatic'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hStatic'
  rcases hStatic' with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPW, hMV⟩, _⟩, hEmpty⟩, hArgLt⟩, hStB⟩, hDisc⟩, hCast⟩,
      hAssert⟩, _⟩, _⟩, _⟩, hLocs⟩, _⟩
  rcases hValid with ⟨hCM, hArgs, hRefs, hSpans⟩
  unfold initStateV2
  rw [ib_false (!Nat.beq p.pointerWidthBits 64 ||
      !Nat.beq p.mirProfileVersion 2) (by rw [hPW, hMV]; rfl)]
  rw [ib_false (!validCallerMemory q.callerMem) (by rw [hCM]; rfl)]
  rw [hEntry]; dsimp only
  rw [ib_false body.basicBlocks.isEmpty hEmpty]
  rw [ib_false (!Nat.blt body.argumentCount body.locals.length)
    (by rw [hArgLt]; rfl)]
  rw [ib_false (!storageAnnotationsInBounds body) (by rw [hStB]; rfl)]
  rw [ib_false (!discriminantTypesValidV2 body) (by rw [hDisc]; rfl)]
  rw [ib_false (!castTypesValid body) (by rw [hCast]; rfl)]
  rw [ib_false (!assertConditionTypesValid body) (by rw [hAssert]; rfl)]
  rw [ib_false (!body.locals.all isSupportedV2LocalTy)
    (by rw [hLocs]; rfl)]
  rw [ib_false (!checkArgsMatchV2 q.args
      ((body.locals.drop 1).take body.argumentCount))
    (by rw [hArgs]; rfl)]
  have hMem : entryMemoryForArgsV2 q.callerMem
      ((body.locals.drop 1).take body.argumentCount) q.args =
      entryMemoryWithCaller q.callerMem := by
    unfold entryMemoryForArgsV2; rw [hNoRaw]; rfl
  rw [hMem]
  rw [ib_false (!refsValidInMemList (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args ||
      !spansPairwiseDisjoint (valueAccessSpansList
        (entryMemoryWithCaller q.callerMem)
        ((body.locals.drop 1).take body.argumentCount) q.args))
    (by rw [hRefs, hSpans]; rfl)]

/-! ## Entry Arguments -/

private theorem checkValV2_ref_ptr_inv {pt : MirTy}
    (hNonSlice : ∀ elem, pt ≠ .slice elem) (hNonStr : pt ≠ .str) {v : Val}
    (h : checkValV2 v (.ref .shared pt) = true) :
    ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  cases pt with
  | slice elem => exact absurd rfl (hNonSlice elem)
  | str => exact absurd rfl hNonStr
  | _ =>
    cases v with
    | ptr p =>
      cases p with
      | mk aid off pw =>
        unfold checkValV2 at h
        try dsimp only at h
        cases hW : IntWidth.beq pw .isize with
        | false =>
          rw [hW, Bool.and_false] at h
          cases h
        | true =>
          have hEqW : pw = .isize := by cases pw <;> first | rfl | cases hW
          exact ⟨⟨aid, off, pw⟩, rfl, hEqW⟩
    | bool _ | scalar _ | unit | char _ | ordering _ | tuple _ | enumVal _ _
    | vec _ _ _ | range _ _ | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _
    | bytes _ => cases h
    | optionVal o => cases o <;> cases h
    | boxPtr _ o => cases o <;> cases h

/-- The single `&pt` entry argument and its validity. -/
private theorem entry_ref_inv {body : Body} {q : Query} {pt : MirTy}
    (hNonSlice : ∀ elem, pt ≠ .slice elem) (hNonStr : pt ≠ .str)
    (hParams : (body.locals.drop 1).take body.argumentCount = [.ref .shared pt])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ pv : PtrVal, q.args = [.ptr pv] ∧ pv.width = .isize ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared pt (.ptr pv) =
        .ok () := by
  rcases hValid with ⟨_, hArgs, hRefs, _⟩
  have hArgs' : checkArgsMatchV2 q.args [.ref .shared pt] = true := by
    rw [← hParams]; exact hArgs
  have hRefs' : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [.ref .shared pt] q.args = true := by
    rw [← hParams]; exact hRefs
  cases hQ : q.args with
  | nil => rw [hQ] at hArgs'; cases hArgs'
  | cons a rest =>
    rw [hQ] at hArgs' hRefs'
    cases rest with
    | cons b rest' =>
      have h0 : (checkValV2 a (.ref .shared pt) &&
          checkArgsMatchV2 (b :: rest') []) = true := hArgs'
      have h1 : checkArgsMatchV2 (b :: rest') [] = false := rfl
      rw [h1, Bool.and_false] at h0
      cases h0
    | nil =>
      have h0 : (checkValV2 a (.ref .shared pt) && checkArgsMatchV2 [] []) =
          true := hArgs'
      have h1 : checkArgsMatchV2 [] [] = true := rfl
      rw [h1, Bool.and_true] at h0
      let ⟨pv, hv, hW⟩ := checkValV2_ref_ptr_inv hNonSlice hNonStr h0
      subst hv
      unfold refsValidInMemList refsValidInMem at hRefs'
      cases hR : refValidInMem (entryMemoryWithCaller q.callerMem) .shared pt
          (.ptr pv) with
      | error _ => rw [hR] at hRefs'; cases hRefs'
      | ok u => cases u; exact ⟨pv, rfl, hW, hR⟩

/-! ## Decoding -/

private theorem dv2_struct (e : TargetEndian) (l : StructLayout)
    (fs : List MirTy) (bs : List AllocByte) :
    decodeValV2 e (.struct_ l fs) bs =
      (match layoutOfTyV2 (.struct_ l fs) with
       | none => .error .unsupported
       | some lay =>
         if !Nat.beq bs.length lay.size then
           .error .unsupported
         else
           match decodeStructFieldsV2 e bs l.fieldOffsets fs with
           | .error k => .error k
           | .ok none => .ok none
           | .ok (some vs) => .ok (some (.tuple vs))) := rfl

private theorem dsf_cons (e : TargetEndian) (bs : List AllocByte) (off : Nat)
    (offs : List Nat) (ty : MirTy) (tys : List MirTy) :
    decodeStructFieldsV2 e bs (off :: offs) (ty :: tys) =
      (match layoutOfTyV2 ty with
       | none => .error .unsupported
       | some fl =>
         match decodeValV2 e ty ((bs.drop off).take fl.size),
             decodeStructFieldsV2 e bs offs tys with
         | .error k, _ => .error k
         | _, .error k => .error k
         | .ok none, _ => .ok none
         | _, .ok none => .ok none
         | .ok (some v), .ok (some vs) => .ok (some (v :: vs))) := rfl

private theorem dv2_struct_inv {e : TargetEndian} {l : StructLayout}
    {fs : List MirTy} {bs : List AllocByte} {w : Val}
    (h : decodeValV2 e (.struct_ l fs) bs = .ok (some w)) :
    ∃ vs, w = .tuple vs ∧
      decodeStructFieldsV2 e bs l.fieldOffsets fs = .ok (some vs) := by
  rw [dv2_struct] at h
  cases hL : layoutOfTyV2 (.struct_ l fs) with
  | none => rw [hL] at h; cases h
  | some lay =>
    rw [hL] at h
    try dsimp only at h
    cases hN : !Nat.beq bs.length lay.size with
    | true => rw [hN] at h; cases h
    | false =>
      rw [hN] at h
      rw [ib_false false rfl] at h
      cases hD : decodeStructFieldsV2 e bs l.fieldOffsets fs with
      | error k => rw [hD] at h; cases h
      | ok o =>
        cases o with
        | none => rw [hD] at h; cases h
        | some vs =>
          rw [hD] at h
          injection h with h
          injection h with h
          exact ⟨vs, h.symm, rfl⟩

private theorem dsf_cons_inv {e : TargetEndian} {bs : List AllocByte}
    {off : Nat} {offs : List Nat} {ty : MirTy} {tys : List MirTy}
    {fl : LayoutData} {r : List Val}
    (hL : layoutOfTyV2 ty = some fl)
    (h : decodeStructFieldsV2 e bs (off :: offs) (ty :: tys) = .ok (some r)) :
    ∃ v vs, r = v :: vs ∧
      decodeValV2 e ty ((bs.drop off).take fl.size) = .ok (some v) ∧
      decodeStructFieldsV2 e bs offs tys = .ok (some vs) := by
  rw [dsf_cons, hL] at h
  try dsimp only at h
  cases h1 : decodeValV2 e ty ((bs.drop off).take fl.size) with
  | error k => rw [h1] at h; cases h
  | ok o1 =>
    cases h2 : decodeStructFieldsV2 e bs offs tys with
    | error k => rw [h1, h2] at h; cases o1 <;> cases h
    | ok o2 =>
      rw [h1, h2] at h
      cases o1 with
      | none => cases h
      | some v =>
        cases o2 with
        | none => cases h
        | some vs =>
          injection h with h
          injection h with h
          exact ⟨v, vs, h.symm, rfl, rfl⟩

/-- A decoded integer is a well-formed value of its type. -/
private theorem decInt_check {w : IntWidth} {s : Bool} {bs : List AllocByte}
    {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.int w s) bs = .ok (some v)) :
    ∃ bits : BitVec 128, v = .scalar ⟨w, s, truncateBits w bits⟩ ∧
      checkValV2 v (.int w s) = true := by
  have h' : decodeVal profileV2TargetEndian (.int w s) bs = .ok (some v) := h
  unfold decodeVal at h'
  try dsimp only at h'
  cases hL : layoutOfTy (.int w s) with
  | none => rw [hL] at h'; cases h'
  | some lay =>
    rw [hL] at h'
    try dsimp only at h'
    cases hN : !Nat.beq bs.length lay.size with
    | true => rw [hN] at h'; cases h'
    | false =>
      rw [hN, ib_false false rfl] at h'
      cases hZ : Nat.beq lay.size 0 with
      | true =>
        rw [hZ, ib_true true rfl] at h'
        have hE : evalConstLit (.int w s) .zeroSized = .error .unsupported :=
          rfl
        rw [hE] at h'
        cases h'
      | false =>
        rw [hZ, ib_false false rfl] at h'
        cases hI : initBytes? bs with
        | none => rw [hI] at h'; cases h'
        | some raw =>
          rw [hI] at h'
          try dsimp only at h'
          generalize BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw) =
            bits at h'
          unfold evalConstLit at h'
          try dsimp only at h'
          cases hT : (truncateBits w bits != bits) with
          | true => rw [hT] at h'; cases h'
          | false =>
            rw [hT] at h'
            injection h' with h'
            injection h' with h'
            subst h'
            have hEq : truncateBits w bits = bits := by
              cases hB : (truncateBits w bits == bits) with
              | true => exact eq_of_beq hB
              | false =>
                have hNe : (truncateBits w bits != bits) = true := by
                  show (!(truncateBits w bits == bits)) = true
                  rw [hB]; rfl
                rw [hNe] at hT; cases hT
            refine ⟨bits, rfl, ?_⟩
            show checkVal (.scalar ⟨w, s, truncateBits w bits⟩) (.int w s) = true
            unfold checkVal Val.ty? ScalarVal.wf
            dsimp only
            rw [hEq, hEq, beq_self_eq_true, ib_true true rfl]
            cases w <;> cases s <;> rfl

/-- The tail of a successfully decoded struct field list, whatever the
layout of its first field. -/
private theorem dsf_cons_tail {e : TargetEndian} {bs : List AllocByte}
    {off : Nat} {offs : List Nat} {ty : MirTy} {tys : List MirTy}
    {r : List Val}
    (h : decodeStructFieldsV2 e bs (off :: offs) (ty :: tys) = .ok (some r)) :
    ∃ v vs, r = v :: vs ∧ decodeStructFieldsV2 e bs offs tys = .ok (some vs) := by
  cases hL : layoutOfTyV2 ty with
  | none => rw [dsf_cons, hL] at h; cases h
  | some fl =>
    let ⟨v, vs, hr, _, hT⟩ := dsf_cons_inv hL h
    exact ⟨v, vs, hr, hT⟩

/-! ## Reference and Load Helpers -/

/-- Inversion of a valid shared reference to a self-recursive struct of
positive size: the pointee goes through the owned-data path of
`refValidInMem`, so the reference has provenance, its allocation is live,
in bounds, and aligned, and the pointee bytes decode. The fuelled heap walk
(`ownedValidInMem` / `recOwnedValidV2`) over the decoded value is not
needed. -/
private theorem refValid_rec_inv {m : MemoryState} {id : Nat} {defn : MirTy}
    {lay : LayoutData} {pv : PtrVal}
    (hAdm : isOwnedDataTyV2 (.recAdt id defn) = true)
    (hLay : layoutOfTyV2 (.recAdt id defn) = some lay)
    (hPos : Nat.blt 0 lay.size = true)
    (hRef : refValidInMem m .shared (.recAdt id defn) (.ptr pv) = .ok ()) :
    ∃ (aid : AllocId) (a : Allocation) (w : Val),
      pv.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧
      (!a.live || !isInBounds a pv.offsetBytes.toNat lay.size ||
        !isAligned a pv.offsetBytes.toNat lay.alignLog2) = false ∧
      decodeValV2 profileV2TargetEndian defn
        ((a.bytes.drop pv.offsetBytes.toNat).take lay.size) = .ok (some w) := by
  unfold refValidInMem at hRef
  try dsimp only at hRef
  rw [ib_false _ (by rw [hAdm, Bool.not_true, Bool.and_false])] at hRef
  rw [hLay] at hRef
  try dsimp only at hRef
  cases hAid : pv.allocId with
  | none =>
    rw [hAid] at hRef
    try dsimp only at hRef
    rw [ib_true _ (by rw [hPos, Bool.or_true])] at hRef
    cases hRef
  | some aid =>
    rw [hAid] at hRef
    try dsimp only at hRef
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at hRef; cases hRef
    | some a =>
      rw [hFind] at hRef
      try dsimp only at hRef
      cases hChk : (!a.live || !isInBounds a pv.offsetBytes.toNat lay.size ||
          !isAligned a pv.offsetBytes.toNat lay.alignLog2) with
      | true => rw [hChk] at hRef; cases hRef
      | false =>
        rw [hChk, ib_false false rfl] at hRef
        rw [ib_false (Mutability.beq .shared .mut && Nat.blt 0 lay.size &&
          !Mutability.beq a.mutability .mut) rfl] at hRef
        try dsimp only at hRef
        cases hDec : decodeValV2 profileV2TargetEndian defn
            ((a.bytes.drop pv.offsetBytes.toNat).take lay.size) with
        | error k =>
          have hDec' : decodeValV2 profileV2TargetEndian (.recAdt id defn)
              ((a.bytes.drop pv.offsetBytes.toNat).take lay.size) =
              .error k := hDec
          first | cases hRef | (rw [hDec'] at hRef; cases hRef)
        | ok o =>
          cases o with
          | none =>
            have hDec' : decodeValV2 profileV2TargetEndian (.recAdt id defn)
                ((a.bytes.drop pv.offsetBytes.toNat).take lay.size) =
                .ok none := hDec
            first | cases hRef | (rw [hDec'] at hRef; cases hRef)
          | some w => exact ⟨aid, a, w, rfl, hFind, hChk, hDec⟩

private theorem chk_parts {a : Allocation} {off size al : Nat}
    (h : (!a.live || !isInBounds a off size || !isAligned a off al) = false) :
    a.live = true ∧ isInBounds a off size = true ∧ isAligned a off al = true := by
  cases hL : a.live <;> cases hI : isInBounds a off size <;>
    cases hA : isAligned a off al <;> rw [hL, hI, hA] at h <;>
    first | exact ⟨rfl, rfl, rfl⟩ | cases h

private theorem inBounds_sub {a : Allocation} {off k n s : Nat}
    (h : isInBounds a off s = true) (hk : k + n ≤ s) :
    isInBounds a (off + k) n = true := by
  unfold isInBounds at h ⊢
  rw [Nat.add_assoc]
  exact Nat.ble_eq.mpr (Nat.le_trans (Nat.add_le_add_left hk off)
    (Nat.le_of_ble_eq_true h))

private theorem aligned_add {a : Allocation} {off k : Nat}
    (h : isAligned a off 3 = true) (hk : k % 8 = 0) :
    isAligned a (off + k) 3 = true := by
  unfold isAligned at h ⊢
  cases hA : Nat.ble 3 a.alignLog2 with
  | false => rw [hA] at h; cases h
  | true =>
    rw [hA] at h
    show Nat.beq ((off + k) % 8) 0 = true
    have h' : Nat.beq (off % 8) 0 = true := h
    rw [Nat.add_mod, hk, Nat.add_zero, Nat.mod_mod]
    exact h'

/-- Load the `u64` field at byte offset `k` of an `s`-byte struct window. -/
private theorem load_u64_field {m : MemoryState} {aid : AllocId}
    {a : Allocation} {off k s : Nat} {v : Val}
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true) (hIn : isInBounds a off s = true)
    (hAl : isAligned a off 3 = true) (hk : k + 8 ≤ s) (hk8 : k % 8 = 0)
    (hDec : decodeValV2 profileV2TargetEndian u64T
      ((((a.bytes.drop off).take s).drop k).take 8) = .ok (some v)) :
    loadIndirectV2 m u64T ⟨aid, off + k⟩ = .ok (some v) := by
  unfold loadIndirectV2 readBytes
  rw [layoutOfTyV2_u64]
  try dsimp only
  rw [hFind]
  try dsimp only
  rw [ib_false (Nat.beq 8 0) rfl]
  rw [ib_false _ (by rw [hLive, inBounds_sub hIn hk, aligned_add hAl hk8]; rfl)]
  try dsimp only
  rw [← field_window a.bytes off k 8 s hk]
  exact hDec

/-! ## Statement Steps -/

/-- `dst = copy (*ptr).projs` through a shared reference to a sized
struct. -/
private theorem evalStepV2_assign_copy_deref_proj {p : Program}
    {frame : FrameState} {mem : MemoryState} {cm : CallerMemory}
    {body : Body} {bb : BasicBlock} {dst ptrLid : LocalId}
    {pt leafTy : MirTy} {projs : List ProjectionElem} {pv : PtrVal}
    {aid : AllocId} {a : Allocation} {ptLay leafLay : LayoutData}
    {subOff : Nat} {resVal : Val} {locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.use (.copy ⟨ptrLid, .deref :: projs⟩))))
    (hNe : projs.isEmpty = false)
    (hRes : resolveIndexProjsV2 body.locals frame.locals mem projs = .ok projs)
    (hDstTy : placeStaticTyV2 body.locals ⟨dst, []⟩ = some leafTy)
    (hPtrTy : Trusted.MirSemantics.getElem? body.locals ptrLid =
      some (.ref .shared pt))
    (hUnsized : isUnsizedTy pt = false)
    (hPtLay : layoutOfTyV2 pt = some ptLay)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals ptrLid =
      some (.immediate (some (.ptr pv))))
    (hProj : projectMemoryLayoutV2 pt projs = .ok (leafTy, subOff))
    (hLeafLay : layoutOfTyV2 leafTy = some leafLay)
    (hLeafBeq : leafTy.beq leafTy = true)
    (hAid : pv.allocId = some aid)
    (hFind : findAllocation aid mem.allocations = some a)
    (hAddrLt : (!Nat.blt (pv.offsetBytes.toNat + subOff) (Nat.pow 2 64) ||
      !Nat.blt subOff isizeMaxBytes) = false)
    (hRefChk : (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size ||
      !isAligned a pv.offsetBytes.toNat ptLay.alignLog2) = false)
    (hSubChk : (Nat.blt 0 subOff &&
      (!a.live || !isInBounds a pv.offsetBytes.toNat subOff)) = false)
    (hAlign : isAligned a pv.offsetBytes.toNat ptLay.alignLog2 = true)
    (hLoad : loadIndirectV2 mem leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ =
      .ok (some resVal))
    (hWp : writePlaceV2 body.locals frame.locals mem ⟨dst, []⟩ leafTy resVal =
      .ok (locals2, mem))
    (hHaz : checkAssignCopyHazardV2 body.locals frame.locals mem (.local dst)
      leafTy (.use (.copy ⟨ptrLid, .deref :: projs⟩)) = .ok ()) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem⟩ := by
  rw [writePlaceV2_local] at hWp
  rw [evalStepV2_stmt rfl hB hBB hSt]
  unfold evalStatementV2; dsimp only; rw [hDstTy]; dsimp only
  unfold resolvePlaceDestV2; dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2; dsimp only
  rw [hPtrTy, hSlot]; dsimp only
  rw [ib_false false rfl, ib_true (!projs.isEmpty) (by rw [hNe]; rfl), hRes]
  try dsimp only
  unfold readDerefProjectedV2 projectDerefPlaceV2
  rw [ib_false _ hUnsized, hPtLay]; dsimp only
  rw [hProj]; dsimp only
  rw [hLeafLay]; dsimp only
  rw [ib_false _ hAddrLt]
  rw [hAid]; dsimp only
  rw [hFind]; dsimp only
  rw [ib_false (true && _) (by rw [hRefChk]; rfl)]
  rw [ib_false _ hSubChk]; dsimp only
  rw [ib_false (!isAligned _ _ _) (by rw [hAlign]; rfl), hLoad]; dsimp only
  rw [ib_false (!leafTy.beq leafTy) (by rw [hLeafBeq]; rfl)]
  dsimp only; rw [hWp]; dsimp only; rw [hHaz]

/-- Everything the body of `MemoryId::id` needs from a valid `&MemoryId`. -/
private theorem memoryId_facts {cm : CallerMemory} {pv : PtrVal}
    (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared memT (.ptr pv) =
      .ok ()) :
    ∃ (aid : AllocId) (a : Allocation) (v : Val),
      pv.allocId = some aid ∧
      findAllocation aid (entryMemoryWithCaller cm).allocations = some a ∧
      (!a.live || !isInBounds a pv.offsetBytes.toNat 24 ||
        !isAligned a pv.offsetBytes.toNat 3) = false ∧
      Nat.blt (pv.offsetBytes.toNat + 0) (Nat.pow 2 64) = true ∧
      loadIndirectV2 (entryMemoryWithCaller cm) u64T
        ⟨aid, pv.offsetBytes.toNat + 0⟩ = .ok (some v) ∧
      checkValV2 v u64T = true ∧
      (∃ bits, v = .scalar ⟨.i64, false, truncateBits .i64 bits⟩) := by
  let ⟨aid, a, w, hAid, hFind, hChk, hDec⟩ :=
    refValid_rec_inv rfl layoutOfTyV2_mem rfl hRef
  let ⟨vs, _, hF⟩ := dv2_struct_inv hDec
  have hF' : decodeStructFieldsV2 profileV2TargetEndian
      ((a.bytes.drop pv.offsetBytes.toNat).take 24) [16, 0, 8]
      [nsT, u64T, MirTy.option (MirTy.box (MirTy.recSelf 2159889692))] =
      .ok (some vs) := hF
  let ⟨_, r0, _, hR0⟩ := dsf_cons_tail hF'
  let ⟨v1, _, _, hV1, _⟩ := dsf_cons_inv (fl := ⟨8, 3⟩) rfl hR0
  let ⟨bits1, hv1, hChk1⟩ := decInt_check hV1
  let ⟨hLive, hIn, hAl⟩ := chk_parts hChk
  have hLe0 : pv.offsetBytes.toNat + 0 ≤ a.bytes.length := by
    rw [Nat.add_zero]
    exact Nat.le_trans (Nat.le_add_right _ 24) (Nat.le_of_ble_eq_true hIn)
  exact ⟨aid, a, v1, hAid, hFind, hChk,
    entry_offset_blt_pow64 hCM hFind hLe0,
    load_u64_field hFind hLive hIn hAl (by decide) rfl hV1,
    hChk1, ⟨bits1, hv1⟩⟩

/-! ## Body 0: `MemoryId::id` -/

private theorem memoryId_id_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.ptr pv] =>
      match pv.allocId with
      | none => False
      | some aid =>
        ∃ v : Val,
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) u64T
            ⟨aid, pv.offsetBytes.toNat + 0⟩ = .ok (some v) ∧
          BehaviorV2 (entryProgForBody Captured.program 0) q
            (TerminalOut.returned ⟨v, q.callerMem⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ⟨pv, hQ, _, hRef⟩ := entry_ref_inv (pt := memT)
    (fun _ h => by cases h) (fun h => by cases h) rfl hValid
  let ⟨aid, a, v, hAid, hFind, hChk, hBlt0, hLoad, hVWf, ⟨bits, hV⟩⟩ :=
    memoryId_facts hCM hRef
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  have hStatic : BodyStaticAdmittedV2 (entryProgForBody Captured.program 0)
      Captured.body_0 = true := by
    unfold BodyStaticAdmittedV2; decide
  have hInit := initStateV2_ok_of (p := entryProgForBody Captured.program 0)
    (body := Captured.body_0) rfl hStatic hValid rfl
  rw [hQ] at hInit
  have hInitSt :
      initLocalsLoop Captured.body_0 [.ptr pv] 0 Captured.body_0.locals =
      [.immediate none, .immediate (some (.ptr pv))] := rfl
  rw [hInitSt] at hInit
  let L0 : List LocalSlot := [.immediate none, .immediate (some (.ptr pv))]
  let L1 : List LocalSlot := [.immediate (some v), .immediate (some (.ptr pv))]
  let ⟨hLive, hIn, hAl⟩ := chk_parts hChk
  -- bb0[0]: `_0 = copy ((*_1).1: u64)`, the `id` field at offset 0.
  have h01 : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_copy_deref_proj (pt := memT) (projs := [.field 1 u64T])
      (ptLay := ⟨24, 3⟩) (leafLay := ⟨8, 3⟩) (subOff := 0)
      rfl rfl rfl rfl rfl rfl rfl rfl layoutOfTyV2_mem rfl rfl
      layoutOfTyV2_u64 rfl hAid hFind
      (by rw [hBlt0]; rfl) (by rw [hLive, hIn, hAl]; rfl) (by rfl) hAl
      hLoad (writePlaceV2_imm_ok hVWf rfl rfl) rfl
  -- bb0 terminator: `return`.
  have hRet : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ =
      .done (.returned ⟨v, q.callerMem⟩) := by
    rw [evalStepV2_return_imm (p := entryProgForBody Captured.program 0)
      (frame := ⟨0, 0, 1, L1, none, none, none⟩) (mem := m0)
      (cm := q.callerMem)
      rfl rfl rfl rfl rfl rfl rfl (by rw [hV]; rfl) (by rw [hV]; rfl)
      (by rw [hV]; rfl) (by rw [hV]; rfl)]
    rw [returnMem_entry _ hCM]
  have hChain : ChainStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      (.done (.returned ⟨v, q.callerMem⟩)) :=
    ChainStepV2.step h01 (.base hRet)
  have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
  refine ⟨hRes.1, ?_⟩
  rw [hQ]
  show match pv.allocId with
    | none => False
    | some aid =>
      ∃ v : Val,
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) u64T
          ⟨aid, pv.offsetBytes.toNat + 0⟩ = .ok (some v) ∧
        BehaviorV2 (entryProgForBody Captured.program 0) q
          (TerminalOut.returned ⟨v, q.callerMem⟩)
  rw [hAid]
  exact ⟨v, hLoad, hRes.2⟩

/-! ## Top-Level Unit Verification Theorem -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, ?_⟩
      intro q hValid _
      exact (memoryId_id_correct q hValid).1
    | succ _ =>
      change none = some body at hBody
      cases hBody
  · intro q hValid
    exact (memoryId_id_correct q hValid).2

end Proof
