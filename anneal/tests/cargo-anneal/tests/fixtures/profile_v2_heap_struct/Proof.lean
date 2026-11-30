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
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Types -/

local notation "u8T" => MirTy.int IntWidth.i8 false

local notation "usizeT" => MirTy.int IntWidth.isize false

local notation "hashT" => MirTy.struct_ (StructLayout.mk 3736682287 32 0 [0])
  [MirTy.array (MirTy.int IntWidth.i8 false) 32]

local notation "boxT" => MirTy.box (MirTy.slice hashT)

local notation "sliceRefT" => MirTy.ref Mutability.shared (MirTy.slice hashT)

local notation "verT" => MirTy.struct_ (StructLayout.mk 3830533961 16 3 [0]) [boxT]

local notation "rsT" => MirTy.struct_ (StructLayout.mk 914548304 32 3 [16, 24, 0])
  [MirTy.int IntWidth.isize false, MirTy.int IntWidth.i32 false, boxT]

private theorem layoutOfTyV2_hash : layoutOfTyV2 hashT = some ⟨32, 0⟩ := rfl
private theorem layoutOfTyV2_box : layoutOfTyV2 boxT = some ⟨16, 3⟩ := rfl
private theorem layoutOfTyV2_ver : layoutOfTyV2 verT = some ⟨16, 3⟩ := rfl
private theorem layoutOfTyV2_rs : layoutOfTyV2 rsT = some ⟨32, 3⟩ := rfl
private theorem layoutOfTyV2_usize : layoutOfTyV2 usizeT = some ⟨8, 3⟩ := rfl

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

private theorem validate_eq (elem : MirTy) (sz : Nat) (bytes : List AllocByte) :
    ∀ (n off : Nat), validateSliceElemsV2 elem bytes sz off n =
      sliceElemsValidV2 elem sz n ((bytes.drop off).take (n * sz))
  | 0, _ => rfl
  | n + 1, off => by
    have h1 : ((bytes.drop off).take ((n + 1) * sz)).take sz =
        (bytes.drop off).take sz := by
      rw [tk_tk _ sz ((n + 1) * sz)
        (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_add_left _ _)]
    have h2 : ((bytes.drop off).take ((n + 1) * sz)).drop sz =
        (bytes.drop (off + sz)).take (n * sz) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (n * sz) sz, dr_tk, dr_dr]
    show (match decodeValV2 profileV2TargetEndian elem
          ((bytes.drop off).take sz) with
        | .ok (some _) => validateSliceElemsV2 elem bytes sz (off + sz) n
        | .ok none => .error .undefined
        | .error k => .error k) =
      (match decodeValV2 profileV2TargetEndian elem
          (((bytes.drop off).take ((n + 1) * sz)).take sz) with
        | .ok (some _) => sliceElemsValidV2 elem sz n
            (((bytes.drop off).take ((n + 1) * sz)).drop sz)
        | .ok none => .error .undefined
        | .error k => .error k)
    rw [h1, h2, validate_eq elem sz bytes n (off + sz)]

private theorem uint64_ofNat_toNat (c : UInt64) : UInt64.ofNat c.toNat = c := by
  cases c with
  | ofBitVec bv =>
    show UInt64.ofBitVec (BitVec.ofNat 64 bv.toNat) = UInt64.ofBitVec bv
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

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

private theorem chainStepV2_reachesResultV2 {p : Program} {s : State}
    {r : StepResult State TerminalOut}
    (hChain : ChainStepV2 p s r) :
    ∃ sEnd, ReachesV2 p s sEnd ∧ StepV2 p sEnd r := by
  induction hChain with
  | @base sEnd r h => exact ⟨sEnd, .refl sEnd, ⟨0, rfl, h⟩⟩
  | @step s s' r h _ ih =>
    let ⟨sEnd, hRest, hEnd⟩ := ih
    exact ⟨sEnd, ReachesV2.head ⟨0, rfl, h⟩ hRest, hEnd⟩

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

private inductive ChainTo (p : Program) : State → State → Prop where
  | refl (s : State) : ChainTo p s s
  | step {s s' s'' : State}
      (h : evalStepV2 p s = .step s')
      (rest : ChainTo p s' s'') : ChainTo p s s''

private theorem chainTo_chainStepV2 {p : Program} {s1 s2 : State}
    {r : StepResult State TerminalOut}
    (h1 : ChainTo p s1 s2) (h2 : ChainStepV2 p s2 r) :
    ChainStepV2 p s1 r := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact .step h (ih h2)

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

private theorem writePlaceV2_local_live {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem mem' : MemoryState}
    {dst : Place} {dstTy : MirTy} {val : Val}
    (hNoProj : dst.projection.isEmpty = true)
    (hWp : writePlaceV2 bodyLocals locals mem dst dstTy val =
      .ok (locals', mem')) :
    ∃ s, Trusted.MirSemantics.getElem? locals dst.localId = some s ∧
      s ≠ .dead := by
  have hP : dst.projection = [] := by
    cases h : dst.projection with
    | nil => rfl
    | cons _ _ => rw [h] at hNoProj; cases hNoProj
  unfold writePlaceV2 resolvePlaceDestV2 writePlaceDestV2 at hWp
  rw [hP] at hWp; dsimp only at hWp
  cases hChk : checkValV2 val dstTy with
  | false =>
    rw [hChk] at hWp; rw [ib_true (!false) rfl] at hWp; cases hWp
  | true =>
    rw [hChk] at hWp; rw [ib_false (!true) rfl] at hWp
    cases hDst : Trusted.MirSemantics.getElem? locals dst.localId with
    | none => rw [hDst] at hWp; cases hWp
    | some s =>
      cases s with
      | dead => rw [hDst] at hWp; cases hWp
      | immediate _ | indirect _ | partialTuple _ =>
        exact ⟨_, rfl, by intro h; cases h⟩

private theorem evalStepV2_coreCall {p : Program} {frame : FrameState}
    {mem mem2 mem3 : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock} {op : CoreCallOp} {args : List Operand} {dst : Place}
    {target : BasicBlockId} {uw : UnwindAction} {dstTy : MirTy}
    {typedArgs : List (MirTy × Val)} {resVal : Val}
    {locals1 locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hNoProj : dst.projection.isEmpty = true)
    (hTy : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hArgs : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (typedArgs, locals1, mem))
    (hCall :
      execCoreCallOpWithMem mem op typedArgs dstTy = .ok (resVal, mem2))
    (hWp : writePlaceV2 body.locals locals1 mem2 dst dstTy resVal =
      .ok (locals2, mem3)) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[
        { frame with
          blockIdx := target, stmtIdx := 0, locals := locals2 }], cm, mem3⟩
      := by
  rw [evalStepV2_term rfl hB hBB hEnd (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [ib_false (!dst.projection.isEmpty) (by rw [hNoProj]; rfl)]
  rw [hTy]; dsimp only; rw [hArgs]; dsimp only
  let ⟨slot, hSlot, hNeDead⟩ := writePlaceV2_local_live hNoProj hWp
  rw [hSlot]
  cases slot with
  | dead => exact False.elim (hNeDead rfl)
  | immediate _ | indirect _ | partialTuple _ =>
    dsimp only
    cases op
    case sliceSplitAt reqMut elem =>
      have hC : execSliceSplitAtCall mem reqMut elem typedArgs dstTy =
          .ok resVal mem2 := by
        unfold execCoreCallOpWithMem execAllocCoreCall execCoreCallWithMem
          execCoreContractOp at hCall
        dsimp only at hCall
        cases h : execSliceSplitAtCall mem reqMut elem typedArgs dstTy with
        | ok v m' => rw [h] at hCall; cases hCall; rfl
        | panicked => rw [h] at hCall; cases hCall
        | fault k => rw [h] at hCall; cases hCall
      dsimp only; rw [hC]; dsimp only; rw [hWp]; rfl
    all_goals (dsimp only; rw [hCall]; dsimp only; rw [hWp]; rfl)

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

private theorem u8_refsValidArr (m : MemoryState) :
    ∀ vs : List Val, refsValidInMemArray m u8T vs = true
  | [] => rfl
  | v :: vs => by
    change (refsValidInMem m u8T v && refsValidInMemArray m u8T vs) = true
    rw [u8_refsValidArr m vs]
    cases v <;> rfl

private theorem u8_spansArr :
    ∀ vs : List Val, refAccessSpansArray u8T vs = []
  | [] => rfl
  | v :: vs => by
    change refAccessSpans u8T v ++ refAccessSpansArray u8T vs = []
    rw [u8_spansArr vs]
    cases v <;> rfl

private theorem u8_allocIdsArr :
    ∀ vs : List Val, refAllocIdsArray u8T vs = []
  | [] => rfl
  | v :: vs => by
    change refAllocIds u8T v ++ refAllocIdsArray u8T vs = []
    rw [u8_allocIdsArr vs]
    cases v <;> rfl

private theorem u8_ptrAllocIdsArr :
    ∀ vs : List Val, ptrOrRefAllocIdsArray u8T vs = []
  | [] => rfl
  | v :: vs => by
    change ptrOrRefAllocIds u8T v ++ ptrOrRefAllocIdsArray u8T vs = []
    rw [u8_ptrAllocIdsArr vs]
    cases v <;> rfl

/-- Reference side conditions of returning a `[u8; n]`-field struct. -/
private theorem u8arr_struct_ret (cm : CallerMemory) (m : MemoryState)
    (l : StructLayout) (n : Nat) (x : Val) :
    refsStayInCallerMem cm (.struct_ l [.array u8T n]) (.tuple [x]) = true ∧
    refsValidInMem m (.struct_ l [.array u8T n]) (.tuple [x]) = true ∧
    spansPairwiseDisjoint
      (valueAccessSpans m (.struct_ l [.array u8T n]) (.tuple [x])) = true ∧
    hasEscapingRodataPtr cm m (.struct_ l [.array u8T n]) (.tuple [x]) =
      false := by
  have hValSpan :
      valueAccessSpans m (.struct_ l [.array u8T n]) (.tuple [x]) =
      refAccessSpans (.struct_ l [.array u8T n]) (.tuple [x]) := by
    unfold valueAccessSpans
    rw [ib_true (!tyHasNestedHeapHandleV2 (.struct_ l [.array u8T n])) rfl]
  rw [hValSpan]
  cases x with
  | array vs =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((refAllocIdsArray u8T vs ++ []).all _) = true
      rw [u8_allocIdsArr vs]; rfl
    · change (refsValidInMemArray m u8T vs && true) = true
      rw [u8_refsValidArr m vs]; rfl
    · change spansPairwiseDisjoint (refAccessSpansArray u8T vs ++ []) = true
      rw [u8_spansArr vs]; rfl
    · change anyRodataAllocId cm m (ptrOrRefAllocIdsArray u8T vs ++ []) =
        false
      rw [u8_ptrAllocIdsArr vs]; rfl
  | _ => exact ⟨rfl, rfl, rfl, rfl⟩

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

private theorem dv2_array (e : TargetEndian) (elem : MirTy) (len : Nat)
    (bs : List AllocByte) :
    decodeValV2 e (.array elem len) bs =
      (match layoutOfTyV2 elem with
       | none => .error .unsupported
       | some elemLay =>
         if !Nat.beq bs.length (len * elemLay.size) then
           .error .unsupported
         else
           match decodeFixedChunks elemLay.size (decodeValV2 e elem) len bs with
           | .error k => .error k
           | .ok none => .ok none
           | .ok (some vs) => .ok (some (.array vs))) := rfl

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

private theorem dsf_nil_inv {e : TargetEndian} {bs : List AllocByte}
    {r : List Val}
    (h : decodeStructFieldsV2 e bs [] [] = .ok (some r)) : r = [] := by
  have h' : (Except.ok (some []) : Except FaultKind (Option (List Val))) =
      .ok (some r) := h
  injection h' with h'
  injection h' with h'
  exact h'.symm

private theorem decodeValV2_box_slice_inv {endian : TargetEndian}
    {elem : MirTy} {bs : List AllocByte} {dv : Val}
    (h : decodeValV2 endian (.box (.slice elem)) bs = .ok (some dv)) :
    ∃ (p : PtrVal) (len : UInt64), dv = .boxPtr p (some len) := by
  delta decodeValV2 at h; dsimp only at h; delta decodeValV2._f at h
  try dsimp only at h
  rw [ib_true (isUnsizedTy (.slice elem)) rfl] at h
  cases hLen : !bs.length.beq 16 with
  | true => rw [hLen] at h; cases h
  | false =>
    rw [hLen] at h
    cases hP : initBytes? (List.take 8 bs) with
    | none => rw [hP] at h; cases h
    | some pRaw =>
      rw [hP] at h
      cases hProv : readPtrProv? (List.take 8 bs) with
      | none => rw [hProv] at h; cases h
      | some prov =>
        rw [hProv] at h
        cases hL : initBytes? (List.drop 8 bs) with
        | none => rw [hL] at h; cases h
        | some lRaw =>
          rw [hL] at h
          injection h with hSome
          injection hSome with hDv
          exact ⟨_, _, hDv.symm⟩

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
            refine ⟨bits, rfl, ?_⟩
            show checkVal (.scalar ⟨w, s, truncateBits w bits⟩) (.int w s) = true
            exact checkVal_int_iff.mpr ⟨_, rfl, truncateBits_idem w bits⟩

private theorem chunks_check {f : List AllocByte → Except FaultKind (Option Val)}
    {ty : MirTy}
    (hf : ∀ bs v, f bs = .ok (some v) → checkValV2 v ty = true) :
    ∀ (n : Nat) (bs : List AllocByte) (vs : List Val),
      decodeFixedChunks 1 f n bs = .ok (some vs) →
      vs.length = n ∧ checkValUniformV2 (fun v => checkValV2 v ty) vs = true
  | 0, bs, vs, h => by
    unfold decodeFixedChunks at h
    cases hE : bs.isEmpty with
    | false => rw [hE] at h; cases h
    | true =>
      rw [hE] at h
      injection h with h
      injection h with h
      subst h
      exact ⟨rfl, rfl⟩
  | n + 1, bs, vs, h => by
    unfold decodeFixedChunks at h
    cases h1 : f (bs.take 1) with
    | error k => rw [h1] at h; cases h
    | ok o1 =>
      cases h2 : decodeFixedChunks 1 f n (bs.drop 1) with
      | error k => rw [h1, h2] at h; cases o1 <;> cases h
      | ok o2 =>
        rw [h1, h2] at h
        cases o1 with
        | none => cases h
        | some v =>
          cases o2 with
          | none => cases h
          | some vs' =>
            injection h with h
            injection h with h
            subst h
            let ⟨hLen, hAll⟩ := chunks_check hf n (bs.drop 1) vs' h2
            refine ⟨by rw [List.length_cons, hLen], ?_⟩
            show (checkValV2 v ty &&
              checkValUniformV2 (fun v => checkValV2 v ty) vs') = true
            rw [hf _ _ h1, hAll]; rfl

/-- A decoded `Hash` is a well-formed `Hash` value with no references. -/
private theorem decHash_inv {bs : List AllocByte} {w : Val}
    (h : decodeValV2 profileV2TargetEndian hashT bs = .ok (some w)) :
    ∃ x, w = .tuple [x] ∧ checkValV2 w hashT = true := by
  let ⟨vs, hw, hF⟩ := dv2_struct_inv h
  let ⟨x, rest, hvs, hX, hRest⟩ := dsf_cons_inv (fl := ⟨32, 0⟩) rfl hF
  have hNil := dsf_nil_inv hRest
  subst hw hvs hNil
  refine ⟨x, rfl, ?_⟩
  rw [dv2_array] at hX
  have hU8 : layoutOfTyV2 u8T = some ⟨1, 0⟩ := rfl
  rw [hU8] at hX
  try dsimp only at hX
  cases hN : !Nat.beq ((List.drop 0 bs).take 32).length (32 * 1) with
  | true => rw [hN] at hX; cases hX
  | false =>
    rw [hN, ib_false false rfl] at hX
    cases hC : decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian u8T) 32
        ((List.drop 0 bs).take 32) with
    | error k => rw [hC] at hX; cases hX
    | ok o =>
      cases o with
      | none => rw [hC] at hX; cases hX
      | some vs =>
        rw [hC] at hX
        injection hX with hX
        injection hX with hX
        subst hX
        let ⟨hLen, hAll⟩ := chunks_check
          (fun _ _ hd => let ⟨_, _, hc⟩ := decInt_check hd; hc) 32 _ vs hC
        show (checkValV2 (.array vs) (.array u8T 32) && true) = true
        show ((Nat.beq vs.length 32 &&
          checkValUniformV2 (fun v => checkValV2 v u8T) vs) && true) = true
        rw [hLen, hAll]; rfl

/-! ## Initialization of Decoded `Hash` Bytes -/

private theorem initBytes_allInit : ∀ {bs : List AllocByte} {raw : List UInt8},
    initBytes? bs = some raw → isSliceAllInit bs = true
  | [], _, _ => rfl
  | .uninit :: _, _, h => by cases h
  | .init b _ :: rest, raw, h => by
    cases hR : initBytes? rest with
    | none =>
      have h' : (match initBytes? rest with
          | some bs => some (b :: bs)
          | none => none) = some raw := h
      rw [hR] at h'
      cases h'
    | some r => exact (initBytes_allInit hR : isSliceAllInit rest = true)

/-- A decoded integer comes from fully initialized bytes. -/
private theorem decInt_init {w : IntWidth} {s : Bool} {bs : List AllocByte}
    {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.int w s) bs = .ok (some v)) :
    isSliceAllInit bs = true := by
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
        | some raw => exact initBytes_allInit hI

private theorem chunks_init {f : List AllocByte → Except FaultKind (Option Val)}
    (hf : ∀ bs v, f bs = .ok (some v) → isSliceAllInit bs = true) :
    ∀ (n : Nat) (bs : List AllocByte) (vs : List Val),
      decodeFixedChunks 1 f n bs = .ok (some vs) → isSliceAllInit bs = true
  | 0, bs, vs, h => by
    unfold decodeFixedChunks at h
    cases bs with
    | nil => rfl
    | cons x xs =>
      rw [ib_false (x :: xs).isEmpty rfl] at h
      cases h
  | n + 1, bs, vs, h => by
    unfold decodeFixedChunks at h
    cases h1 : f (bs.take 1) with
    | error k => rw [h1] at h; cases h
    | ok o1 =>
      cases h2 : decodeFixedChunks 1 f n (bs.drop 1) with
      | error k => rw [h1, h2] at h; cases o1 <;> cases h
      | ok o2 =>
        rw [h1, h2] at h
        cases o1 with
        | none => cases h
        | some v =>
          cases o2 with
          | none => cases h
          | some vs' =>
            have hA := hf _ _ h1
            have hB := chunks_init hf n (bs.drop 1) vs' h2
            cases bs with
            | nil => rfl
            | cons x xs =>
              cases x with
              | uninit => cases hA
              | init b p => exact hB

/-- A decoded `Hash` (`[u8; 32]`, no padding) comes from fully initialized
bytes. -/
private theorem decHash_init {bs : List AllocByte} {w : Val}
    (h : decodeValV2 profileV2TargetEndian hashT bs = .ok (some w)) :
    isSliceAllInit ((bs.drop 0).take 32) = true := by
  let ⟨_, _, hF⟩ := dv2_struct_inv h
  let ⟨_, _, _, hX, _⟩ := dsf_cons_inv (fl := ⟨32, 0⟩) rfl hF
  rw [dv2_array] at hX
  have hU8 : layoutOfTyV2 u8T = some ⟨1, 0⟩ := rfl
  rw [hU8] at hX
  try dsimp only at hX
  cases hN : !Nat.beq ((List.drop 0 bs).take 32).length (32 * 1) with
  | true => rw [hN] at hX; cases hX
  | false =>
    rw [hN, ib_false false rfl] at hX
    cases hC : decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian u8T) 32
        ((List.drop 0 bs).take 32) with
    | error k => rw [hC] at hX; cases hX
    | ok o =>
      cases o with
      | none => rw [hC] at hX; cases hX
      | some vs' => exact chunks_init (fun _ _ hd => decInt_init hd) 32 _ vs' hC

private theorem tk_add : ∀ (l : List AllocByte) (m n : Nat),
    l.take (m + n) = l.take m ++ (l.drop m).take n
  | l, 0, n => by rw [Nat.zero_add]; rfl
  | [], m + 1, n => by rw [tk_nil, tk_nil, dr_nil, tk_nil]; try rfl
  | x :: xs, m + 1, n => by
    rw [Nat.add_right_comm]
    show x :: xs.take (m + n) = x :: (xs.take m ++ (xs.drop m).take n)
    rw [tk_add xs m n]

private theorem isSliceAllInit_append :
    ∀ (A B : List AllocByte),
      isSliceAllInit (A ++ B) = (isSliceAllInit A && isSliceAllInit B)
  | [], _ => rfl
  | .uninit :: _, _ => rfl
  | .init _ _ :: rest, B => isSliceAllInit_append rest B

/-- `n` valid `Hash` elements span `n * 32` initialized bytes. -/
private theorem sliceHash_init :
    ∀ (n : Nat) (bs : List AllocByte),
      sliceElemsValidV2 hashT 32 n bs = .ok () →
      isSliceAllInit (bs.take (n * 32)) = true
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | n + 1, bs, h => by
    have h' : (match decodeValV2 profileV2TargetEndian hashT (bs.take 32) with
        | .ok (some _) => sliceElemsValidV2 hashT 32 n (bs.drop 32)
        | .ok none => .error .undefined
        | .error k => .error k) = .ok () := h
    cases hD : decodeValV2 profileV2TargetEndian hashT (bs.take 32) with
    | error k => rw [hD] at h'; cases h'
    | ok o =>
      cases o with
      | none => rw [hD] at h'; cases h'
      | some w =>
        rw [hD] at h'
        have hA : isSliceAllInit (bs.take 32) = true := by
          have h0 : isSliceAllInit ((bs.take 32).take 32) = true :=
            decHash_init hD
          rw [tk_tk bs 32 32 (Nat.le_refl 32)] at h0
          exact h0
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (n * 32) 32, tk_add,
          isSliceAllInit_append, hA, sliceHash_init n (bs.drop 32) h']
        try rfl

/-! ## Owned Heap Validity -/

private theorem allocIdListContains_nil (x : AllocId) :
    allocIdListContains x [] = false := rfl

private theorem ovm_box {m : MemoryState} {bp : PtrVal} {len : UInt64}
    (h : ownedValidInMem m false boxT (.boxPtr bp (some len)) = .ok ()) :
    ownedHeapBufValidInMem m false hashT bp len len = .ok () := by
  unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2 recOwnedWalkV2 at h
  rw [show recResolveV2 none hashT = some hashT from rfl] at h
  try dsimp only at h
  unfold recEnterBufV2 at h
  try dsimp only at h
  rw [layoutOfTyV2_hash] at h
  try dsimp only at h
  revert h
  cases !Nat.beq (len.toNat * 32) 0 <;>
  (try dsimp only) <;>
  cases bp.allocId <;>
  (intro h
   try dsimp only at h
   try rw [ib_false _ (allocIdListContains_nil _)] at h
   try dsimp only at h
   cases hH : ownedHeapBufValidInMem m false hashT bp len len with
   | error k => rw [hH] at h; cases h
   | ok u => cases u; rfl)

private theorem ovm_ver {m : MemoryState} {bv : Val}
    (h : ownedValidInMem m false verT (.tuple [bv]) = .ok ()) :
    ownedValidInMem m false boxT bv = .ok () := by
  unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2 recOwnedWalkV2
    recOwnedWalkListV2 at h
  unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2
  cases hW : recOwnedWalkV2 m false
      (recOwnedValidAtV2 m false (m.allocations.length + 1)) none [] boxT bv with
  | error k => rw [hW] at h; cases h
  | ok vis' => rfl

private theorem ovm_rs {m : MemoryState} {s0 s1 : ScalarVal} {bv : Val}
    (h : ownedValidInMem m false rsT
      (.tuple [.scalar s0, .scalar s1, bv]) = .ok ()) :
    ownedValidInMem m false boxT bv = .ok () := by
  unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2 recOwnedWalkV2
    recOwnedWalkListV2 at h
  try dsimp only [recOwnedWalkV2, recOwnedWalkListV2] at h
  unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2
  cases hW : recOwnedWalkV2 m false
      (recOwnedValidAtV2 m false (m.allocations.length + 1)) none [] boxT bv with
  | error k => rw [hW] at h; cases h
  | ok vis' => rfl

/-- The owned `Box<[Hash]>` buffer is a valid `&[Hash]`, and its pointer has
`isize` width and (when it has provenance) a live allocation. -/
private theorem owned_hash_slice_ok {m : MemoryState} {bp : PtrVal}
    {len : UInt64}
    (hOwn : ownedHeapBufValidInMem m false hashT bp len len = .ok ()) :
    bp.width = .isize ∧
    refValidInMem m .shared (.slice hashT) (.slicePtr bp len) = .ok () ∧
    (∀ baid, bp.allocId = some baid →
      ∃ a, findAllocation baid m.allocations = some a) := by
  have hBuf : heapBufValidInMem m false hashT bp len len = .ok () := by
    unfold ownedHeapBufValidInMem at hOwn
    cases hH : heapBufValidInMem m false hashT bp len len with
    | error k => rw [hH] at hOwn; cases hOwn
    | ok u => cases u; rfl
  unfold heapBufValidInMem at hBuf
  cases hW : IntWidth.beq bp.width .isize with
  | false => rw [hW] at hBuf; cases hBuf
  | true =>
    have hWEq : bp.width = .isize := by
      cases hpw : bp.width <;> rw [hpw] at hW <;> first | rfl | cases hW
    rw [hW, ib_false (!true) rfl, layoutOfTyV2_hash] at hBuf
    try dsimp only at hBuf
    rw [ib_false (!Nat.beq 32 0 && !Nat.ble len.toNat len.toNat)
      (by rw [Nat.ble_eq_true_of_le (Nat.le_refl _)]; rfl)] at hBuf
    cases hBound : Nat.blt (len.toNat * 32) isizeMaxBytes with
    | false => rw [hBound] at hBuf; cases hBuf
    | true =>
      rw [hBound, ib_false (!true) rfl, ib_false (Nat.beq 32 0) rfl] at hBuf
      refine ⟨hWEq, ?_⟩
      unfold refValidInMem
      try dsimp only
      rw [ib_false (!isSizedNoRefV2Ty hashT && !isOwnedDataTyV2 hashT) rfl]
      rw [layoutOfTyV2_hash]
      try dsimp only
      rw [ib_false (Nat.blt 0 len.toNat && !isInhabitedV2Ty hashT)
        (by rw [show isInhabitedV2Ty hashT = true from rfl, Bool.not_true,
          Bool.and_false])]
      unfold sliceRefRawCheck
      try dsimp only
      rw [ib_false (!Nat.blt (len.toNat * 32) isizeMaxBytes)
        (by rw [hBound]; rfl)]
      cases hZ : Nat.beq len.toNat 0 with
      | true =>
        rw [hZ, ib_true true rfl] at hBuf
        have hLen0 : len.toNat = 0 := Nat.eq_of_beq_eq_true hZ
        unfold zeroCapPtrValidInMem at hBuf
        cases hAid : bp.allocId with
        | none =>
          rw [hAid] at hBuf
          try dsimp only at hBuf
          cases hOff : (Nat.beq bp.offsetBytes.toNat 0 ||
              !Nat.beq (Nat.mod bp.offsetBytes.toNat (Nat.pow 2 0)) 0) with
          | true => rw [hOff] at hBuf; cases hBuf
          | false =>
            try dsimp only
            rw [hLen0, Nat.zero_mul]
            have hO0 : Nat.beq bp.offsetBytes.toNat 0 = false := by
              cases h0 : Nat.beq bp.offsetBytes.toNat 0 with
              | false => rfl
              | true => rw [h0] at hOff; cases hOff
            rw [hO0]
            rw [ib_false (false || Nat.blt 0 0) rfl]
            rw [ib_false (!Nat.beq (Nat.mod bp.offsetBytes.toNat (Nat.pow 2 0)) 0)
              (by show (!(Nat.beq (bp.offsetBytes.toNat % 1) 0)) = false
                  rw [Nat.mod_one]; rfl)]
            exact ⟨rfl, fun _ h => by cases h⟩
        | some aid =>
          rw [hAid] at hBuf
          try dsimp only at hBuf
          cases hFind : findAllocation aid m.allocations with
          | none => rw [hFind] at hBuf; cases hBuf
          | some a =>
            rw [hFind] at hBuf
            try dsimp only at hBuf
            cases hChk : (!a.live || !isInBounds a bp.offsetBytes.toNat 0 ||
                !isAligned a bp.offsetBytes.toNat 0) with
            | true => rw [hChk] at hBuf; cases hBuf
            | false =>
              try dsimp only
              rw [hLen0, Nat.zero_mul]
              try rw [hFind]
              try dsimp only
              rw [ib_false _ hChk]
              rw [ib_false (Mutability.beq .shared .mut && Nat.blt 0 0 &&
                !Mutability.beq a.mutability .mut) rfl]
              exact ⟨rfl, fun b hb => by cases hb; exact ⟨a, hFind⟩⟩
      | false =>
        rw [hZ, ib_false false rfl] at hBuf
        cases hAid : bp.allocId with
        | none => rw [hAid] at hBuf; cases hBuf
        | some aid =>
          rw [hAid] at hBuf
          try dsimp only at hBuf
          cases hFind : findAllocation aid m.allocations with
          | none => rw [hFind] at hBuf; cases hBuf
          | some a =>
            rw [hFind] at hBuf
            try dsimp only at hBuf
            cases hChk : (!a.live ||
                !isInBounds a bp.offsetBytes.toNat (len.toNat * 32) ||
                !isAligned a bp.offsetBytes.toNat 0) with
            | true => rw [hChk] at hBuf; cases hBuf
            | false =>
              rw [hChk, ib_false false rfl,
                ib_false (false && !Mutability.beq a.mutability .mut) rfl,
                ib_false (isIntMirTy hashT) rfl] at hBuf
              try dsimp only
              try rw [hFind]
              try dsimp only
              rw [ib_false _ hChk]
              rw [ib_false (Mutability.beq .shared .mut &&
                Nat.blt 0 (len.toNat * 32) &&
                !Mutability.beq a.mutability .mut) rfl]
              try dsimp only
              rw [ib_false (false || Nat.beq 32 0) rfl, validate_eq, hBuf]
              exact ⟨rfl, fun b hb => by cases hb; exact ⟨a, hFind⟩⟩

/-! ## Reference and Load Helpers -/

/-- Inversion of a valid shared reference to a struct of positive size. -/
private theorem refValid_struct_inv {m : MemoryState} {l : StructLayout}
    {fs : List MirTy} {lay : LayoutData} {pv : PtrVal}
    (hAdm : isOwnedDataTyV2 (.struct_ l fs) = true)
    (hLay : layoutOfTyV2 (.struct_ l fs) = some lay)
    (hPos : Nat.blt 0 lay.size = true)
    (hRef : refValidInMem m .shared (.struct_ l fs) (.ptr pv) = .ok ()) :
    ∃ (aid : AllocId) (a : Allocation) (w : Val),
      pv.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧
      (!a.live || !isInBounds a pv.offsetBytes.toNat lay.size ||
        !isAligned a pv.offsetBytes.toNat lay.alignLog2) = false ∧
      decodeValV2 profileV2TargetEndian (.struct_ l fs)
        ((a.bytes.drop pv.offsetBytes.toNat).take lay.size) = .ok (some w) ∧
      ownedValidInMem m false (.struct_ l fs) w = .ok () := by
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
        cases hDec : decodeValV2 profileV2TargetEndian (.struct_ l fs)
            ((a.bytes.drop pv.offsetBytes.toNat).take lay.size) with
        | error k => rw [hDec] at hRef; cases hRef
        | ok o =>
          cases o with
          | none => rw [hDec] at hRef; cases hRef
          | some w =>
            rw [hDec] at hRef
            exact ⟨aid, a, w, rfl, hFind, hChk, hDec, hRef⟩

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

/-- Load the `Box<[Hash]>` field at byte offset `k` of an `s`-byte struct
window. -/
private theorem load_box_field {m : MemoryState} {aid : AllocId}
    {a : Allocation} {off k s : Nat} {bv : Val}
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true) (hIn : isInBounds a off s = true)
    (hAl : isAligned a off 3 = true) (hk : k + 16 ≤ s) (hk8 : k % 8 = 0)
    (hDec : decodeValV2 profileV2TargetEndian boxT
      ((((a.bytes.drop off).take s).drop k).take 16) = .ok (some bv)) :
    loadIndirectV2 m boxT ⟨aid, off + k⟩ = .ok (some bv) := by
  unfold loadIndirectV2 readBytes
  rw [layoutOfTyV2_box]
  try dsimp only
  rw [hFind]
  try dsimp only
  rw [ib_false (Nat.beq 16 0) rfl]
  rw [ib_false _ (by rw [hLive, inBounds_sub hIn hk, aligned_add hAl hk8]; rfl)]
  try dsimp only
  rw [← field_window a.bytes off k 16 s hk]
  exact hDec

/-- Load the `usize` field at byte offset `k` of an `s`-byte struct window. -/
private theorem load_usize_field {m : MemoryState} {aid : AllocId}
    {a : Allocation} {off k s : Nat} {v : Val}
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true) (hIn : isInBounds a off s = true)
    (hAl : isAligned a off 3 = true) (hk : k + 8 ≤ s) (hk8 : k % 8 = 0)
    (hDec : decodeValV2 profileV2TargetEndian usizeT
      ((((a.bytes.drop off).take s).drop k).take 8) = .ok (some v)) :
    loadIndirectV2 m usizeT ⟨aid, off + k⟩ = .ok (some v) := by
  unfold loadIndirectV2 readBytes
  rw [layoutOfTyV2_usize]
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
    {dstOld : Option Val}
    (hDstSlot : Trusted.MirSemantics.getElem? frame.locals dst =
      some (.immediate dstOld)) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem⟩ := by
  have hHaz : checkAssignCopyHazardV2 body.locals frame.locals mem (.local dst)
      leafTy (.use (.copy ⟨ptrLid, .deref :: projs⟩)) = .ok () := by
    unfold checkAssignCopyHazardV2; dsimp only
    cases isMemoryCopyReprTyV2 leafTy with
    | false => rfl
    | true =>
      rw [ib_false (!true) rfl]
      unfold destCopySpanV2 srcPlaceCopySpanV2; dsimp only
      rw [hDstSlot, hPtrTy, hSlot]; dsimp only
      rw [hAid]; dsimp only
      rw [ib_false projs.isEmpty hNe, hProj]; dsimp only
      rw [hLeafLay]; rfl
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
  rw [ib_false (!leafTy.beq leafTy) (by rw [MirTy.beq_iff.mpr rfl]; rfl)]
  dsimp only; rw [hWp]; dsimp only; rw [hHaz]

private def isNotRefMirTy : MirTy → Bool
  | .ref _ _ => false
  | _ => true

/-- `dst = copy (*ptr)` through a shared reference to a sized non-reference
pointee. -/
private theorem evalStepV2_assign_copy_deref {p : Program} {frame : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {body : Body} {bb : BasicBlock}
    {dst ptrLid : LocalId} {valTy : MirTy} {pv : PtrVal}
    {aid : AllocId} {lay : LayoutData} {resVal : Val}
    {locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.use (.copy ⟨ptrLid, [.deref]⟩))))
    (hDstTy : placeStaticTyV2 body.locals ⟨dst, []⟩ = some valTy)
    (hPtrTy : Trusted.MirSemantics.getElem? body.locals ptrLid =
      some (.ref .shared valTy))
    (hUnsized : isUnsizedTy valTy = false)
    (hLay : layoutOfTyV2 valTy = some lay)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals ptrLid =
      some (.immediate (some (.ptr pv))))
    (hAid : pv.allocId = some aid)
    (hLoad : loadIndirectV2 mem valTy ⟨aid, pv.offsetBytes.toNat⟩ =
      .ok (some resVal))
    (hWp : writePlaceV2 body.locals frame.locals mem ⟨dst, []⟩ valTy resVal =
      .ok (locals2, mem))
    {dstOld : Option Val}
    (hDstSlot : Trusted.MirSemantics.getElem? frame.locals dst =
      some (.immediate dstOld))
    (hNonRef : isNotRefMirTy valTy = true := by rfl) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem⟩ := by
  have hHaz : checkAssignCopyHazardV2 body.locals frame.locals mem (.local dst)
      valTy (.use (.copy ⟨ptrLid, [.deref]⟩)) = .ok () := by
    unfold checkAssignCopyHazardV2; dsimp only
    cases isMemoryCopyReprTyV2 valTy with
    | false => rfl
    | true =>
      rw [ib_false (!true) rfl]
      unfold destCopySpanV2 srcPlaceCopySpanV2; dsimp only
      rw [hDstSlot, hPtrTy, hSlot]; dsimp only
      rw [hAid]; dsimp only
      rw [ib_true ([] : List ProjectionElem).isEmpty rfl, hLay]; rfl
  rw [writePlaceV2_local] at hWp
  rw [evalStepV2_stmt rfl hB hBB hSt]
  unfold evalStatementV2; dsimp only; rw [hDstTy]; dsimp only
  unfold resolvePlaceDestV2; dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2; dsimp only
  rw [hPtrTy, hSlot]; dsimp only
  rw [ib_false (isUnsizedTy valTy) hUnsized]
  rw [hLay]; dsimp only
  rw [ib_false false rfl, ib_false (![].isEmpty) rfl]
  rw [hAid]; dsimp only
  rw [hLoad]; dsimp only
  cases valTy with
  | ref _ _ => cases hNonRef
  | _ =>
    dsimp only
    rw [ib_false (!MirTy.beq _ _) (by rw [MirTy.beq_iff.mpr rfl]; rfl)]
    dsimp only; rw [hWp]; dsimp only; rw [hHaz]

/-- `dst = boxAsRef(copy src)` for a `Box<[Hash]>` local. -/
private theorem evalStepV2_assign_boxAsRef {p : Program}
    {frame : FrameState} {mem : MemoryState} {cm : CallerMemory}
    {body : Body} {bb : BasicBlock} {dst src : LocalId}
    {pv : PtrVal} {len : UInt64} {locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.cast .boxAsRef (.copy ⟨src, []⟩) sliceRefT)))
    (hDstTy : placeStaticTyV2 body.locals ⟨dst, []⟩ = some sliceRefT)
    (hSrcTy : Trusted.MirSemantics.getElem? body.locals src = some boxT)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals src =
      some (.immediate (some (.boxPtr pv (some len)))))
    (hRef : refValidInMem mem .shared (.slice hashT) (.slicePtr pv len) = .ok ())
    (hWp : writePlaceV2 body.locals frame.locals mem ⟨dst, []⟩ sliceRefT
      (.slicePtr pv len) = .ok (locals2, mem)) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem⟩ := by
  rw [writePlaceV2_local] at hWp
  rw [evalStepV2_stmt rfl hB hBB hSt]
  unfold evalStatementV2; dsimp only; rw [hDstTy]; dsimp only
  unfold resolvePlaceDestV2; dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2; dsimp only
  rw [hSrcTy, hSlot]; dsimp only
  rw [ib_false (!isSupportedV2LocalTy boxT) rfl]
  rw [ib_false false rfl]
  unfold evalCastKindV2; dsimp only
  rw [ib_false (!MirTy.beq sliceRefT sliceRefT) rfl]
  rw [ib_false (!MirTy.beq (.slice hashT) (.slice hashT)) rfl]
  rw [hRef]; dsimp only; rw [hWp]; rfl

/-- `dst = &(*src)` reborrowing a `&[Hash]` local. -/
private theorem evalStepV2_assign_reborrow_slice {p : Program}
    {frame : FrameState} {mem : MemoryState} {cm : CallerMemory}
    {body : Body} {bb : BasicBlock} {dst src : LocalId}
    {pv : PtrVal} {len : UInt64} {locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.ref .shared ⟨src, [.deref]⟩)))
    (hDstTy : placeStaticTyV2 body.locals ⟨dst, []⟩ = some sliceRefT)
    (hSrcTy : Trusted.MirSemantics.getElem? body.locals src = some sliceRefT)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals src =
      some (.immediate (some (.slicePtr pv len))))
    (hRef : refValidInMem mem .shared (.slice hashT) (.slicePtr pv len) = .ok ())
    (hWp : writePlaceV2 body.locals frame.locals mem ⟨dst, []⟩ sliceRefT
      (.slicePtr pv len) = .ok (locals2, mem)) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem⟩ := by
  rw [writePlaceV2_local] at hWp
  rw [evalStepV2_stmt rfl hB hBB hSt]
  unfold evalStatementV2; dsimp only; rw [hDstTy]; dsimp only
  unfold resolvePlaceDestV2; dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  unfold evalRvalueV2 evalRefRvalueV2; dsimp only
  rw [hSrcTy, hSlot]; dsimp only
  rw [ib_false (Mutability.beq .shared .shared &&
      Mutability.beq .shared .mut) rfl]
  rw [ib_false (!MirTy.beq sliceRefT sliceRefT) rfl]
  rw [hRef]; dsimp only; rw [hWp]; rfl

/-- `dst = &(*src).0` borrowing the `Box<[Hash]>` field of a `&Verifier`. -/
private theorem evalStepV2_assign_ref_box_field {p : Program}
    {frame : FrameState} {mem : MemoryState} {cm : CallerMemory}
    {body : Body} {bb : BasicBlock} {dst src : LocalId}
    {pv : PtrVal} {aid : AllocId} {a : Allocation} {locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.ref .shared ⟨src, [.deref, .field 0 boxT]⟩)))
    (hDstTy : placeStaticTyV2 body.locals ⟨dst, []⟩ =
      some (.ref .shared boxT))
    (hSrcTy : Trusted.MirSemantics.getElem? body.locals src =
      some (.ref .shared verT))
    (hSlot : Trusted.MirSemantics.getElem? frame.locals src =
      some (.immediate (some (.ptr pv))))
    (hAid : pv.allocId = some aid)
    (hFind : findAllocation aid mem.allocations = some a)
    (hChk : (!a.live || !isInBounds a pv.offsetBytes.toNat 16 ||
      !isAligned a pv.offsetBytes.toNat 3) = false)
    (hRef : refValidInMem mem .shared boxT
      (.ptr ⟨some aid, UInt64.ofNat (pv.offsetBytes.toNat + 0), .isize⟩) =
        .ok ())
    (hWp : writePlaceV2 body.locals frame.locals mem ⟨dst, []⟩
      (.ref .shared boxT)
      (.ptr ⟨some aid, UInt64.ofNat (pv.offsetBytes.toNat + 0), .isize⟩) =
        .ok (locals2, mem)) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem⟩ := by
  rw [writePlaceV2_local] at hWp
  rw [evalStepV2_stmt rfl hB hBB hSt]
  unfold evalStatementV2; dsimp only; rw [hDstTy]; dsimp only
  unfold resolvePlaceDestV2; dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  unfold evalRvalueV2 evalRefRvalueV2; dsimp only
  dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  unfold placeAddrV2 projectDerefPlaceV2; dsimp only
  rw [hSrcTy, hSlot]; dsimp only
  rw [ib_false (isUnsizedTy verT) rfl, layoutOfTyV2_ver]
  have hProj : projectMemoryLayoutV2 verT [.field 0 boxT] = .ok (boxT, 0) := rfl
  rw [hProj]; dsimp only
  rw [ib_false _ (by
    rw [Nat.blt_eq.mpr (by rw [Nat.add_zero]; exact pv.offsetBytes.toBitVec.isLt)]
    rfl)]
  rw [hAid]; dsimp only
  rw [hFind]; dsimp only
  rw [ib_false (true && _) (by rw [hChk]; rfl)]
  rw [ib_false (Nat.blt 0 0 && _) rfl]; dsimp only
  rw [ib_false (Mutability.beq .shared .shared &&
      Mutability.beq .shared .mut) rfl]
  rw [ib_false (!MirTy.beq (.ref .shared boxT) (.ref .shared boxT)) rfl]
  rw [hRef]; dsimp only; rw [hWp]; rfl

private theorem execCoreCallOpWithMem_sliceLen {m : MemoryState}
    {p : PtrVal} {len : UInt64}
    (hRef : refValidInMem m .shared (.slice hashT) (.slicePtr p len) = .ok ()) :
    execCoreCallOpWithMem m .sliceLen [(sliceRefT, .slicePtr p len)] usizeT =
      .ok (.scalar
        ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩,
        m) := by
  unfold execCoreCallOpWithMem execAllocCoreCall; dsimp only
  unfold execCoreCallWithMem; dsimp only
  unfold execCoreCallOp; dsimp only
  rw [ib_false (!MirTy.beq usizeT usizeT) rfl]
  rw [hRef]

/-! ## Struct Facts Shared by the Bodies -/

/-- Everything the bodies of `Verifier` need from a valid `&Verifier`. -/
private theorem verifier_facts {cm : CallerMemory} {pv : PtrVal}
    (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared verT (.ptr pv) =
      .ok ()) :
    ∃ (aid : AllocId) (a : Allocation) (bp : PtrVal) (len : UInt64),
      pv.allocId = some aid ∧
      findAllocation aid (entryMemoryWithCaller cm).allocations = some a ∧
      (!a.live || !isInBounds a pv.offsetBytes.toNat 16 ||
        !isAligned a pv.offsetBytes.toNat 3) = false ∧
      Nat.blt (pv.offsetBytes.toNat + 0) (Nat.pow 2 64) = true ∧
      loadIndirectV2 (entryMemoryWithCaller cm) boxT
        ⟨aid, pv.offsetBytes.toNat + 0⟩ = .ok (some (.boxPtr bp (some len))) ∧
      refValidInMem (entryMemoryWithCaller cm) .shared boxT
        (.ptr ⟨some aid, pv.offsetBytes, .isize⟩) = .ok () ∧
      bp.width = .isize ∧
      refValidInMem (entryMemoryWithCaller cm) .shared (.slice hashT)
        (.slicePtr bp len) = .ok () ∧
      (∀ baid, bp.allocId = some baid →
        ∃ b, findAllocation baid cm.allocations = some b) := by
  let ⟨aid, a, w, hAid, hFind, hChk, hDec, hOwn⟩ :=
    refValid_struct_inv rfl layoutOfTyV2_ver rfl hRef
  let ⟨vs, hw, hF⟩ := dv2_struct_inv hDec
  let ⟨bv, rest, hvs, hBox, hRest⟩ := dsf_cons_inv layoutOfTyV2_box hF
  have hNil := dsf_nil_inv hRest
  subst hw hvs hNil
  let ⟨bp, len, hbv⟩ := decodeValV2_box_slice_inv hBox
  subst hbv
  have hOwnBox := ovm_ver hOwn
  let ⟨hW, hSlice, hProv⟩ := owned_hash_slice_ok (ovm_box hOwnBox)
  let ⟨hLive, hIn, hAl⟩ := chk_parts hChk
  have hLe : pv.offsetBytes.toNat + 0 ≤ a.bytes.length := by
    rw [Nat.add_zero]
    exact Nat.le_trans (Nat.le_add_right _ 16) (Nat.le_of_ble_eq_true hIn)
  have hBoxRef : refValidInMem (entryMemoryWithCaller cm) .shared boxT
      (.ptr ⟨some aid, pv.offsetBytes, .isize⟩) = .ok () := by
    unfold refValidInMem
    try dsimp only
    rw [ib_false (!isSupportedV2PointeeTy boxT && !isOwnedDataTyV2 boxT) rfl]
    rw [layoutOfTyV2_box]
    try dsimp only
    rw [hFind]
    try dsimp only
    rw [ib_false _ hChk]
    rw [ib_false (Mutability.beq .shared .mut && Nat.blt 0 16 &&
      !Mutability.beq a.mutability .mut) rfl]
    try dsimp only
    have hWin : (a.bytes.drop pv.offsetBytes.toNat).take 16 =
        (((a.bytes.drop pv.offsetBytes.toNat).take 16).drop 0).take 16 := by
      rw [field_window a.bytes pv.offsetBytes.toNat 0 16 16 (Nat.le_refl _),
        Nat.add_zero]
    rw [hWin, hBox]
    exact hOwnBox
  refine ⟨aid, a, bp, len, hAid, hFind, hChk,
    entry_offset_blt_pow64 hCM hFind hLe,
    load_box_field hFind hLive hIn hAl (Nat.le_refl _) rfl hBox,
    hBoxRef, hW, hSlice, hProv⟩

/-- Everything the bodies of `ReadSized` need from a valid `&ReadSized`. -/
private theorem readSized_facts {cm : CallerMemory} {pv : PtrVal}
    (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared rsT (.ptr pv) =
      .ok ()) :
    ∃ (aid : AllocId) (a : Allocation) (bp : PtrVal) (len : UInt64)
      (rsV : Val),
      pv.allocId = some aid ∧
      findAllocation aid (entryMemoryWithCaller cm).allocations = some a ∧
      (!a.live || !isInBounds a pv.offsetBytes.toNat 32 ||
        !isAligned a pv.offsetBytes.toNat 3) = false ∧
      Nat.blt (pv.offsetBytes.toNat + 0) (Nat.pow 2 64) = true ∧
      Nat.blt (pv.offsetBytes.toNat + 16) (Nat.pow 2 64) = true ∧
      loadIndirectV2 (entryMemoryWithCaller cm) boxT
        ⟨aid, pv.offsetBytes.toNat + 0⟩ = .ok (some (.boxPtr bp (some len))) ∧
      loadIndirectV2 (entryMemoryWithCaller cm) usizeT
        ⟨aid, pv.offsetBytes.toNat + 16⟩ = .ok (some rsV) ∧
      checkValV2 rsV usizeT = true ∧
      (∃ bits, rsV = .scalar ⟨.isize, false, truncateBits .isize bits⟩) ∧
      bp.width = .isize ∧
      refValidInMem (entryMemoryWithCaller cm) .shared (.slice hashT)
        (.slicePtr bp len) = .ok () := by
  let ⟨aid, a, w, hAid, hFind, hChk, hDec, hOwn⟩ :=
    refValid_struct_inv rfl layoutOfTyV2_rs rfl hRef
  let ⟨vs, hw, hF⟩ := dv2_struct_inv hDec
  let ⟨v0, r0, hvs0, hV0, hR0⟩ := dsf_cons_inv (fl := ⟨8, 3⟩) rfl hF
  let ⟨v1, r1, hvs1, hV1, hR1⟩ := dsf_cons_inv (fl := ⟨4, 2⟩) rfl hR0
  let ⟨bv, r2, hvs2, hBox, hR2⟩ := dsf_cons_inv layoutOfTyV2_box hR1
  have hNil := dsf_nil_inv hR2
  subst hw hvs0 hvs1 hvs2 hNil
  let ⟨bp, len, hbv⟩ := decodeValV2_box_slice_inv hBox
  subst hbv
  let ⟨bits0, hv0, hChk0⟩ := decInt_check hV0
  let ⟨bits1, hv1, _⟩ := decInt_check hV1
  subst hv0 hv1
  let ⟨hW, hSlice, _⟩ := owned_hash_slice_ok (ovm_box (ovm_rs hOwn))
  let ⟨hLive, hIn, hAl⟩ := chk_parts hChk
  have hLe0 : pv.offsetBytes.toNat + 0 ≤ a.bytes.length := by
    rw [Nat.add_zero]
    exact Nat.le_trans (Nat.le_add_right _ 32) (Nat.le_of_ble_eq_true hIn)
  have hLe16 : pv.offsetBytes.toNat + 16 ≤ a.bytes.length :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 16 ≤ 32) _)
      (Nat.le_of_ble_eq_true hIn)
  refine ⟨aid, a, bp, len, _, hAid, hFind, hChk,
    entry_offset_blt_pow64 hCM hFind hLe0,
    entry_offset_blt_pow64 hCM hFind hLe16,
    load_box_field hFind hLive hIn hAl (by decide) rfl hBox,
    load_usize_field hFind hLive hIn hAl (by decide) rfl hV0,
    hChk0, ⟨bits0, rfl⟩, hW, hSlice⟩

private theorem checkValV2_usize (n : Nat) :
    checkValV2 (.scalar ⟨.isize, false,
      truncateBits .isize (BitVec.ofNat 128 n)⟩) usizeT = true := by
  unfold checkValV2 checkVal Val.ty?; dsimp only
  rw [scalarWf_truncateBits]; rfl

/-! ## Returned References -/

private theorem ret_slice_ok {cm : CallerMemory} {bp : PtrVal} {len : UInt64}
    (hProv : ∀ baid, bp.allocId = some baid →
      ∃ b, findAllocation baid cm.allocations = some b) :
    hasEscapingRodataPtr cm (entryMemoryWithCaller cm) sliceRefT
      (.slicePtr bp len) = false ∧
    refsStayInCallerMem cm sliceRefT (.slicePtr bp len) = true ∧
    spansPairwiseDisjoint (refAccessSpans sliceRefT (.slicePtr bp len)) =
      true := by
  cases hA : bp.allocId with
  | none =>
    refine ⟨?_, ?_, ?_⟩
    · unfold hasEscapingRodataPtr ptrOrRefAllocIds; rw [hA]; rfl
    · unfold refsStayInCallerMem refAllocIds; rw [hA]; rfl
    · unfold refAccessSpans; rw [layoutOfTyV2_hash, hA]; rfl
  | some baid =>
    let ⟨b, hb⟩ := hProv baid hA
    refine ⟨?_, ?_, ?_⟩
    · unfold hasEscapingRodataPtr ptrOrRefAllocIds; rw [hA]
      show (isRodataAllocId cm (entryMemoryWithCaller cm) baid || false) = false
      unfold isRodataAllocId; rw [hb]; rfl
    · unfold refsStayInCallerMem refAllocIds; rw [hA]
      show ((findAllocation baid cm.allocations).isSome && true) = true
      rw [hb]; rfl
    · unfold refAccessSpans; rw [layoutOfTyV2_hash, hA]; rfl

/-! ## Body 0: `Verifier::hash_count` -/

private theorem body0_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.ptr self] =>
      ∃ (aid : AllocId) (data : PtrVal) (len : UInt64),
        self.allocId = some aid ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) boxT
          ⟨aid, self.offsetBytes.toNat + 0⟩ =
          .ok (some (.boxPtr data (some len))) ∧
        WellFormedV2 (entryProgForBody Captured.program 0) q ∧
        BehaviorV2 (entryProgForBody Captured.program 0) q
          (TerminalOut.returned
            ⟨.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩,
              q.callerMem⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ⟨pv, hQ, _, hRef⟩ := entry_ref_inv (pt := verT)
    (fun _ h => by cases h) (fun h => by cases h) rfl hValid
  let ⟨aid, a, bp, len, hAid, hFind, hChk, hBlt, hLoad, _, hBPW, hSlice, _⟩ :=
    verifier_facts hCM hRef
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  have hStatic : BodyStaticAdmittedV2 (entryProgForBody Captured.program 0)
      Captured.body_0 = true := by
    unfold BodyStaticAdmittedV2; decide
  have hInit := initStateV2_ok_of (p := entryProgForBody Captured.program 0)
    (body := Captured.body_0) rfl hStatic hValid rfl
  rw [hQ] at hInit
  have hInitSt :
      initLocalsLoop Captured.body_0 [.ptr pv] 0 Captured.body_0.locals =
      [.immediate none, .immediate (some (.ptr pv)), .dead, .immediate none,
       .immediate none] := rfl
  rw [hInitSt] at hInit
  let pvV : Option Val := some (.ptr pv)
  let bxV : Option Val := some (.boxPtr bp (some len))
  let brV : Option Val := some (.slicePtr bp len)
  let lenVal : Val :=
    .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩
  let L0 : List LocalSlot :=
    [.immediate none, .immediate pvV, .dead, .immediate none, .immediate none]
  let L1 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate none, .immediate none,
     .immediate none]
  let L2 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate none, .immediate bxV,
     .immediate none]
  let L3 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate none, .immediate bxV,
     .immediate brV]
  let L4 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate brV, .immediate bxV,
     .immediate brV]
  let L4m : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate none, .immediate bxV,
     .immediate brV]
  let L5 : List LocalSlot :=
    [.immediate (some lenVal), .immediate pvV, .immediate none, .immediate bxV,
     .immediate brV]
  let L6 : List LocalSlot :=
    [.immediate (some lenVal), .immediate pvV, .dead, .immediate bxV,
     .immediate brV]
  have hBoxWf : checkValV2 (.boxPtr bp (some len)) boxT = true := by
    unfold checkValV2; rw [hBPW]; rfl
  have hBRefWf : checkValV2 (.slicePtr bp len) sliceRefT = true := by
    unfold checkValV2; rw [hBPW]; rfl
  let ⟨hLive, hIn, hAl⟩ := chk_parts hChk
  have c01 : ChainTo (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      ⟨[⟨0, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ :=
    ChainTo.step rfl (ChainTo.refl _)
  have h12 : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 0, 2, L2, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_copy_deref_proj (pt := verT) (projs := [.field 0 boxT])
      (ptLay := ⟨16, 3⟩) (leafLay := ⟨16, 3⟩) (subOff := 0)
      rfl rfl rfl rfl rfl rfl rfl rfl layoutOfTyV2_ver rfl rfl
      layoutOfTyV2_box hAid hFind
      (by rw [hBlt]; rfl) (by rw [hLive, hIn, hAl]; rfl) (by rfl) hAl
      hLoad (writePlaceV2_imm_ok hBoxWf rfl rfl) rfl
  have h23 : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 2, L2, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 0, 3, L3, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_boxAsRef rfl rfl rfl rfl rfl rfl hSlice
      (writePlaceV2_imm_ok hBRefWf rfl rfl)
  have h34 : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 3, L3, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 0, 4, L4, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_reborrow_slice rfl rfl rfl rfl rfl rfl hSlice
      (writePlaceV2_imm_ok hBRefWf rfl rfl)
  have h45 : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 4, L4, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 1, 0, L5, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_coreCall (locals1 := L4m) rfl rfl rfl rfl rfl rfl rfl
      (execCoreCallOpWithMem_sliceLen hSlice)
      (writePlaceV2_imm_ok (checkValV2_usize _) rfl rfl)
  have c56 : ChainTo (entryProgForBody Captured.program 0)
      ⟨[⟨0, 1, 0, L5, none, none, none⟩], q.callerMem, m0⟩
      ⟨[⟨0, 1, 1, L6, none, none, none⟩], q.callerMem, m0⟩ :=
    ChainTo.step rfl (ChainTo.refl _)
  have hRet : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 1, 1, L6, none, none, none⟩], q.callerMem, m0⟩ =
      .done (.returned ⟨lenVal, q.callerMem⟩) := by
    rw [evalStepV2_return_imm (p := entryProgForBody Captured.program 0)
      (frame := ⟨0, 1, 1, L6, none, none, none⟩) (mem := m0)
      (cm := q.callerMem)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rw [returnMem_entry _ hCM]
  have hChain : ChainStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      (.done (.returned ⟨lenVal, q.callerMem⟩)) :=
    chainTo_chainStepV2 c01
      (ChainStepV2.step h12
        (ChainStepV2.step h23
          (ChainStepV2.step h34
            (ChainStepV2.step h45
              (chainTo_chainStepV2 c56 (.base hRet))))))
  have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
  refine ⟨hRes.1, ?_⟩
  rw [hQ]
  exact ⟨aid, bp, len, hAid, hLoad, hRes.1, hRes.2⟩

/-! ## Body 1: `Verifier::hashes` -/

private theorem body1_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    match q.args with
    | [.ptr self] =>
      ∃ (aid : AllocId) (data : PtrVal) (len : UInt64),
        self.allocId = some aid ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) boxT
          ⟨aid, self.offsetBytes.toNat⟩ =
          .ok (some (.boxPtr data (some len))) ∧
        WellFormedV2 (entryProgForBody Captured.program 1) q ∧
        BehaviorV2 (entryProgForBody Captured.program 1) q
          (TerminalOut.returned ⟨.slicePtr data len, q.callerMem⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ⟨pv, hQ, _, hRef⟩ := entry_ref_inv (pt := verT)
    (fun _ h => by cases h) (fun h => by cases h) rfl hValid
  let ⟨aid, a, bp, len, hAid, hFind, hChk, _, hLoad, hBoxRef, hBPW, hSlice,
    hProv⟩ := verifier_facts hCM hRef
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  have hStatic : BodyStaticAdmittedV2 (entryProgForBody Captured.program 1)
      Captured.body_1 = true := by
    unfold BodyStaticAdmittedV2; decide
  have hInit := initStateV2_ok_of (p := entryProgForBody Captured.program 1)
    (body := Captured.body_1) rfl hStatic hValid rfl
  rw [hQ] at hInit
  have hInitSt :
      initLocalsLoop Captured.body_1 [.ptr pv] 0 Captured.body_1.locals =
      [.immediate none, .immediate (some (.ptr pv)), .dead, .immediate none,
       .immediate none] := rfl
  rw [hInitSt] at hInit
  have hOfs : UInt64.ofNat (pv.offsetBytes.toNat + 0) = pv.offsetBytes := by
    rw [Nat.add_zero, uint64_ofNat_toNat]
  let fp : PtrVal :=
    ⟨some aid, UInt64.ofNat (pv.offsetBytes.toNat + 0), .isize⟩
  have hRefF : refValidInMem m0 .shared boxT (.ptr fp) = .ok () := by
    show refValidInMem m0 .shared boxT
      (.ptr ⟨some aid, UInt64.ofNat (pv.offsetBytes.toNat + 0), .isize⟩) = _
    rw [hOfs]; exact hBoxRef
  have hLoadF : loadIndirectV2 m0 boxT ⟨aid, fp.offsetBytes.toNat⟩ =
      .ok (some (.boxPtr bp (some len))) := by
    show loadIndirectV2 m0 boxT
      ⟨aid, (UInt64.ofNat (pv.offsetBytes.toNat + 0)).toNat⟩ = _
    rw [hOfs]; exact hLoad
  let pvV : Option Val := some (.ptr pv)
  let fpV : Option Val := some (.ptr fp)
  let bxV : Option Val := some (.boxPtr bp (some len))
  let brV : Option Val := some (.slicePtr bp len)
  let L0 : List LocalSlot :=
    [.immediate none, .immediate pvV, .dead, .immediate none, .immediate none]
  let L1 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate none, .immediate none,
     .immediate none]
  let L2 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate fpV, .immediate none,
     .immediate none]
  let L3 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate fpV, .immediate bxV,
     .immediate none]
  let L4 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate fpV, .immediate bxV,
     .immediate brV]
  let L5 : List LocalSlot :=
    [.immediate brV, .immediate pvV, .immediate fpV, .immediate bxV,
     .immediate brV]
  let L6 : List LocalSlot :=
    [.immediate brV, .immediate pvV, .dead, .immediate bxV, .immediate brV]
  have hBoxWf : checkValV2 (.boxPtr bp (some len)) boxT = true := by
    unfold checkValV2; rw [hBPW]; rfl
  have hBRefWf : checkValV2 (.slicePtr bp len) sliceRefT = true := by
    unfold checkValV2; rw [hBPW]; rfl
  have c01 : ChainTo (entryProgForBody Captured.program 1)
      ⟨[⟨1, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      ⟨[⟨1, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ :=
    ChainTo.step rfl (ChainTo.refl _)
  have h12 : evalStepV2 (entryProgForBody Captured.program 1)
      ⟨[⟨1, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨1, 0, 2, L2, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_ref_box_field rfl rfl rfl rfl rfl rfl hAid hFind hChk
      hRefF (writePlaceV2_imm_ok rfl rfl rfl)
  have h23 : evalStepV2 (entryProgForBody Captured.program 1)
      ⟨[⟨1, 0, 2, L2, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨1, 0, 3, L3, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_copy_deref (valTy := boxT) (lay := ⟨16, 3⟩)
      rfl rfl rfl rfl rfl rfl layoutOfTyV2_box rfl rfl hLoadF
      (writePlaceV2_imm_ok hBoxWf rfl rfl) rfl
  have h34 : evalStepV2 (entryProgForBody Captured.program 1)
      ⟨[⟨1, 0, 3, L3, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨1, 0, 4, L4, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_boxAsRef rfl rfl rfl rfl rfl rfl hSlice
      (writePlaceV2_imm_ok hBRefWf rfl rfl)
  have h45 : evalStepV2 (entryProgForBody Captured.program 1)
      ⟨[⟨1, 0, 4, L4, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨1, 0, 5, L5, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_reborrow_slice rfl rfl rfl rfl rfl rfl hSlice
      (writePlaceV2_imm_ok hBRefWf rfl rfl)
  have c56 : ChainTo (entryProgForBody Captured.program 1)
      ⟨[⟨1, 0, 5, L5, none, none, none⟩], q.callerMem, m0⟩
      ⟨[⟨1, 0, 6, L6, none, none, none⟩], q.callerMem, m0⟩ :=
    ChainTo.step rfl (ChainTo.refl _)
  let ⟨hNoRo, hStay, hDisj⟩ := ret_slice_ok (len := len) hProv
  have hRefsV : refsValidInMem m0 sliceRefT (.slicePtr bp len) = true := by
    unfold refsValidInMem; rw [hSlice]
  have hRet : evalStepV2 (entryProgForBody Captured.program 1)
      ⟨[⟨1, 0, 6, L6, none, none, none⟩], q.callerMem, m0⟩ =
      .done (.returned ⟨.slicePtr bp len, q.callerMem⟩) := by
    rw [evalStepV2_return_imm (p := entryProgForBody Captured.program 1)
      (frame := ⟨1, 0, 6, L6, none, none, none⟩) (mem := m0)
      (cm := q.callerMem)
      rfl rfl rfl rfl rfl rfl rfl hStay hRefsV hDisj hNoRo]
    rw [returnMem_entry _ hCM]
  have hChain : ChainStepV2 (entryProgForBody Captured.program 1)
      ⟨[⟨1, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      (.done (.returned ⟨.slicePtr bp len, q.callerMem⟩)) :=
    chainTo_chainStepV2 c01
      (ChainStepV2.step h12
        (ChainStepV2.step h23
          (ChainStepV2.step h34
            (ChainStepV2.step h45
              (chainTo_chainStepV2 c56 (.base hRet))))))
  have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
  refine ⟨hRes.1, ?_⟩
  rw [hQ]
  exact ⟨aid, bp, len, hAid, hLoad, hRes.1, hRes.2⟩

/-! ## Body 2: `ReadSized::read_size` -/

private theorem body2_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q ∧
    match q.args with
    | [.ptr self] =>
      ∃ (aid : AllocId) (v : Val),
        self.allocId = some aid ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) usizeT
          ⟨aid, self.offsetBytes.toNat + 16⟩ = .ok (some v) ∧
        WellFormedV2 (entryProgForBody Captured.program 2) q ∧
        BehaviorV2 (entryProgForBody Captured.program 2) q
          (TerminalOut.returned ⟨v, q.callerMem⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ⟨pv, hQ, _, hRef⟩ := entry_ref_inv (pt := rsT)
    (fun _ h => by cases h) (fun h => by cases h) rfl hValid
  let ⟨aid, a, _, _, rsV, hAid, hFind, hChk, _, hBlt16, _, hLoad, hRsWf,
    ⟨bits, hRsV⟩, _, _⟩ := readSized_facts hCM hRef
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  have hStatic : BodyStaticAdmittedV2 (entryProgForBody Captured.program 2)
      Captured.body_2 = true := by
    unfold BodyStaticAdmittedV2; decide
  have hInit := initStateV2_ok_of (p := entryProgForBody Captured.program 2)
    (body := Captured.body_2) rfl hStatic hValid rfl
  rw [hQ] at hInit
  have hInitSt :
      initLocalsLoop Captured.body_2 [.ptr pv] 0 Captured.body_2.locals =
      [.immediate none, .immediate (some (.ptr pv))] := rfl
  rw [hInitSt] at hInit
  let L0 : List LocalSlot := [.immediate none, .immediate (some (.ptr pv))]
  let L1 : List LocalSlot := [.immediate (some rsV), .immediate (some (.ptr pv))]
  let ⟨hLive, hIn, hAl⟩ := chk_parts hChk
  have h01 : evalStepV2 (entryProgForBody Captured.program 2)
      ⟨[⟨2, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨2, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_copy_deref_proj (pt := rsT) (projs := [.field 0 usizeT])
      (ptLay := ⟨32, 3⟩) (leafLay := ⟨8, 3⟩) (subOff := 16)
      rfl rfl rfl rfl rfl rfl rfl rfl layoutOfTyV2_rs rfl rfl
      layoutOfTyV2_usize hAid hFind
      (by rw [hBlt16]; rfl)
      (by rw [hLive, hIn, hAl]; rfl)
      (by
        have hIn16 : isInBounds a pv.offsetBytes.toNat 16 = true :=
          Nat.ble_eq.mpr
            (Nat.le_trans (Nat.add_le_add_left (by decide : 16 ≤ 32) _)
              (Nat.le_of_ble_eq_true hIn))
        rw [hLive, hIn16]; rfl)
      hAl
      hLoad (writePlaceV2_imm_ok hRsWf rfl rfl) rfl
  have hRet : evalStepV2 (entryProgForBody Captured.program 2)
      ⟨[⟨2, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ =
      .done (.returned ⟨rsV, q.callerMem⟩) := by
    rw [evalStepV2_return_imm (p := entryProgForBody Captured.program 2)
      (frame := ⟨2, 0, 1, L1, none, none, none⟩) (mem := m0)
      (cm := q.callerMem)
      rfl rfl rfl rfl rfl rfl rfl (by rw [hRsV]; rfl) (by rw [hRsV]; rfl)
      (by rw [hRsV]; rfl) (by rw [hRsV]; rfl)]
    rw [returnMem_entry _ hCM]
  have hChain : ChainStepV2 (entryProgForBody Captured.program 2)
      ⟨[⟨2, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      (.done (.returned ⟨rsV, q.callerMem⟩)) :=
    ChainStepV2.step h01 (.base hRet)
  have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
  refine ⟨hRes.1, ?_⟩
  rw [hQ]
  exact ⟨aid, rsV, hAid, hLoad, hRes.1, hRes.2⟩

/-! ## Body 3: `ReadSized::hash_count` -/

private theorem body3_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    WellFormedV2 (entryProgForBody Captured.program 3) q ∧
    match q.args with
    | [.ptr self] =>
      ∃ (aid : AllocId) (data : PtrVal) (len : UInt64),
        self.allocId = some aid ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) boxT
          ⟨aid, self.offsetBytes.toNat + 0⟩ =
          .ok (some (.boxPtr data (some len))) ∧
        WellFormedV2 (entryProgForBody Captured.program 3) q ∧
        BehaviorV2 (entryProgForBody Captured.program 3) q
          (TerminalOut.returned
            ⟨.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩,
              q.callerMem⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ⟨pv, hQ, _, hRef⟩ := entry_ref_inv (pt := rsT)
    (fun _ h => by cases h) (fun h => by cases h) rfl hValid
  let ⟨aid, a, bp, len, _, hAid, hFind, hChk, hBlt, _, hLoad, _, _, _, hBPW,
    hSlice⟩ := readSized_facts hCM hRef
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  have hStatic : BodyStaticAdmittedV2 (entryProgForBody Captured.program 3)
      Captured.body_3 = true := by
    unfold BodyStaticAdmittedV2; decide
  have hInit := initStateV2_ok_of (p := entryProgForBody Captured.program 3)
    (body := Captured.body_3) rfl hStatic hValid rfl
  rw [hQ] at hInit
  have hInitSt :
      initLocalsLoop Captured.body_3 [.ptr pv] 0 Captured.body_3.locals =
      [.immediate none, .immediate (some (.ptr pv)), .dead, .immediate none,
       .immediate none] := rfl
  rw [hInitSt] at hInit
  let pvV : Option Val := some (.ptr pv)
  let bxV : Option Val := some (.boxPtr bp (some len))
  let brV : Option Val := some (.slicePtr bp len)
  let lenVal : Val :=
    .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩
  let L0 : List LocalSlot :=
    [.immediate none, .immediate pvV, .dead, .immediate none, .immediate none]
  let L1 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate none, .immediate none,
     .immediate none]
  let L2 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate none, .immediate bxV,
     .immediate none]
  let L3 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate none, .immediate bxV,
     .immediate brV]
  let L4 : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate brV, .immediate bxV,
     .immediate brV]
  let L4m : List LocalSlot :=
    [.immediate none, .immediate pvV, .immediate none, .immediate bxV,
     .immediate brV]
  let L5 : List LocalSlot :=
    [.immediate (some lenVal), .immediate pvV, .immediate none, .immediate bxV,
     .immediate brV]
  let L6 : List LocalSlot :=
    [.immediate (some lenVal), .immediate pvV, .dead, .immediate bxV,
     .immediate brV]
  have hBoxWf : checkValV2 (.boxPtr bp (some len)) boxT = true := by
    unfold checkValV2; rw [hBPW]; rfl
  have hBRefWf : checkValV2 (.slicePtr bp len) sliceRefT = true := by
    unfold checkValV2; rw [hBPW]; rfl
  let ⟨hLive, hIn, hAl⟩ := chk_parts hChk
  have c01 : ChainTo (entryProgForBody Captured.program 3)
      ⟨[⟨3, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      ⟨[⟨3, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ :=
    ChainTo.step rfl (ChainTo.refl _)
  have h12 : evalStepV2 (entryProgForBody Captured.program 3)
      ⟨[⟨3, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨3, 0, 2, L2, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_copy_deref_proj (pt := rsT) (projs := [.field 2 boxT])
      (ptLay := ⟨32, 3⟩) (leafLay := ⟨16, 3⟩) (subOff := 0)
      rfl rfl rfl rfl rfl rfl rfl rfl layoutOfTyV2_rs rfl rfl
      layoutOfTyV2_box hAid hFind
      (by rw [hBlt]; rfl) (by rw [hLive, hIn, hAl]; rfl) (by rfl) hAl
      hLoad (writePlaceV2_imm_ok hBoxWf rfl rfl) rfl
  have h23 : evalStepV2 (entryProgForBody Captured.program 3)
      ⟨[⟨3, 0, 2, L2, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨3, 0, 3, L3, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_boxAsRef rfl rfl rfl rfl rfl rfl hSlice
      (writePlaceV2_imm_ok hBRefWf rfl rfl)
  have h34 : evalStepV2 (entryProgForBody Captured.program 3)
      ⟨[⟨3, 0, 3, L3, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨3, 0, 4, L4, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_reborrow_slice rfl rfl rfl rfl rfl rfl hSlice
      (writePlaceV2_imm_ok hBRefWf rfl rfl)
  have h45 : evalStepV2 (entryProgForBody Captured.program 3)
      ⟨[⟨3, 0, 4, L4, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨3, 1, 0, L5, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_coreCall (locals1 := L4m) rfl rfl rfl rfl rfl rfl rfl
      (execCoreCallOpWithMem_sliceLen hSlice)
      (writePlaceV2_imm_ok (checkValV2_usize _) rfl rfl)
  have c56 : ChainTo (entryProgForBody Captured.program 3)
      ⟨[⟨3, 1, 0, L5, none, none, none⟩], q.callerMem, m0⟩
      ⟨[⟨3, 1, 1, L6, none, none, none⟩], q.callerMem, m0⟩ :=
    ChainTo.step rfl (ChainTo.refl _)
  have hRet : evalStepV2 (entryProgForBody Captured.program 3)
      ⟨[⟨3, 1, 1, L6, none, none, none⟩], q.callerMem, m0⟩ =
      .done (.returned ⟨lenVal, q.callerMem⟩) := by
    rw [evalStepV2_return_imm (p := entryProgForBody Captured.program 3)
      (frame := ⟨3, 1, 1, L6, none, none, none⟩) (mem := m0)
      (cm := q.callerMem)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rw [returnMem_entry _ hCM]
  have hChain : ChainStepV2 (entryProgForBody Captured.program 3)
      ⟨[⟨3, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      (.done (.returned ⟨lenVal, q.callerMem⟩)) :=
    chainTo_chainStepV2 c01
      (ChainStepV2.step h12
        (ChainStepV2.step h23
          (ChainStepV2.step h34
            (ChainStepV2.step h45
              (chainTo_chainStepV2 c56 (.base hRet))))))
  have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
  refine ⟨hRes.1, ?_⟩
  rw [hQ]
  exact ⟨aid, bp, len, hAid, hLoad, hRes.1, hRes.2⟩

/-! ## Body 4: `<Hash as Clone>::clone` -/

private theorem body4_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_4 q) :
    WellFormedV2 (entryProgForBody Captured.program 4) q ∧
    match q.args with
    | [.ptr self] =>
      ∃ (aid : AllocId) (v : Val),
        self.allocId = some aid ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) hashT
          ⟨aid, self.offsetBytes.toNat⟩ = .ok (some v) ∧
        WellFormedV2 (entryProgForBody Captured.program 4) q ∧
        BehaviorV2 (entryProgForBody Captured.program 4) q
          (TerminalOut.returned ⟨v, q.callerMem⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ⟨pv, hQ, _, hRef⟩ := entry_ref_inv (pt := hashT)
    (fun _ h => by cases h) (fun h => by cases h) rfl hValid
  let ⟨aid, a, w, hAid, hFind, hChk, hDec, _⟩ :=
    refValid_struct_inv rfl layoutOfTyV2_hash rfl hRef
  let ⟨x, hw, hWf⟩ := decHash_inv hDec
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  have hLoad : loadIndirectV2 m0 hashT ⟨aid, pv.offsetBytes.toNat⟩ =
      .ok (some w) := by
    unfold loadIndirectV2 readBytes
    rw [layoutOfTyV2_hash]
    try dsimp only
    rw [hFind]
    try dsimp only
    rw [ib_false (Nat.beq 32 0) rfl, ib_false _ hChk]
    exact hDec
  have hStatic : BodyStaticAdmittedV2 (entryProgForBody Captured.program 4)
      Captured.body_4 = true := by
    unfold BodyStaticAdmittedV2; decide
  have hInit := initStateV2_ok_of (p := entryProgForBody Captured.program 4)
    (body := Captured.body_4) rfl hStatic hValid rfl
  rw [hQ] at hInit
  have hInitSt :
      initLocalsLoop Captured.body_4 [.ptr pv] 0 Captured.body_4.locals =
      [.immediate none, .immediate (some (.ptr pv))] := rfl
  rw [hInitSt] at hInit
  let L0 : List LocalSlot := [.immediate none, .immediate (some (.ptr pv))]
  let L1 : List LocalSlot := [.immediate (some w), .immediate (some (.ptr pv))]
  have h01 : evalStepV2 (entryProgForBody Captured.program 4)
      ⟨[⟨4, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨4, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_copy_deref (valTy := hashT) (lay := ⟨32, 0⟩)
      rfl rfl rfl rfl rfl rfl layoutOfTyV2_hash rfl hAid hLoad
      (writePlaceV2_imm_ok hWf rfl rfl) rfl
  have hRet : evalStepV2 (entryProgForBody Captured.program 4)
      ⟨[⟨4, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ =
      .done (.returned ⟨w, q.callerMem⟩) := by
    rw [evalStepV2_return_imm (p := entryProgForBody Captured.program 4)
      (frame := ⟨4, 0, 1, L1, none, none, none⟩) (mem := m0)
      (cm := q.callerMem)
      rfl rfl rfl rfl rfl rfl rfl
      (by rw [hw]; exact (u8arr_struct_ret q.callerMem m0 _ _ x).1)
      (by rw [hw]; exact (u8arr_struct_ret q.callerMem m0 _ _ x).2.1)
      (by rw [hw]; exact (u8arr_struct_ret q.callerMem m0 _ _ x).2.2.1)
      (by rw [hw]; exact (u8arr_struct_ret q.callerMem m0 _ _ x).2.2.2)]
    rw [returnMem_entry _ hCM]
  have hChain : ChainStepV2 (entryProgForBody Captured.program 4)
      ⟨[⟨4, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      (.done (.returned ⟨w, q.callerMem⟩)) :=
    ChainStepV2.step h01 (.base hRet)
  have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
  refine ⟨hRes.1, ?_⟩
  rw [hQ]
  exact ⟨aid, w, hAid, hLoad, hRes.1, hRes.2⟩

/-! ## Crate Theorem -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, ?_⟩
      intro q hValid _
      exact (body0_ok q hValid).1
    | succ d1 =>
      cases d1 with
      | zero =>
        cases hBody
        refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, ?_⟩
        intro q hValid _
        exact (body1_ok q hValid).1
      | succ d2 =>
        cases d2 with
        | zero =>
          cases hBody
          refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, ?_⟩
          intro q hValid _
          exact (body2_ok q hValid).1
        | succ d3 =>
          cases d3 with
          | zero =>
            cases hBody
            refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, ?_⟩
            intro q hValid _
            exact (body3_ok q hValid).1
          | succ d4 =>
            cases d4 with
            | zero =>
              cases hBody
              refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, ?_⟩
              intro q hValid _
              exact (body4_ok q hValid).1
            | succ _ =>
              cases hBody
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q hValid
      exact (body0_ok q hValid).2
    · intro q hValid
      exact (body1_ok q hValid).2
    · intro q hValid
      exact (body2_ok q hValid).2
    · intro q hValid
      exact (body3_ok q hValid).2
    · intro q hValid
      exact (body4_ok q hValid).2

end Proof
