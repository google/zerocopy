-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.CallSummaryV2
public import Anneal.LoopInvV2.CountCanary

public section

namespace Anneal.CallSummaryV2.BumpCanary

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.LoopInvV2.CountCanary

/-!
# Profile v2 Call-Summary Canary: a Call Through `&mut`

`callBumpProg` is the Profile v2 MIR that `anneal-rustc-capture` (with
`--panic abort --overflow-checks`) produces for

```
fn bump(x: &mut usize, k: usize) -> usize {
    *x = k;
    k
}

pub fn call_bump(n: usize) -> usize {
    let mut a = 0;
    let r = bump(&mut a, n);
    r
}
```

`bump_summary` is a `CallSummaryV2` for `bump`: from any memory in which its
`&mut` argument points to a live, mutable, in-bounds allocation, and above any
caller frames, `bump` returns `k` and changes only the allocation behind its
`&mut` argument. `callBump_returns` composes the caller with this summary
through `wpUntilV2_call_framed` and proves, for every `n < 2^64`, that
`call_bump` on `n` returns `n`.
-/

/-! ## The Captured Program -/

/-- `"rust-path-v1::"` followed by two characters, as the capture splits
identities. -/
abbrev rustPath (c0 c1 : Nat) : String :=
  String.ofList [Char.ofNat 114, Char.ofNat 117, Char.ofNat 115,
    Char.ofNat 116, Char.ofNat 45, Char.ofNat 112, Char.ofNat 97,
    Char.ofNat 116, Char.ofNat 104, Char.ofNat 45, Char.ofNat 118,
    Char.ofNat 49, Char.ofNat 58, Char.ofNat 58, Char.ofNat c0, Char.ofNat c1]

/-- `&mut usize`. -/
abbrev mutUsizeTy : MirTy := .ref .mut usizeTy

/-- Captured body of `call_bump`. -/
@[expose] def callBumpBody : Body := {
  argumentCount := 1
  locals := [usizeTy, usizeTy, usizeTy, usizeTy, mutUsizeTy, mutUsizeTy,
    usizeTy]
  basicBlocks := [
    { statements := [.storageLive 2, .assign ⟨2, []⟩ (.use (usizeConst 0)),
        .storageLive 3, .storageLive 4, .storageLive 5,
        .assign ⟨5, []⟩ (.ref .mut ⟨2, []⟩),
        .assign ⟨4, []⟩ (.ref .mut ⟨5, [.deref]⟩), .storageLive 6,
        .assign ⟨6, []⟩ (.use (.copy ⟨1, []⟩))]
      terminator := .call 1 [.move ⟨4, []⟩, .move ⟨6, []⟩] ⟨3, []⟩ (some 1)
        .unreachable },
    { statements := [.storageDead 6, .storageDead 4, .storageDead 5,
        .assign ⟨0, []⟩ (.use (.copy ⟨3, []⟩)), .storageDead 3,
        .storageDead 2]
      terminator := .return_ }
  ]
  identity := stringAppend (rustPath 99 97)
    (String.ofList [Char.ofNat 108, Char.ofNat 108, Char.ofNat 95,
      Char.ofNat 98, Char.ofNat 117, Char.ofNat 109, Char.ofNat 112])
}

/-- Captured body of `bump`. -/
@[expose] def bumpBody : Body := {
  argumentCount := 2
  locals := [usizeTy, mutUsizeTy, usizeTy, usizeTy]
  basicBlocks := [
    { statements := [.storageLive 3, .assign ⟨3, []⟩ (.use (.copy ⟨2, []⟩)),
        .assign ⟨1, [.deref]⟩ (.use (.move ⟨3, []⟩)), .storageDead 3,
        .assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
      terminator := .return_ }
  ]
  identity := stringAppend (rustPath 98 117)
    (String.ofList [Char.ofNat 109, Char.ofNat 112])
}

/-- Captured program of `call_bump` and `bump`. -/
@[expose] def callBumpProg : Program := {
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit
  entryDefId := 0
  bodies := [callBumpBody, bumpBody]
  overflowChecks := true
  panicStrategy := .abort
  hasLocalPanicHandler := false
}

/-! ## The Callee Summary -/

/-- Precondition of `bump`: the `&mut` argument points into a live, mutable
allocation with eight in-bounds, aligned bytes, and `k < 2^64`. -/
@[expose] def BumpPre (args : List Val) (m : MemoryState) : Prop :=
  ∃ (pv : PtrVal) (k aid : Nat) (a : Allocation),
    args = [.ptr pv, usz k] ∧ k < Nat.pow 2 64 ∧ pv.allocId = some aid ∧
    findAllocation aid m.allocations = some a ∧ a.live = true ∧
    a.mutability = .mut ∧ isInBounds a pv.offsetBytes.toNat 8 = true ∧
    isAligned a pv.offsetBytes.toNat 3 = true

/-- Result relation of `bump`: it returns `k`, changes only the allocation
behind its `&mut` argument, and leaves that allocation live and mutable. -/
@[expose] def BumpPost (args : List Val) (m : MemoryState) (r : Val)
    (m' : MemoryState) : Prop :=
  ∃ (pv : PtrVal) (k aid : Nat),
    args = [.ptr pv, usz k] ∧ pv.allocId = some aid ∧ r = usz k ∧
    FramedV2 (fun x => x = aid) m m' ∧
    ∃ a', findAllocation aid m'.allocations = some a' ∧ a'.live = true ∧
      a'.mutability = .mut

/-- The frame of `bump` at statement `j` with locals `l`. -/
abbrev bumpFrame (j : Nat) (l : List LocalSlot) (dst : Place)
    (t : BasicBlockId) : FrameState :=
  { defId := 1, blockIdx := 0, stmtIdx := j, locals := l, retDst? := some dst,
    retTarget? := some t }

/-- A `usize` value below `2^64` encodes to eight bytes. -/
theorem encode_usz {k : Nat} (hk : k < Nat.pow 2 64) :
    ∃ bs, encodeValV2 profileV2TargetEndian usizeTy (usz k) = .ok bs ∧
      bs.length = 8 := by
  have hC : checkVal (usz k) usizeTy = true := checkValV2_usz hk
  unfold encodeValV2
  rw [ite_bool_false (b := !checkValV2 (usz k) usizeTy)
    (by rw [checkValV2_usz hk]; rfl)]
  dsimp only
  unfold encodeVal
  rw [ite_bool_false (b := !checkVal (usz k) usizeTy) (by rw [hC]; rfl)]
  exact ⟨_, rfl, by rfl⟩

/-- The store `*x = k` into a live, mutable, in-bounds, aligned allocation
changes only that allocation, which stays live and mutable. -/
theorem store_usz {m : MemoryState} {aid : AllocId} {a : Allocation}
    {off k : Nat} (hk : k < Nat.pow 2 64)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true) (hMut : a.mutability = .mut)
    (hIn : isInBounds a off 8 = true) (hAl : isAligned a off 3 = true) :
    ∃ m', storeIndirectV2 m usizeTy ⟨aid, off⟩ (usz k) = .ok m' ∧
      FramedV2 (fun x => x = aid) m m' ∧
      ∃ a', findAllocation aid m'.allocations = some a' ∧ a'.live = true ∧
        a'.mutability = .mut := by
  have hId : a.allocId = aid := findAllocation_allocId hFind
  let ⟨bs, hEnc, hLen⟩ := encode_usz hk
  have hIn' : isInBounds a off bs.length = true := by
    rw [hLen]
    exact hIn
  have hW := writeBytes_nonempty_ok_of_alloc (place := ⟨aid, off⟩)
    (alignLog2 := 3) (by rw [hLen]; rfl) hFind hLive hMut hIn' hAl
  let newBytes := a.bytes.take off ++ bs ++ a.bytes.drop (off + bs.length)
  let a' : Allocation := { a with bytes := newBytes }
  refine ⟨{ m with allocations := replaceAllocation a' m.allocations }, ?_,
    ?_, a', ?_, hLive, hMut⟩
  · unfold storeIndirectV2
    rw [show layoutOfTyV2 usizeTy = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [hEnc]
    exact hW
  · have hF := FramedV2.replace m a'
    rw [show a'.allocId = aid from hId] at hF
    exact hF
  · have hE : findAllocation a'.allocId (replaceAllocation a' m.allocations) =
        some a' := findAllocation_replace_eq
          (by rw [show a'.allocId = aid from hId]; exact hFind)
    rw [show a'.allocId = aid from hId] at hE
    exact hE

theorem bumpBody_get :
    Trusted.MirSemantics.getElem? callBumpProg.bodies 1 = some bumpBody :=
  rfl

/-- **Callee summary.** `bump` satisfies `BumpPre`/`BumpPost` above any caller
frames, in any memory: it never faults or terminates early, and it reaches
its `return` with result `k` after changing only the allocation behind its
`&mut` argument. -/
theorem bump_summary :
    CallSummaryV2 callBumpProg 1 BumpPre BumpPost (fun _ => False)
      (fun _ => False) := by
  intro calleeBody args m dst t stack cm hCallee hPre
  rw [bumpBody_get] at hCallee
  injection hCallee with hBody
  subst hBody
  let ⟨pv, k, aid, a, hArgs, hk, hAid, hFind, hLive, hMut, hIn, hAl⟩ := hPre
  subst hArgs
  let ⟨m', hStore, hFr, a', hF', hL', hM'⟩ :=
    store_usz (off := pv.offsetBytes.toNat) hk hFind hLive hMut hIn hAl
  have hW : writePlaceDestV2 [un, iv (.ptr pv), iv (usz k), un] m
      (.deref usizeTy ⟨8, 3⟩ pv) usizeTy (usz k) =
      .ok ([un, iv (.ptr pv), iv (usz k), un], m') := by
    exact writePlaceDestV2_deref_ok (checkValV2_usz hk) hAid hFind hLive hMut
      hStore
  refine ⟨5, ?_⟩
  exact wpUntilV2_step_eq
    (evalStepV2_stmt_frame_step (frame' := bumpFrame 1
      [un, iv (.ptr pv), iv (usz k), un] dst t) rfl rfl rfl rfl)
    (wpUntilV2_step_eq
    (evalStepV2_stmt_frame_step (frame' := bumpFrame 2
      [un, iv (.ptr pv), iv (usz k), iv (usz k)] dst t) rfl rfl rfl
      (evalStatementV2_assign_frame rfl rfl
        (evalRvalueV2_use_copy_ok rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (checkValV2_usz hk) rfl rfl) rfl))
    (wpUntilV2_step_eq
    (evalStepV2_stmt_frame_step (frame' := bumpFrame 3
      [un, iv (.ptr pv), iv (usz k), un] dst t) rfl rfl rfl
      (evalStatementV2_assign_frame rfl rfl rfl hW rfl))
    (wpUntilV2_step_eq
    (evalStepV2_stmt_frame_step (frame' := bumpFrame 4
      [un, iv (.ptr pv), iv (usz k), .dead] dst t) rfl rfl rfl rfl)
    (wpUntilV2_step_eq
    (evalStepV2_stmt_frame_step (frame' := bumpFrame 5
      [iv (usz k), iv (.ptr pv), iv (usz k), .dead] dst t) rfl rfl rfl
      (evalStatementV2_assign_frame rfl rfl
        (evalRvalueV2_use_copy_ok rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (checkValV2_usz hk) rfl rfl) rfl))
    (wpUntilV2_stop ⟨bumpFrame 5 [iv (usz k), iv (.ptr pv), iv (usz k), .dead]
      dst t, bumpBody, _, usizeTy, usz k, m', rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      pv, k, aid, rfl, hAid, rfl, hFr, a', hF', hL', hM'⟩)))))

/-! ## The Caller -/

/-- The seven locals of `call_bump`. -/
abbrev ls7 (s0 s1 s2 s3 s4 s5 s6 : LocalSlot) : List LocalSlot :=
  [s0, s1, s2, s3, s4, s5, s6]

/-- The pointer to `a`, the stack allocation `2` that `&mut a` creates. -/
abbrev ptrA : PtrVal := ⟨some 2, 0, .isize⟩

/-- `a`'s local, after `&mut a` moves it to memory. -/
abbrev indA : LocalSlot := .indirect ⟨2, 0⟩

/-- Allocation `2` holding `0_usize`. -/
abbrev allocA : Allocation :=
  ⟨2, 3, .mut, List.replicate 8 (.init 0 none), true⟩

/-- The memory after `&mut a`. -/
abbrev memA : MemoryState := ⟨3, [allocA]⟩

/-- The empty caller memory. -/
abbrev cm0 : CallerMemory := ⟨[]⟩

/-- A single-frame state of `call_bump`. -/
abbrev cst (m : MemoryState) (b j : Nat) (l : List LocalSlot) : State :=
  stateV2 (frameV2 0 b j l) cm0 m

theorem callBumpBody_get :
    Trusted.MirSemantics.getElem? callBumpProg.bodies 0 = some callBumpBody :=
  rfl

section Caller

variable (n : Nat)

theorem caller_s0 :
    evalStepV2 callBumpProg (cst (entryMemoryWithCaller cm0) 0 0
      (ls7 un (iv (usz n)) .dead .dead .dead .dead .dead)) =
    .step (cst (entryMemoryWithCaller cm0) 0 1
      (ls7 un (iv (usz n)) un .dead .dead .dead .dead)) :=
  rfl

theorem caller_s1 :
    evalStepV2 callBumpProg (cst (entryMemoryWithCaller cm0) 0 1
      (ls7 un (iv (usz n)) un .dead .dead .dead .dead)) =
    .step (cst (entryMemoryWithCaller cm0) 0 2
      (ls7 un (iv (usz n)) (iv (usz 0)) .dead .dead .dead .dead)) := rfl

theorem caller_s2 :
    evalStepV2 callBumpProg (cst (entryMemoryWithCaller cm0) 0 2
      (ls7 un (iv (usz n)) (iv (usz 0)) .dead .dead .dead .dead)) =
    .step (cst (entryMemoryWithCaller cm0) 0 3
      (ls7 un (iv (usz n)) (iv (usz 0)) un .dead .dead .dead)) := rfl

theorem caller_s3 :
    evalStepV2 callBumpProg (cst (entryMemoryWithCaller cm0) 0 3
      (ls7 un (iv (usz n)) (iv (usz 0)) un .dead .dead .dead)) =
    .step (cst (entryMemoryWithCaller cm0) 0 4
      (ls7 un (iv (usz n)) (iv (usz 0)) un un .dead .dead)) := rfl

theorem caller_s4 :
    evalStepV2 callBumpProg (cst (entryMemoryWithCaller cm0) 0 4
      (ls7 un (iv (usz n)) (iv (usz 0)) un un .dead .dead)) =
    .step (cst (entryMemoryWithCaller cm0) 0 5
      (ls7 un (iv (usz n)) (iv (usz 0)) un un un .dead)) := rfl

/-- `_5 = &mut _2` moves `a` to memory. -/
theorem caller_s5 :
    evalStepV2 callBumpProg (cst (entryMemoryWithCaller cm0) 0 5
      (ls7 un (iv (usz n)) (iv (usz 0)) un un un .dead)) =
    .step (cst memA 0 6
      (ls7 un (iv (usz n)) indA un un (iv (.ptr ptrA)) .dead)) := rfl

/-- `_4 = &mut (*_5)` reborrows. -/
theorem caller_s6 :
    evalStepV2 callBumpProg (cst memA 0 6
      (ls7 un (iv (usz n)) indA un un (iv (.ptr ptrA)) .dead)) =
    .step (cst memA 0 7
      (ls7 un (iv (usz n)) indA un (iv (.ptr ptrA)) (iv (.ptr ptrA)) .dead)) :=
  rfl

theorem caller_s7 :
    evalStepV2 callBumpProg (cst memA 0 7
      (ls7 un (iv (usz n)) indA un (iv (.ptr ptrA)) (iv (.ptr ptrA)) .dead)) =
    .step (cst memA 0 8
      (ls7 un (iv (usz n)) indA un (iv (.ptr ptrA)) (iv (.ptr ptrA)) un)) :=
  rfl

/-- `_6 = copy _1`. -/
theorem caller_s8 {n : Nat} (hn : n < Nat.pow 2 64) :
    evalStepV2 callBumpProg (cst memA 0 8
      (ls7 un (iv (usz n)) indA un (iv (.ptr ptrA)) (iv (.ptr ptrA)) un)) =
    .step (cst memA 0 9 (ls7 un (iv (usz n)) indA un (iv (.ptr ptrA))
      (iv (.ptr ptrA)) (iv (usz n)))) :=
  evalStepV2_assign_local callBumpBody_get rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (checkValV2_usz hn) rfl rfl)

/-- The caller's locals at the call, after the arguments are moved out. -/
abbrev callLocals (n : Nat) : List LocalSlot :=
  ls7 un (iv (usz n)) indA un un (iv (.ptr ptrA)) un

/-- The `.call` to `bump` pushes `bump`'s entry frame. -/
theorem caller_call {n : Nat} (hn : n < Nat.pow 2 64) :
    evalStepV2 callBumpProg (mkStateV2 [frameV2 0 0 9 (ls7 un (iv (usz n))
      indA un (iv (.ptr ptrA)) (iv (.ptr ptrA)) (iv (usz n)))] cm0 memA) =
    .step (mkStateV2 (calleeFrameV2 1
      (initLocalsLoop bumpBody [.ptr ptrA, usz n] 0 bumpBody.locals)
      ⟨3, []⟩ 1 ::
      [frameV2 0 0 9 (callLocals n)]) cm0 memA) :=
  evalStepV2_call_ok (typedArgs := [(mutUsizeTy, .ptr ptrA), (usizeTy, usz n)])
    (locals1 := callLocals n) (dslot := un) rfl rfl rfl rfl rfl
    (fun _ h => by cases h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun h => by cases h) rfl
    (by
      change (checkValV2 (.ptr ptrA) mutUsizeTy &&
        (checkValV2 (usz n) usizeTy && true)) = true
      rw [checkValV2_usz hn]
      rfl)
    rfl rfl

/-- The caller's locals after `bump` returns `n` into `_3`. -/
abbrev retLocals (n : Nat) : List LocalSlot :=
  ls7 un (iv (usz n)) indA (iv (usz n)) un (iv (.ptr ptrA)) un

/-- `bb1` up to `_0 = copy _3`, in any memory. -/
theorem caller_r0 (m : MemoryState) :
    evalStepV2 callBumpProg (cst m 1 0 (retLocals n)) =
    .step (cst m 1 1
      (ls7 un (iv (usz n)) indA (iv (usz n)) un (iv (.ptr ptrA)) .dead)) := rfl

theorem caller_r1 (m : MemoryState) :
    evalStepV2 callBumpProg (cst m 1 1
      (ls7 un (iv (usz n)) indA (iv (usz n)) un (iv (.ptr ptrA)) .dead)) =
    .step (cst m 1 2
      (ls7 un (iv (usz n)) indA (iv (usz n)) .dead (iv (.ptr ptrA)) .dead)) :=
  rfl

theorem caller_r2 (m : MemoryState) :
    evalStepV2 callBumpProg (cst m 1 2
      (ls7 un (iv (usz n)) indA (iv (usz n)) .dead (iv (.ptr ptrA)) .dead)) =
    .step (cst m 1 3
      (ls7 un (iv (usz n)) indA (iv (usz n)) .dead .dead .dead)) := rfl

theorem caller_r3 {n : Nat} (hn : n < Nat.pow 2 64) (m : MemoryState) :
    evalStepV2 callBumpProg (cst m 1 3
      (ls7 un (iv (usz n)) indA (iv (usz n)) .dead .dead .dead)) =
    .step (cst m 1 4
      (ls7 (iv (usz n)) (iv (usz n)) indA (iv (usz n)) .dead .dead .dead)) :=
  evalStepV2_assign_local callBumpBody_get rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (checkValV2_usz hn) rfl rfl)

theorem caller_r4 (m : MemoryState) :
    evalStepV2 callBumpProg (cst m 1 4
      (ls7 (iv (usz n)) (iv (usz n)) indA (iv (usz n)) .dead .dead .dead)) =
    .step (cst m 1 5
      (ls7 (iv (usz n)) (iv (usz n)) indA .dead .dead .dead .dead)) := rfl

/-- `StorageDead(_2)` deallocates `a`. -/
theorem caller_r5 {m : MemoryState} {a : Allocation}
    (hFind : findAllocation 2 m.allocations = some a)
    (hLive : a.live = true) (hMut : a.mutability = .mut) :
    evalStepV2 callBumpProg (cst m 1 5
      (ls7 (iv (usz n)) (iv (usz n)) indA .dead .dead .dead .dead)) =
    .step (cst { m with
        allocations := replaceAllocation { a with live := false }
          m.allocations } 1 6
      (ls7 (iv (usz n)) (iv (usz n)) .dead .dead .dead .dead .dead)) :=
  (evalStepV2_stmt callBumpBody_get rfl rfl).trans
    (evalStatementV2_storageDead_frame (old := indA) rfl rfl rfl
      (deallocateStack_ok hFind hLive hMut))

/-- `return` yields `n`. -/
theorem caller_r6 (m : MemoryState) :
    evalStepV2 callBumpProg (cst m 1 6
      (ls7 (iv (usz n)) (iv (usz n)) .dead .dead .dead .dead .dead)) =
    .done (.returned ⟨usz n, extractReturnMemoryV2 cm0 m
      (ls7 (iv (usz n)) (iv (usz n)) .dead .dead .dead .dead .dead)⟩) :=
  evalStepV2_return_ok callBumpBody_get rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl

end Caller

/-! ## Composition -/

/-- Postcondition of `call_bump`: it returns its argument. -/
@[expose] def callBumpPost (n : Nat) (out : TerminalOut) : Prop :=
  ∃ rm, out = .returned ⟨usz n, rm⟩

/-- From `bump`'s result relation: the result is `n`, and only `a` changed. -/
theorem bumpPost_inv {n : Nat} {r : Val} {memD : MemoryState}
    (h : BumpPost [.ptr ptrA, usz n] memA r memD) :
    r = usz n ∧ FramedV2 (fun x => x = 2) memA memD ∧
      ∃ a', findAllocation 2 memD.allocations = some a' ∧ a'.live = true ∧
        a'.mutability = .mut := by
  let ⟨pv, k, aid, hArgs, hAid, hr, hFr, a', hF', hL', hM'⟩ := h
  injection hArgs with hPtr hRest
  injection hRest with hK
  injection hPtr with hPv
  subst hPv
  injection hAid with hAid
  subst hAid
  rw [hK]
  exact ⟨hr, hFr, a', hF', hL', hM'⟩

/-- The caller's run after `bump` returns: the destination holds `n`, and
the caller returns `n`. -/
theorem caller_after_call {n : Nat} (hn : n < Nat.pow 2 64) (r : Val)
    (memD : MemoryState) (locals2 : List LocalSlot)
    (hR : BumpPost [.ptr ptrA, usz n] memA r memD)
    (hSet : Trusted.MirSemantics.setElem? (callLocals n) 3
      (.immediate (some r)) = some locals2) :
    ∃ f, wpUntilV2 callBumpProg (fun _ => False) (callBumpPost n)
      (fun _ => False) f
      (mkStateV2 [frameAtHeadV2 (frameV2 0 0 9 (callLocals n)) 1 locals2] cm0
        memD) := by
  let ⟨hr, _, a', hF', hL', hM'⟩ := bumpPost_inv hR
  subst hr
  rw [show Trusted.MirSemantics.setElem? (callLocals n) 3
      (.immediate (some (usz n))) = some (retLocals n) from rfl] at hSet
  injection hSet with hL
  subst hL
  exact ⟨7,
    wpUntilV2_step_eq (caller_r0 n memD)
    (wpUntilV2_step_eq (caller_r1 n memD)
    (wpUntilV2_step_eq (caller_r2 n memD)
    (wpUntilV2_step_eq (caller_r3 hn memD)
    (wpUntilV2_step_eq (caller_r4 n memD)
    (wpUntilV2_step_eq (caller_r5 n hF' hL' hM')
    (wpUntilV2_done_eq (caller_r6 n _) ⟨_, rfl⟩))))))⟩

/-- The caller's run from the `.call`: `wpUntilV2_call_framed` composes the
call step, `bump_summary`, and the return. -/
theorem caller_from_call {n : Nat} (hn : n < Nat.pow 2 64) :
    ∃ f, wpUntilV2 callBumpProg (fun _ => False) (callBumpPost n)
      (fun _ => False) f
      (mkStateV2 [frameV2 0 0 9 (ls7 un (iv (usz n)) indA un
        (iv (.ptr ptrA)) (iv (.ptr ptrA)) (iv (usz n)))] cm0 memA) :=
  wpUntilV2_call_framed (W := fun x => x = 2)
    (R := BumpPost [.ptr ptrA, usz n] memA) (caller_call hn) rfl rfl rfl rfl
    rfl rfl rfl
    (let ⟨f, h⟩ := bump_summary bumpBody [.ptr ptrA, usz n] memA ⟨3, []⟩ 1
      [frameV2 0 0 9 (callLocals n)] cm0 rfl
      ⟨ptrA, n, 2, allocA, rfl, hn, rfl, rfl, rfl, rfl, rfl, rfl⟩
     ⟨f, wpUntilV2_mono (fun _ h => h) (fun _ h => False.elim h)
       (fun _ h => h) h⟩)
    (fun r memD hR =>
      let ⟨hr, hFr, _⟩ := bumpPost_inv hR
      ⟨by rw [hr]; exact checkValV2_usz hn, hFr⟩)
    (fun r memD locals2 hR _ hSet =>
      caller_after_call hn r memD locals2 hR hSet)

/-- `call_bump` is statically admitted. -/
theorem callBump_admitted :
    BodyStaticAdmittedV2 callBumpProg callBumpBody = true := rfl

/-- **Canary.** For every `n < 2^64`, `call_bump` on `n` (with no caller
memory) satisfies `SatisfiesPostV2` (hence `WellFormedV2`), never diverges,
and has a terminating behavior that returns `n`. The proof steps through the
caller and uses `bump_summary` for the call. -/
theorem callBump_returns (n : Nat) (hn : n < Nat.pow 2 64) :
    SatisfiesPostV2 callBumpProg { args := [usz n], callerMem := cm0 }
        (callBumpPost n) ∧
      ¬ DivergesV2 callBumpProg { args := [usz n], callerMem := cm0 } ∧
      ∃ out, BehaviorV2 callBumpProg { args := [usz n], callerMem := cm0 }
        out ∧ callBumpPost n out := by
  have hValid : ValidEntryArgsV2 callBumpBody
      { args := [usz n], callerMem := cm0 } := by
    refine ⟨rfl, ?_, rfl, rfl⟩
    change (checkValV2 (usz n) usizeTy && true) = true
    rw [checkValV2_usz hn]
    rfl
  have hInit := BodyCtx.initStateV2_ok_frameV2 ⟨callBumpProg, 0, callBumpBody⟩
    rfl callBump_admitted hValid
  let ⟨F, hF⟩ := caller_from_call hn
  exact wellFormed_and_spec_of_wpUntilV2 (f₁ := F + 9) hInit
    (wpUntilV2_step_eq (caller_s0 n)
    (wpUntilV2_step_eq (caller_s1 n)
    (wpUntilV2_step_eq (caller_s2 n)
    (wpUntilV2_step_eq (caller_s3 n)
    (wpUntilV2_step_eq (caller_s4 n)
    (wpUntilV2_step_eq (caller_s5 n)
    (wpUntilV2_step_eq (caller_s6 n)
    (wpUntilV2_step_eq (caller_s7 n)
    (wpUntilV2_step_eq (caller_s8 hn) hF)))))))))
    (fun _ h => False.elim h)

end Anneal.CallSummaryV2.BumpCanary

end
