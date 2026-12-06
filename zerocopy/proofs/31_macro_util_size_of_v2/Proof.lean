-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.SimpLemmas
import Init.Data.List.Basic
import Init.RCases
import Expected
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem forall_getElem?_cons {α : Type} {P : Nat → α → Prop}
    {x : α} {xs : List α}
    (hHead : P 0 x)
    (hTail : ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? xs n = some y → P (n + 1) y) :
    ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? (x :: xs) n = some y → P n y
  | 0, y, h => by cases h; exact hHead
  | n + 1, y, h => hTail n y h

private theorem forall_getElem?_nil {α : Type} {P : Nat → α → Prop} :
    ∀ (n : Nat) (y : α),
      Trusted.MirSemantics.getElem? ([] : List α) n = some y → P n y
  | _, _, h => by cases h

private theorem returnsExactly_of_exec {defId : DefId} {q : Query}
    {fuel : Nat} {out : TerminalOut}
    (hExec : execProgV2 (entryProgForBody Captured.program defId) fuel q
      (fun o => o = out)) :
    WellFormedV2 (entryProgForBody Captured.program defId) q ∧
    Spec.returnsExactly Captured.program defId q out := by
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2 _ rfl⟩

private theorem evalStepV2_memSizeOf_ok {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {cm : CallerMemory} {m : MemoryState}
    {ty : MirTy} {unwind : UnwindAction} {n : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks 0 = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements 0 = none)
    (hEnd : Nat.beq 0 bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall (.memSizeOf ty) [] ⟨0, []⟩ (some 1) unwind)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals 0 = some (.int .isize false))
    (hExec : execCoreCallOp m (.memSizeOf ty) [] (.int .isize false) = .ok (Spec.usizeVal n))
    (hCheck : checkValV2 (Spec.usizeVal n) (.int .isize false) = true) :
    evalStepV2 p (stateV2 (frameV2 defId 0 0 [.immediate none]) cm m) =
      .step (stateV2 (frameV2 defId 1 0 [.immediate (some (Spec.usizeVal n))]) cm m) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hDstTy]
  dsimp only [evalArgOperandsV2, execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome]
  rw [hExec]
  dsimp only [writePlaceV2, resolvePlaceDestV2, writePlaceDestV2]
  rw [hCheck]
  rfl

private theorem sizeOf_body_exec {defId : DefId} {body : Body} {n : Nat}
    (hBody :
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hParams : (body.locals.drop 1).take body.argumentCount = [])
    (hInit : initLocalsLoop body [] 0 body.locals = [.immediate none])
    (hStep1 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0 [.immediate none]) cm m) =
      .step (stateV2 (frameV2 defId 1 0
        [.immediate (some (Spec.usizeVal n))]) cm m))
    (hStep2 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 1 0
          [.immediate (some (Spec.usizeVal n))]) cm m) =
      .done (.returned ⟨Spec.usizeVal n,
        extractReturnMemoryV2 cm m [.immediate (some (Spec.usizeVal n))]⟩))
    (q : Query) (hValid : ValidEntryArgsV2 body q) :
    execProgV2 (entryProgForBody Captured.program defId) 2 q
      (fun o => o = .returned ⟨Spec.usizeVal n, q.callerMem⟩) := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgs : q.args = [] := by
    have h : checkArgsMatchV2 q.args
        ((body.locals.drop 1).take body.argumentCount) = true := hValid.2.1
    rw [hParams] at h
    revert h
    cases q.args with
    | nil => intro _; rfl
    | cons _ _ => intro h; cases h
  let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
  have hInitState :
      initStateV2 (entryProgForBody Captured.program defId) q =
      .ok (stateV2 (frameV2 defId 0 0 [.immediate none])
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    have h := ctx.initStateV2_ok_frameV2 hBody hAdm hValid
      (by rw [hParams]; rfl)
    rw [hArgs, hInit] at h
    exact h
  unfold execProgV2
  rw [hInitState]
  apply execOutcomeStateV2_step (hStep1 _ _)
  exact execOutcomeStateV2_done (hStep2 _ _)
    (by rw [extractReturnMemoryV2_entryMemory,
      extractCallerMemory_entry q.callerMem hCM])

private theorem sizeOf_body_verified {defId : DefId} {body : Body}
    {identity : String} {n : Nat}
    (hBody :
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hArgc : body.argumentCount = 0)
    (hParams : (body.locals.drop 1).take body.argumentCount = [])
    (hInit : initLocalsLoop body [] 0 body.locals = [.immediate none])
    (hStep1 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0 [.immediate none]) cm m) =
      .step (stateV2 (frameV2 defId 1 0
        [.immediate (some (Spec.usizeVal n))]) cm m))
    (hStep2 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 1 0
          [.immediate (some (Spec.usizeVal n))]) cm m) =
      .done (.returned ⟨Spec.usizeVal n,
        extractReturnMemoryV2 cm m [.immediate (some (Spec.usizeVal n))]⟩)) :
    BodyVerifiedV2 Captured.program defId body
      (Spec.specs.safety body.identity) ∧
    Spec.sizeOfBodyPost Captured.program defId identity n := by
  have hExec := sizeOf_body_exec hBody hAdm hParams hInit hStep1 hStep2
  refine ⟨⟨hBody, hAdm, fun q hValid _ =>
    (returnsExactly_of_exec (hExec q hValid)).1⟩, ?_⟩
  unfold Spec.sizeOfBodyPost
  rw [hBody]
  exact ⟨hId, hSafe, hArgc, fun q hValid =>
    (returnsExactly_of_exec (hExec q hValid)).2⟩

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0
      (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.sizeOfBodyPost Captured.program 0 (Spec.sizeOfId "&[u8]") 16 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1
      (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.sizeOfBodyPost Captured.program 1 (Spec.sizeOfId "&mut [u8]") 16 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2
      (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.sizeOfBodyPost Captured.program 2 (Spec.sizeOfId "&mut u32") 8 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body3_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3
      (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.sizeOfBodyPost Captured.program 3 (Spec.sizeOfId "&u8") 8 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body4_verified :
    BodyVerifiedV2 Captured.program 4 Captured.body_4
      (Spec.specs.safety Captured.body_4.identity) ∧
    Spec.sizeOfBodyPost Captured.program 4 (Spec.sizeOfId "()") 0 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body5_verified :
    BodyVerifiedV2 Captured.program 5 Captured.body_5
      (Spec.specs.safety Captured.body_5.identity) ∧
    Spec.sizeOfBodyPost Captured.program 5 (Spec.sizeOfId "*const [u8]") 16 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body6_verified :
    BodyVerifiedV2 Captured.program 6 Captured.body_6
      (Spec.specs.safety Captured.body_6.identity) ∧
    Spec.sizeOfBodyPost Captured.program 6 (Spec.sizeOfId "*const u8") 8 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body7_verified :
    BodyVerifiedV2 Captured.program 7 Captured.body_7
      (Spec.specs.safety Captured.body_7.identity) ∧
    Spec.sizeOfBodyPost Captured.program 7 (Spec.sizeOfId "*mut [u32]") 16 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body8_verified :
    BodyVerifiedV2 Captured.program 8 Captured.body_8
      (Spec.specs.safety Captured.body_8.identity) ∧
    Spec.sizeOfBodyPost Captured.program 8 (Spec.sizeOfId "*mut u32") 8 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body9_verified :
    BodyVerifiedV2 Captured.program 9 Captured.body_9
      (Spec.specs.safety Captured.body_9.identity) ∧
    Spec.sizeOfBodyPost Captured.program 9 (Spec.sizeOfId "[[u8; 2]; 3]") 6 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body10_verified :
    BodyVerifiedV2 Captured.program 10 Captured.body_10
      (Spec.specs.safety Captured.body_10.identity) ∧
    Spec.sizeOfBodyPost Captured.program 10 (Spec.sizeOfId "[u32; 4]") 16 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body11_verified :
    BodyVerifiedV2 Captured.program 11 Captured.body_11
      (Spec.specs.safety Captured.body_11.identity) ∧
    Spec.sizeOfBodyPost Captured.program 11 (Spec.sizeOfId "[u8; 0]") 0 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body12_verified :
    BodyVerifiedV2 Captured.program 12 Captured.body_12
      (Spec.specs.safety Captured.body_12.identity) ∧
    Spec.sizeOfBodyPost Captured.program 12 (Spec.sizeOfId "[u8; 4]") 4 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body13_verified :
    BodyVerifiedV2 Captured.program 13 Captured.body_13
      (Spec.specs.safety Captured.body_13.identity) ∧
    Spec.sizeOfBodyPost Captured.program 13 (Spec.sizeOfId "bool") 1 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body14_verified :
    BodyVerifiedV2 Captured.program 14 Captured.body_14
      (Spec.specs.safety Captured.body_14.identity) ∧
    Spec.sizeOfBodyPost Captured.program 14 (Spec.sizeOfId "byteorder::Order") 1 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body15_verified :
    BodyVerifiedV2 Captured.program 15 Captured.body_15
      (Spec.specs.safety Captured.body_15.identity) ∧
    Spec.sizeOfBodyPost Captured.program 15 (Spec.sizeOfId "char") 4 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body16_verified :
    BodyVerifiedV2 Captured.program 16 Captured.body_16
      (Spec.specs.safety Captured.body_16.identity) ∧
    Spec.sizeOfBodyPost Captured.program 16 (Spec.sizeOfId "core::cmp::Ordering") 1 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body17_verified :
    BodyVerifiedV2 Captured.program 17 Captured.body_17
      (Spec.specs.safety Captured.body_17.identity) ∧
    Spec.sizeOfBodyPost Captured.program 17 (Spec.sizeOfId "core::option::Option<bool>") 1 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body18_verified :
    BodyVerifiedV2 Captured.program 18 Captured.body_18
      (Spec.specs.safety Captured.body_18.identity) ∧
    Spec.sizeOfBodyPost Captured.program 18 (Spec.sizeOfId "core::option::Option<u16>") 4 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body19_verified :
    BodyVerifiedV2 Captured.program 19 Captured.body_19
      (Spec.specs.safety Captured.body_19.identity) ∧
    Spec.sizeOfBodyPost Captured.program 19 (Spec.sizeOfId "core::option::Option<u32>") 8 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body20_verified :
    BodyVerifiedV2 Captured.program 20 Captured.body_20
      (Spec.specs.safety Captured.body_20.identity) ∧
    Spec.sizeOfBodyPost Captured.program 20 (Spec.sizeOfId "core::option::Option<u8>") 2 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body21_verified :
    BodyVerifiedV2 Captured.program 21 Captured.body_21
      (Spec.specs.safety Captured.body_21.identity) ∧
    Spec.sizeOfBodyPost Captured.program 21 (Spec.sizeOfId "error::AllocError") 0 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body22_verified :
    BodyVerifiedV2 Captured.program 22 Captured.body_22
      (Spec.specs.safety Captured.body_22.identity) ∧
    Spec.sizeOfBodyPost Captured.program 22 (Spec.sizeOfId "i128") 16 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body23_verified :
    BodyVerifiedV2 Captured.program 23 Captured.body_23
      (Spec.specs.safety Captured.body_23.identity) ∧
    Spec.sizeOfBodyPost Captured.program 23 (Spec.sizeOfId "i16") 2 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body24_verified :
    BodyVerifiedV2 Captured.program 24 Captured.body_24
      (Spec.specs.safety Captured.body_24.identity) ∧
    Spec.sizeOfBodyPost Captured.program 24 (Spec.sizeOfId "i32") 4 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body25_verified :
    BodyVerifiedV2 Captured.program 25 Captured.body_25
      (Spec.specs.safety Captured.body_25.identity) ∧
    Spec.sizeOfBodyPost Captured.program 25 (Spec.sizeOfId "i64") 8 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body26_verified :
    BodyVerifiedV2 Captured.program 26 Captured.body_26
      (Spec.specs.safety Captured.body_26.identity) ∧
    Spec.sizeOfBodyPost Captured.program 26 (Spec.sizeOfId "i8") 1 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body27_verified :
    BodyVerifiedV2 Captured.program 27 Captured.body_27
      (Spec.specs.safety Captured.body_27.identity) ∧
    Spec.sizeOfBodyPost Captured.program 27 (Spec.sizeOfId "isize") 8 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body28_verified :
    BodyVerifiedV2 Captured.program 28 Captured.body_28
      (Spec.specs.safety Captured.body_28.identity) ∧
    Spec.sizeOfBodyPost Captured.program 28 (Spec.sizeOfId "layout::CastType") 1 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body29_verified :
    BodyVerifiedV2 Captured.program 29 Captured.body_29
      (Spec.specs.safety Captured.body_29.identity) ∧
    Spec.sizeOfBodyPost Captured.program 29 (Spec.sizeOfId "pointer::cast::IdCast") 0 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body30_verified :
    BodyVerifiedV2 Captured.program 30 Captured.body_30
      (Spec.specs.safety Captured.body_30.identity) ∧
    Spec.sizeOfBodyPost Captured.program 30 (Spec.sizeOfId "u128") 16 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body31_verified :
    BodyVerifiedV2 Captured.program 31 Captured.body_31
      (Spec.specs.safety Captured.body_31.identity) ∧
    Spec.sizeOfBodyPost Captured.program 31 (Spec.sizeOfId "u16") 2 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body32_verified :
    BodyVerifiedV2 Captured.program 32 Captured.body_32
      (Spec.specs.safety Captured.body_32.identity) ∧
    Spec.sizeOfBodyPost Captured.program 32 (Spec.sizeOfId "u32") 4 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body33_verified :
    BodyVerifiedV2 Captured.program 33 Captured.body_33
      (Spec.specs.safety Captured.body_33.identity) ∧
    Spec.sizeOfBodyPost Captured.program 33 (Spec.sizeOfId "u64") 8 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body34_verified :
    BodyVerifiedV2 Captured.program 34 Captured.body_34
      (Spec.specs.safety Captured.body_34.identity) ∧
    Spec.sizeOfBodyPost Captured.program 34 (Spec.sizeOfId "u8") 1 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body35_verified :
    BodyVerifiedV2 Captured.program 35 Captured.body_35
      (Spec.specs.safety Captured.body_35.identity) ∧
    Spec.sizeOfBodyPost Captured.program 35 (Spec.sizeOfId "usize") 8 :=
  sizeOf_body_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_memSizeOf_ok rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · exact
      forall_getElem?_cons body0_verified.1 (
      forall_getElem?_cons body1_verified.1 (
      forall_getElem?_cons body2_verified.1 (
      forall_getElem?_cons body3_verified.1 (
      forall_getElem?_cons body4_verified.1 (
      forall_getElem?_cons body5_verified.1 (
      forall_getElem?_cons body6_verified.1 (
      forall_getElem?_cons body7_verified.1 (
      forall_getElem?_cons body8_verified.1 (
      forall_getElem?_cons body9_verified.1 (
      forall_getElem?_cons body10_verified.1 (
      forall_getElem?_cons body11_verified.1 (
      forall_getElem?_cons body12_verified.1 (
      forall_getElem?_cons body13_verified.1 (
      forall_getElem?_cons body14_verified.1 (
      forall_getElem?_cons body15_verified.1 (
      forall_getElem?_cons body16_verified.1 (
      forall_getElem?_cons body17_verified.1 (
      forall_getElem?_cons body18_verified.1 (
      forall_getElem?_cons body19_verified.1 (
      forall_getElem?_cons body20_verified.1 (
      forall_getElem?_cons body21_verified.1 (
      forall_getElem?_cons body22_verified.1 (
      forall_getElem?_cons body23_verified.1 (
      forall_getElem?_cons body24_verified.1 (
      forall_getElem?_cons body25_verified.1 (
      forall_getElem?_cons body26_verified.1 (
      forall_getElem?_cons body27_verified.1 (
      forall_getElem?_cons body28_verified.1 (
      forall_getElem?_cons body29_verified.1 (
      forall_getElem?_cons body30_verified.1 (
      forall_getElem?_cons body31_verified.1 (
      forall_getElem?_cons body32_verified.1 (
      forall_getElem?_cons body33_verified.1 (
      forall_getElem?_cons body34_verified.1 (
      forall_getElem?_cons body35_verified.1 (
      forall_getElem?_nil))))))))))))))))))))))))))))))))))))
  · exact ⟨body0_verified.2, body1_verified.2, body2_verified.2, body3_verified.2, body4_verified.2, body5_verified.2, body6_verified.2, body7_verified.2, body8_verified.2, body9_verified.2, body10_verified.2, body11_verified.2, body12_verified.2, body13_verified.2, body14_verified.2, body15_verified.2, body16_verified.2, body17_verified.2, body18_verified.2, body19_verified.2, body20_verified.2, body21_verified.2, body22_verified.2, body23_verified.2, body24_verified.2, body25_verified.2, body26_verified.2, body27_verified.2, body28_verified.2, body29_verified.2, body30_verified.2, body31_verified.2, body32_verified.2, body33_verified.2, body34_verified.2, body35_verified.2, trivial⟩

end Proof
