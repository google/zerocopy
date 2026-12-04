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
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2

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

private theorem marker_verified {defId : DefId} {body : Body}
    {identity : String}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hArgc : body.argumentCount = 0)
    (hParams : (body.locals.drop 1).take body.argumentCount = [])
    (hInit : initLocalsLoop body [] 0 body.locals = [.immediate (some .unit)])
    (hStep1 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 0 [.immediate (some .unit)]) cm m) =
      .step (stateV2 (frameV2 defId 0 1 [.immediate (some .unit)]) cm m))
    (hStep2 : ∀ (cm : CallerMemory) (m : MemoryState),
      evalStepV2 (entryProgForBody Captured.program defId)
        (stateV2 (frameV2 defId 0 1 [.immediate (some .unit)]) cm m) =
      .done (.returned ⟨.unit,
        extractReturnMemoryV2 cm m [.immediate (some .unit)]⟩)) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
    Spec.markerBodyPost Captured.program defId identity := by
  have hExec : ∀ q : Query, ValidEntryArgsV2 body q →
      execProgV2 (entryProgForBody Captured.program defId) 2 q
        (fun o => o = .returned ⟨.unit, q.callerMem⟩) := by
    intro q hValid
    have hCM : validCallerMemory q.callerMem = true := hValid.1
    have hArgs : q.args = [] := by
      have h := hValid.2.1; rw [hParams] at h; revert h
      cases q.args with | nil => intro _; rfl | cons _ _ => intro h; cases h
    let ctx : BodyCtx := ⟨Captured.program, defId, body⟩
    have hInitState :
        initStateV2 (entryProgForBody Captured.program defId) q =
        .ok (stateV2 (frameV2 defId 0 0 [.immediate (some .unit)])
          q.callerMem (entryMemoryWithCaller q.callerMem)) := by
      have h := ctx.initStateV2_ok_frameV2 hBody hAdm hValid (by rw [hParams]; rfl)
      rw [hArgs, hInit] at h; exact h
    unfold execProgV2; rw [hInitState]
    apply execOutcomeStateV2_step (hStep1 _ _)
    exact execOutcomeStateV2_done (hStep2 _ _)
      (by rw [extractReturnMemoryV2_entryMemory, extractCallerMemory_entry q.callerMem hCM])
  refine ⟨⟨hBody, hAdm, fun q hValid _ =>
    (spec_and_behaviorV2_of_exec_eq (hExec q hValid)).1⟩, ?_⟩
  unfold Spec.markerBodyPost; rw [hBody]
  exact ⟨hId, hSafe, hArgc, fun q hValid =>
    let hRes := spec_and_behaviorV2_of_exec_eq (hExec q hValid)
    ⟨hRes.2.1, hRes.2.2.2 _ rfl⟩⟩

private theorem mustUse_verified {defId : DefId} {body : Body} {t : MirTy}
    {identity : String} {obs : List SymObligationV2}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hId : body.identity = identity)
    (hSafe : body.isUnsafe = false)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hArgCnt : body.argumentCount = 1)
    (hNoRaw : tyListHasRawPtrV2 [t] = false)
    (hExec : symExecTreeV2 body SymCutConfigV2.empty 6 (initSymFrameV2 defId body) [] =
      .ok (.ret t (.arg 0) obs))
    (hObsForm : obs = [.checkVal (.arg 0) t] ∨
      obs = [.refsValid (.arg 0) t, .checkVal (.arg 0) t]) :
    BodyVerifiedV2 Captured.program defId body (Spec.specs.safety body.identity) ∧
    Spec.identityBodyPost Captured.program defId identity := by
  let ⟨hVer, hPost⟩ :=
    symExecV2_identity_verified hBody hAdm hParams hArgCnt hNoRaw hExec hObsForm
  refine ⟨hVer, ?_⟩
  unfold Spec.identityBodyPost; rw [hBody]
  exact ⟨hId, hSafe, hPost⟩

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0 (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.markerBodyPost Captured.program 0 "rust-path-v1::impls::tuples::_::<impl FromBytes for (i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1 (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.markerBodyPost Captured.program 1 "rust-path-v1::impls::tuples::_::<impl FromBytes for (u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2 (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.markerBodyPost Captured.program 2 "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body3_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3 (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.markerBodyPost Captured.program 3 "rust-path-v1::impls::tuples::_::<impl FromBytes for (u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body4_verified :
    BodyVerifiedV2 Captured.program 4 Captured.body_4 (Spec.specs.safety Captured.body_4.identity) ∧
    Spec.markerBodyPost Captured.program 4 "rust-path-v1::impls::tuples::_::<impl FromZeros for (bool, char, usize)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body5_verified :
    BodyVerifiedV2 Captured.program 5 Captured.body_5 (Spec.specs.safety Captured.body_5.identity) ∧
    Spec.markerBodyPost Captured.program 5 "rust-path-v1::impls::tuples::_::<impl FromZeros for (i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body6_verified :
    BodyVerifiedV2 Captured.program 6 Captured.body_6 (Spec.specs.safety Captured.body_6.identity) ∧
    Spec.markerBodyPost Captured.program 6 "rust-path-v1::impls::tuples::_::<impl FromZeros for (u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body7_verified :
    BodyVerifiedV2 Captured.program 7 Captured.body_7 (Spec.specs.safety Captured.body_7.identity) ∧
    Spec.markerBodyPost Captured.program 7 "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body8_verified :
    BodyVerifiedV2 Captured.program 8 Captured.body_8 (Spec.specs.safety Captured.body_8.identity) ∧
    Spec.markerBodyPost Captured.program 8 "rust-path-v1::impls::tuples::_::<impl FromZeros for (u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body9_verified :
    BodyVerifiedV2 Captured.program 9 Captured.body_9 (Spec.specs.safety Captured.body_9.identity) ∧
    Spec.markerBodyPost Captured.program 9 "rust-path-v1::impls::tuples::_::<impl Immutable for ([u8; 4], u32, usize)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body10_verified :
    BodyVerifiedV2 Captured.program 10 Captured.body_10 (Spec.specs.safety Captured.body_10.identity) ∧
    Spec.markerBodyPost Captured.program 10 "rust-path-v1::impls::tuples::_::<impl Immutable for (bool, char, usize)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body11_verified :
    BodyVerifiedV2 Captured.program 11 Captured.body_11 (Spec.specs.safety Captured.body_11.identity) ∧
    Spec.markerBodyPost Captured.program 11 "rust-path-v1::impls::tuples::_::<impl Immutable for (i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body12_verified :
    BodyVerifiedV2 Captured.program 12 Captured.body_12 (Spec.specs.safety Captured.body_12.identity) ∧
    Spec.markerBodyPost Captured.program 12 "rust-path-v1::impls::tuples::_::<impl Immutable for (u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body13_verified :
    BodyVerifiedV2 Captured.program 13 Captured.body_13 (Spec.specs.safety Captured.body_13.identity) ∧
    Spec.markerBodyPost Captured.program 13 "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body14_verified :
    BodyVerifiedV2 Captured.program 14 Captured.body_14 (Spec.specs.safety Captured.body_14.identity) ∧
    Spec.markerBodyPost Captured.program 14 "rust-path-v1::impls::tuples::_::<impl Immutable for (u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body15_verified :
    BodyVerifiedV2 Captured.program 15 Captured.body_15 (Spec.specs.safety Captured.body_15.identity) ∧
    Spec.markerBodyPost Captured.program 15 "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (bool, char, usize)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body16_verified :
    BodyVerifiedV2 Captured.program 16 Captured.body_16 (Spec.specs.safety Captured.body_16.identity) ∧
    Spec.markerBodyPost Captured.program 16 "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (i8, i16, i32, i64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body17_verified :
    BodyVerifiedV2 Captured.program 17 Captured.body_17 (Spec.specs.safety Captured.body_17.identity) ∧
    Spec.markerBodyPost Captured.program 17 "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body18_verified :
    BodyVerifiedV2 Captured.program 18 Captured.body_18 (Spec.specs.safety Captured.body_18.identity) ∧
    Spec.markerBodyPost Captured.program 18 "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body19_verified :
    BodyVerifiedV2 Captured.program 19 Captured.body_19 (Spec.specs.safety Captured.body_19.identity) ∧
    Spec.markerBodyPost Captured.program 19 "rust-path-v1::impls::tuples::_::<impl TryFromBytes for (u8, u16, u32, u64)>::only_derive_is_allowed_to_implement_this_trait" :=
  marker_verified rfl (by decide) (by decide) rfl rfl rfl rfl
    (fun _ _ => evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl))
    (fun _ _ => evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem body20_verified :
    BodyVerifiedV2 Captured.program 20 Captured.body_20 (Spec.specs.safety Captured.body_20.identity) ∧
    Spec.identityBodyPost Captured.program 20 "rust-path-v1::util::macro_util::must_use::<&[u64]>" :=
  mustUse_verified (t := (Captured.body_20.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body21_verified :
    BodyVerifiedV2 Captured.program 21 Captured.body_21 (Spec.specs.safety Captured.body_21.identity) ∧
    Spec.identityBodyPost Captured.program 21 "rust-path-v1::util::macro_util::must_use::<&mut [u16]>" :=
  mustUse_verified (t := (Captured.body_21.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body22_verified :
    BodyVerifiedV2 Captured.program 22 Captured.body_22 (Spec.specs.safety Captured.body_22.identity) ∧
    Spec.identityBodyPost Captured.program 22 "rust-path-v1::util::macro_util::must_use::<&mut [u64]>" :=
  mustUse_verified (t := (Captured.body_22.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body23_verified :
    BodyVerifiedV2 Captured.program 23 Captured.body_23 (Spec.specs.safety Captured.body_23.identity) ∧
    Spec.identityBodyPost Captured.program 23 "rust-path-v1::util::macro_util::must_use::<&mut bool>" :=
  mustUse_verified (t := (Captured.body_23.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body24_verified :
    BodyVerifiedV2 Captured.program 24 Captured.body_24 (Spec.specs.safety Captured.body_24.identity) ∧
    Spec.identityBodyPost Captured.program 24 "rust-path-v1::util::macro_util::must_use::<&mut char>" :=
  mustUse_verified (t := (Captured.body_24.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body25_verified :
    BodyVerifiedV2 Captured.program 25 Captured.body_25 (Spec.specs.safety Captured.body_25.identity) ∧
    Spec.identityBodyPost Captured.program 25 "rust-path-v1::util::macro_util::must_use::<&mut u32>" :=
  mustUse_verified (t := (Captured.body_25.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body26_verified :
    BodyVerifiedV2 Captured.program 26 Captured.body_26 (Spec.specs.safety Captured.body_26.identity) ∧
    Spec.identityBodyPost Captured.program 26 "rust-path-v1::util::macro_util::must_use::<&mut usize>" :=
  mustUse_verified (t := (Captured.body_26.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body27_verified :
    BodyVerifiedV2 Captured.program 27 Captured.body_27 (Spec.specs.safety Captured.body_27.identity) ∧
    Spec.identityBodyPost Captured.program 27 "rust-path-v1::util::macro_util::must_use::<(bool, char, usize)>" :=
  mustUse_verified (t := (Captured.body_27.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body28_verified :
    BodyVerifiedV2 Captured.program 28 Captured.body_28 (Spec.specs.safety Captured.body_28.identity) ∧
    Spec.identityBodyPost Captured.program 28 "rust-path-v1::util::macro_util::must_use::<(u8, u16, u32)>" :=
  mustUse_verified (t := (Captured.body_28.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body29_verified :
    BodyVerifiedV2 Captured.program 29 Captured.body_29 (Spec.specs.safety Captured.body_29.identity) ∧
    Spec.identityBodyPost Captured.program 29 "rust-path-v1::util::macro_util::must_use::<(u8, u16, u32, u64)>" :=
  mustUse_verified (t := (Captured.body_29.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body30_verified :
    BodyVerifiedV2 Captured.program 30 Captured.body_30 (Spec.specs.safety Captured.body_30.identity) ∧
    Spec.identityBodyPost Captured.program 30 "rust-path-v1::util::macro_util::must_use::<[bool; 4]>" :=
  mustUse_verified (t := (Captured.body_30.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body31_verified :
    BodyVerifiedV2 Captured.program 31 Captured.body_31 (Spec.specs.safety Captured.body_31.identity) ∧
    Spec.identityBodyPost Captured.program 31 "rust-path-v1::util::macro_util::must_use::<[layout::CastType; 2]>" :=
  mustUse_verified (t := (Captured.body_31.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body32_verified :
    BodyVerifiedV2 Captured.program 32 Captured.body_32 (Spec.specs.safety Captured.body_32.identity) ∧
    Spec.identityBodyPost Captured.program 32 "rust-path-v1::util::macro_util::must_use::<[u16; 4]>" :=
  mustUse_verified (t := (Captured.body_32.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body33_verified :
    BodyVerifiedV2 Captured.program 33 Captured.body_33 (Spec.specs.safety Captured.body_33.identity) ∧
    Spec.identityBodyPost Captured.program 33 "rust-path-v1::util::macro_util::must_use::<[u64; 2]>" :=
  mustUse_verified (t := (Captured.body_33.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body34_verified :
    BodyVerifiedV2 Captured.program 34 Captured.body_34 (Spec.specs.safety Captured.body_34.identity) ∧
    Spec.identityBodyPost Captured.program 34 "rust-path-v1::util::macro_util::must_use::<core::option::Option<()>>" :=
  mustUse_verified (t := (Captured.body_34.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body35_verified :
    BodyVerifiedV2 Captured.program 35 Captured.body_35 (Spec.specs.safety Captured.body_35.identity) ∧
    Spec.identityBodyPost Captured.program 35 "rust-path-v1::util::macro_util::must_use::<core::option::Option<byteorder::Order>>" :=
  mustUse_verified (t := (Captured.body_35.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body36_verified :
    BodyVerifiedV2 Captured.program 36 Captured.body_36 (Spec.specs.safety Captured.body_36.identity) ∧
    Spec.identityBodyPost Captured.program 36 "rust-path-v1::util::macro_util::must_use::<core::option::Option<char>>" :=
  mustUse_verified (t := (Captured.body_36.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body37_verified :
    BodyVerifiedV2 Captured.program 37 Captured.body_37 (Spec.specs.safety Captured.body_37.identity) ∧
    Spec.identityBodyPost Captured.program 37 "rust-path-v1::util::macro_util::must_use::<core::option::Option<i32>>" :=
  mustUse_verified (t := (Captured.body_37.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body38_verified :
    BodyVerifiedV2 Captured.program 38 Captured.body_38 (Spec.specs.safety Captured.body_38.identity) ∧
    Spec.identityBodyPost Captured.program 38 "rust-path-v1::util::macro_util::must_use::<core::option::Option<layout::CastType>>" :=
  mustUse_verified (t := (Captured.body_38.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body39_verified :
    BodyVerifiedV2 Captured.program 39 Captured.body_39 (Spec.specs.safety Captured.body_39.identity) ∧
    Spec.identityBodyPost Captured.program 39 "rust-path-v1::util::macro_util::must_use::<core::option::Option<u64>>" :=
  mustUse_verified (t := (Captured.body_39.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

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
      forall_getElem?_cons body36_verified.1 (
      forall_getElem?_cons body37_verified.1 (
      forall_getElem?_cons body38_verified.1 (
      forall_getElem?_cons body39_verified.1 (
      forall_getElem?_nil))))))))))))))))))))))))))))))))))))))))
  · exact ⟨body0_verified.2, body1_verified.2, body2_verified.2, body3_verified.2, body4_verified.2, body5_verified.2, body6_verified.2, body7_verified.2, body8_verified.2, body9_verified.2, body10_verified.2, body11_verified.2, body12_verified.2, body13_verified.2, body14_verified.2, body15_verified.2, body16_verified.2, body17_verified.2, body18_verified.2, body19_verified.2, body20_verified.2, body21_verified.2, body22_verified.2, body23_verified.2, body24_verified.2, body25_verified.2, body26_verified.2, body27_verified.2, body28_verified.2, body29_verified.2, body30_verified.2, body31_verified.2, body32_verified.2, body33_verified.2, body34_verified.2, body35_verified.2, body36_verified.2, body37_verified.2, body38_verified.2, body39_verified.2⟩

end Proof
