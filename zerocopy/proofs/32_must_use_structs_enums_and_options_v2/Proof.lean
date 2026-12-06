-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Expected
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2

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

private theorem mustUse_verified {defId : DefId} {body : Body} {t : MirTy}
    {identity : String} {obs : List SymObligationV2}
    (hBody :
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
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
    BodyVerifiedV2 Captured.program defId body
      (Spec.specs.safety body.identity) ∧
    Spec.identityBodyPost Captured.program defId identity := by
  let ⟨hVer, hPost⟩ :=
    symExecV2_identity_verified hBody hAdm hParams hArgCnt hNoRaw hExec hObsForm
  refine ⟨hVer, ?_⟩
  unfold Spec.identityBodyPost
  rw [hBody]
  exact ⟨hId, hSafe, hPost⟩

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0
      (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.identityBodyPost Captured.program 0 (Spec.mustUseId "&[u16]") :=
  mustUse_verified (t := (Captured.body_0.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1
      (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.identityBodyPost Captured.program 1 (Spec.mustUseId "&mut [u32]") :=
  mustUse_verified (t := (Captured.body_1.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2
      (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.identityBodyPost Captured.program 2 (Spec.mustUseId "(byteorder::Order, layout::CastType)") :=
  mustUse_verified (t := (Captured.body_2.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body3_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3
      (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.identityBodyPost Captured.program 3 (Spec.mustUseId "[byteorder::Order; 4]") :=
  mustUse_verified (t := (Captured.body_3.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body4_verified :
    BodyVerifiedV2 Captured.program 4 Captured.body_4
      (Spec.specs.safety Captured.body_4.identity) ∧
    Spec.identityBodyPost Captured.program 4 (Spec.mustUseId "byteorder::Order") :=
  mustUse_verified (t := (Captured.body_4.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body5_verified :
    BodyVerifiedV2 Captured.program 5 Captured.body_5
      (Spec.specs.safety Captured.body_5.identity) ∧
    Spec.identityBodyPost Captured.program 5 (Spec.mustUseId "core::option::Option<u16>") :=
  mustUse_verified (t := (Captured.body_5.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body6_verified :
    BodyVerifiedV2 Captured.program 6 Captured.body_6
      (Spec.specs.safety Captured.body_6.identity) ∧
    Spec.identityBodyPost Captured.program 6 (Spec.mustUseId "core::option::Option<u8>") :=
  mustUse_verified (t := (Captured.body_6.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body7_verified :
    BodyVerifiedV2 Captured.program 7 Captured.body_7
      (Spec.specs.safety Captured.body_7.identity) ∧
    Spec.identityBodyPost Captured.program 7 (Spec.mustUseId "core::option::Option<usize>") :=
  mustUse_verified (t := (Captured.body_7.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body8_verified :
    BodyVerifiedV2 Captured.program 8 Captured.body_8
      (Spec.specs.safety Captured.body_8.identity) ∧
    Spec.identityBodyPost Captured.program 8 (Spec.mustUseId "error::AllocError") :=
  mustUse_verified (t := (Captured.body_8.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body9_verified :
    BodyVerifiedV2 Captured.program 9 Captured.body_9
      (Spec.specs.safety Captured.body_9.identity) ∧
    Spec.identityBodyPost Captured.program 9 (Spec.mustUseId "i128") :=
  mustUse_verified (t := (Captured.body_9.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body10_verified :
    BodyVerifiedV2 Captured.program 10 Captured.body_10
      (Spec.specs.safety Captured.body_10.identity) ∧
    Spec.identityBodyPost Captured.program 10 (Spec.mustUseId "i16") :=
  mustUse_verified (t := (Captured.body_10.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body11_verified :
    BodyVerifiedV2 Captured.program 11 Captured.body_11
      (Spec.specs.safety Captured.body_11.identity) ∧
    Spec.identityBodyPost Captured.program 11 (Spec.mustUseId "i32") :=
  mustUse_verified (t := (Captured.body_11.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body12_verified :
    BodyVerifiedV2 Captured.program 12 Captured.body_12
      (Spec.specs.safety Captured.body_12.identity) ∧
    Spec.identityBodyPost Captured.program 12 (Spec.mustUseId "i64") :=
  mustUse_verified (t := (Captured.body_12.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body13_verified :
    BodyVerifiedV2 Captured.program 13 Captured.body_13
      (Spec.specs.safety Captured.body_13.identity) ∧
    Spec.identityBodyPost Captured.program 13 (Spec.mustUseId "isize") :=
  mustUse_verified (t := (Captured.body_13.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body14_verified :
    BodyVerifiedV2 Captured.program 14 Captured.body_14
      (Spec.specs.safety Captured.body_14.identity) ∧
    Spec.identityBodyPost Captured.program 14 (Spec.mustUseId "layout::CastType") :=
  mustUse_verified (t := (Captured.body_14.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body15_verified :
    BodyVerifiedV2 Captured.program 15 Captured.body_15
      (Spec.specs.safety Captured.body_15.identity) ∧
    Spec.identityBodyPost Captured.program 15 (Spec.mustUseId "pointer::cast::IdCast") :=
  mustUse_verified (t := (Captured.body_15.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body16_verified :
    BodyVerifiedV2 Captured.program 16 Captured.body_16
      (Spec.specs.safety Captured.body_16.identity) ∧
    Spec.identityBodyPost Captured.program 16 (Spec.mustUseId "u128") :=
  mustUse_verified (t := (Captured.body_16.locals.drop 1).headD .unit)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body17_verified :
    BodyVerifiedV2 Captured.program 17 Captured.body_17
      (Spec.specs.safety Captured.body_17.identity) ∧
    Spec.identityBodyPost Captured.program 17 (Spec.mustUseId "u16") :=
  mustUse_verified (t := (Captured.body_17.locals.drop 1).headD .unit)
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
      forall_getElem?_nil))))))))))))))))))
  · exact ⟨body0_verified.2, body1_verified.2, body2_verified.2, body3_verified.2, body4_verified.2, body5_verified.2, body6_verified.2, body7_verified.2, body8_verified.2, body9_verified.2, body10_verified.2, body11_verified.2, body12_verified.2, body13_verified.2, body14_verified.2, body15_verified.2, body16_verified.2, body17_verified.2, trivial⟩

end Proof
