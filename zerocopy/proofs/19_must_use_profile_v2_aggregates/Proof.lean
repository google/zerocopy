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

/-! ## Shared Symbolic-Execution Discharge -/

/-- Discharges any 1-argument `must_use::<T>` Profile v2 identity body (both
`Rvalue.use` and `Rvalue.useRetag`, including memory-copy aggregates and
`Option<&u8>`) directly via `Anneal.MirSymExec.V2`. -/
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

/-! ## Per-Body Verification (`0` .. `15`) -/

private theorem body0_verified :
    BodyVerifiedV2 Captured.program 0 Captured.body_0
      (Spec.specs.safety Captured.body_0.identity) ∧
    Spec.identityBodyPost Captured.program 0 (Spec.mustUseId "&[u32]") :=
  mustUse_verified (t := .ref .shared (.slice (.int .i32 false)))
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body1_verified :
    BodyVerifiedV2 Captured.program 1 Captured.body_1
      (Spec.specs.safety Captured.body_1.identity) ∧
    Spec.identityBodyPost Captured.program 1 (Spec.mustUseId "&bool") :=
  mustUse_verified (t := .ref .shared .bool)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body2_verified :
    BodyVerifiedV2 Captured.program 2 Captured.body_2
      (Spec.specs.safety Captured.body_2.identity) ∧
    Spec.identityBodyPost Captured.program 2 (Spec.mustUseId "&char") :=
  mustUse_verified (t := .ref .shared .char)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body3_verified :
    BodyVerifiedV2 Captured.program 3 Captured.body_3
      (Spec.specs.safety Captured.body_3.identity) ∧
    Spec.identityBodyPost Captured.program 3 (Spec.mustUseId "&mut [u8; 4]") :=
  mustUse_verified (t := .ref .mut (.array (.int .i8 false) 4))
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body4_verified :
    BodyVerifiedV2 Captured.program 4 Captured.body_4
      (Spec.specs.safety Captured.body_4.identity) ∧
    Spec.identityBodyPost Captured.program 4 (Spec.mustUseId "&mut [u8]") :=
  mustUse_verified (t := .ref .mut (.slice (.int .i8 false)))
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body5_verified :
    BodyVerifiedV2 Captured.program 5 Captured.body_5
      (Spec.specs.safety Captured.body_5.identity) ∧
    Spec.identityBodyPost Captured.program 5 (Spec.mustUseId "&u64") :=
  mustUse_verified (t := .ref .shared (.int .i64 false))
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body6_verified :
    BodyVerifiedV2 Captured.program 6 Captured.body_6
      (Spec.specs.safety Captured.body_6.identity) ∧
    Spec.identityBodyPost Captured.program 6 (Spec.mustUseId "(bool,)") :=
  mustUse_verified (t := .tuple [.bool])
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body7_verified :
    BodyVerifiedV2 Captured.program 7 Captured.body_7
      (Spec.specs.safety Captured.body_7.identity) ∧
    Spec.identityBodyPost Captured.program 7 (Spec.mustUseId "(char, ())") :=
  mustUse_verified (t := .tuple [.char, .unit])
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body8_verified :
    BodyVerifiedV2 Captured.program 8 Captured.body_8
      (Spec.specs.safety Captured.body_8.identity) ∧
    Spec.identityBodyPost Captured.program 8 (Spec.mustUseId "(u8, u32)") :=
  mustUse_verified (t := .tuple [.int .i8 false, .int .i32 false])
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body9_verified :
    BodyVerifiedV2 Captured.program 9 Captured.body_9
      (Spec.specs.safety Captured.body_9.identity) ∧
    Spec.identityBodyPost Captured.program 9 (Spec.mustUseId "[(); 3]") :=
  mustUse_verified (t := .array .unit 3)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body10_verified :
    BodyVerifiedV2 Captured.program 10 Captured.body_10
      (Spec.specs.safety Captured.body_10.identity) ∧
    Spec.identityBodyPost Captured.program 10 (Spec.mustUseId "[u32; 2]") :=
  mustUse_verified (t := .array (.int .i32 false) 2)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body11_verified :
    BodyVerifiedV2 Captured.program 11 Captured.body_11
      (Spec.specs.safety Captured.body_11.identity) ∧
    Spec.identityBodyPost Captured.program 11 (Spec.mustUseId "[u8; 4]") :=
  mustUse_verified (t := .array (.int .i8 false) 4)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body12_verified :
    BodyVerifiedV2 Captured.program 12 Captured.body_12
      (Spec.specs.safety Captured.body_12.identity) ∧
    Spec.identityBodyPost Captured.program 12
      (Spec.mustUseId "core::ops::range::RangeFrom<usize>") :=
  mustUse_verified (t := .rangeFrom (.int .isize false))
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body13_verified :
    BodyVerifiedV2 Captured.program 13 Captured.body_13
      (Spec.specs.safety Captured.body_13.identity) ∧
    Spec.identityBodyPost Captured.program 13
      (Spec.mustUseId "core::ops::range::RangeTo<usize>") :=
  mustUse_verified (t := .rangeTo (.int .isize false))
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

private theorem body14_verified :
    BodyVerifiedV2 Captured.program 14 Captured.body_14
      (Spec.specs.safety Captured.body_14.identity) ∧
    Spec.identityBodyPost Captured.program 14
      (Spec.mustUseId "core::option::Option<&u8>") :=
  mustUse_verified (t := .option (.ref .shared (.int .i8 false)))
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inr rfl)

private theorem body15_verified :
    BodyVerifiedV2 Captured.program 15 Captured.body_15
      (Spec.specs.safety Captured.body_15.identity) ∧
    Spec.identityBodyPost Captured.program 15
      (Spec.mustUseId "core::option::Option<bool>") :=
  mustUse_verified (t := .option .bool)
    rfl (by decide) rfl (by decide) rfl rfl rfl rfl (Or.inl rfl)

/-! ## Top-Level Claim -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    match defId, hBody with
    | 0, h =>
      cases (h : some Captured.body_0 = some body); exact body0_verified.1
    | 1, h =>
      cases (h : some Captured.body_1 = some body); exact body1_verified.1
    | 2, h =>
      cases (h : some Captured.body_2 = some body); exact body2_verified.1
    | 3, h =>
      cases (h : some Captured.body_3 = some body); exact body3_verified.1
    | 4, h =>
      cases (h : some Captured.body_4 = some body); exact body4_verified.1
    | 5, h =>
      cases (h : some Captured.body_5 = some body); exact body5_verified.1
    | 6, h =>
      cases (h : some Captured.body_6 = some body); exact body6_verified.1
    | 7, h =>
      cases (h : some Captured.body_7 = some body); exact body7_verified.1
    | 8, h =>
      cases (h : some Captured.body_8 = some body); exact body8_verified.1
    | 9, h =>
      cases (h : some Captured.body_9 = some body); exact body9_verified.1
    | 10, h =>
      cases (h : some Captured.body_10 = some body); exact body10_verified.1
    | 11, h =>
      cases (h : some Captured.body_11 = some body); exact body11_verified.1
    | 12, h =>
      cases (h : some Captured.body_12 = some body); exact body12_verified.1
    | 13, h =>
      cases (h : some Captured.body_13 = some body); exact body13_verified.1
    | 14, h =>
      cases (h : some Captured.body_14 = some body); exact body14_verified.1
    | 15, h =>
      cases (h : some Captured.body_15 = some body); exact body15_verified.1
    | n + 16, h => nomatch (h : (none : Option Body) = some body)
  · exact ⟨body0_verified.2, body1_verified.2, body2_verified.2,
      body3_verified.2, body4_verified.2, body5_verified.2, body6_verified.2,
      body7_verified.2, body8_verified.2, body9_verified.2, body10_verified.2,
      body11_verified.2, body12_verified.2, body13_verified.2,
      body14_verified.2, body15_verified.2, trivial⟩

end Proof
