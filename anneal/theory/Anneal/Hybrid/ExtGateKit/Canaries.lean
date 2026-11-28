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
public import Init.Data.List.Basic
public import Trusted.Framework
public import Anneal.InitLemmas
public import Anneal.Framework.StepWp
public import Anneal.Hybrid
public import Anneal.Backend
public import Anneal.Hybrid.ExtGateKit

public section

/-!
# Canaries and Refutations for `Anneal.Hybrid.ExtGateKit`
(`Anneal.Hybrid.ExtGateKit.Canaries`)

Exercises every builder in `Anneal.Hybrid.ExtGateKit`:
`mkNonVacuousSubgoalGate`, `nonVacuousGate_inhabited`, `mkWitnessFreeGate`,
`ExtDialectOp` (`.core` and `.ext`), `DialectSemTable`, `evalExtDialectOp`,
`mkDialectRulePackGate`, `dialectRulePack_entry_inhabited`, and sequential
2-pass composition via `Anneal.Backend.composePassGates` +
`liftContractAlongRefinement`, along with negative tamper rejections.
-/

namespace Anneal.Hybrid.ExtGateKit.Canaries

open Trusted.Framework Anneal.InitLemmas Anneal.Framework.StepWp
open Anneal.Hybrid Anneal.Backend Anneal.Hybrid.ExtGateKit

/-! ## 1. Non-Vacuous & Witness-Free Subgoal Gate Canaries -/

/-- Non-vacuous quotient-and-remainder gate (`n = d * q + r ∧ r < d`). -/
@[expose] def divModNonVacuous :
    NonVacuousGate (Nat × Nat) (Nat × Nat) Unit
      (fun nd => 0 < nd.2)
      (fun nd qr => nd.1 = nd.2 * qr.1 + qr.2 ∧ qr.2 < nd.2) :=
  mkNonVacuousSubgoalGate (X := Nat × Nat) (Y := Nat × Nat) (W := Unit)
    (fun nd => 0 < nd.2)
    (fun nd qr => nd.1 = nd.2 * qr.1 + qr.2 ∧ qr.2 < nd.2)
    (fun _ => 2)
    (fun _ => 1)
    (fun nd qr _ =>
      Nat.beq nd.1 (nd.2 * qr.1 + qr.2) && Nat.blt qr.2 nd.2)
    (fun nd qr _ _ _ hChk =>
      ⟨nat_eq_of_beq (bool_and_left hChk),
       (nat_blt_iff qr.2 nd.2).1 (bool_and_right hChk)⟩)
    (100, 8) (12, 4) ()
    (Nat.zero_lt_succ 7)
    rfl

theorem divMod_inhabited_and_cut_canary :
    (∃ (x0 : Nat × Nat) (y0 : Nat × Nat) (w0 : Unit),
      0 < x0.2 ∧
      evalGate (E := Unit) divModNonVacuous.gate x0 (.candidate y0 w0) =
        .ok y0 ∧
      (x0.1 = x0.2 * y0.1 + y0.2 ∧ y0.2 < x0.2)) ∧
    (100 = 8 * 12 + 4 ∧ 4 < 8) :=
  ⟨nonVacuousGate_inhabited divModNonVacuous,
   certGateCut_sound divModNonVacuous.gate (Nat.zero_lt_succ 7)
     (BoolCertCut.seal (gateCheckBounded divModNonVacuous.gate)
       ((100, 8), (12, 4), ()) rfl)⟩

theorem divMod_rejects_tampered_remainder :
    evalGate (E := Unit) divModNonVacuous.gate (100, 8)
      (.candidate (11, 12) ()) = .error .rejectedByChecker :=
  rfl

/-- Witness-free gate (`mkWitnessFreeGate`) checking 4096-byte page alignment.
-/
@[expose] def pageAlignGate :
    CertifiedGate Nat Nat Unit (fun sz => sz ≤ 65536)
      (fun sz aligned => sz ≤ aligned ∧ Nat.mod aligned 4096 = 0) :=
  mkWitnessFreeGate (X := Nat) (Y := Nat)
    (fun sz => sz ≤ 65536)
    (fun sz aligned => sz ≤ aligned ∧ Nat.mod aligned 4096 = 0)
    (fun sz aligned => Nat.ble sz aligned && Nat.beq (Nat.mod aligned 4096) 0)
    (fun _ _ _ hChk =>
      ⟨Nat.le_of_ble_eq_true (bool_and_left hChk),
       nat_eq_of_beq (bool_and_right hChk)⟩)

theorem pageAlign_witnessFree_canary :
    (5000 ≤ 8192 ∧ Nat.mod 8192 4096 = 0) ∧
    evalGate (E := Unit) pageAlignGate 5000 (.candidate 8190 ()) =
      .error .rejectedByChecker :=
  ⟨certGateCut_sound pageAlignGate (Nat.le_of_ble_eq_true rfl)
     (BoolCertCut.seal (gateCheckBounded pageAlignGate) (5000, 8192, ()) rfl),
   rfl⟩

/-! ## 2. `ExtDialectOp` + 2-Pass `composePassGates` Canary -/

/-- Dialect table where `(dialectId=7, opId=1, imm=4)` scales input `0` by `4`
and all unknown dialect tags fail closed to `.poison`. -/
@[expose] def scaleDialectTbl : DialectSemTable where
  evalExt := fun _ d o imm args =>
    match Nat.beq d 7 && Nat.beq o 1 && Nat.beq imm 4, args with
    | true, [.val v] => .val (v * 4)
    | _, _ => .poison

theorem scaleDialect_wellTyped_and_beq_canary (env : Nat → Nat) (q : Nat) :
    WellTypedVal
      (evalExtDialectOp scaleDialectTbl env (.ext 7 1 4) [.val q]) ∧
    WellTypedVal
      (evalExtDialectOp scaleDialectTbl env (.core .shl)
        [.val q, .val 2]) ∧
    ExtDialectOp.ext 7 1 4 = ExtDialectOp.ext 7 1 4 :=
  ⟨evalExtDialectOp_wellTyped scaleDialectTbl env (.ext 7 1 4) [.val q],
   evalExtDialectOp_wellTyped scaleDialectTbl env (.core .shl)
     [.val q, .val 2],
   extDialectOp_eq_of_beq (a := .ext 7 1 4) (b := .ext 7 1 4) rfl⟩

/-- Single-instruction representation over `ExtDialectOp` feeding argument `q`.
-/
@[expose] def evalSingleExtOp (op : ExtDialectOp) (q : Nat)
    (out : ExecOutcome Nat Unit) : Prop :=
  match op with
  | .ext 7 1 4 => out = .returned (word64 (q * 4)) ()
  | .core .mulWrap => out = .returned (word64 (q * 4)) ()
  | .core .shl => out = .returned (word64 (q * 4)) ()
  | _ => out = .returned 0 ()

/-- Pass 1 (`packId = 700`): lowers `.ext 7 1 4` to `.core .mulWrap`. -/
@[expose] def lowerExtScaleRule :
    DialectRuleSpec Nat Nat Unit ExtDialectOp
      (fun _ q => q ≤ 1024) evalSingleExtOp where
  ruleId := 10
  checkApply := fun src tgt =>
    ExtDialectOp.beq src (.ext 7 1 4) &&
      ExtDialectOp.beq tgt (.core .mulWrap)
  sound := by
    intro src tgt hChk
    have hSrc := extDialectOp_eq_of_beq (bool_and_left hChk)
    have hTgt := extDialectOp_eq_of_beq (bool_and_right hChk)
    rw [hSrc, hTgt]
    exact fun _ _ hNoUb => ⟨hNoUb, fun _ hOut => hOut⟩

/-- Pass 2 (`packId = 701`): strength-reduces `.core .mulWrap` to
`.core .shl`. -/
@[expose] def mulToShlRule :
    DialectRuleSpec Nat Nat Unit ExtDialectOp
      (fun _ q => q ≤ 1024) evalSingleExtOp where
  ruleId := 20
  checkApply := fun src tgt =>
    ExtDialectOp.beq src (.core .mulWrap) &&
      ExtDialectOp.beq tgt (.core .shl)
  sound := by
    intro src tgt hChk
    have hSrc := extDialectOp_eq_of_beq (bool_and_left hChk)
    have hTgt := extDialectOp_eq_of_beq (bool_and_right hChk)
    rw [hSrc, hTgt]
    exact fun _ _ hNoUb => ⟨hNoUb, fun _ hOut => hOut⟩

@[expose] def pack1 :
    DialectRulePack Nat Nat Unit ExtDialectOp
      (fun _ => True) (fun _ q => q ≤ 1024) evalSingleExtOp where
  packId       := 700
  rules        := [lowerExtScaleRule]
  entryInhabit := fun _ _ => ⟨0, Nat.zero_le 1024⟩

@[expose] def pack2 :
    DialectRulePack Nat Nat Unit ExtDialectOp
      (fun _ => True) (fun _ q => q ≤ 1024) evalSingleExtOp where
  packId       := 701
  rules        := [mulToShlRule]
  entryInhabit := fun _ _ => ⟨0, Nat.zero_le 1024⟩

@[expose] def pass1Gate :=
  mkDialectRulePackGate pack1 (fun _ => 2) ExtDialectOp.beq
    (fun _ _ h => extDialectOp_eq_of_beq h)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h)

@[expose] def pass2Gate :=
  mkDialectRulePackGate pack2 (fun _ => 2) ExtDialectOp.beq
    (fun _ _ h => extDialectOp_eq_of_beq h)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h)

/-- Sequential 2-pass pipeline composed directly via
`Anneal.Backend.composePassGates`: `.ext 7 1 4 -> .core .mulWrap ->
.core .shl`. -/
@[expose] def twoPassPipelineGate :
    CertifiedGate ExtDialectOp ExtDialectOp
      (ExtDialectOp × List (RuleStepWitness ExtDialectOp) ×
        List (RuleStepWitness ExtDialectOp))
      (fun _ => True)
      (fun src tgt =>
        SemRefinesUnder (fun q => q ≤ 1024)
          (evalSingleExtOp src) (evalSingleExtOp tgt)) :=
  composePassGates pass1Gate pass2Gate (fun _ => 1) (fun _ => 4)
    (fun _ _ _ hR1 hR2 => semRefinesUnder_trans hR1 hR2.2)

theorem twoPassPipeline_refines_and_lifts_contract :
    let w1 : List (RuleStepWitness ExtDialectOp) :=
      [{ packId := 700, ruleId := 10, next := .core .mulWrap }]
    let w2 : List (RuleStepWitness ExtDialectOp) :=
      [{ packId := 701, ruleId := 20, next := .core .shl }]
    let c : SimpleContract Nat Nat Unit :=
      { pre        := fun q => q ≤ 1024
        effects    := { terminates := true, noUnwind := true, noAbort := true }
        postReturn := fun q v _ => v = word64 (q * 4) }
    (∃ q : Nat, q ≤ 1024) ∧
    evalGate (E := Unit) twoPassPipelineGate (.ext 7 1 4)
      (.candidate (.core .shl) (.core .mulWrap, w1, w2)) =
      .ok (.core .shl) ∧
    SatisfiesContract (evalSingleExtOp (.core .shl)) c := by
  have hRef :=
    certGateCut_sound twoPassPipelineGate True.intro
      (BoolCertCut.seal (gateCheckBounded twoPassPipelineGate)
        (.ext 7 1 4, .core .shl,
         (.core .mulWrap,
          [{ packId := 700, ruleId := 10, next := .core .mulWrap }],
          [{ packId := 701, ruleId := 20, next := .core .shl }])) rfl)
  have hSrc : SatisfiesContract (evalSingleExtOp (.ext 7 1 4))
      { pre        := fun q => q ≤ 1024
        effects    := { terminates := true, noUnwind := true, noAbort := true }
        postReturn := fun q v _ => v = word64 (q * 4) } := by
    intro _ _
    exact ⟨(fun h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
  exact ⟨dialectRulePack_entry_inhabited pack1 (src := .ext 7 1 4) True.intro,
    rfl, liftContractAlongRefinement (fun _ h => h) hSrc hRef⟩

theorem pass1Gate_rejects_wrong_pack_and_oversized :
    let badPack : List (RuleStepWitness ExtDialectOp) :=
      [{ packId := 999, ruleId := 10, next := .core .mulWrap }]
    let step : RuleStepWitness ExtDialectOp :=
      { packId := 700, ruleId := 10, next := .core .mulWrap }
    evalGate (E := Unit) pass1Gate (.ext 7 1 4)
      (.candidate (.core .mulWrap) badPack) = .error .rejectedByChecker ∧
    evalGate (E := Unit) pass1Gate (.ext 7 1 4)
      (.candidate (.core .mulWrap) [step, step, step]) =
      .error (.witnessOversized 3 2) :=
  ⟨rfl, rfl⟩

end Anneal.Hybrid.ExtGateKit.Canaries

end
