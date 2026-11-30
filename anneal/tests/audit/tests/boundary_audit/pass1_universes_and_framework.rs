// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Universe polymorphism, the theory umbrella and manifest, and Pass 1
//! replay of the trusted framework.
//!
//! This module holds the universe-polymorphism test. `theory_umbrella`,
//! `framework`, and `framework_link` hold the rest.

use super::*;

#[path = "pass1_universes_and_framework/framework.rs"]
mod framework;
#[path = "pass1_universes_and_framework/framework_link.rs"]
mod framework_link;
#[path = "pass1_universes_and_framework/theory_umbrella.rs"]
mod theory_umbrella;

/// Verifies `requireClaimProof` universe-parameter rejection in both Pass 1
/// (`"audit"`) and Pass 2 (`"correspondence-audit"`): neither a required
/// `*Claim` definition nor its proof theorem may declare universe parameters.
#[test]
fn rejects_universe_polymorphic_claims_and_proofs() {
    // 1. Pass 1 (`Audit`): universe-polymorphic claim and theorem rejection.
    let fix = TempFixture::new(None);
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();
    checker.set_require_mir_wp(true);

    let stage = checker.stage().to_path_buf();
    let src = stage.join("src/univ-poly");
    let lib = stage.join("lib");
    let theory_lib = stage.join("theory-lib");

    compile_forged_module(
        &mut checker,
        &src,
        &lib,
        &[],
        "Trusted.MirAst",
        "prelude\nimport Init.Core\nnamespace Trusted.MirAst\ndef x : Nat := 0\nend Trusted.MirAst\n",
    );
    compile_forged_module(
        &mut checker,
        &src,
        &theory_lib,
        &[],
        "Anneal.MirWp.Canaries",
        "prelude\nimport Init.Core\n",
    );
    let run_pass1_audit = |chk: &mut Checker| {
        chk.inspect(InspectorRequest::Audit {
            trusted: vec![
                "Trusted".to_string(),
                "Trusted.MirAst".to_string(),
                "Trusted.MirSemantics".to_string(),
            ],
            theory: vec!["Anneal.MirWp".to_string(), "Anneal.MirWp.Canaries".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                ("Trusted.MirAst".to_string(), TrustTier::Candidate(CandidateFeature::MirAst)),
                (
                    "Trusted.MirSemantics".to_string(),
                    TrustTier::Candidate(CandidateFeature::MirSemantics),
                ),
            ]),
        })
    };

    // 1a. Universe-polymorphic Pass 1 claim.
    compile_forged_module(
        &mut checker,
        &src,
        &lib,
        &["Trusted.MirAst"],
        "Trusted.MirSemantics",
        "prelude\nimport Init.Core\nimport Trusted.MirAst\n\
         namespace Trusted.MirSemantics\n\
         def SatisfiesPost : Prop := True\n\
         def Diverges : Prop := True\n\
         def Behavior : Prop := True\n\
         def WpSoundnessClaim.{u} (_f : Nat) : Prop :=\n\
           (fun (_ : PUnit.{u + 1}) => And SatisfiesPost (And Diverges Behavior)) PUnit.unit\n\
         end Trusted.MirSemantics\n",
    );
    compile_forged_module(
        &mut checker,
        &src,
        &theory_lib,
        &["Trusted.MirSemantics"],
        "Anneal.MirWp",
        "prelude\nimport Init.Core\nimport Trusted.MirSemantics\n\
         namespace Anneal.MirWp\n\
         def wpProg : Nat := 0\n\
         theorem wellFormed_and_spec_of_wp : \
           Trusted.MirSemantics.WpSoundnessClaim.{0} wpProg := \
           And.intro True.intro (And.intro True.intro True.intro)\n\
         end Anneal.MirWp\n",
    );
    let err_claim_u = run_pass1_audit(&mut checker).unwrap_err();
    assert_eq!(err_claim_u.code, 1, "unexpected code: {err_claim_u}");
    assert_eq!(err_claim_u.phase, "audit");
    assert!(
        err_claim_u.message.contains(
            "claim Trusted.MirSemantics.WpSoundnessClaim must have no universe parameters"
        ),
        "unexpected Pass 1 poly-claim error: {err_claim_u}"
    );

    // 1b. Universe-polymorphic Pass 1 proof theorem.
    compile_forged_module(
        &mut checker,
        &src,
        &lib,
        &["Trusted.MirAst"],
        "Trusted.MirSemantics",
        "prelude\nimport Init.Core\nimport Trusted.MirAst\n\
         namespace Trusted.MirSemantics\n\
         def SatisfiesPost : Prop := True\n\
         def Diverges : Prop := True\n\
         def Behavior : Prop := True\n\
         def WpSoundnessClaim (_f : Nat) : Prop := And SatisfiesPost (And Diverges Behavior)\n\
         end Trusted.MirSemantics\n",
    );
    compile_forged_module(
        &mut checker,
        &src,
        &theory_lib,
        &["Trusted.MirSemantics"],
        "Anneal.MirWp",
        "prelude\nimport Init.Core\nimport Trusted.MirSemantics\n\
         namespace Anneal.MirWp\n\
         def wpProg : Nat := 0\n\
         theorem wellFormed_and_spec_of_wp.{u} :\n\
           (fun (_ : PUnit.{u + 1}) => Trusted.MirSemantics.WpSoundnessClaim wpProg) PUnit.unit :=\n\
           And.intro True.intro (And.intro True.intro True.intro)\n\
         end Anneal.MirWp\n",
    );
    let err_thm_u = run_pass1_audit(&mut checker).unwrap_err();
    assert_eq!(err_thm_u.code, 1, "unexpected code: {err_thm_u}");
    assert_eq!(err_thm_u.phase, "audit");
    assert!(
        err_thm_u.message.contains(
            "theorem Anneal.MirWp.wellFormed_and_spec_of_wp must have no universe parameters"
        ),
        "unexpected Pass 1 poly-theorem error: {err_thm_u}"
    );

    // 2. Pass 2 (`CorrespondenceAudit`): universe-polymorphic claim and
    // theorem rejection.
    let vendor_lib = stage.join("univ-vendor-lib");
    let corr_lib = stage.join("univ-corr-lib");
    compile_forged_module(
        &mut checker,
        &src,
        &vendor_lib,
        &[],
        "Miri.UnivStub",
        "prelude\nimport Init.Core\n\
         namespace Miri.Interpreter.ExecutionMachine\n\
         def step : Nat := 0\n\
         def AllowedStep : Nat := 0\n\
         def withValidation : Nat := 0\n\
         def stepHooks : Nat := 0\n\
         def rvalueHooks : Nat := 0\n\
         def operandHooks : Nat := 0\n\
         def projectionHooks : Nat := 0\n\
         def discriminantHooks : Nat := 0\n\
         def scalarHooks : Nat := 0\n\
         end Miri.Interpreter.ExecutionMachine\n\
         namespace Miri.Interpreter.Step\n\
         def step : Nat := 0\n\
         def evalStatement : Nat := 0\n\
         end Miri.Interpreter.Step\n\
         namespace Miri.Interpreter.ControlFlow\n\
         def goToBlock : Nat := 0\n\
         def evalTerminator : Nat := 0\n\
         def returnFromCurrentFrame : Nat := 0\n\
         end Miri.Interpreter.ControlFlow\n\
         namespace Miri.Interpreter.ExecutionControl\n\
         def hooks : Nat := 0\n\
         end Miri.Interpreter.ExecutionControl\n\
         namespace Miri.Interpreter.MachineHooks\n\
         def storageLiveDyn : Nat := 0\n\
         def storageDead : Nat := 0\n\
         end Miri.Interpreter.MachineHooks\n\
         namespace Miri.Interpreter.OperandMachine\n\
         def evalOperand : Nat := 0\n\
         def evalPlaceToOp : Nat := 0\n\
         end Miri.Interpreter.OperandMachine\n\
         namespace Miri.Interpreter.PlaceMachine\n\
         def readImmediate : Nat := 0\n\
         def writeMemory : Nat := 0\n\
         end Miri.Interpreter.PlaceMachine\n\
         namespace Miri.Interpreter.ValidityVisitor\n\
         def validatePlace : Nat := 0\n\
         end Miri.Interpreter.ValidityVisitor\n\
         namespace Miri.Interpreter.ValidityMemory\n\
         def bind : Nat := 0\n\
         end Miri.Interpreter.ValidityMemory\n\
         namespace Miri.Interpreter\n\
         def evalRvalueIntoPlace : Nat := 0\n\
         def evalOperand : Nat := 0\n\
         end Miri.Interpreter\n\
         namespace Miri.Interpreter.TerminatorMachine\n\
         def beforeTerminatorWithChoice : Nat := 0\n\
         end Miri.Interpreter.TerminatorMachine\n\
         namespace Miri.Interpreter.ScalarOps\n\
         def binary : Nat := 0\n\
         def unary : Nat := 0\n\
         end Miri.Interpreter.ScalarOps\n\
         namespace Miri.Interpreter.IntegerOps\n\
         def binary : Nat := 0\n\
         def binaryBool : Nat := 0\n\
         def unary : Nat := 0\n\
         end Miri.Interpreter.IntegerOps\n\
         namespace Miri.Interpreter.Discriminant\n\
         def readDiscriminant : Nat := 0\n\
         def discriminantForVariant : Nat := 0\n\
         end Miri.Interpreter.Discriminant\n\
         namespace Miri.Memory.ScalarInt\n\
         def truncateFromUInt : Nat := 0\n\
         def tryFromUInt : Nat := 0\n\
         def tryToBool : Nat := 0\n\
         end Miri.Memory.ScalarInt\n",
    );
    compile_forged_module(
        &mut checker,
        &src,
        &lib,
        &[],
        "Trusted.MirSemantics",
        "prelude\nimport Init.Core\n\
         namespace Trusted.MirSemantics\n\
         def WellFormed : Prop := True\n\
         def Behavior : Prop := True\n\
         def Diverges : Prop := True\n\
         end Trusted.MirSemantics\n",
    );
    let run_pass2_audit = |chk: &mut Checker| {
        chk.inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib.clone(), vendor_lib.clone(), corr_lib.clone()],
            trusted: vec!["Trusted".to_string(), "Trusted.MirSemantics".to_string()],
            corr_trusted: vec!["Trusted.Correspondence".to_string()],
            theory: Vec::new(),
            corr_theory: vec!["Anneal.MirCorrespondenceProof".to_string()],
            vendor_miri: vec!["Miri.UnivStub".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                (
                    "Trusted.MirSemantics".to_string(),
                    TrustTier::Candidate(CandidateFeature::MirSemantics),
                ),
                (
                    "Trusted.Correspondence".to_string(),
                    TrustTier::Candidate(CandidateFeature::MirSemantics),
                ),
            ]),
        })
    };

    // 2a. Universe-polymorphic `CorrespondenceClaim`.
    compile_forged_module(
        &mut checker,
        &src,
        &lib,
        &["Trusted.MirSemantics"],
        "Trusted.Correspondence",
        "prelude\nimport Init.Core\nimport Trusted.MirSemantics\n\
         namespace Trusted.Correspondence\n\
         def RefWellFormed : Prop := True\n\
         def RefBehavior : Prop := True\n\
         def RefDiverges : Prop := True\n\
         def encodeProg : Nat := 0\n\
         def CorrespondenceClaim.{u} : Prop :=\n\
           (fun (_ : PUnit.{u + 1}) =>\n\
             Trusted.MirSemantics.WellFormed ∧ RefWellFormed ∧\n\
             Trusted.MirSemantics.Behavior ∧ RefBehavior ∧\n\
             Trusted.MirSemantics.Diverges ∧ RefDiverges ∧ encodeProg = encodeProg) PUnit.unit\n\
         end Trusted.Correspondence\n",
    );
    compile_forged_module(
        &mut checker,
        &src,
        &corr_lib,
        &["Trusted.Correspondence"],
        "Anneal.MirCorrespondenceProof",
        "prelude\nimport Init.Core\nimport Trusted.Correspondence\n\
         namespace Anneal.MirCorrespondenceProof\n\
         theorem correspondence_claim_holds : \
           Trusted.Correspondence.CorrespondenceClaim.{0} :=\n\
           ⟨True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, Eq.refl _⟩\n\
         end Anneal.MirCorrespondenceProof\n",
    );
    let err_p2_claim = run_pass2_audit(&mut checker).unwrap_err();
    assert_eq!(err_p2_claim.code, 1, "unexpected code: {err_p2_claim}");
    assert_eq!(err_p2_claim.phase, "correspondence-audit");
    assert!(
        err_p2_claim.message.contains(
            "claim Trusted.Correspondence.CorrespondenceClaim must have no universe parameters"
        ),
        "unexpected Pass 2 poly-claim error: {err_p2_claim}"
    );

    // 2b. Universe-polymorphic `correspondence_claim_holds`.
    compile_forged_module(
        &mut checker,
        &src,
        &lib,
        &["Trusted.MirSemantics"],
        "Trusted.Correspondence",
        "prelude\nimport Init.Core\nimport Trusted.MirSemantics\n\
         namespace Trusted.Correspondence\n\
         def RefWellFormed : Prop := True\n\
         def RefBehavior : Prop := True\n\
         def RefDiverges : Prop := True\n\
         def encodeProg : Nat := 0\n\
         def CorrespondenceClaim : Prop :=\n\
           Trusted.MirSemantics.WellFormed ∧ RefWellFormed ∧\n\
           Trusted.MirSemantics.Behavior ∧ RefBehavior ∧\n\
           Trusted.MirSemantics.Diverges ∧ RefDiverges ∧ encodeProg = encodeProg\n\
         end Trusted.Correspondence\n",
    );
    compile_forged_module(
        &mut checker,
        &src,
        &corr_lib,
        &["Trusted.Correspondence"],
        "Anneal.MirCorrespondenceProof",
        "prelude\nimport Init.Core\nimport Trusted.Correspondence\n\
         namespace Anneal.MirCorrespondenceProof\n\
         theorem correspondence_claim_holds.{u} :\n\
           (fun (_ : PUnit.{u + 1}) => Trusted.Correspondence.CorrespondenceClaim) PUnit.unit :=\n\
           ⟨True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, Eq.refl _⟩\n\
         end Anneal.MirCorrespondenceProof\n",
    );
    let err_p2_thm = run_pass2_audit(&mut checker).unwrap_err();
    assert_eq!(err_p2_thm.code, 1, "unexpected code: {err_p2_thm}");
    assert_eq!(err_p2_thm.phase, "correspondence-audit");
    assert!(
        err_p2_thm.message.contains(
            "theorem Anneal.MirCorrespondenceProof.correspondence_claim_holds must have no universe parameters"
        ),
        "unexpected Pass 2 poly-theorem error: {err_p2_thm}"
    );
}
