// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `Trusted.Correspondence` claims spec and canonical claim bodies.

/// Canonical `BytesCodecMatchesMiriClaim` body for substring replacement tests.
pub const VALID_BYTES_CODEC_DEF: &str = "def BytesCodecMatchesMiriClaim : Prop :=\n\
               Trusted.MirSemantics.encodeVal = Trusted.MirSemantics.decodeVal ∧\n\
               Trusted.MirSemantics.profileTargetEndian = Miri.Memory.Allocation.writeScalar ∧\n\
               Miri.Memory.Allocation.getBytesUnchecked = Miri.Memory.Allocation.readScalar ∧\n\
               Miri.Memory.Allocation.writeUninit = Miri.Memory.Allocation.writeUninit\n";

/// Canonical `CanaryD11EnumDiscriminantAndConstOkClaim` body.
pub const VALID_D11_DEF: &str = "def CanaryD11EnumDiscriminantAndConstOkClaim : Prop :=\n\
               Trusted.MirSemantics.progEnumExplicitReprU8 = Trusted.MirSemantics.progEnumSignedTagIsize ∧\n\
               encodeProg = encodeProg ∧ Trusted.MirSemantics.WellFormed ∧\n\
               Trusted.MirSemantics.Behavior ∧ RefWellFormed ∧ RefBehavior\n";

/// Canonical `CanaryD12ZstEnumMoveAndDiscrOkClaim` body.
pub const VALID_D12_DEF: &str = "def CanaryD12ZstEnumMoveAndDiscrOkClaim : Prop :=\n\
               Trusted.MirSemantics.progZstSingleEnumImplicitRet = Trusted.MirSemantics.progZstSingleEnumMoveAndDiscr ∧\n\
               encodeProg = encodeProg ∧ Trusted.MirSemantics.WellFormed ∧\n\
               Trusted.MirSemantics.Behavior ∧ RefWellFormed ∧ RefBehavior\n";

/// Canonical `CanaryD13EnumInvalidTagAndUninitUbClaim` body.
pub const VALID_D13_DEF: &str = "def CanaryD13EnumInvalidTagAndUninitUbClaim : Prop :=\n\
               Trusted.MirSemantics.progEnumInvalidTagConstUb = Trusted.MirSemantics.progEnumUninitDiscrUb ∧\n\
               encodeProg = encodeProg ∧ Trusted.MirSemantics.ReachesResult ∧\n\
               Trusted.MirSemantics.WellFormed ∧ RefReachesOutcome\n";

/// Declarative spec for `Trusted.Correspondence`.
#[derive(Clone, Debug)]
pub struct ClaimsSpec {
    pub init_ref_state: String,
    pub eval_ref_step: String,
    pub ref_allowed_step: String,
    pub corr_choices: Option<String>,
    pub fault_choices: Option<String>,
    pub wiring: Option<String>,
    pub d6: Option<String>,
    pub ref_step_allowed: Option<String>,
    pub replacements: Vec<(String, String)>,
}

impl ClaimsSpec {
    pub fn valid() -> Self {
        Self {
            init_ref_state: "0".to_string(),
            eval_ref_step: "0".to_string(),
            ref_allowed_step: "Miri.Interpreter.ExecutionMachine.AllowedStep".to_string(),
            corr_choices: None,
            fault_choices: None,
            wiring: None,
            d6: None,
            ref_step_allowed: None,
            replacements: Vec::new(),
        }
    }

    pub fn with_init_ref_state(mut self, body: impl Into<String>) -> Self {
        self.init_ref_state = body.into();
        self
    }

    pub fn with_eval_ref_step(mut self, body: impl Into<String>) -> Self {
        self.eval_ref_step = body.into();
        self
    }

    pub fn with_ref_allowed_step(mut self, body: impl Into<String>) -> Self {
        self.ref_allowed_step = body.into();
        self
    }

    pub fn with_replace(mut self, from: impl Into<String>, to: impl Into<String>) -> Self {
        self.replacements.push((from.into(), to.into()));
        self
    }

    pub fn render(&self) -> String {
        let corr_choices_def = self.corr_choices.as_deref().unwrap_or(
            "Trusted.MirSemantics.WellFormed ∧ RefWellFormed ∧\n\
             RefValidPrefixAtChoices ∧ Trusted.MirSemantics.ValidPrefixAtChoices ∧\n\
             RefBehaviorAtChoices ∧ Trusted.MirSemantics.BehaviorAtChoices ∧\n\
             RefDivergesAtChoices ∧ Trusted.MirSemantics.DivergesAtChoices ∧\n\
             encodeProg = encodeProg",
        );
        let fault_choices_def = self.fault_choices.as_deref().unwrap_or(
            "Trusted.MirSemantics.ReachesResultAtChoices ∧ RefReachesOutcomeAtChoices ∧\n\
             faultToRefOutcome = encodeProg",
        );
        let wiring_def = self.wiring.as_deref().unwrap_or(
            "Miri.Interpreter.ExecutionMachine.step = Miri.Interpreter.ExecutionMachine.stepHooks ∧\n\
             Miri.Interpreter.Step.step = Miri.Interpreter.ExecutionMachine.withValidation ∧\n\
             Miri.Interpreter.ExecutionMachine.operandHooks = Miri.Interpreter.OperandMachine.evalOperand ∧\n\
             Miri.Interpreter.OperandMachine.evalPlaceToOp = Miri.Interpreter.evalOperand ∧\n\
             Miri.Interpreter.MachineHooks.takeLastPendingMoveDeinit = Miri.Interpreter.MachineHooks.recordPendingMoveDeinit ∧\n\
             Miri.Interpreter.FnArg.copyFnArg = Miri.Interpreter.Call.deinitInPlaceArg",
        );
        let d6_def = self.d6.as_deref().unwrap_or(
            "progUseAfterMoveD6 = encodeProg ∧ Trusted.MirSemantics.ReachesResult ∧\n\
             Trusted.MirSemantics.WellFormed ∧ RefReachesOutcome",
        );
        let ref_step_allowed_def = self
            .ref_step_allowed
            .as_deref()
            .unwrap_or("RefStep ∧ RefAllowedStep = refReadReturnVal");
        let mut out = format!(
            "prelude\nimport Init.Core\nimport Miri.FakeStubs\nimport Trusted.MirModel\n\
             import Trusted.MirHelper\nimport Trusted.MirSemantics\nimport Trusted.MirSemantics.SubHelper\n\
             namespace Trusted.Correspondence\n\
             def RefWellFormed : Prop := True\n\
             def RefBehavior : Prop := True\n\
             def RefDiverges : Prop := True\n\
             def RefValidPrefixAtChoices : Prop := True\n\
             def RefBehaviorAtChoices : Prop := True\n\
             def RefDivergesAtChoices : Prop := True\n\
             def RefReachesOutcomeAtChoices : Prop := True\n\
             def decodeProg : Nat := 0\n\
             def encodeProg : Nat := 0\n\
             def typesAreCanonical : Nat := 0\n\
             def encodeStmt : Nat := 0\n\
             def encodeRvalue : Nat := 0\n\
             def encodeOperand : Nat := 0\n\
             def encodePlace : Nat := 0\n\
             def SimulationInv : Prop := True\n\
             def stepResultToRefOutcome : Nat := 0\n\
             def mapStepRes : Nat := 0\n\
             def RefStep : Prop := True\n\
             def RefReaches : Prop := True\n\
             def RefReachesOutcome : Prop := True\n\
             def faultToRefOutcome : Nat := 0\n\
             def refReadReturnVal : Nat := 0\n\
             def progUseAfterMoveD6 : Nat := 0\n\
             def progBinOpCopyThenMoveD7a : Nat := 0\n\
             def progBinOpMoveThenCopyD7b : Nat := 0\n\
             def progBinOpMoveThenMoveD7c : Nat := 0\n\
             def progSelfMoveD8 : Nat := 0\n\
             def progMoveUnitZstD9 : Nat := 0\n\
             def progDirectCallD17 : Nat := 0\n\
             def progSysrootUncheckedAddOkD17 : Nat := 0\n\
             def progSysrootUncheckedAddUbD17 : Nat := 0\n\
             def queryU16_19 : Nat := 0\n\
             def mkAssertProg : Nat := 0\n\
             def transitiveSubHelper : Nat := Trusted.MirSemantics.subEvalHelper\n\
             def initRefState : Nat := {init_ref_state}\n\
             def evalRefStep : Nat := {eval_ref_step}\n\
             def RefAllowedStep : Nat := {ref_allowed_step}\n\
             def CorrespondenceClaim : Prop :=\n\
               Trusted.MirSemantics.WellFormed ∧ RefWellFormed ∧\n\
               Trusted.MirSemantics.Behavior ∧ RefBehavior ∧\n\
               Trusted.MirSemantics.Diverges ∧ RefDiverges ∧ encodeProg = encodeProg\n\
             def FaultEquivalenceClaim : Prop :=\n\
               Trusted.MirSemantics.ReachesResult ∧ RefReachesOutcome ∧\n\
               faultToRefOutcome = encodeProg\n\
             def CorrespondenceAtChoicesClaim : Prop := {corr_choices_def}\n\
             def FaultEquivalenceAtChoicesClaim : Prop := {fault_choices_def}\n\
             def MiriMoveDeinitWiringClaim : Prop := {wiring_def}\n\
             def DecodeProgEncodeProgClaim : Prop := decodeProg = encodeProg\n\
             def EncodeProgTypesCanonicalClaim : Prop := typesAreCanonical = encodeProg\n\
             def EncodeStmtNoDormantNoopsClaim : Prop := encodeStmt = encodeStmt\n\
             def EncodeRvalueBinaryOpIffClaim : Prop := encodeRvalue = encodeOperand\n\
             def EncodeRvalueUnaryOpIffClaim : Prop := encodeRvalue = encodeOperand\n\
             def EncodeStmtAssignIffClaim : Prop :=\n\
               encodeStmt = encodePlace ∧ encodePlace = encodeRvalue\n\
             def StateUniqueOfSimulationInvClaim : Prop := SimulationInv\n\
             def RefStateUniqueOfSimulationInvClaim : Prop := SimulationInv\n\
             def InitRefStateSimClaim : Prop :=\n\
               decodeProg = Trusted.MirSemantics.initState ∧\n\
               initRefState = decodeProg ∧ SimulationInv\n\
             def EvalRefStepEqClaim : Prop :=\n\
               decodeProg = stepResultToRefOutcome ∧ mapStepRes = Trusted.MirSemantics.evalStep ∧\n\
               evalRefStep = evalRefStep\n\
             def SimOfRefStepClaim : Prop :=\n\
               decodeProg = decodeProg ∧ SimulationInv ∧ RefStep ∧ Trusted.MirSemantics.Step\n\
             def SimOfRefReachesClaim : Prop :=\n\
               decodeProg = decodeProg ∧ SimulationInv ∧ RefReaches ∧ Trusted.MirSemantics.Reaches\n\
             def RefWellFormedOfWellFormedClaim : Prop :=\n\
               Trusted.MirSemantics.WellFormed ∧ RefWellFormed ∧ encodeProg = encodeProg\n\
             def RefBehaviorOfBehaviorClaim : Prop :=\n\
               Trusted.MirSemantics.Behavior ∧ RefBehavior ∧ encodeProg = encodeProg\n\
             def BehaviorOfRefBehaviorClaim : Prop :=\n\
               RefBehavior ∧ Trusted.MirSemantics.Behavior ∧ encodeProg = encodeProg\n\
             def BehaviorIffRefBehaviorClaim : Prop :=\n\
               Trusted.MirSemantics.Behavior ∧ RefBehavior ∧ encodeProg = encodeProg\n\
             def DivergesIffRefDivergesClaim : Prop :=\n\
               Trusted.MirSemantics.Diverges ∧ RefDiverges ∧ encodeProg = encodeProg\n\
             def CanaryD6UseAfterMoveUbClaim : Prop := {d6_def}\n\
             def CanaryD7aBinopCopyThenMoveOkClaim : Prop :=\n\
               progBinOpCopyThenMoveD7a = encodeProg ∧ Trusted.MirSemantics.WellFormed ∧\n\
               Trusted.MirSemantics.Behavior ∧ RefWellFormed ∧ RefBehavior\n\
             def CanaryD7bBinopMoveThenCopyUbClaim : Prop :=\n\
               progBinOpMoveThenCopyD7b = encodeProg ∧ Trusted.MirSemantics.ReachesResult ∧\n\
               Trusted.MirSemantics.WellFormed ∧ RefReachesOutcome\n\
             def CanaryD7cBinopMoveThenMoveUbClaim : Prop :=\n\
               progBinOpMoveThenMoveD7c = encodeProg ∧ Trusted.MirSemantics.ReachesResult ∧\n\
               Trusted.MirSemantics.WellFormed ∧ RefReachesOutcome\n\
             def CanaryD8SelfMoveOkClaim : Prop :=\n\
               progSelfMoveD8 = encodeProg ∧ Trusted.MirSemantics.WellFormed ∧\n\
               Trusted.MirSemantics.Behavior ∧ RefWellFormed ∧ RefBehavior\n\
             def CanaryD9MoveUnitZstOkClaim : Prop :=\n\
               progMoveUnitZstD9 = encodeProg ∧ Trusted.MirSemantics.WellFormed ∧\n\
               Trusted.MirSemantics.Behavior ∧ RefWellFormed ∧ RefBehavior\n\
             def CanaryD10AddUncheckedOverflowUbClaim : Prop :=\n\
               Trusted.MirSemantics.progAddUncheckedU32 = Trusted.MirSemantics.progAddU32 ∧\n\
               encodeProg = encodeProg ∧ Trusted.MirSemantics.ReachesResult ∧\n\
               Trusted.MirSemantics.WellFormed ∧ RefReachesOutcome ∧\n\
               Trusted.MirSemantics.Behavior ∧ RefBehavior\n\
             {VALID_D11_DEF}\
             {VALID_D12_DEF}\
             {VALID_D13_DEF}\
             def CanaryD14CharCmpAndSwitchOkClaim : Prop :=\n\
               Trusted.MirSemantics.mkBinOpProg = Trusted.MirSemantics.mkCmpDiscriminantProg ∧\n\
               Trusted.MirAst.BinOp.cmp = Trusted.MirAst.MirTy.char ∧\n\
               Trusted.MirSemantics.progCharSwitch = encodeProg ∧ Trusted.MirSemantics.WellFormed ∧\n\
               Trusted.MirSemantics.Behavior ∧ RefWellFormed ∧ RefBehavior\n\
             def CanaryD15IntToIntCastClaim : Prop :=\n\
               Trusted.MirSemantics.mkIntToIntCastProg = Trusted.MirAst.MirTy.char ∧\n\
               encodeProg = encodeProg ∧ Trusted.MirSemantics.WellFormed ∧\n\
               Trusted.MirSemantics.Behavior ∧ Trusted.MirSemantics.ReachesResult ∧\n\
               RefWellFormed ∧ RefBehavior ∧ RefReachesOutcome\n\
             def CanaryD16WithOverflowOkClaim : Prop :=\n\
               Trusted.MirSemantics.mkBinOpProg = Trusted.MirSemantics.overflowPairTy ∧\n\
               Trusted.MirAst.BinOp.addWithOverflow = Trusted.MirAst.BinOp.subWithOverflow ∧\n\
               encodeProg = encodeProg ∧ Trusted.MirSemantics.WellFormed ∧\n\
               Trusted.MirSemantics.Behavior ∧ RefWellFormed ∧ RefBehavior\n\
             def CanaryD17CallAndSysrootCallClaim : Prop :=\n\
               progDirectCallD17 = progSysrootUncheckedAddOkD17 ∧\n\
               progSysrootUncheckedAddOkD17 = progSysrootUncheckedAddUbD17 ∧\n\
               queryU16_19 = Trusted.MirSemantics.queryEmpty ∧\n\
               Trusted.MirSemantics.scalarNatVal = encodeProg ∧\n\
               Trusted.MirSemantics.WellFormed ∧ Trusted.MirSemantics.Behavior ∧\n\
               Trusted.MirSemantics.ReachesResult ∧ RefWellFormed ∧\n\
               RefBehavior ∧ RefReachesOutcome\n\
             def CanaryD17AssertPanicAbortClaim : Prop :=\n\
               mkAssertProg = mkAssertProg ∧\n\
               Trusted.MirAst.PanicStrategy.abort = Trusted.MirAst.PanicStrategy.unwind ∧\n\
               Trusted.MirAst.AssertKind.divByZero = Trusted.MirAst.AssertKind.boundsCheck ∧\n\
               Trusted.MirAst.AssertKind.misalignedPtrDeref = Trusted.MirAst.AssertKind.divByZero ∧\n\
               Trusted.MirAst.UnwindAction.continue_ = Trusted.MirAst.UnwindAction.cleanup ∧\n\
               Trusted.MirSemantics.TerminalOut.aborted = Trusted.MirSemantics.TerminalOut.aborted ∧\n\
               Trusted.MirSemantics.WellFormed ∧ Trusted.MirSemantics.Behavior ∧\n\
               Trusted.MirSemantics.ReachesResult ∧ RefWellFormed ∧ RefBehavior ∧\n\
               RefReachesOutcome ∧ encodeProg = encodeProg\n\
             def RefStepSoundForAllowedStepClaim : Prop := {ref_step_allowed_def}\n\
             {VALID_BYTES_CODEC_DEF}\
             end Trusted.Correspondence\n",
            init_ref_state = self.init_ref_state,
            eval_ref_step = self.eval_ref_step,
            ref_allowed_step = self.ref_allowed_step,
        );
        for (from, to) in &self.replacements {
            assert_eq!(
                out.matches(from.as_str()).count(),
                1,
                "synthetic claim drifted: missing or ambiguous {from:?}"
            );
            out = out.replace(from, to);
        }
        out
    }
}
