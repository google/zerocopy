// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Canonical claim bodies and static canary definitions for correspondence.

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

pub(super) const CANARY_D7_TO_D10_DEFS: &str = "def CanaryD7aBinopCopyThenMoveOkClaim : Prop :=\n\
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
      Trusted.MirSemantics.Behavior ∧ RefBehavior\n";

pub(super) const CANARY_D14_TO_D17_DEFS: &str = "def CanaryD14CharCmpAndSwitchOkClaim : Prop :=\n\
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
      RefReachesOutcome ∧ encodeProg = encodeProg\n";
