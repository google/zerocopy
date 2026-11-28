// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rendering of the synthetic `Trusted.MirAst`, `Trusted.MirSemantics`,
//! `Anneal.MirWp`, and `Anneal.MirWp.Canaries` modules.

use super::*;

impl MirWpFixtureSpec {
    /// Render `trusted/lean/Trusted/MirAst.lean`.
    pub fn render_mir_ast(&self) -> String {
        let header = if self.module_syntax {
            "-- anneal-trust-tier: candidate:mir_ast\n\
             module\n\
             prelude\n\
             public import Init.NotationExtra\n\
             @[expose] public section\n"
        } else {
            "-- anneal-trust-tier: candidate:mir_ast\n\
             prelude\n\
             import Init.NotationExtra\n"
        };
        let placeholder = if self.module_syntax { "" } else { "def placeholder : Nat := 0\n" };
        let footer = if self.module_syntax { "end\n" } else { "" };
        format!(
            "{header}\
             namespace Trusted.MirAst\n\
             {placeholder}\
             def BinOp.cmp : Prop := True\n\
             def BinOp.addWithOverflow : Prop := True\n\
             def BinOp.subWithOverflow : Prop := True\n\
             def BinOp.mulWithOverflow : Prop := True\n\
             def MirTy.char : Prop := True\n\
             end Trusted.MirAst\n\
             {}\n\
             {footer}",
            self.mir_ast_extra
        )
    }

    /// Render `trusted/lean/Trusted/MirSemantics.lean`.
    pub fn render_mir_semantics(&self) -> String {
        let mut sem = String::from(if self.module_syntax {
            "-- anneal-trust-tier: candidate:mir_semantics\n\
             module\n\
             prelude\n\
             public import Init.NotationExtra\n\
             public import Trusted.MirAst\n\
             @[expose] public section\n"
        } else {
            "-- anneal-trust-tier: candidate:mir_semantics\n\
             prelude\n\
             import Init.NotationExtra\n\
             import Trusted.MirAst\n"
        });
        sem.push_str(
            "namespace Trusted.MirSemantics\n\
             def SatisfiesPost : Prop := True\n\
             def Diverges : Prop := True\n\
             def Behavior : Prop := True\n\
             def ReachesResult : Prop := True\n\
             def WellFormed : Prop := True\n\
             def SatisfiesPostV2 : Prop := True\n\
             def DivergesV2 : Prop := True\n\
             def BehaviorV2 : Prop := True\n\
             def EffectMaskV2 : Prop := True\n\
             def EffectMaskV2.noAbort : Prop := True\n\
             def SafeContractV2 : Prop := True\n\
             def SafeContractV2.post : Prop := True\n\
             def SatisfiesSafeContractV2 : Prop := True\n\
             def BodySatisfiesSafeContractV2 : Prop := True\n\
             def PositiveCanaryClaim : Prop := True\n\
             def NegativeCanaryClaim : Prop := True\n\
             def IntWidthBoundaryCanary : Prop := True\n\
             def Crate : Prop := True\n\
             def CrateTheorem : Prop := True\n\
             def UnitTheorem : Prop := True\n\
             def CrateV2 : Prop := True\n\
             def CrateTheoremV2 : Prop := True\n\
             def UnitTheoremV2 : Prop := True\n\
             def BodyVerified : Prop := True\n\
             def initState : Prop := True\n\
             def evalStep : Prop := True\n\
             def forceAllocation : Prop := True\n\
             def readBytes : Prop := True\n\
             def mkBinOpProg : Prop := True\n\
             def mkUnOpProg : Prop := True\n\
             def charVal : Prop := True\n\
             def mkCmpDiscriminantProg : Prop := True\n\
             def progCharSwitch : Prop := True\n\
             def progInvalidCharConstUb : Prop := True\n\
             def progInvalidCharSwitchCaseUb : Prop := True\n\
             def overflowPairTy : Prop := True\n\
             def mkIntToIntCastProg : Prop := True\n\
             def progCastUninitSourceUb : Prop := True\n\
             def EffectMask.totalNormal : Prop := True\n\
             def EffectMask.partialAnyExit : Prop := True\n\
             def FnContract : Prop := True\n\
             def decodeScalar : Prop := True\n\
             def scalarAsInt : Prop := True\n\
             def BodyContractSatisfied : Prop := True\n\
             def ContractPreInhabited : Prop := True\n\
             def ContractSignature : Prop := True\n\
             def bodyMatchesContractSignature : Prop := True\n\
             def ContractEntry : Prop := True\n\
             def ContractSpecs : Prop := True\n\
             def contractEntryRbLookup : Prop := True\n",
        );
        if let Some(decl) = &self.wp_soundness_claim {
            sem.push_str(decl);
            sem.push('\n');
        }
        if let Some(decl) = &self.wp_fault_soundness_claim {
            sem.push_str(decl);
            sem.push('\n');
        }
        if let Some(decl) = &self.exec_soundness_claim_v2 {
            sem.push_str(decl);
            sem.push('\n');
        }
        if let Some(decl) = &self.safe_contract_soundness_claim_v2 {
            sem.push_str(decl);
            sem.push('\n');
        }
        for canary in SYNTHETIC_CANARIES {
            match self.canary_claim_overrides.get(canary.claim) {
                Some(None) => {}
                Some(Some(custom)) => {
                    sem.push_str(custom);
                    sem.push('\n');
                }
                None => {
                    sem.push_str(&format!("def {} : Prop := {}\n", canary.claim, canary.body));
                }
            }
        }
        sem.push_str("end Trusted.MirSemantics\n");
        sem.push_str("namespace Trusted\n");
        for (alias_name, default_decl) in [
            ("Crate", "abbrev Crate := Trusted.MirSemantics.Crate"),
            (
                "CrateTheorem",
                "noncomputable abbrev CrateTheorem := \
                 Trusted.MirSemantics.CrateTheorem",
            ),
            (
                "UnitTheorem",
                "noncomputable abbrev UnitTheorem := \
                 Trusted.MirSemantics.UnitTheorem",
            ),
            ("CrateV2", "abbrev CrateV2 := Trusted.MirSemantics.CrateV2"),
            (
                "CrateTheoremV2",
                "noncomputable abbrev CrateTheoremV2 := \
                 Trusted.MirSemantics.CrateTheoremV2",
            ),
            (
                "UnitTheoremV2",
                "noncomputable abbrev UnitTheoremV2 := \
                 Trusted.MirSemantics.UnitTheoremV2",
            ),
        ] {
            match self.public_alias_overrides.get(alias_name) {
                Some(None) => {}
                Some(Some(custom)) => {
                    sem.push_str(custom);
                    sem.push('\n');
                }
                None => {
                    sem.push_str(default_decl);
                    sem.push('\n');
                }
            }
        }
        sem.push_str("end Trusted\n");
        if self.module_syntax {
            sem.push_str("end\n");
        }
        sem
    }

    /// Render `theory/Anneal/MirWp.lean`.
    pub fn render_mir_wp(&self) -> String {
        let mut wp = String::from(if self.module_syntax {
            "module\n\
             prelude\n\
             public import Init.NotationExtra\n\
             public import Trusted\n\
             public import Trusted.MirAst\n\
             public import Trusted.MirSemantics\n\
             public section\n\
             namespace Anneal.MirWp\n\
             @[expose] def wpProg : Nat := 0\n\
             @[expose] def wpFaultProg : Nat := 0\n\
             @[expose] def execProgV2 : Nat := 0\n"
        } else {
            "prelude\n\
             import Init.NotationExtra\n\
             import Trusted\n\
             import Trusted.MirAst\n\
             import Trusted.MirSemantics\n\
             namespace Anneal.MirWp\n\
             def wpProg : Nat := 0\n\
             def wpFaultProg : Nat := 0\n\
             def execProgV2 : Nat := 0\n"
        });
        if let Some(decl) = &self.wp_soundness_proof {
            wp.push_str(decl);
            wp.push('\n');
        }
        if let Some(decl) = &self.wp_fault_soundness_proof {
            wp.push_str(decl);
            wp.push('\n');
        }
        if let Some(decl) = &self.exec_soundness_proof_v2 {
            wp.push_str(decl);
            wp.push('\n');
        }
        if let Some(decl) = &self.safe_contract_soundness_proof_v2 {
            wp.push_str(decl);
            wp.push('\n');
        }
        wp.push_str("end Anneal.MirWp\n");
        if !self.mir_wp_extra.is_empty() {
            wp.push_str(&self.mir_wp_extra);
            wp.push('\n');
        }
        if self.module_syntax {
            wp.push_str("end\n");
        }
        wp
    }

    /// Render `theory/Anneal/MirWp/Canaries.lean` when
    /// `self.include_canaries_module` is `true`.
    pub fn render_canaries(&self) -> Option<String> {
        if !self.include_canaries_module {
            return None;
        }
        let mut canaries = String::from(if self.module_syntax {
            "module\n\
             prelude\n\
             public import Init.NotationExtra\n\
             public import Trusted\n\
             public import Trusted.MirAst\n\
             public import Trusted.MirSemantics\n\
             public section\n\
             namespace Anneal.MirWp\n"
        } else {
            "prelude\n\
             import Init.NotationExtra\n\
             import Trusted\n\
             import Trusted.MirAst\n\
             import Trusted.MirSemantics\n\
             namespace Anneal.MirWp\n"
        });
        for canary in SYNTHETIC_CANARIES {
            match self.canary_proof_overrides.get(canary.proof) {
                Some(None) => {}
                Some(Some(custom)) => {
                    canaries.push_str(custom);
                    canaries.push('\n');
                }
                None => {
                    canaries.push_str(&format!(
                        "theorem {} : Trusted.MirSemantics.{} := {}\n",
                        canary.proof, canary.claim, canary.proof_term
                    ));
                }
            }
        }
        canaries.push_str("end Anneal.MirWp\n");
        if !self.canaries_extra.is_empty() {
            canaries.push_str(&self.canaries_extra);
            canaries.push('\n');
        }
        if self.module_syntax {
            canaries.push_str("end\n");
        }
        Some(canaries)
    }
}
