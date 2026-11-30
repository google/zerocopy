// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Negative `TrustedBoundary` audit tests for `MirEnvelopeSpec`: kernel
//! refutation proofs, cross-module and same-module `SpecPreflight` AST
//! user-theorem retention, fail-closed `extractSpecEnvelopeSummary`
//! non-literal rejections, and `inspectSpecVacuity` truncation reasons.

use std::collections::BTreeSet;

use super::{
    Fixture, TargetRole,
    spec_envelope_positive::{EnvelopeAuditCase, crate_envelope_proof},
};

#[test]
fn negative_kernel_tests_reject_dup_id_vacuous_pre_false_law_and_stub_ban() {
    let cases = [
        (
            "duplicate_identity_nodupstrings",
            "Trusted.Framework.CrateMirEnvelopeTheorem",
            ".crate",
            "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def userLawProp : Prop := True
def specs : MirEnvelopeSpec := {
  entries := [
    { identity := \"demo::zero\", sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit },
      contract := { effects := { terminates := true, noUnwind := true, noAbort := true } } },
    { identity := \"demo::zero\", sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit },
      contract := { effects := { terminates := true, noUnwind := true, noAbort := true } } }
  ]
  claimShapes := [.forallSafety, .termination]
  gaps := .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          defaultMirDownstreamGaps
  laws := [userLawProp]
}
end Spec
",
            "\
prelude
import Init.NotationExtra
import Expected
theorem Proof.verify : ¬ Expected.claim := fun h =>
  h.2.2.1.2.2.1.2.1 \"demo::zero\" (List.Mem.head _) rfl
",
        ),
        (
            "uninhabited_behavior_pre_without_waiver",
            "Trusted.Framework.CrateMirEnvelopeTheorem",
            ".crate",
            "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def userLawProp : Prop := True
def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"demo::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := {
      behaviorPre := fun _ => False
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
    requireInhabited := true
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          defaultMirDownstreamGaps
  laws := [userLawProp]
}
end Spec
",
            "\
prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Expected
theorem Proof.verify : ¬ Expected.claim := fun h => by
  have hSatAll := h.2.2.1.2.2.2.1 _ (List.Mem.head _)
  cases hSatAll with
  | intro defId h1 =>
    cases h1 with
    | intro body h2 =>
      cases h2 with
      | intro hAt hSat =>
        cases defId with
        | zero =>
          injection hAt with hEq
          subst hEq
          cases hSat.2.2.2.2.2.2 with
          | inl hL =>
            cases hL.2 with
            | inl hWit =>
              cases hWit with
              | intro _ hQ => exact hQ.2.2
            | inr hUninh =>
              exact hUninh { args := [], callerMem := ⟨[]⟩ } ⟨rfl, rfl, rfl, rfl⟩
          | inr hR => exact Bool.noConfusion hR.1
        | succ _ =>
          dsimp [Trusted.Framework.mirEnvelopeModel, Captured.program,
            Trusted.Framework.MirProfileV2, Trusted.MirSemantics.getElem?] at hAt
          cases hAt
",
        ),
        (
            "false_model_law_crate",
            "Trusted.Framework.CrateMirEnvelopeTheorem",
            ".crate",
            "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"demo::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := {
      postReturn := fun _ r _ => r = .unit
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          defaultMirDownstreamGaps
  laws := [(1 : Nat) = 2]
}
end Spec
",
            "\
prelude
import Init.NotationExtra
import Expected
theorem Proof.verify : ¬ Expected.claim := fun h => by
  cases h.2.2.2.1.1
",
        ),
        (
            "false_model_law_unit",
            "Trusted.Framework.UnitMirEnvelopeTheorem",
            ".unit",
            "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"demo::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := {
      postReturn := fun _ r _ => r = .unit
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := .selectedUnitScope ::
          .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          defaultMirDownstreamGaps
  laws := [False]
}
end Spec
",
            "\
prelude
import Init.NotationExtra
import Expected
theorem Proof.verify : ¬ Expected.claim := fun h =>
  h.2.2.2.1.1
",
        ),
        (
            "local_body_in_stubs",
            "Trusted.Framework.CrateMirEnvelopeTheorem",
            ".crate",
            "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def userLawProp : Prop := True
def specs : MirEnvelopeSpec := {
  entries := []
  stubs := [{
    identity := \"demo::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := {
      postReturn := fun _ _ _ => False
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
  }]
  claimShapes := [.forallSafety]
  gaps := .assumedExternalCallee \"demo::zero\" ::
          .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          defaultMirDownstreamGaps
  laws := [userLawProp]
}
end Spec
",
            "\
prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Expected
theorem Proof.verify : ¬ Expected.claim := fun h => by
  have hStubAll := h.2.2.1.2.2.2.2.1 _ (List.Mem.head _)
  cases hStubAll with
  | intro defId h1 =>
    cases h1 with
    | intro body h2 =>
      cases h2 with
      | intro hAt hStub =>
        cases defId with
        | zero =>
          injection hAt with hEq
          subst hEq
          exact Bool.noConfusion (P := False) hStub.1
        | succ _ =>
          dsimp [Trusted.Framework.mirEnvelopeModel, Captured.program,
            Trusted.Framework.MirProfileV2, Trusted.MirSemantics.getElem?] at hAt
          cases hAt
",
        ),
        (
            "non_empty_refutations_unlicensed_on_v2",
            "Trusted.Framework.CrateMirEnvelopeTheorem",
            ".crate",
            "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def specs : MirEnvelopeSpec := {
  entries := []
  refutations := [{
    identity := \"demo::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    safetyPre := fun _ => True
  }]
  claimShapes := [.existsWitness]
  gaps := .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          defaultMirDownstreamGaps
  laws := []
}
end Spec
",
            "\
prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Expected
theorem Proof.verify : ¬ Expected.claim := fun h => by
  have hRef := h.2.2.1.2.2.2.2.2.1 _ (List.Mem.head _)
  have hLic := (h.2.2.1.1.2.2.2.2.2.2.1 _ hRef.1).1
  exact Bool.noConfusion hLic
",
        ),
    ];

    let sorry_proof = "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := sorry\n";
    for (label, root, scope, spec, refute_proof) in cases {
        assert!(!refute_proof.contains("sorry"), "{label}: refutation must be sorry-free");
        let refute = EnvelopeAuditCase::new(root, scope, spec, refute_proof);
        let refute_err =
            refute.run().expect_err(&format!("case {label} refutation must reject type"));
        assert_eq!(refute_err.code, 1, "{label}: {refute_err}");
        assert!(
            refute_err.message.contains("target theorem type differs from Expected"),
            "{label}: expected kernel refutation type mismatch, got: {refute_err}"
        );

        let sorry_case = EnvelopeAuditCase::new(root, scope, spec, sorry_proof);
        let sorry_err =
            sorry_case.run().expect_err(&format!("case {label} sorry must fail target-audit"));
        assert_eq!(sorry_err.code, 1, "{label}: {sorry_err}");
        assert_eq!(sorry_err.phase, "target-audit", "{label}: {sorry_err}");
    }

    // Invalid captured `mirProfileVersion` values (`0` and `3`) are both
    // kernel-unprovable (`¬ Expected.claim` via `MirProfileV2.programAdmitted`)
    // and rejected fail-closed by `targetAudit`.
    let spec_min = "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def specs : MirEnvelopeSpec := {
  entries := []
  claimShapes := []
  gaps := defaultMirDownstreamGaps
  laws := []
}
end Spec
";
    let refute_bad_ver = "\
prelude
import Init.NotationExtra
import Expected
theorem Proof.verify : ¬ Expected.claim := fun h =>
  Bool.noConfusion h.2.2.1.1.2.1
";
    for bad_ver in [0_u32, 3_u32] {
        let bad_refute = EnvelopeAuditCase::new_with_version(
            "Trusted.Framework.CrateMirEnvelopeTheorem",
            ".crate",
            bad_ver,
            spec_min,
            refute_bad_ver,
        );
        let err = bad_refute.run().expect_err(&format!("version {bad_ver} must fail target-audit"));
        assert_eq!(err.code, 1, "version {bad_ver}: {err}");
        assert!(
            err.message.contains("target theorem type differs from Expected"),
            "version {bad_ver} kernel refutation must typecheck before Expected check: {err}"
        );

        let bad_sorry = EnvelopeAuditCase::new_with_version(
            "Trusted.Framework.CrateMirEnvelopeTheorem",
            ".crate",
            bad_ver,
            spec_min,
            sorry_proof,
        )
        .run_allowing_sorry()
        .expect_err(&format!("version {bad_ver} allow_sorry must reject unsupported version"));
        assert_eq!(bad_sorry.code, 1, "version {bad_ver}: {bad_sorry}");
        assert!(
            bad_sorry
                .message
                .contains(&format!("unsupported captured Program.mirProfileVersion {bad_ver}")),
            "version {bad_ver}: {bad_sorry}"
        );
    }
}

#[test]
fn spec_closure_surfaces_cross_module_and_same_module_compiler_thm_collisions() {
    let spec_base = "\
prelude
inductive BareCross where
  | mk
  | alt
def crossBase : BareCross := .mk
";
    // Lean v4.34.1 reserves `<def>.eq_<N>` on `.defnInfo` declarations, while
    // allowing `<Ind>.ofNat_ctorIdx`, `<Ind>.eq_1`, `<def>.proof_1`,
    // `<def>._proof_1`, `<thm>.eq_def`, and `<thm>.eq_1` in the same module.
    let spec_main = "\
prelude
import Init.NotationExtra
import SpecBase
import Trusted.Framework.Bridge
theorem BareCross.ofNat_ctorIdx : True := trivial
theorem BareCross.mk.inj : True := trivial
theorem BareCross.mk.sizeOf_spec : True := trivial
theorem BareCross._sizeOf_1_eq : True := trivial
theorem crossBase.proof_1 : True := trivial
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
structure PairBox where
  x : Nat
theorem PairBox.ofNat_ctorIdx : True := trivial
theorem PairBox.eq_1 : True := trivial
def helper : Nat := 0
theorem helper.proof_1 : True := trivial
theorem helper._proof_1 : True := trivial
theorem myThm : True := trivial
theorem myThm.eq_def : True := trivial
theorem myThm.eq_1 : True := trivial
def userLawProp : Prop := (1 : Nat) = 1 ∧ helper = 0
theorem userLawProof : userLawProp := ⟨rfl, rfl⟩
def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"demo::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := {
      postReturn := fun _ r _ => r = .unit
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          defaultMirDownstreamGaps
  laws := [userLawProp]
  stepBounds := fun _ => [True]
}
end Spec
";
    let case = EnvelopeAuditCase::new(
        "Trusted.Framework.CrateMirEnvelopeTheorem",
        ".crate",
        spec_main,
        &crate_envelope_proof("⟨Spec.userLawProof, True.intro⟩", "⟨True.intro, True.intro⟩"),
    )
    .with_spec_module("SpecBase", spec_base);

    let rep = case.run().expect("cross-module + same-module Spec audit succeeds");
    let user_decls = rep["specificationUserDecls"].as_array().unwrap();
    let seen: BTreeSet<(&str, &str, &str)> = user_decls
        .iter()
        .map(|d| {
            (
                d["module"].as_str().unwrap(),
                d["name"].as_str().unwrap(),
                d["kind"].as_str().unwrap(),
            )
        })
        .collect();
    for expected in [
        ("SpecBase", "BareCross", "inductive"),
        ("SpecBase", "crossBase", "def"),
        ("Spec", "BareCross.ofNat_ctorIdx", "theorem"),
        ("Spec", "BareCross.mk.inj", "theorem"),
        ("Spec", "BareCross.mk.sizeOf_spec", "theorem"),
        ("Spec", "BareCross._sizeOf_1_eq", "theorem"),
        ("Spec", "crossBase.proof_1", "theorem"),
        ("Spec", "Spec.PairBox", "structure"),
        ("Spec", "Spec.PairBox.ofNat_ctorIdx", "theorem"),
        ("Spec", "Spec.PairBox.eq_1", "theorem"),
        ("Spec", "Spec.helper", "def"),
        ("Spec", "Spec.helper.proof_1", "theorem"),
        ("Spec", "Spec.helper._proof_1", "theorem"),
        ("Spec", "Spec.myThm", "theorem"),
        ("Spec", "Spec.myThm.eq_def", "theorem"),
        ("Spec", "Spec.myThm.eq_1", "theorem"),
    ] {
        assert!(seen.contains(&expected), "missing user decl {expected:?} in {seen:?}");
    }
}

#[test]
fn envelope_summary_and_lint_truncation_fail_closed_on_non_literal_terms() {
    let make_fast_envelope_fixture = |canonical_root: &str,
                                      extra_model: &str,
                                      spec_src: &str|
     -> Fixture {
        let mut f = Fixture::new(
            "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := rfl\n",
        );
        f.request.canonical_root = canonical_root.to_owned();
        let fixed_model = "prelude\nimport Init.Data.List.Basic\n\
                namespace Trusted.MirAst\n\
                structure Body where\n  \
                  argumentCount : Nat\n  \
                  locals : List Nat\n  \
                  basicBlocks : List Nat\n  \
                  isUnsafe : Bool\n  \
                  identity : String\n\
                structure Program where\n  \
                  bodies : List Body\n  \
                  pointerWidthBits : Nat\n  \
                  mirProfileVersion : Nat\n  \
                  entryDefId : Nat\n  \
                  scope : Nat\n  \
                  overflowChecks : Bool\n  \
                  panicStrategy : Nat\n  \
                  hasLocalPanicHandler : Bool\n\
                end Trusted.MirAst\n\
                namespace Trusted.MirSemantics\n\
                inductive Val where | unit\n\
                structure CallerMemory where allocs : List Nat := []\n\
                structure Query where\n  \
                  args : List Val\n  \
                  callerMem : CallerMemory := ⟨[]⟩\n\
                end Trusted.MirSemantics\n\
                namespace Trusted.Framework\n\
                inductive ClaimShape where\n  \
                  | forallSafety\n  \
                  | unknownCtor\n  \
                  | extra (n : Nat)\n\
                inductive DisclosedGap where\n  \
                  | selectedUnitScope\n  \
                  | unbridgedSemantics (s : String)\n  \
                  | customBad\n\
                structure EffectMask where\n  \
                  terminates : Bool\n  \
                  noUnwind : Bool\n  \
                  noAbort : Bool\n\
                structure FnContract where\n  \
                  safetyPre : Trusted.MirSemantics.Query → Prop := fun _ => True\n  \
                  behaviorPre : Trusted.MirSemantics.Query → Prop := fun _ => True\n  \
                  postReturn : Nat := 0\n  \
                  postUnwind : Nat := 0\n  \
                  postAbort : Nat := 0\n  \
                  effects : EffectMask\n\
                structure MirSignature where\n  \
                  isUnsafe : Bool\n  \
                  abi : Nat := 0\n  \
                  params : List Nat := []\n  \
                  ret : Nat := 0\n\
                structure VerifiedEntry where\n  \
                  identity : String\n  \
                  sig : MirSignature\n  \
                  contract : FnContract\n  \
                  requireInhabited : Bool := true\n\
                structure AssumedStub where\n  \
                  identity : String\n\
                structure RefutationEntry where\n  \
                  identity : String\n\
                structure MirEnvelopeSpec where\n  \
                  entries : List VerifiedEntry := []\n  \
                  stubs : List AssumedStub := []\n  \
                  refutations : List RefutationEntry := []\n  \
                  claimShapes : List ClaimShape\n  \
                  gaps : List DisclosedGap\n  \
                  laws : List Prop\n  \
                  stepBounds : Trusted.MirAst.Program → List Prop := fun _ => []\n\
                def touchEnvelopeRefs (p : Trusted.MirAst.Program) (s : MirEnvelopeSpec) : Nat :=\n  \
                  let _ := (s.entries, s.stubs, s.refutations, s.claimShapes, s.gaps, s.laws, s.stepBounds p,\n    \
                    VerifiedEntry.identity, VerifiedEntry.sig, VerifiedEntry.contract, VerifiedEntry.requireInhabited,\n    \
                    MirSignature.isUnsafe, MirSignature.params, FnContract.safetyPre, FnContract.effects,\n    \
                    EffectMask.terminates, EffectMask.noUnwind, EffectMask.noAbort,\n    \
                    AssumedStub.identity, RefutationEntry.identity, Trusted.MirSemantics.Query.mk)\n  \
                  0\n";
        f.set(
            "Model",
            TargetRole::Model,
            &format!(
                "{fixed_model}{extra_model}\nend Trusted.Framework\n\
                     namespace Trusted.MirSemantics\n\
                     structure Crate where\n  \
                       program : Trusted.MirAst.Program\n  \
                       specs : Trusted.Framework.MirEnvelopeSpec\n\
                     def UnitTheorem (c : Crate) : Prop :=\n  \
                       Trusted.Framework.touchEnvelopeRefs c.program c.specs = 0\n\
                     end Trusted.MirSemantics\n"
            ),
        );
        f.set(
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Model\n\
                 def Captured.program : Trusted.MirAst.Program :=\n  \
                   ⟨[], 64, 1, 0, 0, false, 0, false⟩\n",
        );
        f.set("Spec", TargetRole::Specification, spec_src);
        let exp_body = if canonical_root == "Trusted.MirSemantics.UnitTheorem" {
            "Trusted.MirSemantics.UnitTheorem \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)"
        } else {
            "Trusted.Framework.CrateMirEnvelopeTheorem \
                 (Trusted.Framework.MirEnvelope.mk Captured.program Spec.specs)"
        };
        f.set(
            "Expected",
            TargetRole::Expected,
            &format!(
                "prelude\nimport Model\nimport Captured\nimport Spec\n\
                     def Expected.claim : Prop := {exp_body}\n"
            ),
        );
        f
    };

    let std_env_model = "\
structure MirEnvelope where
  program : Trusted.MirAst.Program
  specs : MirEnvelopeSpec
def CrateMirEnvelopeTheorem (c : MirEnvelope) : Prop :=
  touchEnvelopeRefs c.program c.specs = 0
noncomputable def stuckEntries : List VerifiedEntry := Classical.choice ⟨[]⟩
noncomputable def stuckLaws : List Prop := Classical.choice ⟨[]⟩
noncomputable def stuckShapes : List ClaimShape := Classical.choice ⟨[]⟩
noncomputable def stuckGaps : List DisclosedGap := Classical.choice ⟨[]⟩
noncomputable def stuckStr : String := Classical.choice ⟨\"\"⟩
noncomputable def stuckBool : Bool := Classical.choice ⟨false⟩
noncomputable def stuckShape : ClaimShape := Classical.choice ⟨.forallSafety⟩
noncomputable def stuckGap : DisclosedGap := Classical.choice ⟨.selectedUnitScope⟩
noncomputable def stuckParams : List Nat := Classical.choice ⟨[]⟩";

    let summary_reject_cases = [
        (
            "non-literal list in MirEnvelopeSpec.entries",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec :=\n  \
               { entries := stuckEntries, claimShapes := [], gaps := [], laws := [] }\n",
        ),
        (
            "non-literal list in MirEnvelopeSpec.laws",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec :=\n  \
               { entries := [], claimShapes := [], gaps := [], laws := stuckLaws }\n",
        ),
        (
            "non-literal list in MirEnvelopeSpec.claimShapes",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec :=\n  \
               { entries := [], claimShapes := stuckShapes, gaps := [], laws := [] }\n",
        ),
        (
            "non-literal list in MirEnvelopeSpec.gaps",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec :=\n  \
               { entries := [], claimShapes := [], gaps := stuckGaps, laws := [] }\n",
        ),
        (
            "list exceeds 4096 elements in MirEnvelopeSpec.laws",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             def l0 : List Prop := [True]\n\
             def l1 := l0 ++ l0\ndef l2 := l1 ++ l1\ndef l3 := l2 ++ l2\n\
             def l4 := l3 ++ l3\ndef l5 := l4 ++ l4\ndef l6 := l5 ++ l5\n\
             def l7 := l6 ++ l6\ndef l8 := l7 ++ l7\ndef l9 := l8 ++ l8\n\
             def l10 := l9 ++ l9\ndef l11 := l10 ++ l10\ndef l12 := True :: (l11 ++ l11)\n\
             noncomputable def Spec.specs : MirEnvelopeSpec :=\n  \
               { entries := [], claimShapes := [], gaps := [], laws := l12 }\n",
        ),
        (
            "non-literal String in MirVerifiedEntry.identity",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec := {\n  \
               entries := [{\n    \
                 identity := stuckStr\n    \
                 sig := { isUnsafe := false }\n    \
                 contract := { effects := { terminates := true, noUnwind := true, noAbort := true } }\n  \
               }]\n  \
               claimShapes := [], gaps := [], laws := []\n}\n",
        ),
        (
            "non-literal Bool in MirSignature.isUnsafe",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec := {\n  \
               entries := [{\n    \
                 identity := \"fn_a\"\n    \
                 sig := { isUnsafe := stuckBool }\n    \
                 contract := { effects := { terminates := true, noUnwind := true, noAbort := true } }\n  \
               }]\n  \
               claimShapes := [], gaps := [], laws := []\n}\n",
        ),
        (
            "unexpected ClaimShape constructor",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             def Spec.specs : MirEnvelopeSpec :=\n  \
               { entries := [], claimShapes := [.unknownCtor], gaps := [], laws := [] }\n",
        ),
        (
            "unexpected ClaimShape arguments in",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec :=\n  \
               { entries := [], claimShapes := [stuckShape, .extra 0], gaps := [], laws := [] }\n",
        ),
        (
            "unexpected DisclosedGap constructor",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec :=\n  \
               { entries := [], claimShapes := [], gaps := [stuckGap, .customBad], laws := [] }\n",
        ),
    ];

    for (expected_msg, spec_src) in summary_reject_cases {
        let f = make_fast_envelope_fixture(
            "Trusted.Framework.CrateMirEnvelopeTheorem",
            std_env_model,
            spec_src,
        );
        f.reject_audit(expected_msg);
    }

    // Malformed envelope root where `Spec.specs` does not have type
    // `Trusted.Framework.MirEnvelopeSpec`.
    let bad_root_f = make_fast_envelope_fixture(
        "Trusted.Framework.CrateMirEnvelopeTheorem",
        "structure MirEnvelope where\n  program : Trusted.MirAst.Program\n  specs : Nat\n\
         def CrateMirEnvelopeTheorem (_c : MirEnvelope) : Prop := (0 : Nat) = 0\n",
        "prelude\nimport Model\ndef Spec.specs : Nat := 0\n",
    );
    bad_root_f.reject_audit("envelope root expects Trusted.Framework.MirEnvelopeSpec");

    // Verify `inspectSpecVacuity` truncation (`vacuity_check_truncated`)
    // reasons via `UnitTheorem` over `MirEnvelopeSpec`.
    let trunc_cases = [
        (
            "non-literal MirVerifiedEntry metadata",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec := {\n  \
               entries := [{\n    \
                 identity := \"fn_a\"\n    \
                 sig := { isUnsafe := stuckBool }\n    \
                 contract := { effects := { terminates := true, noUnwind := true, noAbort := true } }\n  \
               }]\n  \
               claimShapes := [], gaps := [], laws := []\n}\n",
        ),
        (
            "unreducible MirEnvelopeSpec.entries list",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec :=\n  \
               { entries := stuckEntries, claimShapes := [], gaps := [], laws := [] }\n",
        ),
        (
            "non-literal MirSignature.params",
            "prelude\nimport Model\nopen Trusted.Framework\n\
             noncomputable def Spec.specs : MirEnvelopeSpec := {\n  \
               entries := [{\n    \
                 identity := \"fn_a\"\n    \
                 sig := { isUnsafe := true, params := stuckParams }\n    \
                 contract := { effects := { terminates := false, noUnwind := false, noAbort := false } }\n  \
               }]\n  \
               claimShapes := [], gaps := [], laws := []\n}\n",
        ),
    ];
    for (expected_reason, spec_src) in trunc_cases {
        let rep =
            make_fast_envelope_fixture("Trusted.MirSemantics.UnitTheorem", std_env_model, spec_src)
                .run()
                .unwrap();
        let warnings = rep["specWarnings"].as_array().unwrap();
        assert!(
            warnings.iter().any(|w| {
                w["code"] == "vacuity_check_truncated"
                    && w["message"].as_str().unwrap_or("").contains(expected_reason)
            }),
            "expected truncation reason `{expected_reason}` in {warnings:?}"
        );
    }
}
