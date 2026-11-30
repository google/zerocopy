// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Positive `TrustedBoundary` and `Trusted.Framework.Bridge` audit tests for
//! structured `MirEnvelopeSpec` canonical roots, `specificationUserDecls`
//! extraction, `specificationEnvelope` summaries, and `inspectSpecVacuity`
//! `MirEnvelopeSpec.entries` arity and pattern linting.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

use anneal_audit::{
    Checker, Json, TargetAuditRequest, TargetBindings, TargetModule, TargetRole, sha256_bytes,
};
use anneal_testkit::{LeanAuditFixture, OleanCachePolicy};
use serde_json::json;

pub(super) fn anneal_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .map(|entry| entry.expect("dir entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_lean_files(&path, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("lean") {
            out.push(path);
        }
    }
}

pub(super) fn stage_real_model_and_theory(
    fix: &LeanAuditFixture,
    include_theory: bool,
) -> Vec<TargetModule> {
    let repo = anneal_root();
    let trusted_dir = repo.join("trusted/lean");
    let mut modules = Vec::new();

    let mut trusted_files = Vec::new();
    collect_lean_files(&trusted_dir, &mut trusted_files);
    for path in trusted_files {
        let rel_under_trusted = path.strip_prefix(&trusted_dir).unwrap();
        let rel = Path::new("trusted/lean").join(rel_under_trusted);
        let module = rel_under_trusted
            .with_extension("")
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join(".");
        let bytes = fs::read(&path).unwrap();
        let staged = fix.write_rel(&rel, &bytes).unwrap();
        modules.push(TargetModule {
            module,
            source: staged,
            expected_sha256: sha256_bytes(&bytes),
            role: TargetRole::Model,
        });
    }

    if include_theory {
        let manifest: Json =
            serde_json::from_slice(&fs::read(repo.join("theory/bundle-manifest.json")).unwrap())
                .unwrap();
        for entry in manifest["modules"].as_array().unwrap() {
            let rel_str = entry["path"].as_str().unwrap();
            let rel = Path::new(rel_str);
            let rel_under_theory = rel.strip_prefix("theory").unwrap();
            let module = rel_under_theory
                .with_extension("")
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(".");
            let bytes = fs::read(repo.join(rel)).unwrap();
            let staged = fix.write_rel(rel, &bytes).unwrap();
            modules.push(TargetModule {
                module,
                source: staged,
                expected_sha256: sha256_bytes(&bytes),
                role: TargetRole::Proof,
            });
        }
    }

    modules
}

pub(super) struct EnvelopeAuditCase {
    pub(super) fix: LeanAuditFixture,
    pub(super) modules: Vec<TargetModule>,
    pub(super) canonical_root: String,
}

impl EnvelopeAuditCase {
    pub(super) fn new(
        canonical_root: &str,
        scope_lean: &str,
        spec_lean: &str,
        proof_lean: &str,
    ) -> Self {
        Self::new_with_version(canonical_root, scope_lean, 2, spec_lean, proof_lean)
    }

    pub(super) fn new_with_version(
        canonical_root: &str,
        scope_lean: &str,
        mir_profile_version: u32,
        spec_lean: &str,
        proof_lean: &str,
    ) -> Self {
        let fix = LeanAuditFixture::with_cache_policy(
            &anneal_root(),
            "anneal-spec-env-",
            None,
            false,
            OleanCachePolicy::Shared,
        )
        .unwrap();
        let mut modules = stage_real_model_and_theory(&fix, true);

        let captured_src = format!(
            "\
prelude
import Init.NotationExtra
import Trusted.MirAst
namespace Captured
open Trusted.MirAst
def body0 : Body := {{
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{{ statements := [], terminator := .return_ }}]
  isUnsafe := false
  identity := \"demo::zero\"
}}
def program : Program := {{
  scope := {scope_lean}
  pointerWidthBits := 64
  mirProfileVersion := {mir_profile_version}
  bodies := [body0]
}}
end Captured
"
        );
        let expected_src = format!(
            "\
prelude
import Captured
import Spec
import Trusted.Framework.Bridge
def Expected.claim : Prop :=
  {canonical_root} (Trusted.Framework.MirEnvelope.mk Captured.program Spec.specs)
"
        );

        for (rel, module, src, role) in [
            ("case/Captured.lean", "Captured", captured_src.as_str(), TargetRole::Capture),
            ("case/Spec.lean", "Spec", spec_lean, TargetRole::Specification),
            ("case/Expected.lean", "Expected", expected_src.as_str(), TargetRole::Expected),
            ("case/Proof.lean", "Proof", proof_lean, TargetRole::Proof),
        ] {
            let bytes = src.as_bytes();
            let path = fix.write_rel(Path::new(rel), bytes).unwrap();
            modules.push(TargetModule {
                module: module.to_owned(),
                source: path,
                expected_sha256: sha256_bytes(bytes),
                role,
            });
        }

        Self { fix, modules, canonical_root: canonical_root.to_owned() }
    }

    pub(super) fn with_spec_module(mut self, module: &str, src: &str) -> Self {
        let rel = format!("case/{module}.lean");
        let bytes = src.as_bytes();
        let path = self.fix.write_rel(Path::new(&rel), bytes).unwrap();
        self.modules.push(TargetModule {
            module: module.to_owned(),
            source: path,
            expected_sha256: sha256_bytes(bytes),
            role: TargetRole::Specification,
        });
        self
    }

    pub(super) fn with_sorry_proof(mut self) -> Self {
        let p_src = "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := sorry\n";
        let p_path = self.fix.write_rel(Path::new("case/Proof.lean"), p_src.as_bytes()).unwrap();
        for m in &mut self.modules {
            if m.module == "Proof" {
                m.source = p_path.clone();
                m.expected_sha256 = sha256_bytes(p_src.as_bytes());
            }
        }
        self
    }

    pub(super) fn request(&self) -> TargetAuditRequest {
        TargetAuditRequest {
            modules: self.modules.clone(),
            theorem_module: "Proof".to_owned(),
            theorem_name: "Proof.verify".to_owned(),
            expected_module: "Expected".to_owned(),
            expected_declaration: "Expected.claim".to_owned(),
            canonical_root: self.canonical_root.clone(),
            subject_declaration: "Captured.program".to_owned(),
            specification_declaration: "Spec.specs".to_owned(),
            allow_sorry_in_proof: false,
            bindings: TargetBindings {
                request_sha256: "a".repeat(64),
                capture_sha256: "b".repeat(64),
                model_manifest_sha256: "c".repeat(64),
                specification_manifest_sha256: "d".repeat(64),
            },
        }
    }

    pub(super) fn run(&self) -> Result<Json, anneal_audit::Failure> {
        let env = self.fix.checker_env().unwrap();
        let mut checker = Checker::new_with_env(self.fix.root(), None, env).unwrap();
        checker.run_target(&self.request())
    }

    pub(super) fn run_allowing_sorry(&self) -> Result<Json, anneal_audit::Failure> {
        let mut req = self.request();
        req.allow_sorry_in_proof = true;
        let env = self.fix.checker_env().unwrap();
        let mut checker = Checker::new_with_env(self.fix.root(), None, env).unwrap();
        checker.run_target(&req)
    }
}

pub(super) const ENVELOPE_PROOF_BODY: &str = "\
prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Expected
import Anneal.MirWp
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2StepShield
import Anneal.Framework
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp Anneal.Framework
private theorem exec_zero (callerMem : CallerMemory)
    (hValCm : validCallerMemory callerMem = true) :
    execProgV2 (entryProgForBody Captured.program 0) 1
      { args := [], callerMem := callerMem }
      (fun o => o = .returned ⟨.unit, callerMem⟩) := by
  have hInit :
      initStateV2 (entryProgForBody Captured.program 0)
        { args := [], callerMem := callerMem } =
      Except.ok {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 0
          locals := [LocalSlot.immediate (some .unit)]
        }]
        callerMem := callerMem
        mem := entryMemoryWithCaller callerMem
      } := by
    unfold initStateV2 entryProgForBody
    dsimp only [Captured.program, Query.callerMem, Program.pointerWidthBits,
      Program.mirProfileVersion, Nat.beq]
    rw [hValCm]
    rfl
  have hRet :
      evalStepV2 (entryProgForBody Captured.program 0) {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 0
          locals := [LocalSlot.immediate (some .unit)]
        }]
        callerMem := callerMem
        mem := entryMemoryWithCaller callerMem
      } = StepResult.done (TerminalOut.returned ⟨.unit, callerMem⟩) := by
    have hExt := extractCallerMemory_entryMemoryWithCaller callerMem hValCm
    change StepResult.done (TerminalOut.returned ⟨.unit,
      extractReturnMemoryV2 callerMem
        (entryMemoryWithCaller callerMem) _⟩) =
      StepResult.done (TerminalOut.returned ⟨.unit, callerMem⟩)
    rw [extractReturnMemoryV2_entryMemory, hExt]
  unfold execProgV2
  rw [hInit]
  change
    match evalStepV2 (entryProgForBody Captured.program 0) {
      frames := [{
        defId := 0
        blockIdx := 0
        stmtIdx := 0
        locals := [LocalSlot.immediate (some .unit)]
      }]
      callerMem := callerMem
      mem := entryMemoryWithCaller callerMem
    } with
    | StepResult.step _ => False
    | StepResult.done out => out = .returned ⟨.unit, callerMem⟩
    | StepResult.fault _ => False
  rw [hRet]
";

pub(super) fn crate_envelope_proof(laws_term: &str, step_bounds_term: &str) -> String {
    format!(
        "{ENVELOPE_PROOF_BODY}\
theorem verify : Expected.claim := by
  dsimp only [Expected.claim, CrateMirEnvelopeTheorem, MirEnvelopeHolds,
    mirEnvelopeModel, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings,
    List.map, List.append]
  refine ⟨rfl, (fun h => by cases h),
      ⟨⟨nonEmpty_profile_v2_id, rfl, ?_, rfl,
          fun h => Bool.noConfusion h, ⟨rfl, List.Mem.head _⟩, ?_,
          fun g hg => List.Mem.tail _ (List.Mem.tail _ hg)⟩,
        ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩,
      {laws_term}, {step_bounds_term}⟩
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      rfl
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, absurd_mem_nil⟩
      | tail _ hNil => cases hNil
  · intro _ _
    exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
  · exact ⟨ne_string_of_len_beq_false rfl, absurd_mem_nil, True.intro⟩
  · intro e hMem
    cases hMem with
    | head =>
      refine ⟨0, Captured.body0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro g hg
        have hEq : g = .callerMemoryThreadIsolation \"mir_profile_v2\" := by
          cases hg with
          | head => rfl
          | tail _ hNil => cases hNil
        subst hEq
        exact List.Mem.tail _ (List.Mem.head _)
      · intro q hDom _
        cases q with
        | mk args callerMem =>
          have hValCm : validCallerMemory callerMem = true := hDom.1
          cases args with
          | nil => exact (spec_and_behaviorV2_of_exec_eq (exec_zero callerMem hValCm)).1
          | cons _ _ => exact Bool.noConfusion hDom.2.1
      · intro q hDom _
        cases q with
        | mk args callerMem =>
          have hValCm : validCallerMemory callerMem = true := hDom.1
          cases args with
          | nil =>
            have hSpec := spec_and_behaviorV2_of_exec_eq (exec_zero callerMem hValCm)
            refine ⟨fun _ => hSpec.2.2.1, ?_, ?_, ?_⟩
            · intro r m ⟨out, hBeh, hMap⟩
              have hSat := hSpec.2.2.2 _ rfl
              have hEq := hSat.2 out hBeh
              subst hEq
              injection hMap with hR hM
              subst hR hM
              exact ⟨⟨rfl, hValCm, rfl, rfl, rfl⟩, rfl⟩
            · intro m ⟨out, hBeh, hMap⟩
              have hSat := hSpec.2.2.2 _ rfl
              have hEq := hSat.2 out hBeh
              subst hEq
              cases hMap
            · intro m ⟨out, hBeh, hMap⟩
              have hSat := hSpec.2.2.2 _ rfl
              have hEq := hSat.2 out hBeh
              subst hEq
              cases hMap
          | cons _ _ => exact Bool.noConfusion hDom.2.1
      · exact Or.inl ⟨rfl, Or.inl ⟨{{ args := [], callerMem := ⟨[]⟩ }},
          ⟨rfl, rfl, rfl, rfl⟩, ⟨fun h => Bool.noConfusion h, True.intro⟩⟩⟩
    | tail _ hNil => cases hNil
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      exact List.Mem.head _
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
end Proof
"
    )
}

fn crate_v1_envelope_proof(laws_term: &str, step_bounds_term: &str) -> String {
    format!(
        "\
prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Expected
import Anneal.MirWp
import Anneal.Framework
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp Anneal.Framework
private theorem wp_zero :
    wpProg (entryProgForBody Captured.program 0) 1 {{ args := [] }}
      (fun o => o = .returned ⟨.unit, ⟨[]⟩⟩) :=
  wpProg_of_execProg rfl
theorem verify : Expected.claim := by
  dsimp only [Expected.claim, CrateMirEnvelopeTheorem, MirEnvelopeHolds,
    mirEnvelopeModel, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings,
    List.map, List.append]
  refine ⟨rfl, (fun h => by cases h),
      ⟨⟨nonEmpty_profile_id, rfl, ?_, rfl,
          fun h => Bool.noConfusion h, nonEmpty_oracle_id, ?_, fun _ hg => hg⟩,
        ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩,
      {laws_term}, {step_bounds_term}⟩
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      rfl
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, absurd_mem_nil⟩
      | tail _ hNil => cases hNil
  · intro _ _
    exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
  · exact ⟨ne_string_of_len_beq_false rfl, absurd_mem_nil, True.intro⟩
  · intro e hMem
    cases hMem with
    | head =>
      refine ⟨0, Captured.body0, rfl, rfl, rfl, rfl, absurd_mem_nil, ?_, ?_, ?_⟩
      · intro q hDom _
        cases q with
        | mk args callerMem =>
          let ⟨valid, hMemCm⟩ := hDom
          dsimp at valid hMemCm
          subst hMemCm
          have hNil : args = [] := checkArgsMatch_nil_iff.mp valid
          subst hNil
          exact (spec_and_behavior_of_wp_eq wp_zero).1
      · intro q hDom _
        cases q with
        | mk args callerMem =>
          let ⟨valid, hMemCm⟩ := hDom
          dsimp at valid hMemCm
          subst hMemCm
          have hNil : args = [] := checkArgsMatch_nil_iff.mp valid
          subst hNil
          have hSpec := spec_and_behavior_of_wp_eq wp_zero
          refine ⟨fun _ => hSpec.2.2.1, ?_, ?_, ?_⟩
          · intro r m ⟨out, hBeh, hMap⟩
            have hEq := (hSpec.2.2.2 _ rfl).2 out hBeh
            subst hEq
            injection hMap with hR hM
            subst hR hM
            exact ⟨⟨rfl, rfl⟩, rfl⟩
          · intro m ⟨out, hBeh, hMap⟩
            have hEq := (hSpec.2.2.2 _ rfl).2 out hBeh
            subst hEq
            cases hMap
          · intro m ⟨out, hBeh, hMap⟩
            have hEq := (hSpec.2.2.2 _ rfl).2 out hBeh
            subst hEq
            cases hMap
      · exact Or.inl ⟨rfl, Or.inl ⟨{{ args := [] }}, ⟨rfl, rfl⟩,
          ⟨fun h => Bool.noConfusion h, True.intro⟩⟩⟩
    | tail _ hNil => cases hNil
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      exact List.Mem.head _
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
end Proof
"
    )
}

fn unit_envelope_proof(laws_term: &str, step_bounds_term: &str) -> String {
    format!(
        "{ENVELOPE_PROOF_BODY}\
theorem verify : Expected.claim := by
  dsimp only [Expected.claim, UnitMirEnvelopeTheorem, MirEnvelopeHolds,
    mirEnvelopeModel, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings,
    List.map, List.append]
  refine ⟨rfl, fun _ => List.Mem.head _,
      ⟨⟨nonEmpty_profile_v2_id, rfl, ?_, rfl,
          fun _ => List.Mem.head _, ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩, ?_,
          fun g hg => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hg))⟩,
        ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩,
      {laws_term}, {step_bounds_term}⟩
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      rfl
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, absurd_mem_nil⟩
      | tail _ hNil => cases hNil
  · intro _ _
    exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
  · exact ⟨ne_string_of_len_beq_false rfl, absurd_mem_nil, True.intro⟩
  · intro e hMem
    cases hMem with
    | head =>
      refine ⟨0, Captured.body0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro g hg
        have hEq : g = .callerMemoryThreadIsolation \"mir_profile_v2\" := by
          cases hg with
          | head => rfl
          | tail _ hNil => cases hNil
        subst hEq
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      · intro q hDom _
        cases q with
        | mk args callerMem =>
          have hValCm : validCallerMemory callerMem = true := hDom.1
          cases args with
          | nil => exact (spec_and_behaviorV2_of_exec_eq (exec_zero callerMem hValCm)).1
          | cons _ _ => exact Bool.noConfusion hDom.2.1
      · intro q hDom _
        cases q with
        | mk args callerMem =>
          have hValCm : validCallerMemory callerMem = true := hDom.1
          cases args with
          | nil =>
            have hSpec := spec_and_behaviorV2_of_exec_eq (exec_zero callerMem hValCm)
            refine ⟨fun _ => hSpec.2.2.1, ?_, ?_, ?_⟩
            · intro r m ⟨out, hBeh, hMap⟩
              have hSat := hSpec.2.2.2 _ rfl
              have hEq := hSat.2 out hBeh
              subst hEq
              injection hMap with hR hM
              subst hR hM
              exact ⟨⟨rfl, hValCm, rfl, rfl, rfl⟩, rfl⟩
            · intro m ⟨out, hBeh, hMap⟩
              have hSat := hSpec.2.2.2 _ rfl
              have hEq := hSat.2 out hBeh
              subst hEq
              cases hMap
            · intro m ⟨out, hBeh, hMap⟩
              have hSat := hSpec.2.2.2 _ rfl
              have hEq := hSat.2 out hBeh
              subst hEq
              cases hMap
          | cons _ _ => exact Bool.noConfusion hDom.2.1
      · exact Or.inl ⟨rfl, Or.inl ⟨{{ args := [], callerMem := ⟨[]⟩ }},
          ⟨rfl, rfl, rfl, rfl⟩, ⟨fun h => Bool.noConfusion h, True.intro⟩⟩⟩
    | tail _ hNil => cases hNil
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      exact List.Mem.head _
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
end Proof
"
    )
}

#[test]
fn positive_envelope_roots_extract_user_decls_and_summary() {
    let spec_rich_crate = "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
abbrev MyNat := Nat
inductive Flag where
  | a
  | b
  deriving DecidableEq
structure PairBox where
  x : Nat
class HasTag (α : Type) where
  tag : α → Nat
class SubTag (α : Type) extends HasTag α where
  sub : α → Nat
instance : HasTag PairBox where
  tag p := p.x
def recAdd : Nat → Nat → Nat
  | 0, y => y
  | .succ x, y => .succ (recAdd x y)
private theorem privHelper : (0 : Nat) = 0 := rfl
def userLawProp : Prop := recAdd 1 2 = 3 ∧ privHelper = privHelper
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
  gaps := defaultMirDownstreamGaps
  laws := [userLawProp]
  stepBounds := fun _ => [True]
}
end Spec
";

    let case_v1_capture = EnvelopeAuditCase::new_with_version(
        "Trusted.Framework.CrateMirEnvelopeTheorem",
        ".crate",
        1,
        spec_rich_crate,
        &crate_v1_envelope_proof("⟨Spec.userLawProof, True.intro⟩", "⟨True.intro, True.intro⟩"),
    );
    let rep = case_v1_capture.run().expect(
        "CrateMirEnvelopeTheorem audit succeeds on Profile v1 capture via mirEnvelopeModel",
    );
    assert_eq!(rep["replay"], json!(true));
    assert_eq!(rep["exactType"], json!(true));
    assert_eq!(rep["mirProfileVersion"], json!(1));
    assert_eq!(rep["canonicalRoot"], json!("Trusted.Framework.CrateMirEnvelopeTheorem"));
    let axioms: BTreeSet<&str> =
        rep["axioms"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect();
    assert!(axioms.is_subset(&BTreeSet::from(["propext"])), "{axioms:?}");

    let user_decls = rep["specificationUserDecls"].as_array().unwrap();
    let seen: BTreeSet<(&str, &str)> = user_decls
        .iter()
        .map(|d| (d["name"].as_str().unwrap(), d["kind"].as_str().unwrap()))
        .collect();
    for expected in [
        ("Spec.MyNat", "abbrev"),
        ("Spec.Flag", "inductive"),
        ("Spec.instDecidableEqFlag", "instance"),
        ("Spec.PairBox", "structure"),
        ("Spec.HasTag", "classInductive"),
        ("Spec.SubTag", "classInductive"),
        ("Spec.instHasTagPairBox", "instance"),
        ("Spec.recAdd", "def"),
        ("_private.Spec.0.Spec.privHelper", "theorem"),
        ("Spec.userLawProp", "def"),
        ("Spec.userLawProof", "theorem"),
        ("Spec.specs", "def"),
    ] {
        assert!(seen.contains(&expected), "missing user decl {expected:?} in {seen:?}");
    }
    for banned_suffix in [
        ".inj",
        ".injEq",
        ".eq_1",
        ".eq_def",
        ".ofNat_ctorIdx",
        "._sizeOf_1",
        "._sizeOf_inst",
        ".toHasTag",
    ] {
        assert!(
            !seen.iter().any(|(name, _)| name.ends_with(banned_suffix)),
            "compiler-generated decl leaked with suffix {banned_suffix}: {seen:?}"
        );
    }

    assert_eq!(
        rep["specificationEnvelope"],
        json!({
            "entries": [{
                "identity": "demo::zero",
                "is_unsafe": false,
                "terminates": true,
                "no_unwind": true,
                "no_abort": true,
                "require_inhabited": true
            }],
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forallSafety", "termination"],
            "gaps": [
                "unverifiedDownstream(rustc_mir_opt)",
                "unverifiedDownstream(llvm_codegen)",
                "unverifiedDownstream(linker)",
                "unverifiedDownstream(microarch_timing)"
            ],
            "law_heads": [{ "head": "And", "target_const": "" }],
            "has_step_bounds": true
        })
    );

    let spec_v2_crate = "\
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
  laws := []
}
end Spec
";
    let rep_v2_crate = EnvelopeAuditCase::new(
        "Trusted.Framework.CrateMirEnvelopeTheorem",
        ".crate",
        spec_v2_crate,
        &crate_envelope_proof("True.intro", "True.intro"),
    )
    .run()
    .expect("CrateMirEnvelopeTheorem audit succeeds on Profile v2 capture");
    assert_eq!(rep_v2_crate["replay"], json!(true));

    let spec_v2_unit = "\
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
  laws := []
}
end Spec
";
    let rep_v2_unit = EnvelopeAuditCase::new(
        "Trusted.Framework.UnitMirEnvelopeTheorem",
        ".unit",
        spec_v2_unit,
        &unit_envelope_proof("True.intro", "True.intro"),
    )
    .run()
    .expect("UnitMirEnvelopeTheorem audit succeeds on Profile v2 capture");
    assert_eq!(rep_v2_unit["replay"], json!(true));
}

#[test]
fn inspect_spec_vacuity_flags_envelope_unsatisfiable_safety_arity_and_truncation() {
    let dummy_proof = crate_envelope_proof("True.intro", "True.intro");
    let spec_unsat_safety = "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def wrongAritySafety (q : Query) : Prop :=
  match q.args with
  | [.slicePtr _ _] => True
  | _ => False
def allFalseSafety (q : Query) : Prop :=
  match q.args with
  | [.slicePtr _ _, .scalar _] => False
  | _ => False
def validSplitSafety (q : Query) : Prop :=
  match q.args with
  | [.slicePtr _ len, .scalar mid] => mid.bits.toNat ≤ len.toNat
  | _ => False
def unusedEnvPost (unusedPostQ : Query) (_r : Val) (_m : CallerMemory) : Prop := True
def specs : MirEnvelopeSpec := {
  entries := [
    {
      identity := \"demo::global_false\"
      sig := { isUnsafe := true, abi := .rust, params := [], ret := .unit }
      contract := {
        safetyPre := fun _ => False
        effects := { terminates := false, noUnwind := false, noAbort := false }
      }
      requireInhabited := false
    },
    {
      identity := \"demo::wrong_arity\"
      sig := {
        isUnsafe := true
        abi := .rust
        params := [.ref .shared (.slice (.int .i8 false)), .int .isize false]
        ret := .unit
      }
      contract := {
        safetyPre := wrongAritySafety
        effects := { terminates := false, noUnwind := false, noAbort := false }
      }
      requireInhabited := false
    },
    {
      identity := \"demo::all_false_arms\"
      sig := {
        isUnsafe := true
        abi := .rust
        params := [.ref .shared (.slice (.int .i8 false)), .int .isize false]
        ret := .unit
      }
      contract := {
        safetyPre := allFalseSafety
        effects := { terminates := false, noUnwind := false, noAbort := false }
      }
      requireInhabited := false
    },
    {
      identity := \"demo::valid_split\"
      sig := {
        isUnsafe := true
        abi := .rust
        params := [.ref .shared (.slice (.int .i8 false)), .int .isize false]
        ret := .unit
      }
      contract := {
        safetyPre := validSplitSafety
        postReturn := unusedEnvPost
        effects := { terminates := false, noUnwind := false, noAbort := false }
      }
      requireInhabited := false
    }
  ]
  claimShapes := [.forallSafety]
  gaps := []
  laws := []
}
end Spec
";
    let rep_unsat = EnvelopeAuditCase::new(
        "Trusted.Framework.CrateMirEnvelopeTheorem",
        ".crate",
        spec_unsat_safety,
        &dummy_proof,
    )
    .with_sorry_proof()
    .run_allowing_sorry()
    .expect("allow_sorry reaches spec vacuity");
    let warnings = rep_unsat["specWarnings"].as_array().unwrap();
    for bad_id in ["demo::global_false", "demo::wrong_arity", "demo::all_false_arms"] {
        assert!(
            warnings.iter().any(|w| w["code"] == "unsatisfiable_safety" && w["body"] == bad_id),
            "expected unsatisfiable_safety on {bad_id}: {warnings:?}"
        );
    }
    assert!(
        !warnings.iter().any(|w| w["body"] == "demo::valid_split"),
        "unexpected warning on valid_split: {warnings:?}"
    );
    assert!(
        warnings.iter().any(|w| {
            w["code"] == "unused_spec_binding"
                && w["declaration"] == "Spec.unusedEnvPost"
                && w["message"].as_str().unwrap_or("").contains("unusedPostQ")
        }),
        "expected unused_spec_binding on MirEnvelopeSpec postReturn entrypoint: {warnings:?}"
    );

    let spec_trunc = "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def mkList : Nat → List MirVerifiedEntry
  | 0 => []
  | .succ n => {
      identity := \"demo::zero\"
      sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
      contract := { effects := { terminates := true, noUnwind := true, noAbort := true } }
    } :: mkList n
def specs : MirEnvelopeSpec := {
  entries := mkList 260
  claimShapes := [.forallSafety, .termination]
  gaps := []
  laws := []
}
end Spec
";
    let rep_trunc = EnvelopeAuditCase::new(
        "Trusted.Framework.CrateMirEnvelopeTheorem",
        ".crate",
        spec_trunc,
        &dummy_proof,
    )
    .with_sorry_proof()
    .run_allowing_sorry()
    .expect("260 entries triggers lint truncation");
    let w_trunc = rep_trunc["specWarnings"].as_array().unwrap();
    assert!(
        w_trunc.iter().any(|w| w["code"] == "vacuity_check_truncated"),
        "expected vacuity_check_truncated: {w_trunc:?}"
    );
}

#[test]
fn module_mode_envelope_extracts_private_escaped_and_optional_decls() {
    let spec_src = "\
module
prelude
public import Init.NotationExtra
public import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def modulePrivHelper : Nat := 1
public def «a.b» : Nat := 2
public def withOptLetRec (n : Nat) : Nat := n
termination_by
  (let rec unelabOpt (k : Nat) : Nat := k; unelabOpt n)
@[expose] public def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"demo::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := { effects := { terminates := true, noUnwind := true, noAbort := true } }
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := []
  laws := []
}
end Spec
";
    let dummy_proof = "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := sorry\n";
    let rep = EnvelopeAuditCase::new(
        "Trusted.Framework.CrateMirEnvelopeTheorem",
        ".crate",
        spec_src,
        dummy_proof,
    )
    .with_sorry_proof()
    .run_allowing_sorry()
    .expect(
        "module-mode envelope spec with non-public, escaped, and optional let-rec decls must pass",
    );
    let decls = rep["specificationUserDecls"].as_array().unwrap();
    let names: BTreeSet<&str> = decls.iter().filter_map(|d| d["name"].as_str()).collect();
    assert!(names.contains("Spec.specs"), "missing Spec.specs: {names:?}");
    assert!(names.contains("Spec.«a.b»"), "missing escaped Spec.«a.b»: {names:?}");
    assert!(names.contains("Spec.withOptLetRec"), "missing Spec.withOptLetRec: {names:?}");
    assert!(
        names.iter().any(|n| n.ends_with(".Spec.modulePrivHelper") && n.starts_with("_private.")),
        "missing module-mode non-public decl Spec.modulePrivHelper: {names:?}"
    );
    assert!(
        !names.iter().any(|n| n.contains("unelabOpt")),
        "unelaborated optional tactic let rec should not appear: {names:?}"
    );
}

#[test]
fn anonymous_local_instance_and_where_helpers_extracted() {
    let spec_src = "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
structure DerivedBox where
  x : Nat
  deriving BEq, DecidableEq
class LocalCls (α : Type) where
  val : α
class BaseA (α : Type) where
  a : α
class MidB (α : Type) extends BaseA α where
  b : α
class MidC (α : Type) extends BaseA α where
  c : α
class DiamD (α : Type) extends MidB α, MidC α where
  d : α
class Wrapper (α : Type) where
  inner : α
namespace Wrapper
instance [w : Wrapper (LocalCls Nat)] : LocalCls Nat := w.1
end Wrapper
abbrev DepTarget (p : Bool × Type) : Type := LocalCls p.2
class ProofCarrier (α : Type) where
  ok : α → Prop
  prove : ∀ x, ok x
local instance : LocalCls Nat := ⟨locH⟩ where
  locH : Nat := 1
local instance (p : Bool × Type) [h : LocalCls p.2] : DepTarget p := ⟨depH⟩ where
  depH : p.2 := h.val
local instance : Nonempty DerivedBox := ⟨⟨propH⟩⟩ where
  propH : Nat := 7
instance : LocalCls Bool := ⟨globB⟩ where
  globB : Bool :=
    let rec inner : Bool := true
    inner
instance : ProofCarrier Nat := ⟨fun n => n = n, fun n => by
  cases n
  · rfl
  · rfl⟩
def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"demo::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := { effects := { terminates := true, noUnwind := true, noAbort := true } }
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := []
  laws := []
}
end Spec
";
    let dummy_proof = "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := sorry\n";
    let rep = EnvelopeAuditCase::new(
        "Trusted.Framework.CrateMirEnvelopeTheorem",
        ".crate",
        spec_src,
        dummy_proof,
    )
    .with_sorry_proof()
    .run_allowing_sorry()
    .expect("anonymous local/global/Prop instances with deriving and where helpers must pass");
    let decls = rep["specificationUserDecls"].as_array().unwrap();
    let seen: BTreeSet<(&str, &str)> = decls
        .iter()
        .map(|d| (d["name"].as_str().unwrap(), d["kind"].as_str().unwrap()))
        .collect();
    let expected: BTreeSet<(&str, &str)> = BTreeSet::from([
        ("Spec.DerivedBox", "structure"),
        ("Spec.instBEqDerivedBox", "instance"),
        ("Spec.instDecidableEqDerivedBox", "instance"),
        ("Spec.LocalCls", "classInductive"),
        ("Spec.BaseA", "classInductive"),
        ("Spec.MidB", "classInductive"),
        ("Spec.MidC", "classInductive"),
        ("Spec.DiamD", "classInductive"),
        ("Spec.Wrapper", "classInductive"),
        ("Spec.Wrapper.instLocalClsNat", "instance"),
        ("Spec.DepTarget", "abbrev"),
        ("Spec.ProofCarrier", "classInductive"),
        ("Spec.instLocalClsNat", "instance"),
        ("Spec.instLocalClsNat.locH", "def"),
        ("Spec.instDepTargetOfLocalClsSndBool", "instance"),
        ("Spec.instDepTargetOfLocalClsSndBool.depH", "def"),
        ("Spec.instNonemptyDerivedBox", "instance"),
        ("Spec.instNonemptyDerivedBox.propH", "def"),
        ("Spec.instLocalClsBool", "instance"),
        ("Spec.instLocalClsBool.globB", "def"),
        ("Spec.instLocalClsBool.globB.inner", "def"),
        ("Spec.instProofCarrierNat", "instance"),
        ("Spec.specs", "def"),
    ]);
    assert_eq!(seen, expected, "exact user_declarations set mismatch");
}
