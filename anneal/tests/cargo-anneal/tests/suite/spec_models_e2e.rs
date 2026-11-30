// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end `ModelView` verification on unmodified `zerocopy/src/`
//! (`CastType`, `AllocError`, and `SplitByteSlice::split_at_unchecked`) and
//! fail-closed `missing_model_law` rejection in `cargo-anneal verify`.

use std::{ffi::OsStr, fs, path::Path};

use anneal_testkit::{assert_rejected, assert_verified_untainted};
use serde_json::json;
use tempfile::TempDir;

use super::{
    spec_envelope_e2e::{run_verify, spec_module_golden},
    spec_envelope_zerocopy_e2e::ZEROCOPY_SOURCE_FILES,
};

#[test]
fn real_zerocopy_model_views_verify_and_missing_model_law_fails_closed() {
    let dir = TempDir::new().unwrap();
    let work = dir.path();
    let lean_dir = work.join("lean");
    fs::create_dir_all(&lean_dir).unwrap();

    let zc_src =
        fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../zerocopy/src"))
            .expect("resolve unmodified zerocopy/src");

    // Models real unmodified `zerocopy::layout::CastType` (`Prefix | Suffix`,
    // `ModelLawMulti`) and `zerocopy::error::AllocError` (`struct AllocError;`,
    // `ModelLawSingleton`), plus `viewUsize` (`ModelLawMulti`) referenced in
    // `<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked`'s contract.
    let spec_src = "\
prelude
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def castTypeEnumTy : EnumTy := {
  id := 939859399
  discrWidth := .isize
  discrSigned := true
  tagRepr := .scalar .i8 false
  discriminants := [0, 1]
}
noncomputable def decCastType (v : Val) (_cm__anneal : CallerMemory) : Option Bool :=
  match v with
  | .enumVal _ 0 => some false
  | .enumVal _ 1 => some true
  | _ => none
noncomputable def viewCastType : ModelView Bool := {
  ty := .enum castTypeEnumTy
  dec := decCastType
  inv := fun _ => True
  totalDec := false
}
noncomputable def decAllocError (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewAllocError : ModelView Unit := {
  ty := .unit
  dec := decAllocError
  inv := fun _ => True
  totalDec := true
}
noncomputable def decUsize (v : Val) (_cm__anneal : CallerMemory) : Option Nat :=
  match v with
  | .scalar sv => some sv.bits.toNat
  | _ => none
noncomputable def viewUsize : ModelView Nat := {
  ty := .int .isize false
  dec := decUsize
  inv := fun _ => True
  totalDec := true
}
def splitAtSharedIdentity : String :=
  \"rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked\"
def splitAtSafety (q : Query) : Prop :=
  match q.args with
  | [.slicePtr _ len, midVal] =>
    ∃ mid : Nat, viewUsize.decodeAt midVal q.callerMem = some mid ∧ mid ≤ len.toNat
  | _ => False
def splitAtPostReturn (q : Query) (r : Val) (m : CallerMemory) : Prop :=
  match q.args with
  | [.slicePtr ptr len, .scalar mid] =>
    let pR :=
      match ptr.allocId with
      | none => ptr
      | some _ =>
        { ptr with
          offsetBytes := UInt64.ofNat (ptr.offsetBytes.toNat + mid.bits.toNat) }
    let lenL := UInt64.ofNat mid.bits.toNat
    let lenR := UInt64.ofNat (len.toNat - mid.bits.toNat)
    m = q.callerMem ∧
    r = .tuple [.slicePtr ptr lenL, .slicePtr pR lenR] ∧
    lenL.toNat + lenR.toNat = len.toNat
  | _ => False
noncomputable def specs : MirEnvelopeSpec := {
  entries := [{
    identity := splitAtSharedIdentity
    sig := {
      isUnsafe := true
      abi := .rust
      params := [.ref .shared (.slice (.int .i8 false)), .int .isize false]
      ret := .tuple [
        .ref .shared (.slice (.int .i8 false)),
        .ref .shared (.slice (.int .i8 false))
      ]
    }
    contract := {
      safetyPre := splitAtSafety
      postReturn := splitAtPostReturn
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := .selectedUnitScope ::
          .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          .callerRawPtrAliasing \"mir_profile_v2\" ::
          defaultMirDownstreamGaps
  laws := [
    ModelLawMulti viewCastType,
    ModelLawSingleton viewAllocError,
    ModelLawMulti viewUsize
  ]
}
end Spec
";

    let base_proof = include_str!("../fixtures/profile_v2_zerocopy/Proof.lean");
    let (prefix, _) =
        base_proof.split_once("theorem verify : Expected.claim := by").expect("split Proof.lean");
    let patched_prefix = prefix
        .replace(
            "import Anneal.MirWp.V2Memory",
            "import Anneal.MirWp.V2Memory\nimport Anneal.Framework",
        )
        .replace(
            "      WellFormedV2 (entryProgForBody Captured.program 0) q ∧\n      (∃ out : TerminalOut,\n        BehaviorV2 (entryProgForBody Captured.program 0) q out ∧\n        out = TerminalOut.returned\n          ⟨.tuple [.slicePtr ptr lenL, .slicePtr pR lenR], q.callerMem⟩ ∧\n        lenL.toNat + lenR.toNat = len.toNat)",
            "      WellFormedV2 (entryProgForBody Captured.program 0) q ∧\n      ¬ DivergesV2 (entryProgForBody Captured.program 0) q ∧\n      (∀ out : TerminalOut,\n        BehaviorV2 (entryProgForBody Captured.program 0) q out →\n        out = TerminalOut.returned\n          ⟨.tuple [.slicePtr ptr lenL, .slicePtr pR lenR], q.callerMem⟩) ∧\n      lenL.toNat + lenR.toNat = len.toNat ∧\n      Trusted.Framework.ValidMirReturnValV2 Captured.body_0\n        (.tuple [.slicePtr ptr lenL, .slicePtr pR lenR]) q.callerMem",
        )
        .replace(
            "    have hMidLe : midBits.toNat ≤ len.toNat := hSafe",
            "    have hMidLe : midBits.toNat ≤ len.toNat := by\n      dsimp only [Trusted.Framework.ModelView.decodeAt, Spec.viewUsize, Spec.decUsize] at hSafe\n      have hMidChk : checkValV2 (.scalar ⟨.isize, false, midBits⟩) (.int .isize false) = true := by\n        have hAM := hMatch'\n        rw [hArgs] at hAM\n        dsimp only [checkArgsMatchV2] at hAM\n        cases h1 : checkValV2 (.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len)\n            (.ref .shared (.slice (.int .i8 false))) with\n        | false => rw [h1] at hAM; exact Bool.noConfusion hAM\n        | true =>\n          cases h2 : checkValV2 (.scalar ⟨.isize, false, midBits⟩) (.int .isize false) with\n          | false => rw [h1, h2] at hAM; exact Bool.noConfusion hAM\n          | true => rfl\n      rw [hMidChk] at hSafe\n      cases hSafe with\n      | intro m hm =>\n        injection hm.1 with hEq\n        subst hEq\n        exact hm.2",
        )
        .replace(
            "    have hRes := spec_and_behaviorV2_of_exec_eq hExec\n    rw [← hQ] at hRes\n    rw [hArgs]\n    refine ⟨hRes.1, expectedOut, hRes.2.1, ?_, hSumLen⟩\n    dsimp only [expectedOut]\n    rw [hPRSpecEq]",
            "    have hRes := spec_and_behaviorV2_of_exec_eq hExec\n    have hRetValid : Trusted.Framework.ValidMirReturnValV2 Captured.body_0\n        (.tuple [.slicePtr ptr lenL, .slicePtr pR lenR]) q.callerMem := by\n      dsimp only [Trusted.Framework.ValidMirReturnValV2, Captured.body_0,\n        Trusted.MirSemantics.getElem?]\n      refine ⟨?_, hCM, hStay, ?_, hDisjOut⟩\n      · dsimp only [checkValV2, checkValV2List]; rw [hPRW]; rfl\n      · dsimp only [refsValidInMem, refsValidInMemList]\n        rw [hRefValidL, hRefValidR]\n        rfl\n    have hRes' : WellFormedV2 (entryProgForBody Captured.program 0)\n        ⟨[.slicePtr ptr len, .scalar ⟨.isize, false, midBits⟩], q.callerMem⟩ ∧\n        ¬ DivergesV2 (entryProgForBody Captured.program 0)\n          ⟨[.slicePtr ptr len, .scalar ⟨.isize, false, midBits⟩], q.callerMem⟩ ∧\n        ∀ out : TerminalOut,\n          BehaviorV2 (entryProgForBody Captured.program 0)\n            ⟨[.slicePtr ptr len, .scalar ⟨.isize, false, midBits⟩], q.callerMem⟩ out →\n          out = expectedOut := by\n      exact ⟨hRes.1, hRes.2.2.1, fun out hB =>\n        (hRes.2.2.2 (fun o => o = expectedOut) rfl).2 out hB⟩\n    rw [← hQ] at hRes'\n    rw [hArgs]\n    refine ⟨hRes'.1, hRes'.2.1, (fun out hB => ?_), hSumLen, ?_⟩\n    · have hEq := hRes'.2.2 out hB\n      rw [hEq]\n      dsimp only [expectedOut]\n      rw [hPRSpecEq]\n    · rw [← hPRSpecEq]\n      exact hRetValid",
        );

    let proof_src = format!(
        "{patched_prefix}\
open Trusted.Framework Anneal.Framework in
theorem verify : Expected.claim := by
  dsimp only [Expected.claim, UnitMirEnvelopeTheorem, MirEnvelopeHolds, mirEnvelopeModel,
    Captured.program, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings, List.map,
    List.append]
  refine ⟨rfl, (fun _ => List.Mem.head _),
      ⟨⟨nonEmpty_profile_v2_id, rfl, ?_, rfl, fun _ => List.Mem.head _,
          ⟨rfl, List.Mem.tail _ (List.Mem.head _)⟩, ?_,
          fun g hg => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hg)))⟩,
        ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩,
      ⟨?_, ?_, ?_, True.intro⟩, True.intro⟩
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
      refine ⟨0, Captured.body_0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro g hg
        change g ∈ mirProfileV2RequiredGaps Captured.body_0 at hg
        unfold mirProfileV2RequiredGaps at hg
        cases hRaw : bodyHasRawPtrLocalV2 Captured.body_0 with
        | false =>
          rw [hRaw] at hg
          cases hg with
          | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          | tail _ hNil => cases hNil
        | true =>
          rw [hRaw] at hg
          cases hg with
          | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          | tail _ h2 =>
            cases h2 with
            | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
            | tail _ hNil => cases hNil
      · intro q hDom hSafe
        have hSafePre : Spec.splitAtSafety q := hSafe rfl
        have hCor := split_at_shared_correct q hDom hSafePre
        let ⟨_, _, _, hArgs, _, _⟩ := checkArgsMatchV2_slice_u8_isize_inv hDom.2.1
        rw [hArgs] at hCor
        exact hCor.1
      · intro q hDom hBeh
        have hSafePre : Spec.splitAtSafety q := hBeh.1 rfl
        have hCor := split_at_shared_correct q hDom hSafePre
        let ⟨ptr, len, midBits, hArgs, _, _⟩ := checkArgsMatchV2_slice_u8_isize_inv hDom.2.1
        rw [hArgs] at hCor
        let ⟨_, hNoDiv, hUniq, hSumLen, hRetValid⟩ := hCor
        refine ⟨fun _ => hNoDiv, ?_, ?_, ?_⟩
        · intro r m ⟨out, hBehOut, hMap⟩
          have hEq := hUniq out hBehOut
          subst hEq
          injection hMap with hR hM
          subst hR hM
          refine ⟨hRetValid, ?_⟩
          dsimp only [Spec.splitAtPostReturn]
          rw [hArgs]
          dsimp only
          exact ⟨rfl, rfl, hSumLen⟩
        · intro m ⟨out, hBehOut, hMap⟩
          have hEq := hUniq out hBehOut
          subst hEq
          cases hMap
        · intro m ⟨out, hBehOut, hMap⟩
          have hEq := hUniq out hBehOut
          subst hEq
          cases hMap
      · refine Or.inl ⟨rfl, Or.inl ⟨{{
            args := [.slicePtr ⟨none, 1, .isize⟩ 0, .scalar ⟨.isize, false, 0⟩],
            callerMem := ⟨[]⟩ }}, ?_, ⟨fun _ => ⟨0, rfl, Nat.le_refl 0⟩, True.intro⟩⟩⟩
        refine ⟨rfl, rfl, ?_, rfl⟩
        have hTys : List.take Captured.body_0.argumentCount (List.drop 1 Captured.body_0.locals) =
            [.ref .shared (.slice (.int .i8 false)), .int .isize false] := by rfl
        rw [hTys]
        change refsValidInMem (entryMemoryWithCaller ⟨[]⟩)
          (.ref .shared (.slice (.int .i8 false))) (.slicePtr ⟨none, 1, .isize⟩ 0) &&
          (refsValidInMem (entryMemoryWithCaller ⟨[]⟩) (.int .isize false)
            (.scalar ⟨.isize, false, 0⟩) && true) = true
        unfold refsValidInMem refValidInMem
        dsimp only
        rw [ite_bool_false (by decide :
            (!isSizedNoRefV2Ty (.int .i8 false) && !isOwnedDataTyV2 (.int .i8 false)) = false),
          show layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ from rfl]
        dsimp only
        unfold sliceFromRawPartsCheck sliceRefRawCheck
        rw [ite_bool_false (by decide : (!Nat.blt ((0 : UInt64).toNat * 1) isizeMaxBytes) = false)]
        dsimp only
        rw [ite_bool_false (by decide :
          (Nat.beq ((1 : UInt64).toNat) 0 || Nat.blt 0 ((0 : UInt64).toNat * 1)) = false)]
        rw [ite_bool_false (by decide :
          (!Nat.beq (Nat.mod ((1 : UInt64).toNat) (Nat.pow 2 0)) 0) = false)]
        rfl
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
  · refine ⟨⟨⟨[]⟩, .enumVal Spec.castTypeEnumTy 0, false, .enumVal Spec.castTypeEnumTy 1, true,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro, fun h => Bool.noConfusion h⟩,
      fun _ _ _ _ => rfl, fun h => Bool.noConfusion h⟩
  · refine ⟨⟨⟨[]⟩, .unit, (), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro⟩,
      fun _ _ m1 _ _ m2 _ _ _ _ _ _ =>
        ⟨by cases m1; cases m2; rfl, Or.inl ⟨⟨0, 0⟩, rfl, rfl⟩⟩,
      fun _ v _ hV => ?_⟩
    have hChk : checkValV2 v .unit = true := hV.1
    cases v with
    | unit => exact ⟨(), rfl⟩
    | optionVal ov => cases ov <;> exact Bool.noConfusion hChk
    | boxPtr _ bl => cases bl <;> exact Bool.noConfusion hChk
    | _ => exact Bool.noConfusion hChk
  · refine ⟨⟨⟨[]⟩, .scalar ⟨.isize, false, 0⟩, 0, .scalar ⟨.isize, false, 1⟩, 1,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro, by decide⟩,
      fun _ _ _ _ => rfl,
      fun _ v cm hV => ?_⟩
    have hChk : checkValV2 v (.int .isize false) = true := hV.1
    dsimp only [ModelView.decodeAt, Spec.viewUsize]
    rw [hChk]
    cases v with
    | scalar sv => exact ⟨sv.bits.toNat, rfl⟩
    | optionVal ov => cases ov <;> exact Bool.noConfusion hChk
    | boxPtr _ bl => cases bl <;> exact Bool.noConfusion hChk
    | _ => exact Bool.noConfusion hChk
end Proof
"
    );

    fs::write(lean_dir.join("Spec.lean"), spec_src).unwrap();
    fs::write(lean_dir.join("Proof.lean"), &proof_src).unwrap();

    let golden = json!({
        "root_spec_module": spec_module_golden("Spec", spec_src),
        "imported_spec_modules": {},
        "user_declarations": [
            { "module": "Spec", "name": "Spec.castTypeEnumTy", "kind": "def" },
            { "module": "Spec", "name": "Spec.decAllocError", "kind": "def" },
            { "module": "Spec", "name": "Spec.decCastType", "kind": "def" },
            { "module": "Spec", "name": "Spec.decUsize", "kind": "def" },
            { "module": "Spec", "name": "Spec.specs", "kind": "def" },
            { "module": "Spec", "name": "Spec.splitAtPostReturn", "kind": "def" },
            { "module": "Spec", "name": "Spec.splitAtSafety", "kind": "def" },
            { "module": "Spec", "name": "Spec.splitAtSharedIdentity", "kind": "def" },
            { "module": "Spec", "name": "Spec.viewAllocError", "kind": "def" },
            { "module": "Spec", "name": "Spec.viewCastType", "kind": "def" },
            { "module": "Spec", "name": "Spec.viewUsize", "kind": "def" }
        ],
        "envelope_summary": {
            "entries": [{
                "identity": "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
                "is_unsafe": true,
                "terminates": true,
                "no_unwind": true,
                "no_abort": true,
                "require_inhabited": true
            }],
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forallSafety", "termination"],
            "gaps": [
                "selectedUnitScope",
                "unbridgedSemantics(mir_profile_v2)",
                "callerMemoryThreadIsolation(mir_profile_v2)",
                "callerRawPtrAliasing(mir_profile_v2)",
                "unverifiedDownstream(rustc_mir_opt)",
                "unverifiedDownstream(llvm_codegen)",
                "unverifiedDownstream(linker)",
                "unverifiedDownstream(microarch_timing)"
            ],
            "law_heads": [
                { "head": "Trusted.Framework.ModelLawMulti", "target_const": "Spec.viewCastType" },
                { "head": "Trusted.Framework.ModelLawSingleton", "target_const": "Spec.viewAllocError" },
                { "head": "Trusted.Framework.ModelLawMulti", "target_const": "Spec.viewUsize" }
            ],
            "has_step_bounds": false
        }
    });
    fs::write(
        lean_dir.join("spec-surface.golden.json"),
        serde_json::to_vec_pretty(&golden).unwrap(),
    )
    .unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": zc_src,
            "crate_root": "lib.rs",
            "crate_name": "zerocopy",
            "crate_type": "lib",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": ["no_zerocopy_allocator_api_1_100_0"],
            "env": {"CARGO_PKG_VERSION": "0.8.64"},
            "source_files": ZEROCOPY_SOURCE_FILES
        },
        "scope": {
            "kind": "selected_unit",
            "roots": ["<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked"]
        },
        "proof": {
            "source_root": lean_dir,
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "spec_closure": "spec-surface.golden.json",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });
    let req_path = work.join("request.json");
    fs::write(&req_path, serde_json::to_vec_pretty(&request).unwrap()).unwrap();
    let (out, receipt) = run_verify(work, &[OsStr::new("--request"), req_path.as_os_str()]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "zerocopy ModelView verify failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let verified = assert_verified_untainted(&receipt).unwrap();
    assert_eq!(verified.status, "selected_unit_verified");

    // Negative: wrapping `ModelLawMulti viewUsize` in `∨ True` while keeping
    // `spec-surface.golden.json` self-consistent is rejected fail-closed with
    // `missing_model_law`.
    let bad_spec_src =
        spec_src.replace("    ModelLawMulti viewUsize", "    ModelLawMulti viewUsize ∨ True");
    let bad_proof_src = proof_src.replace(
        "  · refine ⟨⟨⟨[]⟩, .scalar ⟨.isize, false, 0⟩, 0, .scalar ⟨.isize, false, 1⟩, 1,\n        ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro,\n        ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, True.intro, by decide⟩,\n      fun _ _ _ _ => rfl,\n      fun _ v cm hV => ?_⟩\n    have hChk : checkValV2 v (.int .isize false) = true := hV.1\n    dsimp only [ModelView.decodeAt, Spec.viewUsize]\n    rw [hChk]\n    cases v with\n    | scalar sv => exact ⟨sv.bits.toNat, rfl⟩\n    | optionVal ov => cases ov <;> exact Bool.noConfusion hChk\n    | boxPtr _ bl => cases bl <;> exact Bool.noConfusion hChk\n    | _ => exact Bool.noConfusion hChk",
        "  · exact Or.inr True.intro",
    );
    assert_ne!(bad_proof_src, proof_src, "expected viewUsize law proof block replacement");
    fs::write(lean_dir.join("Spec.lean"), &bad_spec_src).unwrap();
    fs::write(lean_dir.join("Proof.lean"), &bad_proof_src).unwrap();
    let mut bad_golden = golden;
    bad_golden["root_spec_module"] = spec_module_golden("Spec", &bad_spec_src);
    bad_golden["envelope_summary"]["law_heads"][2] =
        json!({ "head": "Or", "target_const": "True" });
    fs::write(
        lean_dir.join("spec-surface.golden.json"),
        serde_json::to_vec_pretty(&bad_golden).unwrap(),
    )
    .unwrap();

    let (out_bad, rec_bad) = run_verify(work, &[OsStr::new("--request"), req_path.as_os_str()]);
    assert_eq!(out_bad.status.code(), Some(1));
    assert_rejected(&rec_bad, "proof_failed", Some("audit"), "missing_model_law").unwrap();
}
