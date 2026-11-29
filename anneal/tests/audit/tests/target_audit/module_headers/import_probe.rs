// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The direct Lean unit probe of `validateTargetImports`, one section of the
//! parent module's header admission test.

use super::*;

#[path = "import_probe/forged_requests.rs"]
mod forged_requests;
#[path = "import_probe/target_audit_script.rs"]
mod target_audit_script;

/// Run the direct Lean unit probe of `validateTargetImports`. This is the
/// middle section of the parent module's test, which calls it between its
/// other two sections; it shares no state with them.
pub(super) fn probe_validate_target_imports() {
    // Direct unit probe of `validateTargetImports` confirming both legacy
    // non-`module` and Lean 4 `module`-system import rules as well as
    // acceptance of the synthetic `!hasPrelude` Init pair and the bundled
    // `Anneal.*` `Init.Data.Nat.Bitwise.Basic` exception.
    let probe_fixture = Fixture::new(PROOF);
    let mut probe_checker = probe_fixture.checker();
    let empty_proof_export = probe_checker.stage().join("proof_export_empty.json");
    fs::write(
        &empty_proof_export,
        r#"{"schemaVersion":1,"names":[],"levels":[],"exprs":[],"modules":[],"compilerOverrides":{"implementedBy":[],"extern":[],"csimp":[],"export":[],"init":[],"builtinInit":[],"cpass":[],"constantFold":[],"postponedCompile":[]}}"#,
    )
    .unwrap();
    let empty_proof_export_lit = serde_json::to_string(
        &serde_json::json!({
            "mode": "target-export",
            "sysroot": "",
            "artifacts": [],
            "foundation": [],
            "libraries": [],
            "proofExportPath": empty_proof_export.to_string_lossy(),
            "target": {
                "modules": [{"module": "Spec", "expectedSha256": "0", "role": "specification"}],
                "theoremModule": "Proof",
                "theoremName": "Proof.verify",
                "expectedModule": "Expected",
                "expectedDeclaration": "Expected.claim",
                "canonicalRoot": "R",
                "subjectDeclaration": "S",
                "specificationDeclaration": "P",
                "allowSorryInProof": false,
                "bindings": {
                    "requestSha256": "0",
                    "captureSha256": "0",
                    "modelManifestSha256": "0",
                    "specificationManifestSha256": "0"
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    let (forged_eq_req_lit, forged_dup_req_lit, forged_anon_req_lit) =
        forged_requests::build(probe_checker.stage());
    let inspector = probe_checker.tool_admission().unwrap().inspector.clone();
    let mut probe_src = fs::read_to_string(inspector).unwrap();
    probe_src.push_str(
        r#"

#eval do
  let okPair : Array Lean.Import := #[
    { module := `Init, importAll := false, isExported := true, isMeta := false },
    { module := `Init, importAll := false, isExported := true, isMeta := true }
  ]
  TrustedBoundary.validateTargetImports "Spec" okPair
  let okModuleImps : Array Lean.Import := #[
    { module := `Init, importAll := false, isExported := false, isMeta := false },
    { module := `Init, importAll := false, isExported := false, isMeta := true },
    { module := `Model, importAll := false, isExported := true, isMeta := false },
    { module := `Helper, importAll := false, isExported := false, isMeta := false }
  ]
  TrustedBoundary.validateTargetImports "Spec" okModuleImps (allowModule := true)
  TrustedBoundary.validateTargetImports "Anneal.NatBitwise"
    #[{ module := `Init.Data.Nat.Bitwise.Basic, importAll := true, isExported := false, isMeta := false }]
    (allowModule := true) (allowTheoryImportAll := true)
  let badCases : Array (String × Bool × Bool × Array Lean.Import × String) := #[
    ("importAll", false, false, #[{ module := `Init, importAll := true, isExported := true, isMeta := false }], "import modifiers"),
    ("private", false, false, #[{ module := `Init, importAll := false, isExported := false, isMeta := false }], "import modifiers"),
    ("unpairedMetaInit", false, false, #[{ module := `Init, importAll := false, isExported := true, isMeta := true }], "meta import Init"),
    ("metaNonInit", false, false, #[{ module := `Init, importAll := false, isExported := true, isMeta := false }, { module := `Model, importAll := false, isExported := true, isMeta := true }], "meta import Model"),
    ("lean", false, false, #[{ module := `Lean.Elab, importAll := false, isExported := true, isMeta := false }], "disallowed sysroot import"),
    ("lake", false, false, #[{ module := `Lake, importAll := false, isExported := true, isMeta := false }], "disallowed sysroot import"),
    ("modImportAll", true, false, #[{ module := `Model, importAll := true, isExported := false, isMeta := false }], "import modifiers"),
    ("modTheoryNonBitwiseImportAll", true, true, #[{ module := `Model, importAll := true, isExported := false, isMeta := false }], "import modifiers"),
    ("modMetaNonInit", true, false, #[{ module := `Model, importAll := false, isExported := false, isMeta := true }], "meta import Model"),
    ("modLean", true, false, #[{ module := `Lean.Elab, importAll := false, isExported := true, isMeta := false }], "disallowed sysroot import"),
    ("modLake", true, false, #[{ module := `Lake, importAll := false, isExported := true, isMeta := false }], "disallowed sysroot import")
  ]
  for (label, allowMod, allowBitwiseAll, imps, want) in badCases do
    let ok ← try
      TrustedBoundary.validateTargetImports "Spec" imps
        (allowModule := allowMod) (allowTheoryImportAll := allowBitwiseAll)
      pure false
    catch e =>
      let msg := e.toString
      unless msg.startsWith "policy:" && (msg.splitOn want).length > 1 do
        throw <| IO.userError s!"{label}: unexpected error {msg}"
      pure true
    unless ok do
      throw <| IO.userError s!"{label}: unexpectedly accepted"
"#,
    );
    target_audit_script::append_checks(
        &mut probe_src,
        &forged_eq_req_lit,
        &forged_dup_req_lit,
        &forged_anon_req_lit,
        &empty_proof_export_lit,
    );
    let probe_path = probe_checker.stage().join("ValidateTargetImports.lean");
    fs::write(&probe_path, probe_src).unwrap();
    probe_checker
        .process(
            "validate-target-imports-unit",
            &[probe_path.to_string_lossy().into_owned()],
        )
        .unwrap();
}
