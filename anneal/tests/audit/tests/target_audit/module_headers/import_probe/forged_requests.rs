// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Forged `proof_export_*.json` and `target-audit` request fixtures for
//! `validate-target-imports-unit`.

use super::*;

/// Writes the forged export files under `stage` and returns the JSON
/// request literals `(forged_eq, forged_dup, forged_anon)`.
pub(super) fn build(stage: &Path) -> (String, String, String) {
    let forged_eq_export = stage.join("proof_export_forged_eq.json");
    fs::write(
        &forged_eq_export,
        serde_json::to_string(&serde_json::json!({
            "schemaVersion": 1,
            "names": [
                ["a"],
                ["s", 0, "Option"],
                ["s", 1, "map"],
                ["s", 2, "eq_1"],
                ["s", 0, "True"],
                ["s", 4, "intro"]
            ],
            "levels": [],
            "exprs": [
                ["c", 4, []],
                ["c", 5, []]
            ],
            "modules": [{
                "module": "Proof",
                "isModule": true,
                "imports": [{"module": "Init.Core", "importAll": false, "isExported": true, "isMeta": false}],
                "constNames": [3],
                "constants": [["thm", 3, [], 0, 1, [3]]]
            }],
            "compilerOverrides": {
                "implementedBy": [], "extern": [], "csimp": [],
                "export": [], "init": [], "builtinInit": [],
                "cpass": [], "constantFold": [], "postponedCompile": []
            }
        }))
        .unwrap(),
    )
    .unwrap();
    let forged_eq_req_lit = serde_json::to_string(
        &serde_json::json!({
            "mode": "target-audit",
            "sysroot": "",
            "artifacts": [],
            "graph": {
                "Proof": [{"module": "Init.Core", "importAll": false, "isExported": true, "isMeta": false}]
            },
            "foundation": ["Init.Control.Lawful.Instances", "Init.Core"],
            "libraries": [],
            "axioms": [
                ["Classical.choice", "Init.Prelude"],
                ["Quot.sound", "Init.Prelude"],
                ["propext", "Init.Core"]
            ],
            "proofExportPath": forged_eq_export.to_string_lossy(),
            "target": {
                "modules": [{"module": "Proof", "expectedSha256": "0", "role": "proof", "isModule": true}],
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
    let forged_dup_export = stage.join("proof_export_forged_dup.json");
    fs::write(
        &forged_dup_export,
        serde_json::to_string(&serde_json::json!({
            "schemaVersion": 1,
            "names": [
                ["a"],
                ["s", 0, "Shared"],
                ["s", 1, "dup"],
                ["s", 0, "True"],
                ["s", 3, "intro"],
                ["s", 0, "False"]
            ],
            "levels": [],
            "exprs": [
                ["c", 3, []],
                ["c", 4, []],
                ["c", 5, []]
            ],
            "modules": [
                {
                    "module": "HelperA",
                    "isModule": true,
                    "imports": [{"module": "Init.Core", "importAll": false, "isExported": true, "isMeta": false}],
                    "constNames": [2],
                    "constants": [["thm", 2, [], 0, 1, [2]]]
                },
                {
                    "module": "Proof",
                    "isModule": true,
                    "imports": [{"module": "Init.Core", "importAll": false, "isExported": true, "isMeta": false}],
                    "constNames": [2],
                    "constants": [["thm", 2, [], 2, 1, [2]]]
                }
            ],
            "compilerOverrides": {
                "implementedBy": [], "extern": [], "csimp": [],
                "export": [], "init": [], "builtinInit": [],
                "cpass": [], "constantFold": [], "postponedCompile": []
            }
        }))
        .unwrap(),
    )
    .unwrap();
    let forged_dup_req_lit = serde_json::to_string(
        &serde_json::json!({
            "mode": "target-audit",
            "sysroot": "",
            "artifacts": [],
            "graph": {},
            "foundation": ["Init.Control.Lawful.Instances", "Init.Core"],
            "libraries": [],
            "axioms": [
                ["Classical.choice", "Init.Prelude"],
                ["Quot.sound", "Init.Prelude"],
                ["propext", "Init.Core"]
            ],
            "proofExportPath": forged_dup_export.to_string_lossy(),
            "target": {
                "modules": [
                    {"module": "HelperA", "expectedSha256": "0", "role": "proof", "isModule": true},
                    {"module": "Proof", "expectedSha256": "0", "role": "proof", "isModule": true}
                ],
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
    let forged_anon_export = stage.join("proof_export_forged_anon.json");
    fs::write(
        &forged_anon_export,
        serde_json::to_string(&serde_json::json!({
            "schemaVersion": 1,
            "names": [
                ["a"],
                ["s", 0, "True"],
                ["s", 1, "intro"]
            ],
            "levels": [],
            "exprs": [
                ["c", 1, []],
                ["c", 2, []]
            ],
            "modules": [{
                "module": "Proof",
                "isModule": true,
                "imports": [{"module": "Init.Core", "importAll": false, "isExported": true, "isMeta": false}],
                "constNames": [0],
                "constants": [["thm", 0, [], 0, 1, [0]]]
            }],
            "compilerOverrides": {
                "implementedBy": [], "extern": [], "csimp": [],
                "export": [], "init": [], "builtinInit": [],
                "cpass": [], "constantFold": [], "postponedCompile": []
            }
        }))
        .unwrap(),
    )
    .unwrap();
    let forged_anon_req_lit = serde_json::to_string(
        &serde_json::json!({
            "mode": "target-audit",
            "sysroot": "",
            "artifacts": [],
            "graph": {},
            "foundation": ["Init.Control.Lawful.Instances", "Init.Core"],
            "libraries": [],
            "axioms": [
                ["Classical.choice", "Init.Prelude"],
                ["Quot.sound", "Init.Prelude"],
                ["propext", "Init.Core"]
            ],
            "proofExportPath": forged_anon_export.to_string_lossy(),
            "target": {
                "modules": [{"module": "Proof", "expectedSha256": "0", "role": "proof", "isModule": true}],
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
    (forged_eq_req_lit, forged_dup_req_lit, forged_anon_req_lit)
}
