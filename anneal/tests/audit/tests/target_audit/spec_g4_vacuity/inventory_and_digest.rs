// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fail-closed `target-audit` inventory and digest negative-control tests.

use super::*;

pub(super) fn target_audit_spec_preflight_inventory_and_digest_gates_fail_closed() {
    let mut f = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim :=\n  \
           And.intro rfl (And.intro rfl BitVec.and_self)\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         private def Spec.privHelper (n : Nat) : Nat := n\n\
         def Spec.specs (p : BitVec 8) : Prop :=\n  \
           Spec.privHelper p.toNat = Spec.privHelper p.toNat ∧ BitVec.and p p = p\n",
    );
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    checker.run_target(&f.request).unwrap();
    let proof_export = checker.inspect_target_export(&f.request).unwrap();
    let export_path = checker.stage().join("direct-proof-export.json");
    fs::write(&export_path, serde_json::to_vec(&proof_export).unwrap()).unwrap();

    let adm = checker.admitted().unwrap().clone();
    let non_proof_arts: Vec<Json> = adm
        .artifacts
        .iter()
        .filter(|(k, _)| *k != "Proof")
        .map(|(k, parts)| serde_json::json!([k, parts.to_wire()]))
        .collect();
    let libraries: Vec<&str> = adm.library_modules.iter().map(String::as_str).collect();
    let target_modules: Vec<Json> = f
        .request
        .modules
        .iter()
        .map(|m| {
            serde_json::json!({
                "module": m.module,
                "expectedSha256": m.expected_sha256,
                "role": m.role,
                "isModule": false,
            })
        })
        .collect();
    let base_audit_req = serde_json::json!({
        "mode": "target-audit",
        "sysroot": adm.prefix.to_string_lossy(),
        "artifacts": non_proof_arts,
        "foundation": adm.foundation_modules(),
        "libraries": libraries,
        "graph": &adm.graph,
        "axioms": &adm.axioms,
        "proofExportPath": export_path.to_string_lossy(),
        "target": {
            "modules": target_modules,
            "theoremModule": f.request.theorem_module,
            "theoremName": f.request.theorem_name,
            "expectedModule": f.request.expected_module,
            "expectedDeclaration": f.request.expected_declaration,
            "canonicalRoot": f.request.canonical_root,
            "subjectDeclaration": f.request.subject_declaration,
            "specificationDeclaration": f.request.specification_declaration,
            "allowSorryInProof": f.request.allow_sorry_in_proof,
            "bindings": &f.request.bindings,
        },
    });

    // 1. Direct `"target-audit"` JSON inventory negative controls.
    let valid_decl = serde_json::json!({
        "module": "Spec",
        "name": "Spec.specs",
        "kind": "def",
        "isPrivate": false,
    });
    for (label, mods_val, decls_val, expected_sub) in [
        (
            "only-mods",
            Some(serde_json::json!(["Spec"])),
            None,
            "missing specPreflightDecls in target-audit request",
        ),
        (
            "only-decls",
            None,
            Some(serde_json::json!([valid_decl])),
            "missing specPreflightMods in target-audit request",
        ),
        (
            "unpreflighted-mod",
            Some(serde_json::json!([])),
            Some(serde_json::json!([])),
            "unpreflighted specification module Spec",
        ),
        (
            "missing-public-decl",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec.ghostPublic",
                "kind": "def",
                "isPrivate": false,
            }])),
            "missing specification declaration Spec.ghostPublic in Spec",
        ),
        (
            "missing-private-decl",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec.ghostPriv",
                "kind": "def",
                "isPrivate": true,
            }])),
            "missing private specification declaration Spec.ghostPriv in Spec",
        ),
        (
            "invalid-encoded-name",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec..bad",
                "kind": "def",
                "isPrivate": false,
            }])),
            "invalid encoded specification declaration name Spec..bad",
        ),
        (
            "unescaped-hash-name",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec.#bad",
                "kind": "def",
                "isPrivate": false,
            }])),
            "invalid encoded specification declaration name Spec.#bad",
        ),
        (
            "unknown-decl-kind",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec.specs",
                "kind": "bogusKind",
                "isPrivate": false,
            }])),
            "unknown specification declaration kind bogusKind",
        ),
        (
            "optional-non-def",
            Some(serde_json::json!(["Spec"])),
            Some(serde_json::json!([{
                "module": "Spec",
                "name": "Spec.optThm",
                "kind": "theorem",
                "isPrivate": false,
                "isOptional": true,
            }])),
            "optional specification declaration Spec.optThm must have kind def",
        ),
    ] {
        let mut req = base_audit_req.clone();
        if let Some(m) = mods_val {
            req["specPreflightMods"] = m;
        }
        if let Some(d) = decls_val {
            req["specPreflightDecls"] = d;
        }
        let err = checker.invoke_inspector("target-audit", &req).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{label}: {err}");
        assert!(err.message.contains(expected_sub), "{label}: {err}");
    }

    // 2. E2E `inspect_target` negative control when `Spec.lean` violates
    //    `spec-preflight` (invalid source falls through `err.code == 1` to
    //    `resolveAuthoredSpecDefs`, which fails closed) AND when `Spec.lean`
    //    declares an extra item omitted from compiled `Spec.olean`.
    let spec_with_source = |path: PathBuf, sha: String| -> TargetAuditRequest {
        let mut req = f.request.clone();
        let m = req.modules.iter_mut().find(|m| m.module == "Spec").unwrap();
        m.source = path;
        m.expected_sha256 = sha;
        req
    };

    let spec_orig_src =
        fs::read_to_string(&f.request.modules.iter().find(|m| m.module == "Spec").unwrap().source)
            .unwrap();
    let (bad_path, bad_sha) = f
        .inner
        .write_input_lean(
            "SpecBadPreflight",
            "prelude\nimport Model\n#eval 1\n\
             def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        )
        .unwrap();
    let err_pf = checker.inspect_target(&spec_with_source(bad_path, bad_sha)).unwrap_err();
    assert_eq!((err_pf.code, err_pf.phase.as_str()), (1, "target-audit"), "{err_pf}");
    assert!(err_pf.message.contains("unpreflighted specification module Spec"), "{err_pf}");

    let (extra_path, extra_sha) = f
        .inner
        .write_input_lean(
            "SpecExtraDecl",
            &format!("{spec_orig_src}\ndef Spec.uncompiledGhost : Nat := 0\n"),
        )
        .unwrap();
    let err_extra = checker.inspect_target(&spec_with_source(extra_path, extra_sha)).unwrap_err();
    assert_eq!((err_extra.code, err_extra.phase.as_str()), (1, "target-audit"), "{err_extra}");
    assert!(
        err_extra
            .message
            .contains("missing specification declaration Spec.uncompiledGhost in Spec"),
        "{err_extra}"
    );

    // 3. `inspect_target` cache-miss per-closure preflight isolation: `Model`
    //    admits `Init.Data.BitVec.Basic` into `adm.library_modules`, so `(0#8)`
    //    parses only when `Spec` imports `Init.Data.BitVec.Basic`. Omitting
    //    that import from `Spec.lean` must fail `"spec-preflight"` and reach
    //    `"unpreflighted specification module Spec"` rather than inheriting
    //    `Model`/`Proof`'s library closure.
    let (unclosed_path, unclosed_sha) = f
        .inner
        .write_input_lean(
            "SpecUnclosedBv",
            "prelude\nimport Init.Prelude\ndef Spec.badBv : Nat := (0#8).toNat\n",
        )
        .unwrap();
    let err_closure =
        checker.inspect_target(&spec_with_source(unclosed_path, unclosed_sha)).unwrap_err();
    assert_eq!(
        (err_closure.code, err_closure.phase.as_str()),
        (1, "target-audit"),
        "{err_closure}"
    );
    assert!(
        err_closure.message.contains("unpreflighted specification module Spec"),
        "{err_closure}"
    );

    // 4. `inspect_target` cache-miss invalid module name (path-escape guard):
    //    a leading dot would turn `m.module.replace('.', "/")` into an
    //    absolute path outside `pf_dir`.
    let mut bad_mod_req = f.request.clone();
    bad_mod_req.modules.iter_mut().find(|m| m.module == "Spec").unwrap().module = ".Spec".into();
    let err_bad_mod = checker.inspect_target(&bad_mod_req).unwrap_err();
    assert_eq!(
        (err_bad_mod.code, err_bad_mod.phase.as_str()),
        (1, "target-input"),
        "{err_bad_mod}"
    );
    assert!(err_bad_mod.message.contains("invalid target module name .Spec"), "{err_bad_mod}");

    // 5. `inspect_target` cache-miss source digest tamper: mutating `Spec.lean`
    //    on disk without updating `expected_sha256` fails closed.
    let orig_spec_path =
        f.request.modules.iter().find(|m| m.module == "Spec").unwrap().source.clone();
    fs::write(
        &orig_spec_path,
        "prelude\nimport Model\ndef Spec.specs (p : BitVec 8) : Prop := True\n",
    )
    .unwrap();
    let err_tamper = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!((err_tamper.code, err_tamper.phase.as_str()), (1, "target-input"), "{err_tamper}");
    assert!(err_tamper.message.contains("source digest differs for Spec"), "{err_tamper}");
}
