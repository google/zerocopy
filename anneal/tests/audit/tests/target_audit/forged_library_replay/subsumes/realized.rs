// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Realized foundation theorems defining-module role checks via
//! `subsumesInfo`.

use crate::{Fixture, PROOF, reject_inspected, run_lean_script};

pub(in super::super) fn realized_foundation_theorem_uses_defining_module_role() {
    // 7. Realizing a `.foundation` theorem (`flip.eq_1`) inside a `.source`
    //    `.olean` via `subsumesInfo` derives `storedOrigin` from the actual
    //    defining module (`storedRoleMap`): `Expected` referencing
    //    `Spec.specs` (`TargetRole::Specification`, allowed for `Expected`)
    //    succeeds and kernel-checks both alternates, whereas `Model`
    //    referencing `Spec.specs` (`TargetRole::Model` cannot depend on
    //    `Specification`) fails closed with `"target authority violation"`.
    let forge_flip_sub = |checker: &mut anneal_audit::Checker,
                          label: &str,
                          target_mod: &str,
                          target_olean: &std::path::Path| {
        let prefix = checker.admitted().unwrap().prefix.clone();
        let spec_olean = checker.stage().join("lib/Spec.olean");
        let script = checker.stage().join(format!("{label}.lean"));
        run_lean_script(
            checker,
            label,
            &script,
            &format!(
                "import Lean\n\
                 open Lean in\n\
                 def main : IO Unit := do\n  \
                   initSearchPath (System.FilePath.mk {:?})\n  \
                   let env ← importModules #[{{ module := `Init.Core }}] {{}} \
                     (trustLevel := 0) (plugins := #[]) (loadExts := false) \
                     (level := .private)\n  \
                   let some (.thmInfo flipTv) := env.checked.get.find? `flip.eq_1 \
                     | throw (IO.userError \"missing flip.eq_1\")\n  \
                   let (specData, _) ← readModuleData (System.FilePath.mk {:?})\n  \
                   let some specCi := specData.constants.find? (·.name == `Spec.specs) \
                     | throw (IO.userError \"missing Spec.specs\")\n  \
                   let p := System.FilePath.mk {:?}\n  \
                   let (modData, _) ← readModuleData p\n  \
                   let wrapped := Expr.letE `_spec specCi.type \
                     (.const `Spec.specs []) flipTv.value false\n  \
                   let forged : ConstantInfo := .thmInfo {{ flipTv with value := wrapped }}\n  \
                   saveModuleData p `{target_mod} {{ modData with\n    \
                     constNames := modData.constNames.push `flip.eq_1,\n    \
                     constants := modData.constants.push forged }}\n",
                prefix.to_string_lossy(),
                spec_olean.to_string_lossy(),
                target_olean.to_string_lossy()
            ),
        );
    };
    let f_src_sub = Fixture::new(PROOF);
    let mut c_src_sub = f_src_sub.accepted_checker();
    let expected_olean = c_src_sub.stage().join("lib/Expected.olean");
    forge_flip_sub(
        &mut c_src_sub,
        "forge-expected-subsumes-foundation",
        "Expected",
        &expected_olean,
    );
    let src_sub_ok = c_src_sub
        .inspect(anneal_audit::InspectorRequest::TargetAudit {
            request: f_src_sub.request.clone(),
        })
        .unwrap();
    assert_eq!(src_sub_ok["replay"], true, "{src_sub_ok}");
    assert_eq!(src_sub_ok["exactType"], true, "{src_sub_ok}");
    assert!(
        src_sub_ok["checkedAlternateProofs"].as_u64().unwrap_or(0) >= 2,
        "expected alternate proof checks for realized flip.eq_1: {src_sub_ok}"
    );

    let f_model_sub = Fixture::new(PROOF);
    let mut c_model_sub = f_model_sub.accepted_checker();
    let model_olean_for_sub = c_model_sub.stage().join("lib/Model.olean");
    forge_flip_sub(
        &mut c_model_sub,
        "forge-model-subsumes-foundation",
        "Model",
        &model_olean_for_sub,
    );
    reject_inspected(
        &mut c_model_sub,
        f_model_sub.request.clone(),
        "target authority violation flip.eq_1 references Spec.specs",
    );
}
