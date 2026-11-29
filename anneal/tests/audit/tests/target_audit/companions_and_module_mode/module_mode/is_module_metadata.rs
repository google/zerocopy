// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Forged `isModule` artifact and missing expectation boundary checks.

use std::collections::BTreeMap;

use anneal_audit::ModuleArtifacts;

use super::*;

pub(super) fn check_is_module_expectations(mod_f: &Fixture, checker: &mut cargo_anneal::Checker) {
    // 6. Forged `isModule = false` `.olean` when `"isModule": true` is expected
    //    fails pre-import `"target-audit"` with
    //    `"non-module artifact mismatch"`.
    //    6a pairs the forged non-module `Spec.olean` with header-chained
    //    88-byte synthetic `.olean.server` & `.olean.private` companions so
    //    disabling the pre-import `expected && !actual` check in
    //    `validateTargetArtifactPreImport` either falls through to part-count
    //    rejection or aborts in `CompactedRegion.read` (exit code 2) rather
    //    than matching the post-import message; 6b also checks the 1-part case.
    let mut forged_checker = mod_f.cargo_checker();
    forged_checker.run_target(&mod_f.request).unwrap();
    let nonmod_spec_src = "prelude\nimport Model\n\
        def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n";
    let nonmod_spec_path = forged_checker.stage().join("NonModSpec.lean");
    fs::write(&nonmod_spec_path, nonmod_spec_src).unwrap();
    let hdr_json =
        forged_checker.inspect_headers(&[("Spec".into(), nonmod_spec_path.clone())]).unwrap();
    let hdrs: cargo_anneal::PreflightResult = serde_json::from_value(hdr_json).unwrap();
    forged_checker
        .compile_lean_module(
            "Spec",
            &nonmod_spec_path,
            hdrs.headers[0].imports.clone(),
            false,
            "lib",
            false,
            true,
        )
        .unwrap();
    let nonmod_olean = forged_checker
        .stage()
        .join("lib/Spec.olean")
        .to_string_lossy()
        .into_owned();
    let (forged_srv, forged_prv) =
        craft_chained_olean_companions(forged_checker.stage(), &nonmod_olean, "NonModSpec");
    let mut nonmod_chained = BTreeMap::new();
    nonmod_chained.insert("olean", nonmod_olean.clone());
    nonmod_chained.insert("olean.server", forged_srv);
    nonmod_chained.insert("olean.private", forged_prv);
    forged_checker.admitted_mut().unwrap().artifacts.insert(
        "Spec".into(),
        ModuleArtifacts::from_available(&nonmod_chained, "fixture", || "missing".into()).unwrap(),
    );
    let err = forged_checker.inspect_target(&mod_f.request).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(err.message.contains("non-module artifact mismatch in Spec"), "{err}");

    let mut nonmod_avail = BTreeMap::new();
    nonmod_avail.insert("olean", nonmod_olean);
    forged_checker.admitted_mut().unwrap().artifacts.insert(
        "Spec".into(),
        ModuleArtifacts::from_available(&nonmod_avail, "fixture", || "missing".into()).unwrap(),
    );
    let err = forged_checker.inspect_target(&mod_f.request).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(err.message.contains("non-module artifact mismatch in Spec"), "{err}");

    // 7. Missing `"isModule"` expectation on raw `"target-export"` request
    //    fails closed.
    let mut raw_modes = BTreeMap::new();
    for m in &mod_f.request.modules {
        if m.module != "Spec" {
            raw_modes.insert(m.module.clone(), true);
        }
    }
    let err = checker.inspect_target_with_modes(&mod_f.request, &raw_modes).unwrap_err();
    assert_eq!(err.phase, "target-audit", "{err}");
    assert!(err.message.contains("missing isModule expectation for Spec"), "{err}");
}
