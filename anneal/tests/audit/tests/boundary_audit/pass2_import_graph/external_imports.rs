// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! External-origin and foreign header imports in Pass 2 correspondence
//! modules.

use super::*;

/// Verifies every external-origin branch of `CorrOrigin.importViolation?`
/// (`.vendorMiri -> .repo`, `.sysrootFoundation -> .vendorMiri/.repo`,
/// `.foundation -> .vendorMiri/.repo`) and `checkHeaderImports`'s defensive
/// `"foreign import"` rejection with policy exit code `1`.
#[test]
fn rejects_external_origin_header_imports_and_foreign_imports() {
    let fix = TempFixture::new(None);
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();

    let stage = checker.stage().to_path_buf();
    let trusted_lib = stage.join("lib");
    let ext_src = stage.join("src/ext-imp");
    let ext_path = env::join_paths([&trusted_lib]).unwrap();

    let compile_ext = |chk: &mut Checker, module: &str, body: &str| {
        let rel = module.replace('.', "/");
        let src = ext_src.join(format!("{rel}.lean"));
        fs::create_dir_all(src.parent().unwrap()).unwrap();
        fs::write(&src, body).unwrap();
        let out = trusted_lib.join(format!("{rel}.olean"));
        fs::create_dir_all(out.parent().unwrap()).unwrap();
        chk.process_with_path(
            &format!("compile-{module}"),
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "-R".to_string(),
                ext_src.to_string_lossy().into_owned(),
                "-o".to_string(),
                out.to_string_lossy().into_owned(),
                src.to_string_lossy().into_owned(),
            ],
            Some(&ext_path),
        )
        .unwrap();
    };

    compile_ext(
        &mut checker,
        "Miri.Child",
        "prelude\nimport Init.Core\nnamespace Miri.Child\ndef c : Nat := 1\nend Miri.Child\n",
    );
    compile_ext(
        &mut checker,
        "Miri.ImpTrusted",
        "prelude\nimport Init.Core\nimport Trusted\nnamespace Miri.ImpTrusted\ndef x : Nat := 0\nend Miri.ImpTrusted\n",
    );
    compile_ext(
        &mut checker,
        "FakeSysrootMiri",
        "prelude\nimport Init.Core\nimport Miri.Child\nnamespace FakeSysrootMiri\ndef x : Nat := 0\nend FakeSysrootMiri\n",
    );
    compile_ext(
        &mut checker,
        "Miri.UsesFakeSysrootMiri",
        "prelude\nimport Init.Core\nimport FakeSysrootMiri\nnamespace Miri.UsesFakeSysrootMiri\ndef x : Nat := 0\nend Miri.UsesFakeSysrootMiri\n",
    );
    compile_ext(
        &mut checker,
        "FakeSysrootRepo",
        "prelude\nimport Init.Core\nimport Trusted\nnamespace FakeSysrootRepo\ndef x : Nat := 0\nend FakeSysrootRepo\n",
    );
    compile_ext(
        &mut checker,
        "Miri.UsesFakeSysrootRepo",
        "prelude\nimport Init.Core\nimport FakeSysrootRepo\nnamespace Miri.UsesFakeSysrootRepo\ndef x : Nat := 0\nend Miri.UsesFakeSysrootRepo\n",
    );
    compile_ext(
        &mut checker,
        "FakeFoundMiri",
        "prelude\nimport Init.Core\nimport Miri.Child\nnamespace FakeFoundMiri\ndef x : Nat := 0\nend FakeFoundMiri\n",
    );
    compile_ext(
        &mut checker,
        "FakeFoundRepo",
        "prelude\nimport Init.Core\nimport Trusted\nnamespace FakeFoundRepo\ndef x : Nat := 0\nend FakeFoundRepo\n",
    );

    let search = vec![trusted_lib.clone()];

    // 1. `.vendorMiri` importing `.repo` (`Trusted`).
    let err_miri_repo = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.ImpTrusted".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(err_miri_repo.code, 1);
    assert!(
        err_miri_repo.message.contains("vendor Miri module Miri.ImpTrusted cannot import Trusted"),
        "unexpected vendor->repo error: {err_miri_repo}"
    );

    // 2. `.sysrootFoundation` importing `.vendorMiri`.
    checker
        .set_sysroot_foundation_for_test(vec![
            "FakeSysrootMiri".to_string(),
            "FakeSysrootRepo".to_string(),
        ])
        .unwrap();
    let err_sys_miri = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string(), "Miri.UsesFakeSysrootMiri".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(err_sys_miri.code, 1);
    assert!(
        err_sys_miri.message.contains("sysroot module FakeSysrootMiri cannot import Miri.Child"),
        "unexpected sysroot->vendor error: {err_sys_miri}"
    );

    // 3. `.sysrootFoundation` importing `.repo` (`Trusted`).
    let err_sys_repo = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.UsesFakeSysrootRepo".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(err_sys_repo.code, 1);
    assert!(
        err_sys_repo.message.contains("sysroot module FakeSysrootRepo cannot import Trusted"),
        "unexpected sysroot->repo error: {err_sys_repo}"
    );

    // 4. `.foundation` importing `.vendorMiri`.
    checker
        .admitted_mut()
        .unwrap()
        .foundation_graph
        .insert("FakeFoundMiri".to_string(), Vec::new());
    let err_found_miri = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(err_found_miri.code, 1);
    assert!(
        err_found_miri.message.contains("foundation module FakeFoundMiri cannot import Miri.Child"),
        "unexpected foundation->vendor error: {err_found_miri}"
    );
    checker.admitted_mut().unwrap().foundation_graph.remove("FakeFoundMiri");

    // 5. `.foundation` importing `.repo` (`Trusted`).
    checker
        .admitted_mut()
        .unwrap()
        .foundation_graph
        .insert("FakeFoundRepo".to_string(), Vec::new());
    let err_found_repo = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search,
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(err_found_repo.code, 1);
    assert!(
        err_found_repo.message.contains("foundation module FakeFoundRepo cannot import Trusted"),
        "unexpected foundation->repo error: {err_found_repo}"
    );

    // 6. `checkHeaderImports` defensive `"foreign import"` rejection on a
    // `ModuleData` whose header imports a module absent from `roles`.
    let inspector_path = checker.admitted().unwrap().inspector.clone();
    let tb_lib = stage.join("tb-lib");
    fs::create_dir_all(&tb_lib).unwrap();
    let tb_olean = tb_lib.join("TrustedBoundary.olean");
    checker
        .process(
            "compile-TrustedBoundary",
            &[
                "-j1".to_string(),
                "-M4096".to_string(),
                "-t0".to_string(),
                "-R".to_string(),
                inspector_path.parent().unwrap().to_string_lossy().into_owned(),
                "-o".to_string(),
                tb_olean.to_string_lossy().into_owned(),
                inspector_path.to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
    let driver = stage.join("check_foreign_import.lean");
    fs::write(
        &driver,
        "import TrustedBoundary\n\
         open TrustedBoundary\n\
         #eval show IO Unit from do\n\
           let roles : Std.HashMap Lean.Name RepoOrigin := {}\n\
           let md : Lean.ModuleData := {\n\
             isModule := false\n\
             imports := #[{ module := `Unlisted.Ghost }]\n\
             constNames := #[]\n\
             constants := #[]\n\
             extraConstNames := #[]\n\
             entries := #[]\n\
           }\n\
           checkHeaderImports roles `Trusted.Forged (.repo (.trusted .vetted)) \
             md RepoOrigin.importViolation?\n",
    )
    .unwrap();
    let tb_path = env::join_paths([&tb_lib]).unwrap();
    let err_foreign_imp = checker
        .process_with_path(
            "check-foreign-import",
            &["-j1".to_string(), "-M4096".to_string(), driver.to_string_lossy().into_owned()],
            Some(&tb_path),
        )
        .unwrap_err();
    assert!(
        err_foreign_imp.message.contains("policy:foreign import Unlisted.Ghost in Trusted.Forged"),
        "expected checkHeaderImports foreign-import rejection, got: {err_foreign_imp}"
    );

    // 7. `requireClaimProof` rejects an empty `reqConsts` list at runtime
    // with policy exit code `1`.
    let driver_req = stage.join("check_empty_req_consts.lean");
    fs::write(
        &driver_req,
        "import TrustedBoundary\n\
         open TrustedBoundary\n\
         #eval show IO Unit from do\n\
           let env ← Lean.mkEmptyEnvironment\n\
           let locals : Std.HashMap Lean.Name Lean.ConstantInfo := {}\n\
           requireClaimProof env locals `Trusted.Correspondence \
             `Anneal.MirCorrespondenceProof `Trusted.Correspondence.EmptyReq \
             none `Anneal.MirCorrespondenceProof.empty_req []\n",
    )
    .unwrap();
    let err_empty_req = checker
        .process_with_path(
            "check-empty-req-consts",
            &["-j1".to_string(), "-M4096".to_string(), driver_req.to_string_lossy().into_owned()],
            Some(&tb_path),
        )
        .unwrap_err();
    assert!(
        err_empty_req.message.contains(
            "policy:claim Trusted.Correspondence.EmptyReq requires a non-empty required-constants list"
        ),
        "expected requireClaimProof empty reqConsts rejection, got: {err_empty_req}"
    );
}
