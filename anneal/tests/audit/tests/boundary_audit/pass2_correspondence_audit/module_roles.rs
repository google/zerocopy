// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `classifyCorrModules` module-role and trust-tier rejections.

use super::*;

/// Runs sections 2a through 2d and returns the checker.
pub(super) fn rejects_module_role_violations(
    mut checker: Checker,
    search: Vec<PathBuf>,
) -> Checker {
    // 2a. `classifyCorrModules`: overlapping module role.
    let err_overlap = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Trusted".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert!(
        err_overlap.message.contains("overlapping module role for Trusted"),
        "unexpected overlap error: {err_overlap}"
    );

    // 2b. `classifyCorrModules`: missing trust tier for Trusted module.
    let err_missing_tier = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            module_tiers: BTreeMap::new(),
        })
        .unwrap_err();
    assert!(
        err_missing_tier.message.contains("missing trust tier for Trusted module Trusted"),
        "unexpected missing-tier error: {err_missing_tier}"
    );

    // 2c. `classifyCorrModules`: trust tier declared for non-Trusted module.
    let err_non_trusted_tier = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                ("Miri.Child".to_string(), TrustTier::Vetted),
            ]),
        })
        .unwrap_err();
    assert!(
        err_non_trusted_tier
            .message
            .contains("trust tier declared for non-Trusted module Miri.Child"),
        "unexpected non-trusted-tier error: {err_non_trusted_tier}"
    );

    // 2d. `classifyCorrModules`: foreign module in correspondence environment
    // (`Miri.Parent` imports unlisted `Miri.Child`).
    let err_foreign = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.Parent".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert!(
        err_foreign.message.contains("foreign module Miri.Child in correspondence environment"),
        "unexpected foreign-module error: {err_foreign}"
    );
    checker
}

#[test]
fn rejects_cross_role_duplicate_and_tier_edge_cases() {
    let fix = TempFixture::new(None);
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();

    let lib = checker.stage().join("lib");
    let aux_src = checker.stage().join("src/role-edge");
    let aux_path = env::join_paths([&lib]).unwrap();
    let compile = |chk: &mut Checker, module: &str, body: &str| {
        let rel = module.replace('.', "/");
        let src = aux_src.join(format!("{rel}.lean"));
        let out = lib.join(format!("{rel}.olean"));
        fs::create_dir_all(src.parent().unwrap()).unwrap();
        fs::create_dir_all(out.parent().unwrap()).unwrap();
        fs::write(&src, body).unwrap();
        let flags = ["-j1", "-M2048", "-t0", "-R"];
        let mut args: Vec<String> = flags.into_iter().map(str::to_string).collect();
        args.extend([
            aux_src.to_string_lossy().into_owned(),
            "-o".to_string(),
            out.to_string_lossy().into_owned(),
            src.to_string_lossy().into_owned(),
        ]);
        chk.process_with_path(&format!("compile-{module}"), &args, Some(&aux_path)).unwrap();
    };
    compile(
        &mut checker,
        "Trusted.Cand",
        "prelude\nimport Init.Core\nnamespace Trusted.Cand\ndef h : Nat := 1\nend Trusted.Cand\n",
    );
    compile(
        &mut checker,
        "Anneal.T",
        "prelude\nimport Init.Core\nnamespace Anneal.T\ndef t : Nat := 2\nend Anneal.T\n",
    );
    compile(
        &mut checker,
        "Anneal.P",
        "prelude\nimport Init.Core\nimport Anneal.T\n\
         namespace Anneal.P\ndef p : Nat := Anneal.T.t\nend Anneal.P\n",
    );
    compile(
        &mut checker,
        "Miri.M",
        "prelude\nimport Init.Core\nnamespace Miri.M\ndef m : Nat := 3\nend Miri.M\n",
    );

    let search = vec![lib];
    let mut check_err = |tr: &[&str],
                         ctr: &[&str],
                         th: &[&str],
                         cth: &[&str],
                         vm: &[&str],
                         tiers: &[(&str, TrustTier)],
                         substr: &str| {
        let err = checker
            .inspect(InspectorRequest::CorrespondenceAudit {
                search_path: search.clone(),
                trusted: tr.iter().map(|s| (*s).to_string()).collect(),
                corr_trusted: ctr.iter().map(|s| (*s).to_string()).collect(),
                theory: th.iter().map(|s| (*s).to_string()).collect(),
                corr_theory: cth.iter().map(|s| (*s).to_string()).collect(),
                vendor_miri: vm.iter().map(|s| (*s).to_string()).collect(),
                module_tiers: tiers.iter().map(|(k, v)| ((*k).to_string(), *v)).collect(),
            })
            .unwrap_err();
        assert_eq!(err.code, 1, "unexpected code for {substr}: {err}");
        assert_eq!(err.phase, "correspondence-audit", "unexpected phase for {substr}: {err}");
        assert!(err.message.contains(substr), "expected {substr:?}, got: {err}");
    };

    let tv = [("Trusted", TrustTier::Vetted)];
    let tcv = [("Trusted", TrustTier::Vetted), ("Trusted.Cand", TrustTier::Vetted)];
    let tav = [("Trusted", TrustTier::Vetted), ("Anneal.T", TrustTier::Vetted)];
    let tuv = [("Trusted", TrustTier::Vetted), ("Unlisted.Mod", TrustTier::Vetted)];
    let tiv = [("Trusted", TrustTier::Vetted), ("Init.Core", TrustTier::Vetted)];

    // Overlapping role pairs, duplicates, and foundation/sysroot clashes.
    let ov = "overlapping module role for";
    check_err(&["Trusted"], &["Trusted"], &[], &[], &[], &tv, &format!("{ov} Trusted"));
    check_err(&["Trusted"], &[], &["Trusted"], &[], &[], &tv, &format!("{ov} Trusted"));
    check_err(
        &["Trusted"],
        &["Trusted.Cand"],
        &[],
        &["Trusted.Cand"],
        &[],
        &tcv,
        &format!("{ov} Trusted.Cand"),
    );
    check_err(&["Trusted"], &[], &["Anneal.T"], &["Anneal.T"], &[], &tv, &format!("{ov} Anneal.T"));
    check_err(&["Trusted"], &[], &["Anneal.T"], &[], &["Anneal.T"], &tv, &format!("{ov} Anneal.T"));
    check_err(&["Trusted"], &[], &[], &["Anneal.T"], &["Anneal.T"], &tv, &format!("{ov} Anneal.T"));
    check_err(&["Trusted", "Trusted"], &[], &[], &[], &[], &tv, &format!("{ov} Trusted"));
    check_err(&["Trusted"], &[], &[], &[], &["Miri.M", "Miri.M"], &tv, &format!("{ov} Miri.M"));
    check_err(&["Trusted", "Init.Core"], &[], &[], &[], &[], &tiv, &format!("{ov} Init.Core"));
    check_err(&["Trusted"], &[], &[], &[], &["Std"], &tv, &format!("{ov} Std"));

    // Missing tier for corr_trusted module.
    check_err(
        &["Trusted"],
        &["Trusted.Cand"],
        &[],
        &[],
        &[],
        &tv,
        "missing trust tier for Trusted module Trusted.Cand",
    );

    // Tiers for theory, corr_theory, unlisted, and empty-trusted roles.
    let nt = "trust tier declared for non-Trusted module";
    check_err(&["Trusted"], &[], &["Anneal.T"], &[], &[], &tav, &format!("{nt} Anneal.T"));
    check_err(&["Trusted"], &[], &[], &["Anneal.T"], &[], &tav, &format!("{nt} Anneal.T"));
    check_err(&["Trusted"], &[], &[], &[], &[], &tuv, &format!("{nt} Unlisted.Mod"));
    check_err(&[], &[], &["Anneal.T"], &[], &["Miri.M"], &tv, &format!("{nt} Trusted"));

    // Foreign non-Miri dependency (`Anneal.P` imports unlisted `Anneal.T`).
    check_err(
        &["Trusted"],
        &[],
        &["Anneal.P"],
        &[],
        &[],
        &tv,
        "foreign module Anneal.T in correspondence environment",
    );
}
