// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass 2 import and origin isolation from `theory/`, and forged trusted
//! and correspondence declarations.

use super::*;

/// Pins end-to-end Pass 2 `baseSources` forwarding across
/// [`Checker::run_correspondence_with_closure`] and
/// `preflight_and_order_modules`:
/// - a `vetted` Pass 2 module importing a `vetted` Pass 1 base module passes
///   Pass 2 `"preflight"`, `"correspondence-preflight"`, and sandboxed
///   compilation into `lib/` before failing later in `"correspondence-audit"`
///   on the synthetic empty Miri closure; and
/// - a `vetted` Pass 2 module importing a `candidate:*` Pass 1 base module is
///   rejected in phase `"preflight"` before Pass 2 compilation.
#[test]
fn preflights_pass2_vetted_imports_against_authenticated_pass1_base_sources() {
    let setup_pass1 = |corr_import: &str| {
        let fix = TempFixture::new(None);
        fs::create_dir_all(fix.root.join("trusted/lean/Trusted")).unwrap();
        fs::write(
            fix.root.join("trusted/lean/Trusted/VettedBase.lean"),
            b"-- anneal-trust-tier: vetted\n\
              prelude\nimport Init.Core\n\
              namespace Trusted.VettedBase\n\
              def ok : Nat := 1\n\
              end Trusted.VettedBase\n",
        )
        .unwrap();
        fs::write(
            fix.root.join("trusted/lean/Trusted/CandBase.lean"),
            b"-- anneal-trust-tier: candidate:mir_semantics\n\
              prelude\nimport Init.Core\n\
              namespace Trusted.CandBase\n\
              def cand : Nat := 2\n\
              end Trusted.CandBase\n",
        )
        .unwrap();
        let mut checker = fix.checker();
        checker.set_require_mir_wp(false);
        checker.run().unwrap();

        let vendor_dir = fix.root.join("synthetic-miri");
        fs::create_dir_all(&vendor_dir).unwrap();
        let corr_trusted = fix.root.join("trusted/correspondence/Trusted/Correspondence.lean");
        let corr_proof = fix.root.join("correspondence/Anneal/MirCorrespondenceProof.lean");
        fs::create_dir_all(corr_trusted.parent().unwrap()).unwrap();
        fs::create_dir_all(corr_proof.parent().unwrap()).unwrap();
        fs::write(
            &corr_trusted,
            format!(
                "-- anneal-trust-tier: vetted\n\
                 prelude\nimport Init.Core\nimport {corr_import}\n\
                 namespace Trusted.Correspondence\n\
                 def corrOk : Nat := 0\n\
                 end Trusted.Correspondence\n"
            ),
        )
        .unwrap();
        fs::write(
            &corr_proof,
            "prelude\nimport Init.Core\nimport Trusted.Correspondence\n\
             namespace Anneal.MirCorrespondenceProof\n\
             def proofOk : Nat := Trusted.Correspondence.corrOk\n\
             end Anneal.MirCorrespondenceProof\n",
        )
        .unwrap();
        let base_tiers = BTreeMap::from([
            ("Trusted".to_string(), TrustTier::Vetted),
            ("Trusted.VettedBase".to_string(), TrustTier::Vetted),
            ("Trusted.CandBase".to_string(), TrustTier::Candidate(CandidateFeature::MirSemantics)),
        ]);
        (fix, checker, vendor_dir, base_tiers)
    };

    // Case 1: `vetted` Pass 2 importing `vetted` Pass 1 base module passes
    // `"preflight"` and `"correspondence-preflight"` and compiles Pass 2.
    let (_fix_ok, mut checker_ok, vendor_ok, base_tiers_ok) = setup_pass1("Trusted.VettedBase");
    let err_ok = checker_ok
        .run_correspondence_with_closure(
            &base_tiers_ok,
            &vendor_ok,
            "synthetic-commit",
            &[],
            &BTreeMap::new(),
        )
        .unwrap_err();
    assert_eq!(err_ok.code, 1, "unexpected error: {err_ok}");
    assert_eq!(
        err_ok.phase, "correspondence-audit",
        "vetted -> vetted Pass 2 import must clear preflight and compile: {err_ok}"
    );
    assert!(
        checker_ok.stage().join("lib/Trusted/Correspondence.olean").exists(),
        "Pass 2 Trusted.Correspondence must compile when importing vetted Pass 1 module"
    );
    assert!(
        checker_ok.stage().join("theory-lib/Anneal/MirCorrespondenceProof.olean").exists(),
        "Pass 2 Anneal.MirCorrespondenceProof must compile after preflight passes"
    );

    // Case 2: `vetted` Pass 2 importing `candidate` Pass 1 base module fails in
    // phase `"preflight"` before Pass 2 compilation.
    let (_fix_bad, mut checker_bad, vendor_bad, base_tiers_bad) = setup_pass1("Trusted.CandBase");
    let err_bad = checker_bad
        .run_correspondence_with_closure(
            &base_tiers_bad,
            &vendor_bad,
            "synthetic-commit",
            &[],
            &BTreeMap::new(),
        )
        .unwrap_err();
    assert_eq!(err_bad.code, 1, "unexpected error: {err_bad}");
    assert_eq!(err_bad.phase, "preflight", "expected preflight failure: {err_bad}");
    assert!(
        err_bad.message.contains(
            "vetted module Trusted.Correspondence cannot import candidate:mir_semantics module Trusted.CandBase"
        ),
        "unexpected error: {err_bad}"
    );
    assert!(
        !checker_bad.stage().join("lib/Trusted/Correspondence.olean").exists(),
        "Pass 2 Trusted.Correspondence must not compile on vetted -> candidate import"
    );
}

#[path = "pass2_module_isolation/correspondence.rs"]
mod correspondence;
#[path = "pass2_module_isolation/trusted_theory.rs"]
mod trusted_theory;
