// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `MirWp` non-backsliding and claim/proof rules for parameters, canaries,
//! and contract canaries.

use super::*;

fn expect_mir_wp_audit_policy_err(spec: &MirWpFixtureSpec, expected_substring: &str) {
    let fix = materialize_mir_wp(spec);
    let mut checker = fix.checker();
    let err = checker.run().unwrap_err();
    assert_eq!(err.code, 1, "expected exit code 1, got: {err}");
    assert_eq!(err.phase, "audit", "expected audit phase, got: {err}");
    assert!(checker.execution_began(), "expected Lean execution before audit failure: {err}");
    assert!(
        err.message.contains(expected_substring),
        "expected error containing {expected_substring:?}, got: {err}"
    );
}

/// Ensures Pass 1 `anneal-audit` discovers, compiles, and fails closed on
/// policy violations in decoupled `*Canaries.lean` modules even when neither
/// `Anneal.lean` nor any runtime umbrella imports them.
#[test]
fn rejects_decoupled_unimported_canary_module_violations() {
    // 0. Positive control: a clean standalone unimported canary module is
    // discovered, compiled, audited, and recorded in the audit graph.
    let fix_ok = materialize_mir_wp(&MirWpFixtureSpec::valid());
    fs::create_dir_all(fix_ok.root.join("theory/Anneal/Subsys")).unwrap();
    fs::write(
        fix_ok.root.join("theory/Anneal/Subsys/Canaries.lean"),
        b"prelude\nimport Init.NotationExtra\ntheorem unimported_ok : True := True.intro\n",
    )
    .unwrap();
    let mut checker_ok = fix_ok.checker();
    let report = checker_ok.run().expect("clean decoupled canary must pass");
    assert!(
        report["graph"]
            .as_object()
            .expect("audit report graph object")
            .contains_key("Anneal.Subsys.Canaries"),
        "clean decoupled canary must appear in Pass-1 audit graph"
    );

    // 1. Standalone unimported canary with forbidden `sorry` syntax fails
    // preflight before Lean compilation.
    let fix_sorry = materialize_mir_wp(&MirWpFixtureSpec::valid());
    fs::create_dir_all(fix_sorry.root.join("theory/Anneal/Subsys")).unwrap();
    fs::write(
        fix_sorry.root.join("theory/Anneal/Subsys/Canaries.lean"),
        b"prelude\nimport Init.NotationExtra\ntheorem unimported_bad : False := by sorry\n",
    )
    .unwrap();
    let mut checker_sorry = fix_sorry.checker();
    let err_sorry = checker_sorry.run().unwrap_err();
    assert_eq!(err_sorry.code, 1, "expected policy exit 1: {err_sorry}");
    assert_eq!(err_sorry.phase, "preflight", "expected preflight rejection: {err_sorry}");
    assert!(
        !checker_sorry.execution_began(),
        "preflight must fail before compilation: {err_sorry}"
    );
    assert!(
        err_sorry.message.contains("tacticSorry"),
        "expected diagnostic to cite disallowed tacticSorry syntax: {err_sorry}"
    );

    // 2. Standalone unimported canary using `sorryAx` passes preflight and
    // fails closed during compilation (`-DwarningAsError=true`).
    let fix_sorry_ax = materialize_mir_wp(&MirWpFixtureSpec::valid());
    fs::create_dir_all(fix_sorry_ax.root.join("theory/Anneal/Subsys")).unwrap();
    fs::write(
        fix_sorry_ax.root.join("theory/Anneal/Subsys/Canaries.lean"),
        b"prelude\nimport Init.NotationExtra\n\
          theorem unimported_sorry_ax : False := sorryAx False true\n",
    )
    .unwrap();
    let mut checker_sorry_ax = fix_sorry_ax.checker();
    let err_sorry_ax = checker_sorry_ax.run().unwrap_err();
    assert_eq!(err_sorry_ax.code, 2, "expected compile exit 2: {err_sorry_ax}");
    assert_eq!(
        err_sorry_ax.phase, "compile-Anneal.Subsys.Canaries",
        "expected compilation of unimported canary: {err_sorry_ax}"
    );
    assert!(checker_sorry_ax.execution_began(), "expected compilation to run: {err_sorry_ax}");
    assert!(
        err_sorry_ax.message.contains("declaration uses `sorry`"),
        "expected Lean sorry diagnostic: {err_sorry_ax}"
    );

    // 3. Even if a standalone unimported canary `.olean` is compiled without
    // `-DwarningAsError=true`, Phase-2 `"audit"` independently rejects
    // `sorryAx`.
    let stage = checker_ok.stage().to_path_buf();
    let src = stage.join("src/decoupled-canary-audit");
    let theory_lib = stage.join("theory-lib");
    compile_forged_module(
        &mut checker_ok,
        &src,
        &theory_lib,
        &[],
        "Anneal.Subsys.Canaries",
        "prelude\nimport Init.NotationExtra\n\
         theorem unimported_sorry_ax : False := sorryAx False true\n",
    );
    let err_audit = checker_ok
        .inspect(InspectorRequest::Audit {
            trusted: vec![
                "Trusted".to_string(),
                "Trusted.MirAst".to_string(),
                "Trusted.MirSemantics".to_string(),
            ],
            theory: vec![
                "Anneal.Wp".to_string(),
                "Anneal.MirWp".to_string(),
                "Anneal.MirWp.Canaries".to_string(),
                "Anneal.Subsys.Canaries".to_string(),
            ],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                ("Trusted.MirAst".to_string(), TrustTier::Candidate(CandidateFeature::MirAst)),
                (
                    "Trusted.MirSemantics".to_string(),
                    TrustTier::Candidate(CandidateFeature::MirSemantics),
                ),
            ]),
        })
        .unwrap_err();
    assert_eq!(err_audit.code, 1, "expected policy exit 1: {err_audit}");
    assert_eq!(err_audit.phase, "audit", "expected Phase-2 audit rejection: {err_audit}");
    assert!(
        err_audit.message.contains("sorryAx"),
        "expected diagnostic to cite disallowed axiom sorryAx: {err_audit}"
    );
}

#[path = "pass1_mir_wp_gates/canary_claims.rs"]
mod canary_claims;
#[path = "pass1_mir_wp_gates/non_backsliding.rs"]
mod non_backsliding;
#[path = "pass1_mir_wp_gates/param_claims.rs"]
mod param_claims;
