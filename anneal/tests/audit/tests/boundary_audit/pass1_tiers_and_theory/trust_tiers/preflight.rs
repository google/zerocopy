// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Syntactic `"preflight"` tier-isolation and `base_trusted_sources`
//! checks.

use super::*;

/// Verifies syntactic `"preflight"` tier isolation across direct and
/// staged `base_trusted_sources` inputs.
pub(super) fn check_preflight_tier_isolation() {
    // 1a. A vetted module (`Trusted.lean`) importing and referencing a
    // candidate constant in `Trusted/Cand.lean` is rejected during
    // `"preflight"` before compilation starts.
    let mut f_contam = TempFixture::new(Some(&format!(
        "{HEADER}import Trusted.Cand\nnamespace Trusted\ndef badVetted : Prop := candHelper\nend Trusted\n"
    )));
    fs::create_dir_all(f_contam.root.join("trusted/lean/Trusted")).unwrap();
    fs::write(
        f_contam.root.join("trusted/lean/Trusted/Cand.lean"),
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\nnamespace Trusted\ndef candHelper : Prop := True\nend Trusted\n",
    )
    .unwrap();
    let err_contam = f_contam.check_expected(Some(1), Some("preflight"), Some(false)).unwrap_err();
    assert!(
        err_contam.message.contains(
            "vetted module Trusted cannot import candidate:mir_semantics module Trusted.Cand"
        ),
        "unexpected error: {err_contam}"
    );

    // 1b. Even a declaration-free `vetted` umbrella `Trusted.lean` importing a
    // `candidate:<feature>` module is rejected during `"preflight"` before
    // compilation starts.
    let mut f_decl_free = TempFixture::new(Some(&format!("{HEADER}import Trusted.Cand\n")));
    fs::create_dir_all(f_decl_free.root.join("trusted/lean/Trusted")).unwrap();
    fs::write(
        f_decl_free.root.join("trusted/lean/Trusted/Cand.lean"),
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\nnamespace Trusted\ndef candHelper : Prop := True\nend Trusted\n",
    )
    .unwrap();
    let err_decl_free =
        f_decl_free.check_expected(Some(1), Some("preflight"), Some(false)).unwrap_err();
    assert!(
        err_decl_free.message.contains(
            "vetted module Trusted cannot import candidate:mir_semantics module Trusted.Cand"
        ),
        "unexpected error: {err_decl_free}"
    );

    // 1c. Direct Lean `"preflight"` sensitivity check (independent of Rust's
    // `check_preflight_tier_imports` in `preflight_and_order_modules`): calling
    // `InspectorRequest::Preflight` directly rejects declaration-free
    // `vetted -> candidate` and `vetted -> theory` imports inside
    // `TrustedBoundary.lean`'s `checkPreflightTierImports`.
    let mut checker_lean_pf = f_decl_free.checker();
    checker_lean_pf.tool_admission().unwrap();
    let lean_pf_trusted = checker_lean_pf.stage().join("pf-trusted.lean");
    let lean_pf_cand = checker_lean_pf.stage().join("pf-cand.lean");
    fs::write(&lean_pf_trusted, format!("{HEADER}import Trusted.Cand\n")).unwrap();
    fs::write(
        &lean_pf_cand,
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\n",
    )
    .unwrap();
    let err_lean_pf = checker_lean_pf
        .inspect(InspectorRequest::Preflight {
            sources: vec![
                ("Trusted".to_string(), lean_pf_trusted),
                ("Trusted.Cand".to_string(), lean_pf_cand),
            ],
            base_trusted_sources: Vec::new(),
            allow_local_semireducible: false,
        })
        .unwrap_err();
    assert_eq!(err_lean_pf.code, 1, "unexpected code: {err_lean_pf}");
    assert_eq!(err_lean_pf.phase, "preflight", "unexpected phase: {err_lean_pf}");
    assert!(
        err_lean_pf.message.contains(
            "vetted module Trusted cannot import candidate:mir_semantics module Trusted.Cand"
        ),
        "unexpected Lean preflight error: {err_lean_pf}"
    );

    let lean_pf_trusted_theory = checker_lean_pf.stage().join("pf-trusted-theory.lean");
    let lean_pf_theory = checker_lean_pf.stage().join("pf-theory.lean");
    fs::write(&lean_pf_trusted_theory, format!("{HEADER}import Anneal.Helper\n")).unwrap();
    fs::write(&lean_pf_theory, b"prelude\nimport Init.NotationExtra\n").unwrap();
    let err_lean_pf_theory = checker_lean_pf
        .inspect(InspectorRequest::Preflight {
            sources: vec![
                ("Trusted".to_string(), lean_pf_trusted_theory),
                ("Anneal.Helper".to_string(), lean_pf_theory),
            ],
            base_trusted_sources: Vec::new(),
            allow_local_semireducible: false,
        })
        .unwrap_err();
    assert_eq!(err_lean_pf_theory.code, 1, "unexpected theory code: {err_lean_pf_theory}");
    assert_eq!(err_lean_pf_theory.phase, "preflight", "unexpected phase: {err_lean_pf_theory}");
    assert!(
        err_lean_pf_theory
            .message
            .contains("vetted module Trusted cannot import non-foundation module Anneal.Helper"),
        "unexpected Lean preflight theory error: {err_lean_pf_theory}"
    );

    // 1d. Authenticating staged `base_trusted_sources` (`"baseSources"`) in
    // `InspectorRequest::Preflight` accepts a `vetted` correspondence source
    // importing a `vetted` on-disk base module, rejects importing an on-disk
    // `candidate` base module, rejects non-`Trusted`, foundation-named,
    // malformed-syntax, or duplicate `base_trusted_sources` entries, and
    // rejects duplicate or base-colliding `sources`.
    let lean_pf_base_vetted = checker_lean_pf.stage().join("pf-base-vetted.lean");
    let lean_pf_base_cand = checker_lean_pf.stage().join("pf-base-cand.lean");
    let lean_pf_base_theory = checker_lean_pf.stage().join("pf-base-theory.lean");
    let lean_pf_base_tactic = checker_lean_pf.stage().join("pf-base-tactic.lean");
    fs::write(&lean_pf_base_vetted, HEADER.as_bytes()).unwrap();
    fs::write(
        &lean_pf_base_cand,
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\n",
    )
    .unwrap();
    fs::write(&lean_pf_base_theory, b"prelude\nimport Init.NotationExtra\n").unwrap();
    fs::write(&lean_pf_base_tactic, format!("{HEADER}theorem bad : Eq 0 0 := by rfl\n")).unwrap();
    let pf_base_sources = vec![
        ("Trusted.Base".to_string(), lean_pf_base_vetted.clone()),
        ("Trusted.Cand".to_string(), lean_pf_base_cand.clone()),
    ];
    let lean_pf_corr_ok = checker_lean_pf.stage().join("pf-corr-ok.lean");
    fs::write(&lean_pf_corr_ok, format!("{HEADER}import Trusted.Base\n")).unwrap();
    checker_lean_pf
        .inspect(InspectorRequest::Preflight {
            sources: vec![("Trusted.Correspondence".to_string(), lean_pf_corr_ok.clone())],
            base_trusted_sources: pf_base_sources.clone(),
            allow_local_semireducible: false,
        })
        .expect("vetted source importing vetted base module in baseSources must pass");

    let lean_pf_corr_bad = checker_lean_pf.stage().join("pf-corr-bad.lean");
    fs::write(&lean_pf_corr_bad, format!("{HEADER}import Trusted.Cand\n")).unwrap();
    let err_pf_base_cand = checker_lean_pf
        .inspect(InspectorRequest::Preflight {
            sources: vec![("Trusted.Correspondence".to_string(), lean_pf_corr_bad)],
            base_trusted_sources: pf_base_sources.clone(),
            allow_local_semireducible: false,
        })
        .unwrap_err();
    assert_eq!(err_pf_base_cand.code, 1, "unexpected code: {err_pf_base_cand}");
    assert_eq!(err_pf_base_cand.phase, "preflight");
    assert!(
        err_pf_base_cand.message.contains(
            "vetted module Trusted.Correspondence cannot import candidate:mir_semantics module Trusted.Cand"
        ),
        "unexpected base-candidate error: {err_pf_base_cand}"
    );

    let err_pf_non_trusted_base = checker_lean_pf
        .inspect(InspectorRequest::Preflight {
            sources: vec![("Trusted.Correspondence".to_string(), lean_pf_corr_ok.clone())],
            base_trusted_sources: vec![("Anneal.Helper".to_string(), lean_pf_base_theory)],
            allow_local_semireducible: false,
        })
        .unwrap_err();
    assert_eq!(err_pf_non_trusted_base.code, 1);
    assert_eq!(err_pf_non_trusted_base.phase, "preflight");
    assert!(
        err_pf_non_trusted_base.message.contains("non-Trusted base preflight source Anneal.Helper"),
        "unexpected non-Trusted base source error: {err_pf_non_trusted_base}"
    );

    let err_pf_foundation_base = checker_lean_pf
        .inspect(InspectorRequest::Preflight {
            sources: vec![("Trusted.Correspondence".to_string(), lean_pf_corr_ok.clone())],
            base_trusted_sources: vec![("Init.Core".to_string(), lean_pf_base_vetted.clone())],
            allow_local_semireducible: false,
        })
        .unwrap_err();
    assert_eq!(err_pf_foundation_base.code, 1);
    assert_eq!(err_pf_foundation_base.phase, "preflight");
    assert!(
        err_pf_foundation_base.message.contains("non-Trusted base preflight source Init.Core"),
        "unexpected foundation base source error: {err_pf_foundation_base}"
    );

    let err_pf_dup_base = checker_lean_pf
        .inspect(InspectorRequest::Preflight {
            sources: vec![("Trusted.Correspondence".to_string(), lean_pf_corr_ok.clone())],
            base_trusted_sources: vec![
                ("Trusted.Base".to_string(), lean_pf_base_cand),
                ("Trusted.Base".to_string(), lean_pf_base_vetted),
            ],
            allow_local_semireducible: false,
        })
        .unwrap_err();
    assert_eq!(err_pf_dup_base.code, 1);
    assert_eq!(err_pf_dup_base.phase, "preflight");
    assert!(
        err_pf_dup_base.message.contains("duplicate base preflight source module Trusted.Base"),
        "unexpected duplicate base source error: {err_pf_dup_base}"
    );

    let err_pf_bad_base_syntax = checker_lean_pf
        .inspect(InspectorRequest::Preflight {
            sources: vec![("Trusted.Correspondence".to_string(), lean_pf_corr_ok)],
            base_trusted_sources: vec![("Trusted.Base".to_string(), lean_pf_base_tactic)],
            allow_local_semireducible: false,
        })
        .unwrap_err();
    assert_eq!(err_pf_bad_base_syntax.code, 1);
    assert_eq!(err_pf_bad_base_syntax.phase, "preflight");

    let lean_pf_override = checker_lean_pf.stage().join("pf-override.lean");
    fs::write(&lean_pf_override, HEADER.as_bytes()).unwrap();
    let lean_pf_user = checker_lean_pf.stage().join("pf-user.lean");
    fs::write(&lean_pf_user, format!("{HEADER}import Trusted.Cand\n")).unwrap();
    let err_pf_collision = checker_lean_pf
        .inspect(InspectorRequest::Preflight {
            sources: vec![
                ("Trusted.Cand".to_string(), lean_pf_override),
                ("Trusted.Correspondence".to_string(), lean_pf_user.clone()),
            ],
            base_trusted_sources: pf_base_sources,
            allow_local_semireducible: false,
        })
        .unwrap_err();
    assert_eq!(err_pf_collision.code, 1, "unexpected collision code: {err_pf_collision}");
    assert_eq!(err_pf_collision.phase, "preflight");
    assert!(
        err_pf_collision
            .message
            .contains("preflight source module Trusted.Cand collides with base module"),
        "unexpected base collision error: {err_pf_collision}"
    );

    let lean_pf_dup_cand = checker_lean_pf.stage().join("pf-dup-cand.lean");
    let lean_pf_dup_vetted = checker_lean_pf.stage().join("pf-dup-vetted.lean");
    let lean_pf_dup_caller = checker_lean_pf.stage().join("pf-dup-caller.lean");
    fs::write(
        &lean_pf_dup_cand,
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\n",
    )
    .unwrap();
    fs::write(&lean_pf_dup_vetted, HEADER.as_bytes()).unwrap();
    fs::write(&lean_pf_dup_caller, format!("{HEADER}import Trusted.Dup\n")).unwrap();
    let err_pf_dup = checker_lean_pf
        .inspect(InspectorRequest::Preflight {
            sources: vec![
                ("Trusted.Dup".to_string(), lean_pf_dup_cand),
                ("Trusted.Dup".to_string(), lean_pf_dup_vetted),
                ("Trusted.DupCaller".to_string(), lean_pf_dup_caller),
            ],
            base_trusted_sources: Vec::new(),
            allow_local_semireducible: false,
        })
        .unwrap_err();
    assert_eq!(err_pf_dup.code, 1, "unexpected duplicate code: {err_pf_dup}");
    assert_eq!(err_pf_dup.phase, "preflight");
    assert!(
        err_pf_dup.message.contains("duplicate preflight source module Trusted.Dup"),
        "unexpected duplicate error: {err_pf_dup}"
    );
}
