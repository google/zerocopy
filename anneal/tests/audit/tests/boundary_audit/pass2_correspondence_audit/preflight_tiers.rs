// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `"correspondence-preflight"` tier checks on Pass 2 sources and
//! validation of caller-supplied `base_trusted_sources`.

use super::*;

/// Runs section 3d and the `base_trusted_sources` checks, and returns the
/// checker.
pub(super) fn rejects_preflight_tier_and_base_source_violations(
    mut checker: Checker,
    search: Vec<PathBuf>,
    stage: PathBuf,
    aux_src: PathBuf,
) -> Checker {
    // 3d. `"correspondence-preflight"` rejects a declaration-free `vetted`
    // Pass 2 source importing a Pass 1 `candidate:mir_semantics` module, a
    // `vendor/lean-miri` module, or a Pass 1 `.repo .theory` module
    // (`Anneal.Helper`) before compilation, deriving Pass 1 base tiers
    // directly from staged `"baseSources"` rather than a caller map.
    let trusted_base_src = checker.modules()["Trusted"].clone();
    let cand_helper_src = aux_src.join("Trusted/CandHelper.lean");
    let corr_pf_dir = stage.join("src/corr-pf-tier");
    fs::create_dir_all(&corr_pf_dir).unwrap();
    let corr_vetted_cand_src = corr_pf_dir.join("CorrVettedCand.lean");
    fs::write(
        &corr_vetted_cand_src,
        "-- anneal-trust-tier: vetted\nprelude\nimport Init.Core\nimport Trusted.CandHelper\n",
    )
    .unwrap();
    let err_pf_cand = checker
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string(), "Trusted.CandHelper".to_string()],
            theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            base_trusted_sources: vec![
                ("Trusted".to_string(), trusted_base_src.clone()),
                ("Trusted.CandHelper".to_string(), cand_helper_src.clone()),
            ],
            sources: vec![("Trusted.CorrVettedCand".to_string(), corr_vetted_cand_src.clone())],
        })
        .unwrap_err();
    assert_eq!(err_pf_cand.code, 1, "unexpected corr-pf cand code: {err_pf_cand}");
    assert_eq!(err_pf_cand.phase, "correspondence-preflight");
    assert!(
        err_pf_cand.message.contains(
            "vetted module Trusted.CorrVettedCand cannot import candidate:mir_semantics module Trusted.CandHelper"
        ),
        "unexpected corr-pf cand error: {err_pf_cand}"
    );

    let corr_vetted_miri_src = corr_pf_dir.join("CorrVettedMiri.lean");
    fs::write(
        &corr_vetted_miri_src,
        "-- anneal-trust-tier: vetted\nprelude\nimport Init.Core\nimport Miri.Child\n",
    )
    .unwrap();
    let err_pf_miri = checker
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            base_trusted_sources: vec![("Trusted".to_string(), trusted_base_src.clone())],
            sources: vec![("Trusted.CorrVettedMiri".to_string(), corr_vetted_miri_src)],
        })
        .unwrap_err();
    assert_eq!(err_pf_miri.code, 1, "unexpected corr-pf miri code: {err_pf_miri}");
    assert_eq!(err_pf_miri.phase, "correspondence-preflight");
    assert!(
        err_pf_miri.message.contains(
            "vetted module Trusted.CorrVettedMiri cannot import non-foundation module Miri.Child"
        ),
        "unexpected corr-pf miri error: {err_pf_miri}"
    );

    let corr_vetted_theory_src = corr_pf_dir.join("CorrVettedTheory.lean");
    fs::write(
        &corr_vetted_theory_src,
        "-- anneal-trust-tier: vetted\nprelude\nimport Init.Core\nimport Anneal.Helper\n",
    )
    .unwrap();
    let err_pf_theory = checker
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal.Helper".to_string()],
            vendor_miri: vec!["Miri.Child".to_string()],
            base_trusted_sources: vec![("Trusted".to_string(), trusted_base_src.clone())],
            sources: vec![("Trusted.CorrVettedTheory".to_string(), corr_vetted_theory_src)],
        })
        .unwrap_err();
    assert_eq!(err_pf_theory.code, 1, "unexpected corr-pf theory code: {err_pf_theory}");
    assert_eq!(err_pf_theory.phase, "correspondence-preflight");
    assert!(
        err_pf_theory.message.contains(
            "vetted module Trusted.CorrVettedTheory cannot import non-foundation module Anneal.Helper"
        ),
        "unexpected corr-pf theory error: {err_pf_theory}"
    );

    // Reject a direct `"correspondence-preflight"` caller that submits a
    // vetted source colliding with an already-loaded Pass 1 `candidate`
    // module (`Trusted.CandHelper`), or submits missing, extra, duplicate,
    // non-`Trusted`, or tactic-contaminated `base_trusted_sources`.
    let corr_fake_cand_src = corr_pf_dir.join("FakeCandHelper.lean");
    fs::write(&corr_fake_cand_src, b"-- anneal-trust-tier: vetted\nprelude\nimport Init.Core\n")
        .unwrap();
    let corr_vetted_cand_src2 = corr_pf_dir.join("CorrVettedCand2.lean");
    fs::write(
        &corr_vetted_cand_src2,
        b"-- anneal-trust-tier: vetted\nprelude\nimport Init.Core\nimport Trusted.CandHelper\n",
    )
    .unwrap();
    let err_pf_cand_collision = checker
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string(), "Trusted.CandHelper".to_string()],
            theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            base_trusted_sources: vec![
                ("Trusted".to_string(), trusted_base_src.clone()),
                ("Trusted.CandHelper".to_string(), cand_helper_src.clone()),
            ],
            sources: vec![
                ("Trusted.CandHelper".to_string(), corr_fake_cand_src),
                ("Trusted.CorrVettedCand".to_string(), corr_vetted_cand_src2),
            ],
        })
        .unwrap_err();
    assert_eq!(err_pf_cand_collision.code, 1, "unexpected collision code: {err_pf_cand_collision}");
    assert_eq!(err_pf_cand_collision.phase, "correspondence-preflight");
    assert!(
        err_pf_cand_collision
            .message
            .contains("preflight source module Trusted.CandHelper collides with base module"),
        "unexpected corr-pf collision error: {err_pf_cand_collision}"
    );

    let err_pf_missing_base = checker
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string(), "Trusted.CandHelper".to_string()],
            theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            base_trusted_sources: vec![("Trusted".to_string(), trusted_base_src.clone())],
            sources: vec![("Trusted.CorrVettedCand".to_string(), corr_vetted_cand_src.clone())],
        })
        .unwrap_err();
    assert_eq!(err_pf_missing_base.code, 1);
    assert_eq!(err_pf_missing_base.phase, "correspondence-preflight");
    assert!(
        err_pf_missing_base
            .message
            .contains("missing base preflight source for Trusted module Trusted.CandHelper"),
        "unexpected corr-pf missing base error: {err_pf_missing_base}"
    );

    let err_pf_extra_base = checker
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            base_trusted_sources: vec![
                ("Trusted".to_string(), trusted_base_src.clone()),
                ("Trusted.CandHelper".to_string(), cand_helper_src),
            ],
            sources: vec![("Trusted.CorrVettedCand".to_string(), corr_vetted_cand_src.clone())],
        })
        .unwrap_err();
    assert_eq!(err_pf_extra_base.code, 1);
    assert_eq!(err_pf_extra_base.phase, "correspondence-preflight");
    assert!(
        err_pf_extra_base.message.contains(
            "extra base preflight source Trusted.CandHelper missing from trusted inventory"
        ),
        "unexpected corr-pf extra base error: {err_pf_extra_base}"
    );

    let err_pf_dup_base = checker
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            base_trusted_sources: vec![
                ("Trusted".to_string(), trusted_base_src.clone()),
                ("Trusted".to_string(), trusted_base_src.clone()),
            ],
            sources: vec![("Trusted.CorrVettedCand".to_string(), corr_vetted_cand_src.clone())],
        })
        .unwrap_err();
    assert_eq!(err_pf_dup_base.code, 1);
    assert_eq!(err_pf_dup_base.phase, "correspondence-preflight");
    assert!(
        err_pf_dup_base.message.contains("duplicate base preflight source module Trusted"),
        "unexpected corr-pf duplicate base error: {err_pf_dup_base}"
    );

    let err_pf_non_trusted_base = checker
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            base_trusted_sources: vec![
                ("Trusted".to_string(), trusted_base_src),
                ("Anneal.Helper".to_string(), aux_src.join("Anneal/Helper.lean")),
            ],
            sources: vec![("Trusted.CorrVettedCand".to_string(), corr_vetted_cand_src.clone())],
        })
        .unwrap_err();
    assert_eq!(err_pf_non_trusted_base.code, 1);
    assert_eq!(err_pf_non_trusted_base.phase, "correspondence-preflight");
    assert!(
        err_pf_non_trusted_base.message.contains("non-Trusted base preflight source Anneal.Helper"),
        "unexpected corr-pf non-Trusted base error: {err_pf_non_trusted_base}"
    );

    let bad_base_tactic_src = corr_pf_dir.join("BadBaseTactic.lean");
    fs::write(
        &bad_base_tactic_src,
        b"-- anneal-trust-tier: vetted\nprelude\nimport Init.Core\ntheorem bad : Eq 0 0 := by rfl\n",
    )
    .unwrap();
    let err_pf_tactic_base = checker
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string()],
            theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            base_trusted_sources: vec![("Trusted".to_string(), bad_base_tactic_src)],
            sources: vec![("Trusted.CorrVettedCand".to_string(), corr_vetted_cand_src)],
        })
        .unwrap_err();
    assert_eq!(err_pf_tactic_base.code, 1);
    assert_eq!(err_pf_tactic_base.phase, "correspondence-preflight");
    checker
}
