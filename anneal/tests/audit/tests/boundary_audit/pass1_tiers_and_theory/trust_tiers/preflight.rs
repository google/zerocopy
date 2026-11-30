// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Syntactic `"preflight"` tier-isolation and `base_trusted_sources`
//! checks.

#[path = "preflight/base_sources.rs"]
mod base_sources;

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

    base_sources::check_base_trusted_sources(&mut checker_lean_pf);
}

const PFX: &str = "prelude\nimport Init.NotationExtra\n";

fn wr_lean(dir: &Path, rel: &str, src: &str) -> PathBuf {
    let p = dir.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(&p, src).unwrap();
    p
}

// Verifies positive `"preflight"` tier rules across vetted, candidate, and
// theory submodules, including `candidate -> candidate` and `baseSources`.
#[test]
fn preflight_accepts_same_and_cross_feature_candidates_and_vetted_imports() {
    let mut fix = TempFixture::new(Some(&format!("{HEADER}import Trusted.VettedSub\n")));
    let td = fix.root.join("trusted/lean/Trusted");
    let ch = "-- anneal-trust-tier: candidate:mir_semantics\n";
    wr_lean(&td, "VettedSub.lean", HEADER);
    wr_lean(&td, "CandB.lean", &format!("{ch}{PFX}"));
    wr_lean(
        &td,
        "Cand.lean",
        &format!("{ch}{PFX}import Trusted.VettedSub\nimport Trusted.CandB\n"),
    );
    wr_lean(&fix.root.join("theory"), "Anneal/Helper.lean", "prelude\nimport Trusted.Cand\n");
    wr_lean(
        &fix.root.join("theory"),
        "Anneal.lean",
        "prelude\nimport Trusted\nimport Trusted.Cand\nimport Anneal.Helper\n",
    );
    let ok = fix.check_expected(None, None, Some(false)).unwrap();
    assert_eq!(ok["replay"], true, "unexpected positive multi-tier result: {ok}");

    let mut c = fix.checker();
    c.tool_admission().unwrap();
    let st = c.stage().to_path_buf();
    let feats =
        ["refinement", "step_result", "memory", "mir_ast", "mir_semantics", "rustc_capture"];
    let base = wr_lean(&st, "b.lean", HEADER);
    let mut srcs = vec![
        (
            "Trusted.VettedSub".into(),
            wr_lean(&st, "vs.lean", &format!("{HEADER}import Trusted.Base\n")),
        ),
        ("Trusted".into(), wr_lean(&st, "t.lean", &format!("{HEADER}import Trusted.VettedSub\n"))),
        ("Anneal.Helper".into(), wr_lean(&st, "ah.lean", "prelude\nimport Trusted.f5\n")),
    ];
    for (i, feat) in feats.iter().enumerate() {
        let imp = if i == 0 { "Trusted.VettedSub".into() } else { format!("Trusted.f{}", i - 1) };
        let body = format!("-- anneal-trust-tier: candidate:{feat}\n{PFX}import {imp}\n");
        srcs.push((format!("Trusted.f{i}"), wr_lean(&st, &format!("f{i}.lean"), &body)));
    }
    let rep = c
        .inspect(InspectorRequest::Preflight {
            sources: srcs,
            base_trusted_sources: vec![("Trusted.Base".into(), base)],
            allow_local_semireducible: false,
        })
        .unwrap();
    let tiers: BTreeMap<String, Option<String>> = rep["headers"]
        .as_array()
        .unwrap()
        .iter()
        .map(|h| (h["module"].as_str().unwrap().into(), h["trustTier"].as_str().map(String::from)))
        .collect();
    assert_eq!(tiers["Trusted"], Some("vetted".into()));
    assert_eq!(tiers["Anneal.Helper"], None);
    for (i, feat) in feats.iter().enumerate() {
        assert_eq!(tiers[&format!("Trusted.f{i}")], Some(format!("candidate:{feat}")));
    }
}

// Verifies `"preflight"` rejections for directive errors, candidate-to-theory
// imports, foundation collisions, forbidden imports, and non-root leaks.
#[test]
fn preflight_rejects_directive_errors_candidate_to_theory_and_non_root_leaks() {
    let f = TempFixture::new(Some(HEADER));
    let mut c = f.checker();
    c.tool_admission().unwrap();
    let st = c.stage().to_path_buf();
    let th = |t: &str, ex: &str| format!("-- anneal-trust-tier: {t}\n{PFX}{ex}");
    let cand_ok = wr_lean(&st, "cand_ok.lean", &th("candidate:rustc_capture", ""));
    let cases = [
        ("Anneal.Helper", format!("{HEADER}def x : Nat := 0\n"), "only allowed in Trusted"),
        ("Trusted.NoTier", PFX.into(), "missing `-- anneal-trust-tier:"),
        ("Trusted.BadFeat", th("candidate:bogus", ""), "invalid trust tier candidate:bogus"),
        ("Trusted.BadRaw", th("draft", ""), "invalid trust tier draft in Trusted.BadRaw"),
        ("Trusted.DupTier", format!("{HEADER}-- anneal-trust-tier: vetted\n"), "multiple trust"),
        ("Init.Core", PFX.into(), "preflight source module Init.Core collides with base module"),
        ("Trusted.VSub", format!("{HEADER}import Trusted.Cand\n"), "cannot import candidate:"),
        ("Trusted.VUnk", format!("{HEADER}import Trusted.Miss\n"), "cannot import non-foundation"),
        ("Trusted.Sys", th("candidate:memory", "import Init.System.IO\n"), "disallowed sysroot"),
    ];
    for (i, (mod_name, src, want)) in cases.iter().enumerate() {
        let mut sources = vec![((*mod_name).into(), wr_lean(&st, &format!("bad_{i}.lean"), src))];
        if *mod_name == "Trusted.VSub" {
            sources.push(("Trusted.Cand".into(), cand_ok.clone()));
        }
        let err = c
            .inspect(InspectorRequest::Preflight {
                sources,
                base_trusted_sources: Vec::new(),
                allow_local_semireducible: false,
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "preflight"), "unexpected: {err}");
        assert!(err.message.contains(want), "expected `{want}`, got: {err}");
    }

    // End-to-end `preflight_and_order_modules`: candidate importing theory,
    // non-root vetted submodule importing candidate, and unknown module import.
    for (cand_imp, sub_imp, want) in [
        ("import Anneal.Helper\n", "", "foreign/missing import Anneal.Helper in Trusted.Cand"),
        ("", "import Trusted.Cand\n", "Trusted.VettedSub cannot import candidate:mir_semantics"),
        ("import Trusted.Missing\n", "", "foreign/missing import Trusted.Missing in Trusted.Cand"),
        (
            "",
            "import Trusted.Missing\n",
            "Trusted.VettedSub cannot import non-foundation module Trusted.Missing",
        ),
    ] {
        let mut fix = TempFixture::new(Some(HEADER));
        let td = fix.root.join("trusted/lean/Trusted");
        wr_lean(&td, "Cand.lean", &th("candidate:mir_semantics", cand_imp));
        wr_lean(&td, "VettedSub.lean", &format!("{HEADER}{sub_imp}"));
        wr_lean(&fix.root.join("theory"), "Anneal/Helper.lean", PFX);
        let err = fix.check_expected(Some(1), Some("preflight"), Some(false)).unwrap_err();
        assert!(err.message.contains(want), "expected `{want}`, got: {err}");
    }
}
