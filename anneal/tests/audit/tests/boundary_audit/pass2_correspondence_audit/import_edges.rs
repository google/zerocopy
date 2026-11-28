// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `CorrOrigin.importViolation?` and `CorrOrigin.edgeViolation?` rejections
//! of `vetted` modules that import or reference lower tiers.

use super::*;

/// Runs sections 3a and 3b and their forged-header edge variants, and
/// returns the checker.
pub(super) fn rejects_vetted_import_and_edge_violations(
    mut checker: Checker,
    search: Vec<PathBuf>,
    stage: PathBuf,
) -> Checker {
    // 3a. `CorrOrigin.importViolation?`: vetted -> candidate (rejected before
    // `checkDeclarationEdges` inspects the constant reference).
    let err_vetted_cand = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search.clone(),
            trusted: vec![
                "Trusted".to_string(),
                "Trusted.CandHelper".to_string(),
                "Trusted.VettedRefsCand".to_string(),
            ],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                (
                    "Trusted.CandHelper".to_string(),
                    TrustTier::Candidate(CandidateFeature::MirSemantics),
                ),
                ("Trusted.VettedRefsCand".to_string(), TrustTier::Vetted),
            ]),
        })
        .unwrap_err();
    assert_eq!(err_vetted_cand.code, 1, "unexpected vetted->cand code: {err_vetted_cand}");
    assert!(
        err_vetted_cand.message.contains(
            "vetted module Trusted.VettedRefsCand cannot import candidate:mir_semantics module Trusted.CandHelper"
        ),
        "unexpected vetted->cand error: {err_vetted_cand}"
    );

    // 3b. `CorrOrigin.importViolation?`: vetted -> vendorMiri (rejected before
    // `checkDeclarationEdges` inspects the constant reference).
    let err_vetted_miri = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: search.clone(),
            trusted: vec!["Trusted".to_string(), "Trusted.VettedRefsMiri".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: vec!["Miri.Child".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                ("Trusted.VettedRefsMiri".to_string(), TrustTier::Vetted),
            ]),
        })
        .unwrap_err();
    assert_eq!(err_vetted_miri.code, 1, "unexpected vetted->miri code: {err_vetted_miri}");
    assert!(
        err_vetted_miri.message.contains(
            "vetted module Trusted.VettedRefsMiri cannot import non-foundation module Miri.Child"
        ),
        "unexpected vetted->miri error: {err_vetted_miri}"
    );

    // 3a-edge & 3b-edge. `CorrOrigin.edgeViolation?` defense in depth: forged
    // `vetted` `.olean` headers importing only `Init.Core` while referencing
    // `Trusted.CandHelper.h` or `Miri.Child.c` remain rejected by
    // `checkDeclarationEdges`.
    for (forged_mod, ref_const, extra_trusted, expected_msg) in [
        (
            "Trusted.ForgedCorrVettedCand",
            "Trusted.CandHelper.h",
            true,
            "vetted constant Trusted.ForgedCorrVettedCand.x references candidate:mir_semantics constant Trusted.CandHelper.h",
        ),
        (
            "Trusted.ForgedCorrVettedMiri",
            "Miri.Child.c",
            false,
            "vetted constant Trusted.ForgedCorrVettedMiri.x references non-foundation constant Miri.Child.c",
        ),
    ] {
        let out = search[0].join(format!("{}.olean", forged_mod.replace('.', "/")));
        fs::create_dir_all(out.parent().unwrap()).unwrap();
        run_lean_script(
            &mut checker,
            &format!("gen-{forged_mod}"),
            &stage.join(format!("gen_{}.lean", forged_mod.replace('.', "_"))),
            &format!(
                "import Lean.Environment\n\
                 open Lean\n\
                 def main : IO Unit := do\n\
                   let ci : ConstantInfo := .defnInfo {{\n\
                     name := `{forged_mod}.x\n\
                     levelParams := []\n\
                     type := .const `Nat []\n\
                     value := .const `{ref_const} []\n\
                     hints := .abbrev\n\
                     safety := .safe\n\
                     all := [`{forged_mod}.x]\n\
                   }}\n\
                   let md : ModuleData := {{\n\
                     isModule := false\n\
                     imports := #[{{ module := `Init.Core }}]\n\
                     constNames := #[`{forged_mod}.x]\n\
                     constants := #[ci]\n\
                     extraConstNames := #[]\n\
                     entries := #[]\n\
                   }}\n\
                   saveModuleData (System.FilePath.mk {:?}) `{forged_mod} md\n",
                out.to_string_lossy()
            ),
        );
        let mut trusted_mods = vec!["Trusted".to_string(), forged_mod.to_string()];
        let mut tiers = BTreeMap::from([
            ("Trusted".to_string(), TrustTier::Vetted),
            (forged_mod.to_string(), TrustTier::Vetted),
        ]);
        if extra_trusted {
            trusted_mods.push("Trusted.CandHelper".to_string());
            tiers.insert(
                "Trusted.CandHelper".to_string(),
                TrustTier::Candidate(CandidateFeature::MirSemantics),
            );
        }
        let err_edge = checker
            .inspect(InspectorRequest::CorrespondenceAudit {
                search_path: search.clone(),
                trusted: trusted_mods,
                corr_trusted: Vec::new(),
                theory: Vec::new(),
                corr_theory: Vec::new(),
                vendor_miri: vec!["Miri.Child".to_string()],
                module_tiers: tiers,
            })
            .unwrap_err();
        assert_eq!(err_edge.code, 1, "unexpected forged edge code for {forged_mod}: {err_edge}");
        assert!(
            err_edge.message.contains(expected_msg),
            "unexpected forged edge error for {forged_mod}: {err_edge}"
        );
    }
    checker
}
