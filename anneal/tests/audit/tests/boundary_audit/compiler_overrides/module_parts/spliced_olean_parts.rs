// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sections 4(b)-(c): spliced overrides in `.olean`/`.olean.server` and
//! non-module `.olean.private` companions.

use super::*;

/// Checks sections 4(b) and 4(c) in Pass 1 and Pass 2.
#[allow(clippy::too_many_arguments)]
pub(super) fn check_spliced_olean_companions(
    checker: &mut Checker,
    stage: &Path,
    theory_lib: &Path,
    cpass_olean: &Path,
    clean_mod_o: &Path,
    clean_mod_s: &Path,
    clean_mod_p: &Path,
    mod_edges: &[ImportEdge],
    cpass_clean_mod: &str,
) {
    let exp_dir = theory_lib.join("Anneal/CleanModExpOnly");
    let srv_dir = theory_lib.join("Anneal/CleanModSrvOnly");
    let prv_nonmod_dir = theory_lib.join("Anneal/CleanModPrivNonMod");
    for dir in [&exp_dir, &srv_dir, &prv_nonmod_dir] {
        fs::create_dir_all(dir.join("Anneal")).unwrap();
    }
    let splice_mod_script = format!(
        "import Lean.Compiler.LCNF.Passes\n\
         import Lean.Elab.Import\n\
         open Lean\n\
         def main : IO Unit := do\n\
           let parts ← readModuleDataParts #[{:?}, {:?}, {:?}]\n\
           let (d, _) ← readModuleData {:?}\n\
           let e := d.entries.filter (fun (n, _) => n == Compiler.LCNF.passManagerExt.name)\n\
           let #[(md0, _), (md1, _), (md2, _)] := parts | throw <| IO.userError \"expected 3 parts\"\n\
           saveModuleDataParts `Anneal.CleanMod #[\n\
             ({:?}, {{ md0 with entries := md0.entries ++ e }}),\n\
             ({:?}, md1),\n\
             ({:?}, md2)]\n\
           saveModuleDataParts `Anneal.CleanMod #[\n\
             ({:?}, md0),\n\
             ({:?}, {{ md1 with entries := md1.entries ++ e }}),\n\
             ({:?}, md2)]\n\
           saveModuleDataParts `Anneal.CleanMod #[\n\
             ({:?}, {{ md0 with entries := md0.entries ++ e }}),\n\
             ({:?}, md1),\n\
             ({:?}, {{ md2 with isModule := false }})]\n",
        clean_mod_o.to_string_lossy(),
        clean_mod_s.to_string_lossy(),
        clean_mod_p.to_string_lossy(),
        cpass_olean.to_string_lossy(),
        exp_dir.join("Anneal/CleanMod.olean").to_string_lossy(),
        exp_dir.join("Anneal/CleanMod.olean.server").to_string_lossy(),
        exp_dir.join("Anneal/CleanMod.olean.private").to_string_lossy(),
        srv_dir.join("Anneal/CleanMod.olean").to_string_lossy(),
        srv_dir.join("Anneal/CleanMod.olean.server").to_string_lossy(),
        srv_dir.join("Anneal/CleanMod.olean.private").to_string_lossy(),
        prv_nonmod_dir.join("Anneal/CleanMod.olean").to_string_lossy(),
        prv_nonmod_dir.join("Anneal/CleanMod.olean.server").to_string_lossy(),
        prv_nonmod_dir.join("Anneal/CleanMod.olean.private").to_string_lossy(),
    );
    run_lean_script(
        checker,
        "gen-spliced-module-parts",
        &stage.join("gen_spliced_module_parts.lean"),
        &splice_mod_script,
    );

    let part_cases = [
        ("exported-only", &exp_dir, cpass_clean_mod),
        ("server-only", &srv_dir, cpass_clean_mod),
        (
            "private-non-module",
            &prv_nonmod_dir,
            "mismatched olean companion isModule flag in Anneal.CleanMod",
        ),
    ];
    for (label, dir, expected) in part_cases {
        let arts = ModuleArtifacts::from_available(
            &BTreeMap::from([
                ("olean", dir.join("Anneal/CleanMod.olean").to_string_lossy().into_owned()),
                (
                    "olean.server",
                    dir.join("Anneal/CleanMod.olean.server").to_string_lossy().into_owned(),
                ),
                (
                    "olean.private",
                    dir.join("Anneal/CleanMod.olean.private").to_string_lossy().into_owned(),
                ),
            ]),
            "test",
            String::new,
        )
        .unwrap();
        {
            let adm = checker.admitted_mut().unwrap();
            adm.artifacts.insert("Anneal.CleanMod".to_string(), arts);
            adm.graph.insert("Anneal.CleanMod".to_string(), mod_edges.to_vec());
        }
        let err_part = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: vec!["Anneal.CleanMod".to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!(
            (err_part.code, err_part.phase.as_str()),
            (1, "audit"),
            "{label}: {err_part}"
        );
        assert!(err_part.message.contains(expected), "{label}: {err_part}");
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove("Anneal.CleanMod");
        adm.graph.remove("Anneal.CleanMod");
    }
    for (label, dir, expected) in part_cases {
        let err_corr = checker
            .inspect(InspectorRequest::CorrespondenceAudit {
                search_path: vec![stage.join("lib"), dir.clone()],
                trusted: vec!["Trusted".to_string()],
                corr_trusted: Vec::new(),
                theory: Vec::new(),
                corr_theory: vec!["Anneal.CleanMod".to_string()],
                vendor_miri: Vec::new(),
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!(
            (err_corr.code, err_corr.phase.as_str()),
            (1, "correspondence-audit"),
            "corr-{label}: {err_corr}"
        );
        assert!(err_corr.message.contains(expected), "corr-{label}: {err_corr}");
    }
}
