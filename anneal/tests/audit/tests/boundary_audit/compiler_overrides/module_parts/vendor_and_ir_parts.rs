// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sections 4(d)-(e): `module` vendor imports without `.ir` parts and
//! overrides hidden strictly in `.ir`/`.ir.sig`.

use super::*;

/// Checks sections 4(d) and 4(e) in Pass 2 `"correspondence-audit"`.
#[allow(clippy::too_many_arguments)]
pub(super) fn check_vendor_and_ir_parts(
    checker: &mut Checker,
    stage: &Path,
    theory_lib: &Path,
    src_dir: &Path,
    cpass_olean: &Path,
    init_core_edge: &ImportEdge,
    clean_mod_o: &Path,
    clean_mod_s: &Path,
    clean_mod_p: &Path,
    cpass_clean_mod: &str,
) {
    compile_module_3part(
        checker,
        stage,
        theory_lib,
        src_dir,
        "Miri.ModVendor",
        "module\nprelude\npublic import Init.Core\n\
         public def Miri.ModVendor.v : Nat := 1\n",
        vec![init_core_edge.clone()],
    );
    for ext in ["ir", "ir.sig"] {
        let _ = fs::remove_file(theory_lib.join(format!("Miri/ModVendor.{ext}")));
    }
    compile_module_3part(
        checker,
        stage,
        theory_lib,
        src_dir,
        "Anneal.RepoUsesVendor",
        "module\nprelude\npublic import Init.Core\nimport Miri.ModVendor\n\
         public def Anneal.RepoUsesVendor.r : Nat := 2\n",
        vec![
            init_core_edge.clone(),
            ImportEdge {
                module: "Miri.ModVendor".to_string(),
                import_all: false,
                is_exported: false,
                is_meta: false,
            },
        ],
    );
    let err_vendor = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![stage.join("lib"), theory_lib.to_path_buf()],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.RepoUsesVendor".to_string()],
            vendor_miri: vec!["Miri.ModVendor".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (err_vendor.code, err_vendor.phase.as_str()),
        (1, "correspondence-audit"),
        "{err_vendor}"
    );
    // The request gets past the override scan and fails later, on the
    // `Miri.Interpreter.ExecutionMachine` module that this fixture omits.
    assert!(
        err_vendor
            .message
            .contains("unknown declaration origin: Miri.Interpreter.ExecutionMachine.step"),
        "{err_vendor}"
    );

    // 4(e). A hook stored only in `.ir` or only in `.ir.sig`, beside clean
    //       `.olean*` parts, fails closed in Pass 2 `"correspondence-audit"`,
    //       which reads `.ir*` parts through the search path. The Pass 1
    //       artifact map that `cargo-anneal` stages holds only `.olean*`
    //       parts, and `"target-audit"` rejects target `.ir` parts.
    let ir_only_dir = theory_lib.join("Anneal/CleanModIrOnly");
    let ir_sig_only_dir = theory_lib.join("Anneal/CleanModIrSigOnly");
    for dir in [&ir_only_dir, &ir_sig_only_dir] {
        fs::create_dir_all(dir.join("Anneal")).unwrap();
        for (src, ext) in [
            (&clean_mod_o, "olean"),
            (&clean_mod_s, "olean.server"),
            (&clean_mod_p, "olean.private"),
        ] {
            fs::copy(src, dir.join(format!("Anneal/CleanMod.{ext}"))).unwrap();
        }
    }
    let splice_ir_script = format!(
        "import Lean.Compiler.LCNF.Passes\n\
         import Lean.Elab.Import\n\
         open Lean\n\
         def main : IO Unit := do\n\
           let parts ← readModuleDataParts #[{:?}, {:?}, {:?}]\n\
           let (d, _) ← readModuleData {:?}\n\
           let e := d.entries.filter (fun (n, _) => n == Compiler.LCNF.passManagerExt.name)\n\
           let #[_, _, (md2, _)] := parts | throw <| IO.userError \"expected 3 parts\"\n\
           let ir : ModuleData := {{ md2 with constNames := #[], constants := #[], entries := #[] }}\n\
           saveModuleDataParts `Anneal.CleanMod.ir #[\n\
             ({:?}, default),\n\
             ({:?}, {{ ir with entries := e }})]\n\
           saveModuleDataParts `Anneal.CleanMod.ir #[\n\
             ({:?}, {{ (default : ModuleData) with entries := e }}),\n\
             ({:?}, ir)]\n",
        clean_mod_o.to_string_lossy(),
        clean_mod_s.to_string_lossy(),
        clean_mod_p.to_string_lossy(),
        cpass_olean.to_string_lossy(),
        ir_only_dir.join("Anneal/CleanMod.ir.sig").to_string_lossy(),
        ir_only_dir.join("Anneal/CleanMod.ir").to_string_lossy(),
        ir_sig_only_dir.join("Anneal/CleanMod.ir.sig").to_string_lossy(),
        ir_sig_only_dir.join("Anneal/CleanMod.ir").to_string_lossy(),
    );
    run_lean_script(
        checker,
        "gen-spliced-module-ir-parts",
        &stage.join("gen_spliced_module_ir_parts.lean"),
        &splice_ir_script,
    );
    for (label, dir) in [("ir-only", &ir_only_dir), ("ir-sig-only", &ir_sig_only_dir)] {
        let err_ir_corr = checker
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
            (err_ir_corr.code, err_ir_corr.phase.as_str()),
            (1, "correspondence-audit"),
            "corr-{label}: {err_ir_corr}"
        );
        assert!(err_ir_corr.message.contains(cpass_clean_mod), "corr-{label}: {err_ir_corr}");
    }
}
