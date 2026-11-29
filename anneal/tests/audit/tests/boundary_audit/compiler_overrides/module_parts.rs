// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 4: overrides hidden in individual parts of 3-part Lean 4
//! `module` artifacts in the repository passes.

use super::*;

#[path = "module_parts/spliced_olean_parts.rs"]
mod spliced_olean_parts;
#[path = "module_parts/vendor_and_ir_parts.rs"]
mod vendor_and_ir_parts;

/// Compiles a 3-part Lean 4 `module` and admits it into `chk`.
fn compile_module_3part(
    chk: &mut Checker,
    stage: &Path,
    theory_lib: &Path,
    src_dir: &Path,
    module: &str,
    body: &str,
    edges: Vec<ImportEdge>,
) {
    let rel = module.replace('.', "/");
    let src = src_dir.join(format!("{rel}.lean"));
    fs::create_dir_all(src.parent().unwrap()).unwrap();
    fs::write(&src, body).unwrap();
    let olean = theory_lib.join(format!("{rel}.olean"));
    let srv = theory_lib.join(format!("{rel}.olean.server"));
    let prv = theory_lib.join(format!("{rel}.olean.private"));
    fs::create_dir_all(olean.parent().unwrap()).unwrap();
    let base_setup = chk.write_setup_json(module, &edges).unwrap();
    let mut setup_json: Json =
        serde_json::from_str(&fs::read_to_string(&base_setup).unwrap()).unwrap();
    setup_json["isModule"] = json!(true);
    let mod_setup = stage.join(format!("{module}.mod.setup.json"));
    fs::write(&mod_setup, serde_json::to_string_pretty(&setup_json).unwrap()).unwrap();
    chk.process(
        &format!("compile-{module}"),
        &[
            "-j1".to_string(),
            "-M2048".to_string(),
            "-t0".to_string(),
            "--setup".to_string(),
            mod_setup.to_string_lossy().into_owned(),
            "-o".to_string(),
            olean.to_string_lossy().into_owned(),
            src.to_string_lossy().into_owned(),
        ],
    )
    .unwrap();
    assert!(srv.exists(), "{module} missing .olean.server");
    assert!(prv.exists(), "{module} missing .olean.private");
    let arts = ModuleArtifacts::from_available(
        &BTreeMap::from([
            ("olean", olean.to_string_lossy().into_owned()),
            ("olean.server", srv.to_string_lossy().into_owned()),
            ("olean.private", prv.to_string_lossy().into_owned()),
        ]),
        "test",
        String::new,
    )
    .unwrap();
    let adm = chk.admitted_mut().unwrap();
    adm.artifacts.insert(module.to_string(), arts);
    adm.graph.insert(module.to_string(), edges);
}

/// Runs section 4, including 4(e), and returns the checker.
pub(super) fn repo_passes_reject_overrides_in_module_parts(
    mut checker: Checker,
    stage: PathBuf,
    theory_lib: PathBuf,
    src_dir: PathBuf,
    cpass_olean: PathBuf,
) -> Checker {
    // 4. Multi-part Lean 4 `module` companion coverage:
    //    (a) `private @[export]` inside a compiled 3-part `module` goes only
    //        into `.olean.private`, and `"audit"` still rejects it;
    //    (b) forging an override strictly into `.olean` (`.exported`) or
    //        `.olean.server` (`.server`) while `.olean.private` stays clean
    //        fails closed in Pass 1 `"audit"`, Pass 2
    //        `"correspondence-audit"`, and `"target-export"` <->
    //        `"target-audit"`;
    //    (c) a clean `.olean.private` whose `isModule` flag is `false` under
    //        a `module` `.olean` that carries an override fails closed in both
    //        repository passes, which no longer choose parts by that flag;
    //    (d) a `module` `.repo` module privately importing a `module`
    //        `.vendorMiri` module without `.ir` parts passes the Pass 2
    //        override scan instead of failing to import.
    //    (e) a hook stored only in `.ir` or only in `.ir.sig` fails closed in
    //        Pass 2 `"correspondence-audit"`.
    let init_core_edge = ImportEdge {
        module: "Init.Core".to_string(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    };

    compile_module_3part(
        &mut checker,
        &stage,
        &theory_lib,
        &src_dir,
        "Anneal.BadModPrivExport",
        "module\nprelude\npublic import Init.Core\n\
         @[export anneal_repo_priv_export] private def privExport (n : Nat) : Nat := n\n",
        vec![init_core_edge.clone()],
    );
    let err_priv = checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal.BadModPrivExport".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!((err_priv.code, err_priv.phase.as_str()), (1, "audit"), "{err_priv}");
    assert!(
        err_priv.message.contains("unchecked compiler export override on ")
            && err_priv.message.contains("privExport in Anneal.BadModPrivExport"),
        "{err_priv}"
    );
    {
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove("Anneal.BadModPrivExport");
        adm.graph.remove("Anneal.BadModPrivExport");
    }

    compile_module_3part(
        &mut checker,
        &stage,
        &theory_lib,
        &src_dir,
        "Anneal.CleanMod",
        "module\nprelude\npublic import Init.Core\n\
         @[expose] public section\n\
         def cleanVal : Nat := 1\n\
         end\n",
        vec![init_core_edge.clone()],
    );
    let clean_mod_o = theory_lib.join("Anneal/CleanMod.olean");
    let clean_mod_s = theory_lib.join("Anneal/CleanMod.olean.server");
    let clean_mod_p = theory_lib.join("Anneal/CleanMod.olean.private");
    let mod_edges = vec![init_core_edge.clone()];

    let cpass_clean_mod = "unchecked compiler cpass override badPassInstaller in Anneal.CleanMod";
    spliced_olean_parts::check_spliced_olean_companions(
        &mut checker,
        &stage,
        &theory_lib,
        &cpass_olean,
        &clean_mod_o,
        &clean_mod_s,
        &clean_mod_p,
        &mod_edges,
        cpass_clean_mod,
    );
    vendor_and_ir_parts::check_vendor_and_ir_parts(
        &mut checker,
        &stage,
        &theory_lib,
        &src_dir,
        &cpass_olean,
        &init_core_edge,
        &clean_mod_o,
        &clean_mod_s,
        &clean_mod_p,
        cpass_clean_mod,
    );
    checker
}
