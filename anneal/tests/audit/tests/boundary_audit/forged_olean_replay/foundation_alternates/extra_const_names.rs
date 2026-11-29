// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass-1 and Pass-2 `extraConstNames` IR collision rejections in section 8.

use anneal_audit::Failure;

use super::*;

/// Checks Pass-1 and Pass-2 rejections of `.repo` declarations injected
/// under `.foundation` or `.sysrootFoundation` `extraConstNames` helpers.
pub(super) fn check_extra_const_names(
    checker: &mut Checker,
    stage: &Path,
    lib_dir: PathBuf,
    prefix: &Path,
    inspect_pass1_mod: &impl Fn(&mut Checker, &str, &Path, bool, Vec<ImportEdge>) -> Failure,
) {
    let extra_lib = stage.join("extra-collide-lib");
    let fnd_extra_olean = extra_lib.join("Anneal/ExtraCollide.olean");
    let sys_extra_olean = extra_lib.join("Anneal/SysrootExtraCollide.olean");
    fs::create_dir_all(fnd_extra_olean.parent().unwrap()).unwrap();
    run_lean_script(
        checker,
        "forge-extra-collide",
        &stage.join("forge_extra_collide.lean"),
        &format!(
            "import Lean.Environment\nopen Lean in\n\
             def main : IO Unit := do\n  \
               initSearchPath (System.FilePath.mk {:?})\n  \
               let badFnd : ConstantInfo := .thmInfo {{\n    \
                 name := `mixHash._boxed, levelParams := [],\n    \
                 type := .const `False [], value := .const `True.intro [],\n    \
                 all := [`mixHash._boxed] }}\n  \
               let mdFnd : ModuleData := {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Prelude }}],\n    \
                 constNames := #[`mixHash._boxed], constants := #[badFnd],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.ExtraCollide mdFnd\n  \
               let env ← importModules #[{{ module := `Std.Data.HashMap.Basic }}] {{}} \
                 (trustLevel := 0) (plugins := #[]) (loadExts := false) \
                 (level := .private)\n  \
               let mut picked : Option Name := none\n  \
               for m in env.header.modules, d in env.header.moduleData do\n    \
                 if m.module == `Std.Data.HashMap.Basic then\n      \
                   let modSet : NameSet := .ofList d.constNames.toList\n      \
                   for n in d.extraConstNames do\n        \
                     if !modSet.contains n && (env.checked.get.find? n).isNone &&\n          \
                         env.getModuleIdxFor? n != none then\n          \
                       picked := some n\n          \
                       break\n  \
               let some sysHelper := picked\n    \
                 | throw (IO.userError \"missing Std.Data.HashMap.Basic IR-only helper\")\n  \
               let badSys : ConstantInfo := .thmInfo {{\n    \
                 name := sysHelper, levelParams := [],\n    \
                 type := .const `False [], value := .const `True.intro [],\n    \
                 all := [sysHelper] }}\n  \
               let mdSys : ModuleData := {{\n    \
                 isModule := false,\n    \
                 imports := #[{{ module := `Std.Data.HashMap.Basic }}],\n    \
                 constNames := #[sysHelper], constants := #[badSys],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.SysrootExtraCollide mdSys\n",
            prefix.to_string_lossy(),
            fnd_extra_olean.to_string_lossy(),
            sys_extra_olean.to_string_lossy()
        ),
    );
    let prelude_edge = vec![ImportEdge {
        module: "Init.Prelude".to_string(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    }];
    let p1_extra_err =
        inspect_pass1_mod(checker, "Anneal.ExtraCollide", &fnd_extra_olean, false, prelude_edge);
    assert_eq!(
        (p1_extra_err.code, p1_extra_err.phase.as_str()),
        (1, "audit"),
        "{p1_extra_err}"
    );
    assert!(
        p1_extra_err
            .message
            .contains("uninventoried kernel compiler helper mixHash._boxed"),
        "expected Pass-1 foundation extraConstNames rejection, got: {p1_extra_err}"
    );

    let p2_fnd_extra_err = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), extra_lib.clone()],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.ExtraCollide".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (p2_fnd_extra_err.code, p2_fnd_extra_err.phase.as_str()),
        (1, "correspondence-audit"),
        "{p2_fnd_extra_err}"
    );
    assert!(
        p2_fnd_extra_err
            .message
            .contains("uninventoried kernel compiler helper mixHash._boxed"),
        "expected Pass-2 foundation extraConstNames rejection, got: {p2_fnd_extra_err}"
    );

    let p2_sys_extra_err = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![lib_dir.clone(), extra_lib],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec!["Anneal.SysrootExtraCollide".to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (p2_sys_extra_err.code, p2_sys_extra_err.phase.as_str()),
        (1, "correspondence-audit"),
        "{p2_sys_extra_err}"
    );
    assert!(
        p2_sys_extra_err
            .message
            .contains("uninventoried kernel compiler helper"),
        "expected Pass-2 sysroot extraConstNames rejection, got: {p2_sys_extra_err}"
    );
}
