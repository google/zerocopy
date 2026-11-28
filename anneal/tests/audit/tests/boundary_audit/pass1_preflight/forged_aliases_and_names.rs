// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 3 of the `autoParam` test: the remaining `validateRepoAliases`
//! branches and forged constant names.

use super::*;

/// Runs the alias and constant-name checks and returns the checker.
pub(super) fn checks_forged_aliases_and_constant_names(
    mut checker: Checker,
    forged_src: PathBuf,
    theory_lib: PathBuf,
) -> Checker {
    // Exercise remaining Pass-1 `validateRepoAliases` branches (`opaque`
    // target outside `Trusted`, role-edge violation, and `unsafe` target)
    // before Pass-2 `CorrespondenceAudit` remounts `checker`'s sandbox roots.
    compile_forged_module(
        &mut checker,
        &forged_src,
        &theory_lib,
        &[],
        "Trusted.WithOpaque",
        "prelude\nimport Init.Core\nopaque Trusted.WithOpaque.opq : Nat := 0\n",
    );
    compile_forged_module(
        &mut checker,
        &forged_src,
        &theory_lib,
        &["Trusted.WithOpaque"],
        "Anneal.ForgeExportOpaqueTarget",
        "prelude\nimport Init.Core\nimport Trusted.WithOpaque\n\
         namespace Anneal.ForgeExportOpaqueTarget\n\
         export Trusted.WithOpaque (opq)\n\
         end Anneal.ForgeExportOpaqueTarget\n",
    );
    let err_opq = checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string(), "Trusted.WithOpaque".to_string()],
            theory: vec!["Anneal".to_string(), "Anneal.ForgeExportOpaqueTarget".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                ("Trusted.WithOpaque".to_string(), TrustTier::Vetted),
            ]),
        })
        .unwrap_err();
    assert_eq!((err_opq.code, err_opq.phase.as_str()), (1, "audit"), "{err_opq}");
    assert!(
        err_opq.message.contains("opaque export target Trusted.WithOpaque.opq"),
        "{err_opq}"
    );
    {
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove("Anneal.ForgeExportOpaqueTarget");
        adm.graph.remove("Anneal.ForgeExportOpaqueTarget");
        adm.artifacts.remove("Trusted.WithOpaque");
        adm.graph.remove("Trusted.WithOpaque");
    }

    compile_forged_module(
        &mut checker,
        &forged_src,
        &theory_lib,
        &[],
        "Anneal.HelperTheory",
        "prelude\nimport Init.Core\ndef Anneal.HelperTheory.val : Nat := 0\n",
    );
    for (label, trusted_mod, entry_expr, expected_sub) in [
        (
            "role_edge",
            "Trusted.ForgeAliasEdge",
            "(`Trusted.ForgeAliasEdge.bad, `Anneal.HelperTheory.val)",
            "references Anneal.HelperTheory.val from non-Trusted module Anneal.HelperTheory",
        ),
        (
            "unsafe_target",
            "Trusted.ForgeAliasUnsafe",
            "(`Trusted.ForgeAliasUnsafe.bad, `unsafeCast)",
            "disallowed unsafe/partial/axiom export target unsafeCast",
        ),
    ] {
        compile_forged_module(
            &mut checker,
            &forged_src,
            &theory_lib,
            &[],
            trusted_mod,
            "prelude\nimport Init.Core\ndef Trusted.dummyVal : Nat := 0\n",
        );
        let olean_path = theory_lib.join(format!("{}.olean", trusted_mod.replace('.', "/")));
        let patch_src = forged_src.join(format!("patch_{label}.lean"));
        fs::write(
            &patch_src,
            format!(
                "import Lean\nopen Lean in\ndef main : IO Unit := do\n  \
                   let p := System.FilePath.mk {:?}\n  \
                   let (data, _) ← readModuleData p\n  \
                   let e : Array EnvExtensionEntry := unsafe unsafeCast \
                     (#[{entry_expr}] : Array (Name × Name))\n  \
                   saveModuleData p `{trusted_mod} \
                     {{ data with entries := data.entries.push (Lean.aliasExtension.name, e) }}\n",
                olean_path.to_string_lossy()
            ),
        )
        .unwrap();
        checker
            .process(
                label,
                &["-j1".into(), "-M2048".into(), "--run".into(), patch_src.to_string_lossy().into()],
            )
            .unwrap();
        let err = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string(), trusted_mod.to_string()],
                theory: vec!["Anneal".to_string(), "Anneal.HelperTheory".to_string()],
                module_tiers: BTreeMap::from([
                    ("Trusted".to_string(), TrustTier::Vetted),
                    (trusted_mod.to_string(), TrustTier::Vetted),
                ]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{label}: {err}");
        assert!(err.message.contains(expected_sub), "{label}: {err}");
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove(trusted_mod);
        adm.graph.remove(trusted_mod);
    }
    {
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove("Anneal.HelperTheory");
        adm.graph.remove("Anneal.HelperTheory");
    }

    // Forged `_root_`, `_private`, interleaved `_private`/`_root_`, and
    // malformed constant names in Pass-1 `theory/` `.olean`s must be rejected
    // by `validateRepoConstant`.
    for (label, name_lean_expr, expected_sub) in [
        (
            "repo_root_trusted",
            "`_root_.Trusted.spoof",
            "non-Trusted module Anneal.ForgeRepoConstNorm cannot declare constant _root_.Trusted.spoof in Trusted namespace",
        ),
        (
            "repo_root_priv_trusted",
            "Name.str (Name.str (Name.num (Name.str (Name.str `_root_ \"_private\") \"Anneal\") 0) \"Trusted\") \"spoof\"",
            "in Trusted namespace",
        ),
        (
            "repo_nested_priv_root_expected",
            "Name.str (Name.str (Name.num (Name.str (Name.str (Name.str (Name.num (Name.str `_private \"Anneal\") 0) \"_root_\") \"_private\") \"Anneal\") 0) \"Expected\") \"spoof\"",
            "in reserved kernel namespace Expected",
        ),
        (
            "repo_malformed_priv_nonum",
            "`_private.NoNum.Trusted.spoof",
            "invalid constant identifier _private.NoNum.Trusted.spoof in Anneal.ForgeRepoConstNorm",
        ),
        (
            "repo_embedded_root",
            "`Foo._root_.Trusted.spoof",
            "invalid constant identifier Foo._root_.Trusted.spoof in Anneal.ForgeRepoConstNorm",
        ),
    ] {
        let norm_mod = "Anneal.ForgeRepoConstNorm";
        compile_forged_module(
            &mut checker,
            &forged_src,
            &theory_lib,
            &[],
            norm_mod,
            "prelude\nimport Init.Core\ndef Anneal.ForgeRepoConstNorm.ok : Nat := 0\n",
        );
        let olean_path = theory_lib.join("Anneal/ForgeRepoConstNorm.olean");
        let patch_src = forged_src.join(format!("patch_{label}.lean"));
        fs::write(
            &patch_src,
            format!(
                "import Lean\nopen Lean in\ndef main : IO Unit := do\n  \
                   let p := System.FilePath.mk {:?}\n  \
                   let (data, _) ← readModuleData p\n  \
                   let n : Name := {name_lean_expr}\n  \
                   let ci : ConstantInfo := .defnInfo {{ \
                     name := n, levelParams := [], type := .const `Nat [], \
                     value := .const `Nat.zero [], hints := .opaque, \
                     safety := .safe, all := [n] }}\n  \
                   saveModuleData p `{norm_mod} {{ data with \
                     constNames := data.constNames.push n, \
                     constants := data.constants.push ci }}\n",
                olean_path.to_string_lossy()
            ),
        )
        .unwrap();
        checker
            .process(
                label,
                &["-j1".into(), "-M2048".into(), "--run".into(), patch_src.to_string_lossy().into()],
            )
            .unwrap();
        let err = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: vec!["Anneal".to_string(), norm_mod.to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{label}: {err}");
        assert!(err.message.contains(expected_sub), "{label}: {err}");
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove(norm_mod);
        adm.graph.remove(norm_mod);
    }
    checker
}
