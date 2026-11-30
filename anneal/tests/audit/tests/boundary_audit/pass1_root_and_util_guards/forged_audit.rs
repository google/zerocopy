// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compiled `.olean` Pass 1 forged target-root and panic-ref audits.

use super::{super::*, forged_cases::FORGED_CASES};

pub(super) fn check_forged_olean_target_roots_and_panic_refs(
    checker: &mut Checker,
    forged_src: &Path,
    theory_lib: &Path,
) {
    // 3. Forged `.olean` artifacts bypassing surface `"preflight"` are
    // independently rejected in Pass-1 `"audit"` (`validateRepoConstant`,
    // `validateRepoAliases`, and `validateRepoAutoParamAndMeta`).
    for &(module, imports, body, expected_msg) in FORGED_CASES {
        compile_forged_module(checker, forged_src, theory_lib, imports, module, body);
        let err = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: vec!["Anneal".to_string(), module.to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{module}: {err}");
        assert!(err.message.contains(expected_msg), "{module}: {err}");
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove(module);
        adm.graph.remove(module);
    }

    // Forged `Lean.aliasExtension` entries exporting panic or `'!'`-helper
    // alias names (`isForbiddenRepoPanicRef aliasUser`) to benign targets are
    // rejected in Pass-1 `"audit"` (`validateRepoAliases`).
    for (label, alias_mod, entry_expr, expected_msg) in [
        (
            "panic_alias",
            "Anneal.ForgePanicAlias",
            "(`panicCore, `Anneal.ForgePanicAlias.ok)",
            "disallowed export alias panicCore in Anneal.ForgePanicAlias",
        ),
        (
            "bang_alias",
            "Anneal.ForgeBangAlias",
            "(`Anneal.ForgeBangAlias.bad!, `Anneal.ForgeBangAlias.ok)",
            "disallowed export alias Anneal.ForgeBangAlias.bad! in Anneal.ForgeBangAlias",
        ),
    ] {
        compile_forged_module(
            checker,
            forged_src,
            theory_lib,
            &[],
            alias_mod,
            &format!("prelude\nimport Init.Core\ndef {alias_mod}.ok : Prop := True\n"),
        );
        let olean_path = theory_lib.join(format!("{}.olean", alias_mod.replace('.', "/")));
        let patch_src = forged_src.join(format!("patch_{label}.lean"));
        fs::write(
            &patch_src,
            format!(
                "import Lean\nopen Lean in\ndef main : IO Unit := do\n  \
                   let p := System.FilePath.mk {:?}\n  \
                   let (data, _) ← readModuleData p\n  \
                   let e : Array EnvExtensionEntry := unsafe unsafeCast \
                     (#[{entry_expr}] : Array (Name × Name))\n  \
                   saveModuleData p `{alias_mod} \
                     {{ data with entries := data.entries.push (Lean.aliasExtension.name, e) }}\n",
                olean_path.to_string_lossy()
            ),
        )
        .unwrap();
        checker
            .process(
                label,
                &[
                    "-j1".into(),
                    "-M2048".into(),
                    "--run".into(),
                    patch_src.to_string_lossy().into(),
                ],
            )
            .unwrap();
        let err = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: vec!["Anneal".to_string(), alias_mod.to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{label}: {err}");
        assert!(err.message.contains(expected_msg), "{label}: {err}");
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove(alias_mod);
        adm.graph.remove(alias_mod);
    }

    // 4. `Init.GetElem`'s `List.get!Internal` inside a proof-irrelevant
    // `.thmInfo` proof value (emitted by `Lean.Meta.mkStringLitNeProof` for
    // `simp` on distinct string literals in Pass 2) remains admitted in
    // compiled `.olean` audits while `ForgeListGetBangDef`,
    // `ForgeListGetBangThmType`, and `ForgePanicInThmProof` above fail closed.
    let thm_proof_mod = "Anneal.ValidListGetBangInThmProof";
    compile_forged_module(
        checker,
        forged_src,
        theory_lib,
        &["Init.GetElem", "Init.NotationExtra"],
        thm_proof_mod,
        "prelude\nimport Init.GetElem\nimport Init.NotationExtra\n\
         theorem Anneal.ValidListGetBangInThmProof.x : (1 : Nat) = 1 :=\n\
           Eq.refl (List.get!Internal [1] 0)\n",
    );
    checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal".to_string(), thm_proof_mod.to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .expect("List.get!Internal inside erased .thmInfo proof value must remain admitted");
    let adm = checker.admitted_mut().unwrap();
    adm.artifacts.remove(thm_proof_mod);
    adm.graph.remove(thm_proof_mod);
}
