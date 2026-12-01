// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 4 of the `autoParam` test: the same isolation checks in Pass 2
//! `"correspondence-preflight"` and `"correspondence-audit"`.

use super::*;

/// Runs the Pass 2 `autoParam`, `Lean.Syntax`, and alias checks.
pub(super) fn checks_correspondence_autoparam_isolation(
    mut checker: Checker,
    forged_src: PathBuf,
    stage: PathBuf,
    theory_lib: PathBuf,
) {
    // 4. Pass-2 `"correspondence-preflight"` and `"correspondence-audit"`
    //    coverage for the same `Init.Meta*` / `autoParam` / `Lean.Syntax` /
    //    alias isolation checks.
    let corr_pf_dir = stage.join("src/corr-auto-pf");
    fs::create_dir_all(&corr_pf_dir).unwrap();
    let trusted_base_src = checker.modules()["Trusted"].clone();
    for (label, body, expected_msg) in [
        (
            "corr_pf_init_meta",
            "prelude\nimport Init.Core\nimport Init.Meta.Defs\ndef Anneal.CorrMeta.x : Nat := 0\n",
            "disallowed sysroot import Init.Meta.Defs",
        ),
        (
            "corr_pf_syntax_node",
            "prelude\nimport Init.Core\ndef Anneal.CorrStx.x := Lean.Syntax.node\n",
            "disallowed reference Lean.Syntax.node",
        ),
        (
            "corr_pf_auto_param",
            "prelude\nimport Init.Core\ndef Anneal.CorrAp.x (h : autoParam (0 = 0) y) : Nat := 0\n",
            "disallowed reference autoParam",
        ),
    ] {
        let p = corr_pf_dir.join(format!("{label}.lean"));
        fs::write(&p, body).unwrap();
        let err = checker
            .inspect(InspectorRequest::CorrespondencePreflight {
                search_path: vec![theory_lib.clone()],
                trusted: vec!["Trusted".to_string()],
                theory: Vec::new(),
                vendor_miri: Vec::new(),
                base_trusted_sources: vec![("Trusted".to_string(), trusted_base_src.clone())],
                sources: vec![(format!("Anneal.{label}"), p)],
            })
            .unwrap_err();
        assert_eq!(
            (err.code, err.phase.as_str()),
            (1, "correspondence-preflight"),
            "{label}: {err}"
        );
        assert!(err.message.contains(expected_msg), "{label}: {err}");
    }

    let corr_mod = "Anneal.CorrForgedObfAuto";
    compile_forged_module(
        &mut checker,
        &forged_src,
        &theory_lib,
        &[],
        corr_mod,
        "prelude\nimport Init.Core\n\
         def Anneal.CorrForgedObfAuto.f._auto_1 : Lean.Syntax :=\n  \
           let a := Lean.mkAtom \"x\"\n  a\n\
         def Anneal.CorrForgedObfAuto.f (_h : autoParam (0 = 0) Anneal.CorrForgedObfAuto.f._auto_1) : Nat := 0\n",
    );
    let err_ca = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![theory_lib.clone()],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec![corr_mod.to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!((err_ca.code, err_ca.phase.as_str()), (1, "correspondence-audit"), "{err_ca}");
    assert!(err_ca.message.contains("disallowed non-literal autoParam tactic"), "{err_ca}");
    {
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove(corr_mod);
        adm.graph.remove(corr_mod);
    }

    let corr_alias_mod = "Anneal.CorrForgedTrustedAlias";
    compile_forged_module(
        &mut checker,
        &forged_src,
        &theory_lib,
        &[],
        corr_alias_mod,
        "prelude\nimport Init.Core\n\
         namespace Anneal.Foo.Trusted\ndef fake : Nat := 0\nend Anneal.Foo.Trusted\n\
         export Anneal.Foo (Trusted.fake)\n",
    );
    let err_ca_alias = checker
        .inspect(InspectorRequest::CorrespondenceAudit {
            search_path: vec![theory_lib.clone()],
            trusted: vec!["Trusted".to_string()],
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: vec![corr_alias_mod.to_string()],
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(
        (err_ca_alias.code, err_ca_alias.phase.as_str()),
        (1, "correspondence-audit"),
        "{err_ca_alias}"
    );
    assert!(
        err_ca_alias.message.contains("cannot export alias Trusted.fake in Trusted namespace"),
        "{err_ca_alias}"
    );
}
