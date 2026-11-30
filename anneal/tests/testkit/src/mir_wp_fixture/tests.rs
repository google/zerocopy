// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{fs, path::Path};

use super::*;
use crate::toolchain::ToolchainEnv;

#[path = "tests/canary_parity.rs"]
mod canary_parity;
#[path = "tests/core_and_render.rs"]
mod core_and_render;
#[path = "tests/parse.rs"]
mod parse;

#[test]
fn synthetic_mir_wp_fixture_matches_trusted_boundary_lean_100_percent() {
    let repo_root = ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))
        .expect("resolve anneal repo root");
    let tb_path = repo_root.join("trusted/audit/TrustedBoundary.lean");
    let source =
        fs::read_to_string(&tb_path).unwrap_or_else(|e| panic!("read {}: {e}", tb_path.display()));
    let body = parse::extract_verify_mir_wp_body(&source);
    canary_parity::verify_canary_list_parity(body);
    core_and_render::verify_core_claims_aliases_and_render(&repo_root, body);
}

#[test]
fn theory_umbrella_module_supports_domain_umbrella_and_rejects_invalid_names() {
    let repo_root = ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))
        .expect("resolve anneal repo root");

    let default_spec = MirWpFixtureSpec::valid();
    assert_eq!(
        default_spec.theory_umbrella_rel_path().unwrap(),
        Path::new("theory/Anneal/Wp.lean")
    );
    assert_eq!(default_spec.render_theory_umbrella_import().unwrap(), "import Anneal.Wp\n");

    let wp_mod_spec = MirWpFixtureSpec::valid_module_style();
    assert_eq!(wp_mod_spec.theory_umbrella_rel_path().unwrap(), Path::new("theory/Anneal/Wp.lean"));
    assert_eq!(wp_mod_spec.render_theory_umbrella_import().unwrap(), "public import Anneal.Wp\n");
    assert_eq!(
        wp_mod_spec.render_anneal(),
        "module\n\
         prelude\n\
         public import Init.NotationExtra\n\
         public import Trusted\n\
         public import Anneal.MirWp\n"
    );
    let fix = wp_mod_spec
        .materialize(&repo_root, "test-mir-wp-domain-", OleanCachePolicy::Isolated)
        .expect("materialize domain umbrella fixture");
    assert!(fix.root().join("theory/Anneal/Wp.lean").is_file());
    assert!(!fix.root().join("theory/Anneal.lean").exists());

    let mut legacy_spec = MirWpFixtureSpec::valid();
    legacy_spec.theory_umbrella_module = "Anneal".to_string();
    assert_eq!(legacy_spec.theory_umbrella_rel_path().unwrap(), Path::new("theory/Anneal.lean"));
    assert_eq!(legacy_spec.render_theory_umbrella_import().unwrap(), "import Anneal\n");
    let legacy_fix = legacy_spec
        .materialize(&repo_root, "test-mir-wp-legacy-", OleanCachePolicy::Isolated)
        .expect("materialize legacy synthetic umbrella fixture");
    assert!(legacy_fix.root().join("theory/Anneal.lean").is_file());
    assert!(!legacy_fix.root().join("theory/Anneal/Wp.lean").exists());

    for bad in [
        "",
        "Other",
        "Anneal.",
        "Anneal..Wp",
        "Anneal/Wp",
        "../Escape",
        "Anneal.1bad",
        "Anneal.MirWp",
        "Anneal.MirWp.Canaries",
    ] {
        let mut invalid = MirWpFixtureSpec::valid();
        invalid.theory_umbrella_module = bad.to_string();
        assert!(
            invalid.theory_umbrella_rel_path().is_err(),
            "expected invalid theory_umbrella_module {bad:?} to fail closed"
        );
        assert!(invalid.render_theory_umbrella_import().is_err());
    }
}

#[test]
fn render_anneal_and_ident_segment_validation_cover_variants() {
    let mut mod_legacy = MirWpFixtureSpec::valid_module_style();
    mod_legacy.theory_umbrella_module = "Anneal".to_string();
    mod_legacy.anneal_extra = "-- extra_anneal".to_string();
    assert_eq!(
        mod_legacy.render_anneal(),
        "module\nprelude\npublic import Init.NotationExtra\npublic import Trusted\n\
         public import Trusted.MirAst\npublic import Trusted.MirSemantics\n\
         public import Anneal.MirWp\n-- extra_anneal\n"
    );

    let mut plain = MirWpFixtureSpec::valid();
    plain.theory_umbrella_module = "Anneal._Sub2.Wp_3".to_string();
    assert_eq!(
        plain.theory_umbrella_rel_path().unwrap(),
        Path::new("theory/Anneal/_Sub2/Wp_3.lean")
    );
    assert_eq!(plain.render_theory_umbrella_import().unwrap(), "import Anneal._Sub2.Wp_3\n");
    assert_eq!(
        plain.render_anneal(),
        "prelude\nimport Init.NotationExtra\nimport Trusted\nimport Trusted.MirAst\n\
         import Trusted.MirSemantics\nimport Anneal.MirWp\n"
    );
    plain.anneal_extra = "-- plain_extra".to_string();
    assert!(plain.render_anneal().ends_with("import Anneal.MirWp\n-- plain_extra\n"));

    for bad in ["Anneal.2bad", "Anneal.a-b", "Anneal.α"] {
        let mut invalid = MirWpFixtureSpec::valid();
        invalid.theory_umbrella_module = bad.to_string();
        assert!(invalid.theory_umbrella_rel_path().is_err(), "{bad:?} should fail");
    }
}

#[test]
fn render_ast_semantics_and_wp_respect_overrides_and_module_syntax() {
    let mut spec = MirWpFixtureSpec::valid();
    spec.mir_ast_extra = "-- ast_extra".to_string();
    spec.mir_wp_extra = "-- wp_extra".to_string();
    spec.wp_soundness_claim = None;
    spec.exec_soundness_claim_v2 = None;
    spec.wp_soundness_proof = None;
    spec.safe_contract_soundness_proof_v2 = None;
    spec.canary_claim_overrides.insert(
        "CanaryPositiveAddAnnealClaim".into(),
        Some("def CustomCanaryClaim : Prop := True".into()),
    );
    spec.canary_claim_overrides.insert("CanaryPositiveEmptyUnitFnClaim".into(), None);
    spec.public_alias_overrides.insert("Crate".into(), Some("abbrev CustomCrate := Nat".into()));
    spec.public_alias_overrides.insert("UnitTheoremV2".into(), None);

    let ast = spec.render_mir_ast();
    assert!(
        ast.contains("import Init.NotationExtra\n")
            && !ast.starts_with("-- anneal-trust-tier: candidate:mir_ast\nmodule")
    );
    assert!(
        ast.contains("def placeholder : Nat := 0\n")
            && ast.ends_with("end Trusted.MirAst\n-- ast_extra\n")
    );

    let sem = spec.render_mir_semantics();
    assert!(!sem.contains("def WpSoundnessClaim") && !sem.contains("def ExecSoundnessClaimV2"));
    assert!(
        sem.contains("def WpFaultSoundnessClaim")
            && sem.contains("def SafeContractSoundnessClaimV2")
    );
    assert!(sem.contains("def CustomCanaryClaim : Prop := True\n"));
    assert!(
        !sem.contains("CanaryPositiveAddAnnealClaim")
            && !sem.contains("CanaryPositiveEmptyUnitFnClaim")
    );
    assert!(sem.contains("abbrev CustomCrate := Nat\n") && !sem.contains("abbrev Crate :="));
    assert!(!sem.contains("abbrev UnitTheoremV2"));

    let wp = spec.render_mir_wp();
    assert!(wp.starts_with("prelude\nimport Init.NotationExtra\n"));
    assert!(
        !wp.contains("wellFormed_and_spec_of_wp")
            && !wp.contains("safeContract_soundness_of_execV2")
    );
    assert!(wp.contains("reaches_fault_and_exclusive_of_wpFault") && wp.ends_with("-- wp_extra\n"));

    spec.module_syntax = true;
    let mod_ast = spec.render_mir_ast();
    assert!(
        mod_ast.contains(
            "module\nprelude\npublic import Init.NotationExtra\n@[expose] public section\n"
        )
    );
    assert!(!mod_ast.contains("def placeholder") && mod_ast.ends_with("-- ast_extra\nend\n"));
    let mod_sem = spec.render_mir_semantics();
    assert!(
        mod_sem.contains("public import Trusted.MirAst\n@[expose] public section\n")
            && mod_sem.ends_with("end Trusted\nend\n")
    );
    let mod_wp = spec.render_mir_wp();
    assert!(mod_wp.contains("public import Trusted.MirSemantics\npublic section\nnamespace Anneal.MirWp\n@[expose] def wpProg"));
    assert!(mod_wp.ends_with("-- wp_extra\nend\n"));
}

#[test]
fn render_canaries_and_materialize_handle_toggles_overrides_and_errors() {
    let repo_root = ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))
        .expect("resolve anneal repo root");

    let mut no_can = MirWpFixtureSpec::valid();
    no_can.include_canaries_module = false;
    assert!(no_can.render_canaries().is_none());
    let fix = no_can
        .materialize(&repo_root, "test-mir-wp-no-can-", OleanCachePolicy::Isolated)
        .expect("materialize without canaries");
    assert!(fix.root().join("trusted/lean/Trusted/MirAst.lean").is_file());
    assert!(fix.root().join("trusted/lean/Trusted/MirSemantics.lean").is_file());
    assert!(fix.root().join("theory/Anneal/MirWp.lean").is_file());
    assert!(fix.root().join("theory/Anneal/Wp.lean").is_file());
    assert!(!fix.root().join("theory/Anneal/MirWp/Canaries.lean").exists());

    let mut with_can = MirWpFixtureSpec::valid();
    with_can.canaries_extra = "-- can_extra".to_string();
    with_can.canary_proof_overrides.insert(
        "canary_positive_add_anneal".into(),
        Some("theorem custom_p : True := True.intro".into()),
    );
    with_can.canary_proof_overrides.insert("canary_positive_empty_unit_fn".into(), None);
    let plain_can = with_can.render_canaries().expect("plain canaries");
    assert!(plain_can.starts_with("prelude\nimport Init.NotationExtra\n"));
    assert!(plain_can.contains("theorem custom_p : True := True.intro\n"));
    assert!(
        !plain_can.contains("canary_positive_add_anneal")
            && !plain_can.contains("canary_positive_empty_unit_fn")
    );
    assert!(
        plain_can.contains("theorem canary_positive_stmts_and_cf_anneal")
            && plain_can.ends_with("end Anneal.MirWp\n-- can_extra\n")
    );

    with_can.module_syntax = true;
    let mod_can = with_can.render_canaries().expect("module canaries");
    assert!(
        mod_can.starts_with(
            "module\nprelude\npublic import Init.NotationExtra\npublic import Trusted\n"
        )
    );
    assert!(
        mod_can.contains("public section\nnamespace Anneal.MirWp\n")
            && mod_can.ends_with("-- can_extra\nend\n")
    );

    let mut bad = MirWpFixtureSpec::valid();
    bad.theory_umbrella_module = "Anneal.2bad".to_string();
    assert!(bad.materialize(&repo_root, "test-mir-wp-bad-", OleanCachePolicy::Isolated).is_err());
    assert!(bad.materialize_into(&fix).is_err());
}
