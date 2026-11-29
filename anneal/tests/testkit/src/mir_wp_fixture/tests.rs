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
