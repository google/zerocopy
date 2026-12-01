// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Core WP claim, public alias, and synthetic module rendering checks.

use std::path::Path;

use super::parse::{backtick_names, contains_lean_ident_token, parse_core_require_claim_proofs};
use crate::{
    audit_fixture::OleanCachePolicy,
    mir_wp_fixture::{CORE_WP_CLAIMS, MirWpFixtureSpec, PUBLIC_MIR_ALIASES},
};

pub(super) fn verify_core_claims_aliases_and_render(repo_root: &Path, body: &str) {
    // 2. Verify all three core WP / Profile v2 soundness
    //    `requireClaimProof` calls and their required constants against
    //    `MirWpFixtureSpec::valid()`.
    let spec = MirWpFixtureSpec::valid();
    let parsed_core = parse_core_require_claim_proofs(body);
    assert_eq!(
        parsed_core.len(),
        CORE_WP_CLAIMS.len(),
        "CORE_WP_CLAIMS count drifted from TrustedBoundary.lean"
    );
    let core_claim_bodies = [
        spec.wp_soundness_claim.as_deref().unwrap(),
        spec.wp_fault_soundness_claim.as_deref().unwrap(),
        spec.exec_soundness_claim_v2.as_deref().unwrap(),
        spec.safe_contract_soundness_claim_v2.as_deref().unwrap(),
    ];
    let core_proof_bodies = [
        spec.wp_soundness_proof.as_deref().unwrap(),
        spec.wp_fault_soundness_proof.as_deref().unwrap(),
        spec.exec_soundness_proof_v2.as_deref().unwrap(),
        spec.safe_contract_soundness_proof_v2.as_deref().unwrap(),
    ];
    for (((tb_claim, tb_param, tb_proof, tb_reqs), &(c, p, pr)), idx) in
        parsed_core.iter().zip(CORE_WP_CLAIMS.iter()).zip(0usize..)
    {
        assert_eq!((tb_claim.as_str(), tb_param.as_str(), tb_proof.as_str()), (c, p, pr));
        assert!(
            contains_lean_ident_token(core_claim_bodies[idx], c),
            "core claim decl missing {c}: {}",
            core_claim_bodies[idx]
        );
        for req in tb_reqs {
            assert!(
                contains_lean_ident_token(core_claim_bodies[idx], req),
                "core claim {c} missing required constant token {req:?}: {}",
                core_claim_bodies[idx]
            );
        }
        assert!(
            contains_lean_ident_token(core_proof_bodies[idx], pr),
            "core proof decl missing {pr}: {}",
            core_proof_bodies[idx]
        );
        assert!(
            contains_lean_ident_token(core_proof_bodies[idx], &format!("Anneal.MirWp.{p}")),
            "core proof decl missing Anneal.MirWp.{p}: {}",
            core_proof_bodies[idx]
        );
    }

    // 3. Verify public aliases (`Trusted.Crate`, `Trusted.CrateTheorem`,
    //    `Trusted.UnitTheorem`, `Trusted.CrateV2`,
    //    `Trusted.CrateTheoremV2`, `Trusted.UnitTheoremV2`).
    let alias_marker = "for (aliasName, targetName) in [";
    let alias_start = body.find(alias_marker).expect("alias loop in verifyMirWpCoreTheorems")
        + alias_marker.len();
    let alias_end = body[alias_start..].find("] do").expect("closing `] do` for alias loop");
    let alias_names = backtick_names(&body[alias_start..alias_start + alias_end]);
    let parsed_aliases: Vec<(&str, &str)> = alias_names
        .chunks_exact(2)
        .map(|pair| {
            (
                pair[0].strip_prefix("Trusted.").unwrap(),
                pair[1].strip_prefix("Trusted.MirSemantics.").unwrap(),
            )
        })
        .collect();
    assert_eq!(
        parsed_aliases, PUBLIC_MIR_ALIASES,
        "PUBLIC_MIR_ALIASES drifted from TrustedBoundary.lean"
    );

    // 4. Smoke-check rendering and materialization of both standard and
    //    `module`-syntax baseline specs.
    assert!(spec.render_mir_semantics().contains("ExecSoundnessClaimV2"));
    assert!(spec.render_mir_semantics().contains("CrateTheoremV2"));
    assert!(spec.render_mir_wp().contains("def execProgV2 : Nat := 0"));
    for candidate in [spec, MirWpFixtureSpec::valid_module_style()] {
        let fix =
            candidate.materialize(repo_root, "test-mir-wp-", OleanCachePolicy::Isolated).unwrap();
        assert!(fix.root().join("trusted/lean/Trusted/MirAst.lean").is_file());
        assert!(fix.root().join("trusted/lean/Trusted/MirSemantics.lean").is_file());
        assert!(fix.root().join("theory/Anneal/MirWp.lean").is_file());
        assert!(fix.root().join("theory/Anneal/MirWp/Canaries.lean").is_file());
        assert!(fix.root().join("theory/Anneal/Wp.lean").is_file());
        assert!(!fix.root().join("theory/Anneal.lean").exists());
    }
    let mod_spec = MirWpFixtureSpec::valid_module_style();
    assert!(mod_spec.render_mir_ast().contains("\nmodule\n"));
    assert!(!mod_spec.render_mir_ast().contains("placeholder"));
    assert!(MirWpFixtureSpec::valid().render_mir_ast().contains("def placeholder : Nat := 0"));
    assert!(mod_spec.render_mir_semantics().contains("ExecSoundnessClaimV2"));
    assert!(mod_spec.render_mir_semantics().contains("CrateTheoremV2"));
    assert!(mod_spec.render_mir_wp().contains("@[expose] def execProgV2"));
}

#[cfg(test)]
mod unit_tests {
    use super::*;
    use crate::ToolchainEnv;

    fn repo_root() -> std::path::PathBuf {
        ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))
            .expect("resolve anneal repo root")
    }

    fn format_core_claims(claims: &[(&str, &str, &str)]) -> String {
        let mut out = String::new();
        for (claim, param, proof) in claims {
            out.push_str(&format!(
                "requireClaimProof `Trusted.MirSemantics.{claim} \
                 `Anneal.MirWp.{param} `Anneal.MirWp.{proof} \
                 [`Trusted.MirSemantics.{claim}]\n",
            ));
        }
        out.push_str("let posClaim\n");
        out
    }

    fn format_aliases(aliases: &[(&str, &str)]) -> String {
        let mut out = String::from("for (aliasName, targetName) in [\n");
        for (alias, target) in aliases {
            out.push_str(&format!("  (`Trusted.{alias}, `Trusted.MirSemantics.{target}),\n"));
        }
        out.push_str("] do\n");
        out
    }

    fn valid_synthetic_body() -> String {
        format!("{}{}", format_core_claims(CORE_WP_CLAIMS), format_aliases(PUBLIC_MIR_ALIASES),)
    }

    #[test]
    fn verify_core_claims_aliases_and_render_accepts_synthetic_body() {
        verify_core_claims_aliases_and_render(&repo_root(), &valid_synthetic_body());
    }

    #[test]
    #[should_panic(
        expected = "core claim WpSoundnessClaim missing required constant token \"MissingConstToken\""
    )]
    fn rejects_missing_required_constant_token() {
        let body = valid_synthetic_body().replacen(
            "`Trusted.MirSemantics.WpSoundnessClaim]",
            "`Trusted.MirSemantics.MissingConstToken]",
            1,
        );
        verify_core_claims_aliases_and_render(&repo_root(), &body);
    }

    #[test]
    #[should_panic(expected = "CORE_WP_CLAIMS count drifted from TrustedBoundary.lean")]
    fn rejects_core_claim_count_mismatch() {
        let body = format!(
            "{}{}",
            format_core_claims(&CORE_WP_CLAIMS[..CORE_WP_CLAIMS.len() - 1]),
            format_aliases(PUBLIC_MIR_ALIASES),
        );
        verify_core_claims_aliases_and_render(&repo_root(), &body);
    }

    #[test]
    #[should_panic(
        expected = "left: (\"WrongSoundnessClaim\", \"wpProg\", \"wellFormed_and_spec_of_wp\")"
    )]
    fn rejects_core_claim_name_mismatch() {
        let body = valid_synthetic_body().replacen(
            "requireClaimProof `Trusted.MirSemantics.WpSoundnessClaim ",
            "requireClaimProof `Trusted.MirSemantics.WrongSoundnessClaim ",
            1,
        );
        verify_core_claims_aliases_and_render(&repo_root(), &body);
    }

    #[test]
    #[should_panic(
        expected = "left: (\"WpSoundnessClaim\", \"wrongProg\", \"wellFormed_and_spec_of_wp\")"
    )]
    fn rejects_core_param_mismatch() {
        let mut claims = CORE_WP_CLAIMS.to_vec();
        claims[0].1 = "wrongProg";
        let body = format!("{}{}", format_core_claims(&claims), format_aliases(PUBLIC_MIR_ALIASES));
        verify_core_claims_aliases_and_render(&repo_root(), &body);
    }

    #[test]
    #[should_panic(expected = "left: (\"WpSoundnessClaim\", \"wpProg\", \"wrong_proof_decl\")")]
    fn rejects_core_proof_decl_mismatch() {
        let mut claims = CORE_WP_CLAIMS.to_vec();
        claims[0].2 = "wrong_proof_decl";
        let body = format!("{}{}", format_core_claims(&claims), format_aliases(PUBLIC_MIR_ALIASES));
        verify_core_claims_aliases_and_render(&repo_root(), &body);
    }

    #[test]
    #[should_panic(expected = "unexpected core param: Other.wpProg")]
    fn rejects_missing_wp_param_namespace_prefix() {
        let body = valid_synthetic_body().replacen("`Anneal.MirWp.wpProg ", "`Other.wpProg ", 1);
        verify_core_claims_aliases_and_render(&repo_root(), &body);
    }

    #[test]
    #[should_panic(
        expected = "PUBLIC_MIR_ALIASES drifted from TrustedBoundary.lean\n  left: [(\"Crate\", \"WrongTarget\")"
    )]
    fn rejects_public_mir_alias_entry_mismatch() {
        let mut aliases = PUBLIC_MIR_ALIASES.to_vec();
        aliases[0].1 = "WrongTarget";
        let body = format!("{}{}", format_core_claims(CORE_WP_CLAIMS), format_aliases(&aliases));
        verify_core_claims_aliases_and_render(&repo_root(), &body);
    }

    #[test]
    #[should_panic(expected = "PUBLIC_MIR_ALIASES drifted from TrustedBoundary.lean")]
    fn rejects_public_mir_alias_count_mismatch() {
        let body = format!(
            "{}{}",
            format_core_claims(CORE_WP_CLAIMS),
            format_aliases(&PUBLIC_MIR_ALIASES[..PUBLIC_MIR_ALIASES.len() - 1]),
        );
        verify_core_claims_aliases_and_render(&repo_root(), &body);
    }

    #[test]
    #[should_panic(expected = "alias loop in verifyMirWpCoreTheorems")]
    fn rejects_missing_alias_loop_marker() {
        let body = valid_synthetic_body()
            .replace("for (aliasName, targetName) in [", "for (aliasName, targetName) in {");
        verify_core_claims_aliases_and_render(&repo_root(), &body);
    }

    #[test]
    #[should_panic(expected = "closing `] do` for alias loop")]
    fn rejects_missing_alias_loop_closing_bracket() {
        let body = valid_synthetic_body().replace("] do", "} do");
        verify_core_claims_aliases_and_render(&repo_root(), &body);
    }
}
