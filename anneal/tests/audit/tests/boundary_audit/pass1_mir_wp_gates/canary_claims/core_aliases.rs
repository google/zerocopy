// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Malformed or un-wired `Trusted.{Crate, CrateTheorem, UnitTheorem}` public
//! aliases and their Profile v2 counterparts.

use super::*;

pub(super) fn rejects_bad_mir_wp_core_aliases() {
    // Missing, non-definition, non-abbrev, wrong-module, universe-polymorphic,
    // or un-wired `Trusted.{Crate, CrateTheorem, UnitTheorem}` public aliases
    // and their Profile v2 counterparts are rejected fail-closed by
    // `verifyMirWpCoreTheorems`.
    for alias in [
        "Crate",
        "CrateTheorem",
        "UnitTheorem",
        "CrateV2",
        "CrateTheoremV2",
        "UnitTheoremV2",
    ] {
        let mut missing_alias = MirWpFixtureSpec::valid();
        missing_alias.public_alias_overrides.insert(alias.to_string(), None);
        expect_mir_wp_audit_policy_err(
            &missing_alias,
            &format!("missing required MIR public alias Trusted.{alias}"),
        );

        let mut non_abbrev_alias = MirWpFixtureSpec::valid();
        non_abbrev_alias.public_alias_overrides.insert(
            alias.to_string(),
            Some(format!("def {alias} := Trusted.MirSemantics.{alias}")),
        );
        expect_mir_wp_audit_policy_err(
            &non_abbrev_alias,
            &format!("alias Trusted.{alias} must be an abbrev (ReducibilityHints.abbrev)"),
        );

        let mut rewired_alias = MirWpFixtureSpec::valid();
        rewired_alias
            .public_alias_overrides
            .insert(alias.to_string(), Some(format!("abbrev {alias} : Prop := True")));
        expect_mir_wp_audit_policy_err(
            &rewired_alias,
            &format!("alias Trusted.{alias} must directly alias Trusted.MirSemantics.{alias}"),
        );

        let mut non_def_alias = MirWpFixtureSpec::valid();
        non_def_alias
            .public_alias_overrides
            .insert(alias.to_string(), Some(format!("theorem {alias} : True := True.intro")));
        expect_mir_wp_audit_policy_err(
            &non_def_alias,
            &format!("expected Trusted.{alias} to be a definition"),
        );

        let mut poly_alias = MirWpFixtureSpec::valid();
        poly_alias.public_alias_overrides.insert(
            alias.to_string(),
            Some(format!("abbrev {alias}.{{u}} : Type u → Prop := fun _ => True")),
        );
        expect_mir_wp_audit_policy_err(
            &poly_alias,
            &format!("alias Trusted.{alias} must have no universe parameters"),
        );
    }

    let mut wrong_mod_alias = MirWpFixtureSpec::valid();
    wrong_mod_alias.public_alias_overrides.insert("UnitTheorem".to_string(), None);
    wrong_mod_alias.mir_ast_extra = "\
        namespace Trusted\n\
        abbrev UnitTheorem : Prop := True\n\
        end Trusted"
        .to_string();
    expect_mir_wp_audit_policy_err(
        &wrong_mod_alias,
        "expected Trusted.UnitTheorem to be defined in Trusted.MirSemantics, found Trusted.MirAst",
    );

    let mut cross_wired_alias = MirWpFixtureSpec::valid();
    cross_wired_alias.public_alias_overrides.insert(
        "UnitTheorem".to_string(),
        Some("noncomputable abbrev UnitTheorem := Trusted.MirSemantics.CrateTheorem".to_string()),
    );
    expect_mir_wp_audit_policy_err(
        &cross_wired_alias,
        "alias Trusted.UnitTheorem must directly alias Trusted.MirSemantics.UnitTheorem",
    );

    // A Profile v2 alias wired to its Profile v1 counterpart is rejected.
    for (alias, v1_target) in [
        ("CrateV2", "Crate"),
        ("CrateTheoremV2", "CrateTheorem"),
        ("UnitTheoremV2", "UnitTheorem"),
    ] {
        let mut v1_wired_alias = MirWpFixtureSpec::valid();
        v1_wired_alias.public_alias_overrides.insert(
            alias.to_string(),
            Some(format!(
                "noncomputable abbrev {alias} := Trusted.MirSemantics.{v1_target}"
            )),
        );
        expect_mir_wp_audit_policy_err(
            &v1_wired_alias,
            &format!("alias Trusted.{alias} must directly alias Trusted.MirSemantics.{alias}"),
        );
    }
}
