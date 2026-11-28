// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The theory umbrella and `Anneal` modules, and writing a whole fixture
//! into a [`LeanAuditFixture`].

use super::*;

impl MirWpFixtureSpec {
    /// Validate `self.theory_umbrella_module` as `"Anneal"` or an
    /// `"Anneal.<Sub>..."` dotted Lean module name and return its relative path
    /// under an Anneal root (e.g., `"theory/Anneal.lean"` or
    /// `"theory/Anneal/Wp.lean"`).
    pub fn theory_umbrella_rel_path(&self) -> TestResult<PathBuf> {
        let module = self.theory_umbrella_module.as_str();
        let segments: Vec<&str> = module.split('.').collect();
        if segments.first().copied() != Some("Anneal")
            || !segments.iter().copied().all(is_valid_lean_ident_segment)
        {
            return Err(format!(
                "theory_umbrella_module must be `Anneal` or `Anneal.<Sub>...` with valid Lean \
                 identifier segments, got {module:?}"
            ));
        }
        if matches!(module, "Anneal.MirWp" | "Anneal.MirWp.Canaries") {
            return Err(format!(
                "theory_umbrella_module must not collide with reserved generated module {module:?}"
            ));
        }
        Ok(PathBuf::from(format!("theory/{}.lean", segments.join("/"))))
    }

    /// Render the `import` (or `public import` when `self.module_syntax` is
    /// `true`) line targeting `self.theory_umbrella_module`.
    pub fn render_theory_umbrella_import(&self) -> TestResult<String> {
        self.theory_umbrella_rel_path()?;
        if self.module_syntax {
            Ok(format!("public import {}\n", self.theory_umbrella_module))
        } else {
            Ok(format!("import {}\n", self.theory_umbrella_module))
        }
    }

    /// Render the synthetic theory umbrella module configured by
    /// `self.theory_umbrella_module` (defaults to `theory/Anneal/Wp.lean`).
    pub fn render_anneal(&self) -> String {
        let header = if self.module_syntax {
            if self.theory_umbrella_module == "Anneal" {
                "module\n\
                 prelude\n\
                 public import Init.NotationExtra\n\
                 public import Trusted\n\
                 public import Trusted.MirAst\n\
                 public import Trusted.MirSemantics\n\
                 public import Anneal.MirWp\n"
            } else {
                "module\n\
                 prelude\n\
                 public import Init.NotationExtra\n\
                 public import Trusted\n\
                 public import Anneal.MirWp\n"
            }
        } else {
            "prelude\n\
             import Init.NotationExtra\n\
             import Trusted\n\
             import Trusted.MirAst\n\
             import Trusted.MirSemantics\n\
             import Anneal.MirWp\n"
        };
        if self.anneal_extra.is_empty() {
            header.to_string()
        } else {
            format!("{header}{}\n", self.anneal_extra)
        }
    }

    /// Write all rendered synthetic modules into an existing
    /// [`LeanAuditFixture`].
    pub fn materialize_into(&self, fixture: &LeanAuditFixture) -> TestResult {
        let umbrella_rel = self.theory_umbrella_rel_path()?;
        fixture.write_rel("trusted/lean/Trusted/MirAst.lean", self.render_mir_ast().as_bytes())?;
        fixture.write_rel(
            "trusted/lean/Trusted/MirSemantics.lean",
            self.render_mir_semantics().as_bytes(),
        )?;
        fixture.write_rel("theory/Anneal/MirWp.lean", self.render_mir_wp().as_bytes())?;
        if let Some(canaries) = self.render_canaries() {
            fixture.write_rel("theory/Anneal/MirWp/Canaries.lean", canaries.as_bytes())?;
        }
        fixture.write_rel(&umbrella_rel, self.render_anneal().as_bytes())?;
        Ok(())
    }

    /// Allocate a fresh [`LeanAuditFixture`] from `checkout` and materialize
    /// this synthetic MIR WP module set inside it.
    pub fn materialize(
        &self,
        checkout: &Path,
        prefix: &str,
        cache_policy: OleanCachePolicy,
    ) -> TestResult<LeanAuditFixture> {
        let fixture = LeanAuditFixture::with_cache_policy(
            checkout,
            prefix,
            Some(DEFAULT_VETTED_HEADER),
            false,
            cache_policy,
        )?;
        self.materialize_into(&fixture)?;
        Ok(fixture)
    }
}
