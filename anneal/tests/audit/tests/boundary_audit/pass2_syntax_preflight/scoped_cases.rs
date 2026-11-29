// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Scoped-extension and decoy-namespace preflight test vectors for
//! `rejects_scoped_syntax_and_extensions_in_preflight`.

pub(super) const SCOPED_CASES: &[(&str, &str, &str, &str)] = &[
    (
        "Anneal.ScopedOpen",
        "Anneal/ScopedOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         open Miri.ScopedSyntax\n\
         def f : Nat := sneaky_term\n",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        "Trusted.ScopedOpen",
        "Trusted/ScopedOpen.lean",
        "-- anneal-trust-tier: candidate:mir_semantics\n\
         prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         open Miri.ScopedSyntax\n\
         def f : Nat := sneaky_term\n",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        "Anneal.ScopedOpenIn",
        "Anneal/ScopedOpenIn.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         open Miri.ScopedSyntax in\n\
         def f : Nat := 0\n",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        "Anneal.ScopedNamespace",
        "Anneal/ScopedNamespace.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Miri.ScopedSyntax\n\
         def f : Nat := sneaky_term\n\
         end Miri.ScopedSyntax\n",
        "cannot enter namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        "Anneal.ScopedRelativeOpen",
        "Anneal/ScopedRelativeOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         open Miri.ScopedOuter\n\
         open ScopedInner\n\
         def f : Nat := nested_term\n",
        "cannot open namespace Miri.ScopedOuter.ScopedInner with scoped syntax or extensions",
    ),
    (
        "Anneal.ScopedNestedNsOpen",
        "Anneal/ScopedNestedNsOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Miri.ScopedOuter\n\
         open ScopedInner\n\
         def f : Nat := nested_term\n\
         end Miri.ScopedOuter\n",
        "cannot open namespace Miri.ScopedOuter.ScopedInner with scoped syntax or extensions",
    ),
    (
        "Anneal.ScopedDeclPrefix",
        "Anneal/ScopedDeclPrefix.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         def Miri.ScopedSyntax.sneaky : Nat := sneaky_term\n",
        "cannot declare in namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        "Anneal.ScopedMutualOpen",
        "Anneal/ScopedMutualOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         mutual\n\
         open Miri.ScopedSyntax\n\
         def f : Nat := sneaky_term\n\
         end\n",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        "Anneal.ScopedListOpen",
        "Anneal/ScopedListOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         open List\n\
         def f : Nat := 0\n",
        "cannot open namespace List with scoped syntax or extensions",
    ),
    (
        "Anneal.BadEndScope",
        "Anneal/BadEndScope.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Foo\n\
         end Bar\n",
        "mismatched `end Bar`",
    ),
    // Decoy-namespace shadowing regressions: `Anneal.DecoyNs` is loaded in
    // the union parser environment (without being imported here), declaring
    // unscoped `Anneal.Miri.ScopedSyntax`, `Anneal.Miri`, and
    // `Anneal.Lean.PostprocessTraces`. Preflight must check all candidate
    // resolutions and reject every real scoped target.
    (
        "Anneal.DecoyScopedOpen",
        "Anneal/DecoyScopedOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Anneal\n\
         open Miri.ScopedSyntax\n\
         def f : Nat := sneaky_term\n\
         end Anneal\n",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        "Anneal.DecoyScopedOpenIn",
        "Anneal/DecoyScopedOpenIn.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Anneal\n\
         open Miri.ScopedSyntax in\n\
         def f : Nat := 0\n\
         end Anneal\n",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        "Anneal.DecoyChainedOpen",
        "Anneal/DecoyChainedOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Anneal\n\
         open Miri\n\
         open ScopedSyntax\n\
         def f : Nat := sneaky_term\n\
         end Anneal\n",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        "Anneal.DecoySameCmdChainedOpen",
        "Anneal/DecoySameCmdChainedOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Anneal\n\
         open Miri ScopedSyntax\n\
         def f : Nat := sneaky_term\n\
         end Anneal\n",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        "Anneal.DecoyLeanPostprocessTraces",
        "Anneal/DecoyLeanPostprocessTraces.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Anneal\n\
         open Lean.PostprocessTraces\n\
         def f : Nat := 0\n\
         end Anneal\n",
        "cannot open namespace Lean.PostprocessTraces with scoped syntax or extensions",
    ),
    (
        "Anneal.ChainedExportScopedOpen",
        "Anneal/ChainedExportScopedOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Anneal\n\
         export Miri (ScopedOuter)\n\
         open ScopedOuter.ScopedInner\n\
         def f : Nat := 0\n\
         end Anneal\n",
        "cannot open namespace Miri.ScopedOuter.ScopedInner with scoped syntax or extensions",
    ),
    (
        "Anneal.ChainedExportInScopedOpen",
        "Anneal/ChainedExportInScopedOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Anneal\n\
         export Miri (ScopedOuter)\n\
         open ScopedOuter.ScopedInner in\n\
         def f : Nat := 0\n\
         end Anneal\n",
        "cannot open namespace Miri.ScopedOuter.ScopedInner with scoped syntax or extensions",
    ),
    (
        "Anneal.ChainedExportMutualScopedOpen",
        "Anneal/ChainedExportMutualScopedOpen.lean",
        "prelude\nimport Init.Core\nimport Miri.ScopedExt\n\
         namespace Anneal\n\
         mutual\n\
         export Miri (ScopedOuter)\n\
         open ScopedOuter.ScopedInner\n\
         end\n\
         end Anneal\n",
        "cannot open namespace Miri.ScopedOuter.ScopedInner with scoped syntax or extensions",
    ),
];
