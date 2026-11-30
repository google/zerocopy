// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Negative Pass 2 proof cases exercised by
//! `rejects_pass2_syntax_and_scoped_extensions_in_run_correspondence_pipeline`.

pub(super) const E2E_CASES: &[(&str, &str, &str)] = &[
    (
        // Valid compilable `Miri.ImportLean.ErrM` (`Lean.CoreM Nat`) term
        // using `'!'`-free `throwError`: passes foundation preflight as an
        // identifier/app, so dropping `"correspondence-preflight"` would
        // compile both Pass 2 modules.
        "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         import Trusted.Correspondence\n\
         namespace Anneal.MirCorrespondenceProof\n\
         def f : Miri.ImportLean.ErrM := throwError \"x\"\n\
         end Anneal.MirCorrespondenceProof\n",
        "correspondence-preflight",
        "unsupported syntax kind Lean.termThrowError__",
    ),
    (
        // `m! "x"` parses as an ordinary application of `'!'`-identifier
        // `m!` under foundation `"preflight"`, where `hasBangComponent`
        // rejects it before Pass 2 compilation begins; direct
        // `"correspondence-preflight"` `Lean.termM!_` rejection is covered
        // in `syntax_extensions.rs`.
        "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         import Trusted.Correspondence\n\
         namespace Anneal.MirCorrespondenceProof\n\
         def f : Miri.ImportLean.Msg := m! \"x\"\n\
         end Anneal.MirCorrespondenceProof\n",
        "preflight",
        "disallowed reference m!",
    ),
    (
        // Valid compilable use of synthetic vendor scoped macro: passes
        // foundation preflight and would compile cleanly if
        // `"correspondence-preflight"` did not block scoped namespaces.
        "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         import Trusted.Correspondence\n\
         open Miri.ScopedSyntax\n\
         namespace Anneal.MirCorrespondenceProof\n\
         def f : Nat := sneaky_macro\n\
         end Anneal.MirCorrespondenceProof\n",
        "correspondence-preflight",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        // Decoy-namespace shadowing attack (1-step): `Anneal.DecoyNs`
        // declares unscoped `Anneal.Miri.ScopedSyntax` in Pass 1 `theory/`
        // (not imported here). Under `namespace Anneal`, `lean` resolves
        // `open Miri.ScopedSyntax` to the real scoped namespace and would
        // expand `sneaky_macro`. Preflight must reject all candidates.
        "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         import Trusted.Correspondence\n\
         namespace Anneal\n\
         open Miri.ScopedSyntax\n\
         def f : Nat := sneaky_macro\n\
         end Anneal\n",
        "correspondence-preflight",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        // Decoy-namespace shadowing attack (2-step chain): `Anneal.DecoyNs`
        // declares unscoped `Anneal.Miri` (not imported here). Opening
        // `Miri` then `ScopedSyntax` inside `namespace Anneal` must still
        // track real `Miri` and reject `Miri.ScopedSyntax`.
        "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         import Trusted.Correspondence\n\
         namespace Anneal\n\
         open Miri\n\
         open ScopedSyntax\n\
         def f : Nat := sneaky_macro\n\
         end Anneal\n",
        "correspondence-preflight",
        "cannot open namespace Miri.ScopedSyntax with scoped syntax or extensions",
    ),
    (
        // Opening sysroot `Lean.PostprocessTraces` under `namespace Anneal`
        // (with decoy `Anneal.Lean.PostprocessTraces` in Pass 1 `theory/`)
        // is rejected during foundation `"preflight"` by the root `Lean.*`
        // namespace ban before Pass 2 compilation begins; direct
        // `"correspondence-preflight"` scoped-namespace precedence is
        // covered by `rejects_scoped_syntax_and_extensions_in_preflight`.
        "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         import Trusted.Correspondence\n\
         namespace Anneal\n\
         open Lean.PostprocessTraces\n\
         def f : Nat := 0\n\
         end Anneal\n",
        "preflight",
        "cannot open forbidden namespace Lean.PostprocessTraces",
    ),
    (
        // Pass 2 sends foundation `"preflight"` without
        // `allow_local_semireducible`, so the Pass 1 `theory/` exception is
        // rejected there, before `"correspondence-preflight"` runs.
        "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         import Trusted.Correspondence\n\
         attribute [local semireducible] _root_.Nat.bitwise in\n\
         def f : Nat := 0\n",
        "preflight",
        "only `open` and `variable` commands are permitted on the LHS of `in`",
    ),
];
