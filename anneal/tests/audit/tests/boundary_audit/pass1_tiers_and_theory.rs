// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Trust tiers, namespace hygiene, and reserved theory roots.

use super::*;

#[test]
fn rejects_reserved_kernel_roots_and_user_splitter_children_in_theory() {
    let mut fix =
        TempFixture::new(Some("-- anneal-trust-tier: vetted\nprelude\nimport Init.Prelude\n"));
    fs::create_dir_all(fix.root.join("trusted/lean/Trusted")).unwrap();
    fs::write(
        fix.root.join("trusted/lean/Trusted/MirAst.lean"),
        b"-- anneal-trust-tier: candidate:mir_ast\n\
          prelude\nimport Init.Prelude\n\
          namespace Trusted.MirAst\n\
          structure Place where\n  localId : Nat\n\
          end Trusted.MirAst\n",
    )
    .unwrap();
    fs::create_dir_all(fix.root.join("theory")).unwrap();

    // (a) `def Nat.gcd`, `theorem Nat.gcd` (kernel-accelerated),
    // `theorem Nat.fakeThm` (non-accelerated `.thmInfo` in `Nat`),
    // `private def Nat.privFake`, and `def Int8.fake` in `theory/` must all be
    // rejected by `validateRepoConstant` with exit code 1.
    for (theory_src, expected_msg) in [
        (
            "prelude\nimport Trusted\nnamespace Nat\ndef gcd : Nat := 0\nend Nat\n",
            "repository module Anneal cannot declare constant Nat.gcd in reserved kernel namespace Nat",
        ),
        (
            "prelude\nimport Trusted\nnamespace Nat\ntheorem gcd : True := True.intro\nend Nat\n",
            "repository module Anneal cannot declare constant Nat.gcd in reserved kernel namespace Nat",
        ),
        (
            "prelude\nimport Trusted\nnamespace Nat\ntheorem fakeThm : True := True.intro\nend Nat\n",
            "repository module Anneal cannot declare constant Nat.fakeThm in reserved kernel namespace Nat",
        ),
        (
            "prelude\nimport Trusted\nnamespace Nat\nprivate def privFake : Nat := 0\nend Nat\n",
            "in reserved kernel namespace Nat",
        ),
        (
            "prelude\nimport Trusted\nnamespace Int8\ndef fake : Nat := 0\nend Int8\n",
            "repository module Anneal cannot declare constant Int8.fake in reserved kernel namespace Int8",
        ),
        // (b) User-authored declaration beneath `<CompoundConst>.splitter`
        // (`Trusted.MirAst.Place` is an already-imported compound `Trusted`
        // constant) must be rejected by `isGeneratedSplitterSubtree`.
        (
            "prelude\nimport Trusted\nimport Trusted.MirAst\n\
             namespace Trusted.MirAst.Place.splitter\n\
             private def evil : Nat := 0\n\
             end Trusted.MirAst.Place.splitter\n",
            "non-Trusted module Anneal cannot declare constant",
        ),
    ] {
        fs::write(fix.root.join("theory/Anneal.lean"), theory_src).unwrap();
        let err = fix.check_expected(Some(1), Some("audit"), Some(true)).unwrap_err();
        assert!(
            err.message.starts_with("policy:") && err.message.contains(expected_msg),
            "expected `{expected_msg}`, got: {err}"
        );
    }

    // `theorem Nat.land` collides with `foundation-lock.json`'s
    // `Init.Data.Nat.Bitwise.Basic` and is rejected even earlier by
    // `importModules`.
    fs::write(
        fix.root.join("theory/Anneal.lean"),
        "prelude\nimport Trusted\nnamespace Nat\ntheorem land : True := True.intro\nend Nat\n",
    )
    .unwrap();
    let err_land = fix.check_expected(Some(2), Some("audit"), Some(true)).unwrap_err();
    assert!(
        err_land.message.contains("already contains 'Nat.land'"),
        "expected Nat.land collision rejection, got: {err_land}"
    );
}

/// Pass 1 `"audit"` independently rejects a compiled `theory/` constant whose
/// name ends with a name in `localSemireducibleAllowlist`, even when the
/// module was compiled without repository `"preflight"`, so
/// `declaresLocalSemireducibleShadow` never saw it. Only
/// `validateRepoConstant` can reject it.
#[test]
fn rejects_compiled_local_semireducible_shadow_in_theory() {
    let fix = TempFixture::new(None);
    fs::create_dir_all(fix.root.join("theory")).unwrap();
    fs::write(
        fix.root.join("theory/Anneal.lean"),
        b"prelude\nimport Trusted\nnamespace Anneal\ndef helper : Nat := 0\nend Anneal\n",
    )
    .unwrap();
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();

    let stage = checker.stage().to_path_buf();
    compile_forged_module(
        &mut checker,
        &stage.join("src/forged"),
        &stage.join("lib"),
        &[],
        "Anneal.Forged",
        "prelude\nimport Init.Core\nnamespace Foo.Nat\ndef bitwise : Nat := 0\nend Foo.Nat\n",
    );
    let err = checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal".to_string(), "Anneal.Forged".to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .unwrap_err();
    assert_eq!(err.code, 1, "unexpected code: {err}");
    assert_eq!(err.phase, "audit", "unexpected phase: {err}");
    assert!(
        err.message.contains(
            "theory module Anneal.Forged cannot declare constant Foo.Nat.bitwise, whose name \
             could shadow one in `localSemireducibleAllowlist`"
        ),
        "unexpected error: {err}"
    );
}

#[path = "pass1_tiers_and_theory/trust_tiers.rs"]
mod trust_tiers;
