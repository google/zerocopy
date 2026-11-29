// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parallel DAG compilation and prebuilt `.olean` manifest admission.

use super::*;

#[path = "parallel_dag/miri_closure.rs"]
mod miri_closure;
#[path = "parallel_dag/prebuilt_manifest.rs"]
mod prebuilt_manifest;

/// Verifies Pass 1 parallel DAG compilation on a multi-branch `theory/`
/// diamond (`Anneal.Root` -> `{Anneal.Left, Anneal.Right}` -> `Anneal`) and
/// confirms deterministic earliest-order failure reporting when concurrent
/// sibling modules both fail compilation.
#[test]
fn compiles_pass1_diamond_dag_in_parallel_and_preserves_failure_order() {
    let fix = TempFixture::new(None);
    let theory_dir = fix.root.join("theory/Anneal");
    fs::create_dir_all(&theory_dir).unwrap();
    fs::write(
        theory_dir.join("Root.lean"),
        "prelude\nimport Init.Core\nimport Trusted\nnamespace Anneal.Root\ndef base : Nat := 1\nend Anneal.Root\n",
    )
    .unwrap();
    fs::write(
        theory_dir.join("Left.lean"),
        "prelude\nimport Init.Core\nimport Anneal.Root\nnamespace Anneal.Left\ndef l : Nat := Anneal.Root.base\nend Anneal.Left\n",
    )
    .unwrap();
    fs::write(
        theory_dir.join("Right.lean"),
        "prelude\nimport Init.Core\nimport Anneal.Root\nnamespace Anneal.Right\ndef r : Nat := Anneal.Root.base\nend Anneal.Right\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("theory/Anneal.lean"),
        "prelude\nimport Init.Core\nimport Anneal.Left\nimport Anneal.Right\nnamespace Anneal\ndef top : Nat := Anneal.Left.l\nend Anneal\n",
    )
    .unwrap();

    let mut ok_checker = fix.checker();
    ok_checker.set_require_mir_wp(false);
    let report = ok_checker.run().unwrap();
    assert_eq!(report.get("replay"), Some(&json!(true)));

    // Both sibling leaves fail typechecking; `Anneal.Left` precedes
    // `Anneal.Right` in sorted topological order so its failure must win.
    fs::write(
        theory_dir.join("Left.lean"),
        "prelude\nimport Init.Core\nimport Anneal.Root\nnamespace Anneal.Left\ndef l : Nat := true\nend Anneal.Left\n",
    )
    .unwrap();
    fs::write(
        theory_dir.join("Right.lean"),
        "prelude\nimport Init.Core\nimport Anneal.Root\nnamespace Anneal.Right\ndef r : Nat := false\nend Anneal.Right\n",
    )
    .unwrap();
    let mut err_checker = fix.checker();
    err_checker.set_require_mir_wp(false);
    let err = err_checker.run().unwrap_err();
    assert_eq!(err.code, 2, "expected compile failure: {err}");
    assert_eq!(err.phase, "compile-Anneal.Left", "expected earliest sibling failure, got: {err}");
}
