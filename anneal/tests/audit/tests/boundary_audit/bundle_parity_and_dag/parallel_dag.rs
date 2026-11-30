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

#[test]
fn pass1_discovery_rejects_orphans_artifacts_symlinks_strays_and_missing_umbrellas() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let th = root.join("theory");
    let sub = th.join("Anneal");
    fs::create_dir_all(&sub).unwrap();
    fs::write(sub.join("Leaf.lean"), "prelude\n").unwrap();
    fs::write(th.join("bundle-manifest.json"), "{}\n").unwrap();
    // Domain-scoped `theory/Anneal/` does not require `theory/Anneal.lean`.
    assert!(scan_lean_tree(&th, "Anneal").unwrap().contains_key("Anneal.Leaf"));

    // Symlink root directory must fail closed.
    let link_th = root.join("theory-link");
    symlink(&th, &link_th).unwrap();
    assert!(scan_lean_tree(&link_th, "Anneal").is_err());

    // Empty `trusted/lean` still requires `Trusted.lean`.
    let empty_tr = root.join("empty-trusted");
    fs::create_dir(&empty_tr).unwrap();
    let e_empty = scan_lean_tree(&empty_tr, "Trusted").unwrap_err();
    assert!((e_empty.code == 1) && e_empty.message.contains("missing Trusted.lean umbrella"));

    // Orphan outside `Anneal.*`, bad ident, stray non-Lean, artifacts, and
    // symlinks fail closed.
    let check_bad = |name: &str, rel: &str, setup: &dyn Fn(&Path), needle: &str| {
        let case = root.join(name);
        let c_sub = case.join("Anneal");
        fs::create_dir_all(&c_sub).unwrap();
        let target = case.join(rel);
        setup(&target);
        let err = scan_lean_tree(&case, "Anneal").unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{name}: {err}");
        assert!(err.message.contains(needle), "{name}: {err}");
    };
    check_bad("orphan", "Orphan.lean", &|p| fs::write(p, "prelude\n").unwrap(), "unmappable Lean");
    check_bad(
        "bad-id",
        "Anneal/bad-mod.lean",
        &|p| fs::write(p, "prelude\n").unwrap(),
        "unmappable Lean",
    );
    check_bad("stray", "stray.txt", &|p| fs::write(p, "x").unwrap(), "unexpected non-Lean");
    check_bad("olean", "Anneal/Fake.olean", &|p| fs::write(p, b"x").unwrap(), "compiled artifact");
    check_bad("ilean", "Anneal/Fake.ilean", &|p| fs::write(p, b"x").unwrap(), "compiled artifact");
    check_bad(
        "symlink",
        "Anneal/Link.lean",
        &|p| symlink(sub.join("Leaf.lean"), p).unwrap(),
        "unexpected symlink",
    );

    // `Checker::run` checks `scan_lean_tree` before `tool_admission`
    // (`snapshot`, exit 1).
    let fix = TempFixture::new(None);
    fs::create_dir_all(fix.root.join("theory")).unwrap();
    fs::write(fix.root.join("theory/Orphan.lean"), "prelude\n").unwrap();
    let mut chk = fix.checker_with_lean(Some(Path::new("/nonexistent/lean")));
    chk.set_require_mir_wp(false);
    let err = chk.run().unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{err}");
}

#[test]
fn pass1_preflight_rejects_theory_and_trusted_cycles_and_foreign_imports() {
    let run_fail = |setup: &dyn Fn(&Path), needle: &str| {
        let fix = TempFixture::new(None);
        setup(&fix.root);
        let mut chk = fix.checker();
        chk.set_require_mir_wp(false);
        let err = chk.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "preflight"), "{needle}: {err}");
        assert!(err.message.contains(needle), "{needle}: {err}");
    };

    // Theory mutual cycle (`Anneal.A <-> Anneal.B`).
    run_fail(
        &|r| {
            let d = r.join("theory/Anneal");
            fs::create_dir_all(&d).unwrap();
            fs::write(d.join("A.lean"), "prelude\nimport Init.Core\nimport Anneal.B\n").unwrap();
            fs::write(d.join("B.lean"), "prelude\nimport Init.Core\nimport Anneal.A\n").unwrap();
        },
        "Theory import cycle",
    );
    // Theory self-import (`Anneal.Self -> Anneal.Self`).
    run_fail(
        &|r| {
            let d = r.join("theory/Anneal");
            fs::create_dir_all(&d).unwrap();
            fs::write(d.join("Self.lean"), "prelude\nimport Init.Core\nimport Anneal.Self\n")
                .unwrap();
        },
        "Theory import cycle",
    );
    // Trusted import cycle (`Trusted.A <-> Trusted.B`).
    run_fail(
        &|r| {
            let d = r.join("trusted/lean/Trusted");
            fs::create_dir_all(&d).unwrap();
            fs::write(
                d.join("A.lean"),
                "-- anneal-trust-tier: vetted\nprelude\nimport Init.Core\nimport Trusted.B\n",
            )
            .unwrap();
            fs::write(
                d.join("B.lean"),
                "-- anneal-trust-tier: vetted\nprelude\nimport Init.Core\nimport Trusted.A\n",
            )
            .unwrap();
        },
        "Trusted import cycle",
    );
    // Foreign sysroot import escaping `Trusted`/`Init.Core`/`Anneal.*`.
    run_fail(
        &|r| {
            let d = r.join("theory/Anneal");
            fs::create_dir_all(&d).unwrap();
            fs::write(d.join("Bad.lean"), "prelude\nimport Std.Data.HashMap\n").unwrap();
        },
        "foreign/missing import Std.Data.HashMap in Anneal.Bad",
    );
    // Candidate `Trusted` module importing a `theory/` module.
    run_fail(
        &|r| {
            fs::create_dir_all(r.join("theory/Anneal")).unwrap();
            fs::write(r.join("theory/Anneal/Helper.lean"), "prelude\nimport Init.Core\n").unwrap();
            fs::create_dir_all(r.join("trusted/lean/Trusted")).unwrap();
            fs::write(
                r.join("trusted/lean/Trusted/Cand.lean"),
                "-- anneal-trust-tier: candidate:mir_ast\nprelude\nimport Init.Core\nimport Anneal.Helper\n",
            )
            .unwrap();
        },
        "foreign/missing import Anneal.Helper in Trusted.Cand",
    );
}

#[test]
fn compiles_deeper_multi_branch_pass1_dag_without_root_umbrella_and_isolates_failures() {
    let fix = TempFixture::new(None);
    let sub = fix.root.join("theory/Anneal/Sub");
    fs::create_dir_all(&sub).unwrap();
    fs::write(sub.join("Base.lean"), "prelude\nimport Init.Core\nimport Trusted\nnamespace Anneal.Sub.Base\ndef x : Nat := 2\nend Anneal.Sub.Base\n").unwrap();
    fs::write(sub.join("PassBranch.lean"), "prelude\nimport Init.Core\nimport Anneal.Sub.Base\nnamespace Anneal.Sub.PassBranch\ndef ok : Nat := Anneal.Sub.Base.x + 1\nend Anneal.Sub.PassBranch\n").unwrap();
    fs::write(sub.join("FailBranch.lean"), "prelude\nimport Init.Core\nimport Anneal.Sub.Base\nnamespace Anneal.Sub.FailBranch\ndef ok : Nat := Anneal.Sub.Base.x\nend Anneal.Sub.FailBranch\n").unwrap();
    fs::write(sub.join("Top.lean"), "prelude\nimport Init.Core\nimport Anneal.Sub.PassBranch\nimport Anneal.Sub.FailBranch\nnamespace Anneal.Sub.Top\ndef sum : Nat := Anneal.Sub.PassBranch.ok + Anneal.Sub.FailBranch.ok\nend Anneal.Sub.Top\n").unwrap();

    let mut ok_chk = fix.checker();
    ok_chk.set_require_mir_wp(false);
    assert_eq!(ok_chk.run().unwrap().get("replay"), Some(&json!(true)));

    // Break `FailBranch` while keeping `PassBranch` valid and also breaking
    // same-layer sibling `ZLeaf`: `FailBranch` precedes `ZLeaf`.
    fs::write(sub.join("FailBranch.lean"), "prelude\nimport Init.Core\nimport Anneal.Sub.Base\nnamespace Anneal.Sub.FailBranch\ndef ok : Nat := false\nend Anneal.Sub.FailBranch\n").unwrap();
    fs::write(sub.join("ZLeaf.lean"), "prelude\nimport Init.Core\nimport Anneal.Sub.Base\nnamespace Anneal.Sub.ZLeaf\ndef z : Nat := Anneal.Sub.Base.x + true\nend Anneal.Sub.ZLeaf\n").unwrap();
    let mut err_chk = fix.checker();
    err_chk.set_require_mir_wp(false);
    let err = err_chk.run().unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (2, "compile-Anneal.Sub.FailBranch"), "{err}");
    assert!(!err_chk.stage().join("theory-lib/Anneal/Sub/Top.olean").exists());
}
