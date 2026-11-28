// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Repository import restrictions, the Lean module system, and rejected
//! I/O, debug, dynlib, and system imports.

use super::*;

/// Repository auditing (`Checker::run`) restricts imports in `trusted/lean/`
/// and `theory/` to `foundation-lock.json` even when
/// `trusted/audit/library-lock.json` is present (`library-lock.json` applies
/// exclusively to `targetAudit`), while `vetted` modules are rejected even
/// earlier at tier-import preflight for non-foundation `Init.*` imports.
#[test]
fn rejects_library_lock_imports_in_repository_audit() {
    let checkout = repo_root();

    let mut vetted_fix = TempFixture::new(Some(
        "-- anneal-trust-tier: vetted\nprelude\nimport Init.Data.BitVec.Lemmas\n",
    ));
    fs::copy(
        checkout.join("trusted/audit/library-lock.json"),
        vetted_fix.root.join("trusted/audit/library-lock.json"),
    )
    .unwrap();
    let err = vetted_fix.check_expected(Some(1), Some("preflight"), Some(false)).unwrap_err();
    assert!(
        err.message.contains(
            "vetted module Trusted cannot import non-foundation module Init.Data.BitVec.Lemmas"
        ),
        "unexpected error: {err}"
    );

    let mut cand_fix = TempFixture::new(Some(
        "-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.Data.BitVec.Lemmas\n",
    ));
    fs::copy(
        checkout.join("trusted/audit/library-lock.json"),
        cand_fix.root.join("trusted/audit/library-lock.json"),
    )
    .unwrap();
    let err = cand_fix.check_expected(Some(1), Some("preflight"), Some(false)).unwrap_err();
    assert!(
        err.message.contains("foreign/missing import Init.Data.BitVec.Lemmas in Trusted"),
        "unexpected error: {err}"
    );

    let mut theory_fix = TempFixture::new(Some(
        "-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.Core\n",
    ));
    fs::copy(
        checkout.join("trusted/audit/library-lock.json"),
        theory_fix.root.join("trusted/audit/library-lock.json"),
    )
    .unwrap();
    fs::create_dir_all(theory_fix.root.join("theory/Anneal")).unwrap();
    fs::write(
        theory_fix.root.join("theory/Anneal/Helper.lean"),
        "prelude\nimport Init.Data.BitVec.Lemmas\n",
    )
    .unwrap();
    fs::write(
        theory_fix.root.join("theory/Anneal.lean"),
        "prelude\nimport Init.Core\nimport Anneal.Helper\n",
    )
    .unwrap();
    let err = theory_fix.check_expected(Some(1), Some("preflight"), Some(false)).unwrap_err();
    assert!(
        err.message.contains("foreign/missing import Init.Data.BitVec.Lemmas in Anneal.Helper"),
        "unexpected error: {err}"
    );
}

/// Pass 1 `"preflight"` and `"audit"` admit Lean 4 `module`-system `Trusted`
/// and `theory/` files (`public import`, `@[expose] public section`,
/// `public section` + `@[expose] def`, private `import`, and narrowly scoped
/// `import all Init.Data.Nat.Bitwise.Basic` in `theory/`), thread `isModule`
/// into `lean --setup`, and fail closed when a `theory/` module attempts
/// `import all` on any non-allowlisted foundation module.
#[test]
fn admits_module_system_pass1_and_restricts_import_all() {
    // Positive case: `Trusted` and `Anneal` both use Lean 4 `module` syntax,
    // including `import all Init.Data.Nat.Bitwise.Basic` in `Anneal`.
    {
        let fix = TempFixture::new(Some(
            "-- anneal-trust-tier: vetted\n\
             module\n\
             prelude\n\
             public import Init.Core\n\
             @[expose] public section\n\
             namespace Trusted\n\
             def seed : Nat := 7\n\
             end Trusted\n\
             end\n",
        ));
        fs::create_dir_all(fix.root.join("theory")).unwrap();
        fs::write(
            fix.root.join("theory/Anneal.lean"),
            "module\n\
             prelude\n\
             public import Init.Core\n\
             public import Init.Data.Nat.Bitwise.Basic\n\
             public import Trusted\n\
             import all Init.Data.Nat.Bitwise.Basic\n\
             public section\n\
             namespace Anneal\n\
             @[expose] def bump : Nat := Trusted.seed\n\
             theorem land_bridge (n m : Nat) : Nat.land n m = Nat.bitwise and n m := by rfl\n\
             end Anneal\n\
             end\n",
        )
        .unwrap();

        let mut checker = fix.checker();
        checker.set_require_mir_wp(false);
        let report = checker.run().unwrap();
        assert_eq!(report["replay"], json!(true), "unexpected report: {report}");
        assert!(
            checker.stage().join("lib/Trusted.olean.private").exists(),
            "module-compiled Trusted must emit .olean.private"
        );
        assert!(
            checker.stage().join("theory-lib/Anneal.olean.private").exists(),
            "module-compiled Anneal must emit .olean.private"
        );
    }

    // Negative case: `theory/` cannot `import all` outside the narrow
    // `allowedTheoryImportAllModules` allowlist.
    {
        let fix = TempFixture::new(Some(
            "-- anneal-trust-tier: vetted\n\
             module\n\
             prelude\n\
             public import Init.Core\n\
             @[expose] public section\n\
             namespace Trusted\n\
             def seed : Nat := 7\n\
             end Trusted\n\
             end\n",
        ));
        fs::create_dir_all(fix.root.join("theory")).unwrap();
        fs::write(
            fix.root.join("theory/Anneal.lean"),
            "module\n\
             prelude\n\
             public import Init.Core\n\
             import all Init.Core\n\
             public section\n\
             theorem ok : True := True.intro\n\
             end\n",
        )
        .unwrap();

        let mut checker = fix.checker();
        checker.set_require_mir_wp(false);
        let err = checker.run().unwrap_err();
        assert_eq!(err.code, 1, "expected policy exit 1: {err}");
        assert_eq!(err.phase, "preflight", "expected preflight rejection: {err}");
        assert!(
            err.message.contains("import modifiers are unsupported"),
            "unexpected error: {err}"
        );
    }
}

/// Pass-1 `"preflight"` explicitly rejects `include_str`, `Init/Util.lean`'s
/// `lean_dbg_*` externs (`dbgSleep`, `dbgTrace`, `dbgTraceIfShared`,
/// `dbgStackTrace`), `Lean.LoadDynlib` / `loadDynlib`, `Init.System.*`, and
/// `Std.Internal.UV.*` in both `Trusted` and `theory/` modules.
#[test]
fn preflight_rejects_pure_signature_io_debug_dynlib_and_system_uv() {
    let cases = [
        (
            "include_str",
            "disallowed syntax",
            "def embedded : String := include_str \"Cargo.toml\"\n",
        ),
        ("dbgSleep", "disallowed reference", "def f : Nat := dbgSleep 0 (fun _ => 1)\n"),
        ("dbgTrace", "disallowed reference", "def f : Nat := dbgTrace \"leak\" (fun _ => 1)\n"),
        (
            "dbgTraceIfShared",
            "disallowed reference",
            "def f (x : Nat) : Nat := dbgTraceIfShared \"leak\" x\n",
        ),
        ("dbgStackTrace", "disallowed reference", "def f : Nat := dbgStackTrace (fun _ => 1)\n"),
        (
            "lean_dbg_trace",
            "disallowed reference",
            "def f : Nat := lean_dbg_trace \"leak\" (fun _ => 1)\n",
        ),
        (
            "lean_dbg_sleep",
            "disallowed reference",
            "def f : Nat := lean_dbg_sleep 0 (fun _ => 1)\n",
        ),
        ("loadDynlib", "disallowed reference", "def f : Nat → Nat := loadDynlib\n"),
        ("loadPlugin", "disallowed reference", "def f : Nat → Nat := loadPlugin\n"),
        ("lean_load_dynlib", "disallowed reference", "def f : Nat := Lean.LoadDynlib.foo\n"),
        ("init_system_ident", "disallowed reference", "def f := Init.System.FilePath.mk \".\"\n"),
        ("std_internal_uv_ident", "disallowed reference", "def f := Std.Internal.UV.Loop.mk\n"),
        (
            "open_init_system",
            "disallowed reference System.FilePath.mk",
            "open Init in\ndef f := System.FilePath.mk \".\"\n",
        ),
        (
            "open_std_internal_uv",
            "disallowed reference UV.Loop.mk",
            "open Std.Internal in\ndef f := UV.Loop.mk\n",
        ),
    ];
    for (label, expected_msg, body) in cases {
        let mut trusted_fix = TempFixture::new(Some(&format!("{HEADER}{body}")));
        let err = trusted_fix
            .check_expected(Some(1), Some("preflight"), Some(false))
            .expect_err(&format!("Trusted {label} must fail preflight"));
        assert!(err.message.contains(expected_msg), "Trusted {label}: {err}");

        let mut theory_fix = TempFixture::new(None);
        fs::create_dir_all(theory_fix.root.join("theory")).unwrap();
        fs::write(
            theory_fix.root.join("theory/Anneal.lean"),
            format!("prelude\nimport Init.NotationExtra\n{body}"),
        )
        .unwrap();
        let err = theory_fix
            .check_expected(Some(1), Some("preflight"), Some(false))
            .expect_err(&format!("Theory {label} must fail preflight"));
        assert!(err.message.contains(expected_msg), "Theory {label}: {err}");
    }

    for (label, imp) in [
        ("import_init_system_io", "import Init.System.IO\n"),
        ("import_std_internal_uv", "import Std.Internal.UV\n"),
        ("import_std_internal_uv_tcp", "import Std.Internal.UV.TCP\n"),
    ] {
        let mut theory_fix = TempFixture::new(None);
        fs::create_dir_all(theory_fix.root.join("theory")).unwrap();
        fs::write(
            theory_fix.root.join("theory/Anneal.lean"),
            format!("prelude\nimport Init.NotationExtra\n{imp}def ok : Nat := 0\n"),
        )
        .unwrap();
        let err = theory_fix.check_expected(Some(1), Some("preflight"), Some(false)).unwrap_err();
        assert!(err.message.contains("disallowed sysroot import"), "{label}: {err}");
    }
}
