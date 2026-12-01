// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass 1 preflight: forbidden syntax and attributes, `sorry`, import
//! cycles, scoped namespaces, the module system, and admitted theorem
//! shapes.
//!
//! This file holds the `autoParam` and `Lean.Syntax` test, whose later
//! sections run through helpers in `repo_lean_surface`, `forged_autoparam`,
//! `forged_aliases_and_names`, and `correspondence_autoparam`. The other
//! modules under `pass1_preflight/` hold the other tests.

use super::*;

#[path = "pass1_preflight/correspondence_autoparam.rs"]
mod correspondence_autoparam;
#[path = "pass1_preflight/forbidden_syntax_and_cycles.rs"]
mod forbidden_syntax_and_cycles;
#[path = "pass1_preflight/forged_aliases_and_names.rs"]
mod forged_aliases_and_names;
#[path = "pass1_preflight/forged_autoparam.rs"]
mod forged_autoparam;
#[path = "pass1_preflight/imports_and_module_system.rs"]
mod imports_and_module_system;
#[path = "pass1_preflight/local_semireducible.rs"]
mod local_semireducible;
#[path = "pass1_preflight/realized_theorems.rs"]
mod realized_theorems;
#[path = "pass1_preflight/repo_lean_surface.rs"]
mod repo_lean_surface;

/// Verifies `autoParam` and `Lean.Syntax` isolation across preflight and audit:
/// - Rejects `Init.Meta*`, `autoParam`, `optParam`, `Lean.Syntax*`,
///   `Lean.Name*`, `Lean.SourceInfo*`, `Lean.TSyntax*`, `Lean.Elab*`, and
///   `Lean.Macro*` during Pass-1 `"preflight"` and Pass-2
///   `"correspondence-preflight"` before any Lean module compilation occurs
///   (`execution_began() == false`).
/// - Defense in depth on compiled `.olean`s audited directly in Pass-1
///   `"audit"` and Pass-2 `"correspondence-audit"`: rejects non-`_auto_`
///   `Lean.Syntax` constants, non-literal `_auto_<N>` bodies (e.g. `let`/
///   `Array.mk`), literal `_auto_<N>` scripts encoding disallowed tactics
///   (`set_option ... in ...`), `_auto_<N>` helpers outside `theory/` or
///   `correspondence/`, direct references to `_auto_<N>` / `Lean.Name` /
///   malformed `autoParam`, while still admitting legitimate `theory/`
///   `binderTactic` (`:= by rfl`) helpers and non-`Syntax` declarations whose
///   names happen to end in `_auto_<N>` or `_autoParam`.
#[test]
fn rejects_autoparam_and_syntax_construction_across_preflight_and_olean_audit() {
    // 1. Positive control: legitimate `binderTactic` (`:= by rfl`) and pure
    //    non-`Syntax` declarations named `_auto_1` / `_autoParam` /
    //    `cache_auto_1` in `theory/Anneal.lean` pass full Pass-1 preflight,
    //    compilation, and `validateRepoAutoParamAndMeta` replay.
    let mut good_fix = TempFixture::new(Some(HEADER));
    fs::create_dir_all(good_fix.root.join("theory")).unwrap();
    fs::write(
        good_fix.root.join("theory/Anneal.lean"),
        "prelude\nimport Init.NotationExtra\nimport Trusted\n\
         namespace Anneal\n\
         namespace Sub\ndef subVal : Nat := 7\nend Sub\n\
         export Sub (subVal)\n\
         private theorem privRfl : 0 = 0 := rfl\n\
         def goodBinderAuto (n : Nat) (_h : 0 = 0 := by rfl) : Nat := n\n\
         def goodPrivAuto (n : Nat) (_h : 0 = 0 := by exact privRfl) : Nat := n\n\
         def _auto_1 : Nat := 1\n\
         def _autoParam : Nat := 2\n\
         def cache_auto_1 : Nat := 3\n\
         def useAutoNamed : Nat := _auto_1 + _autoParam + cache_auto_1 + subVal\n\
         end Anneal\n",
    )
    .unwrap();
    let rep_ok = good_fix.check_expected(None, None, None).unwrap();
    assert_eq!(rep_ok.get("replay"), Some(&json!(true)));

    // 2. Pass-1 `"preflight"` rejections in both `theory/Anneal.lean` and
    //    `Trusted.lean` with `execution_began() == false`.
    let import_cases = [
        ("import_init_meta_defs", "import Init.Meta.Defs\n"),
        ("import_init_meta", "import Init.Meta\n"),
    ];
    for (label, imp) in import_cases {
        let mut theory_fix = TempFixture::new(Some(HEADER));
        fs::create_dir_all(theory_fix.root.join("theory")).unwrap();
        fs::write(
            theory_fix.root.join("theory/Anneal.lean"),
            format!("prelude\nimport Init.NotationExtra\n{imp}def Anneal.bad : Nat := 0\n"),
        )
        .unwrap();
        let err = theory_fix
            .check_expected(Some(1), Some("preflight"), Some(false))
            .expect_err(&format!("theory {label} must fail preflight"));
        assert!(err.message.contains("disallowed sysroot import"), "theory {label}: {err}");

        let mut trusted_fix = TempFixture::new(Some(&format!("{HEADER}{imp}")));
        let err_t = trusted_fix
            .check_expected(Some(1), Some("preflight"), Some(false))
            .expect_err(&format!("trusted {label} must fail preflight"));
        assert!(err_t.message.contains("disallowed sysroot import"), "trusted {label}: {err_t}");
    }

    let pure_cases = [
        (
            "auto_param",
            "disallowed reference autoParam",
            "def badAuto (h : autoParam (0 = 0) x) : Nat := 0\n",
        ),
        (
            "opt_param",
            "disallowed reference optParam",
            "def badOpt (n : optParam Nat 0) : Nat := n\n",
        ),
        (
            "lean_syntax_node",
            "disallowed reference Lean.Syntax.node",
            "def badNode := Lean.Syntax.node\n",
        ),
        (
            "lean_source_info",
            "disallowed reference Lean.SourceInfo.none",
            "def badInfo := Lean.SourceInfo.none\n",
        ),
        ("lean_mk_atom", "disallowed reference Lean.mkAtom", "def badAtom := Lean.mkAtom \"x\"\n"),
        (
            "lean_name_mkstr",
            "disallowed reference Lean.Name.mkStr1",
            "def badName := Lean.Name.mkStr1 \"x\"\n",
        ),
        ("lean_tsyntax", "disallowed reference Lean.TSyntax", "def badTStx := Lean.TSyntax\n"),
        (
            "lean_elab",
            "disallowed reference Lean.Elab.Command.CommandElab",
            "def badElab := Lean.Elab.Command.CommandElab\n",
        ),
        (
            "lean_macro",
            "disallowed reference Lean.Macro.throwUnsupported",
            "def badMacro := Lean.Macro.throwUnsupported\n",
        ),
        (
            "lean_term_alias",
            "disallowed reference Lean.Term",
            "def badTerm := Lean.Term\n",
        ),
        (
            "lean_mk_lit",
            "disallowed reference Lean.mkLit",
            "def badLit := Lean.mkLit\n",
        ),
        (
            "repo_export_std_uv",
            "disallowed export item Std.Internal.UV.Loop.alive",
            "export Std.Internal (UV.Loop.alive)\n",
        ),
        (
            "repo_export_std_async",
            "disallowed export item Std.Async.DNS.getAddrInfo",
            "export Std (Async.DNS.getAddrInfo)\n",
        ),
        (
            "repo_export_std_http",
            "disallowed export item Std.Http.Client",
            "export Std (Http.Client)\n",
        ),
        // Chained `export` -> `open` alias tracking (`top`, `in`, and `mutual`)
        // in `TrustedBoundary.lean` is exercised against scoped namespaces in
        // `pass2_syntax_preflight::rejects_scoped_syntax_and_extensions_in_preflight`
        // (`Anneal.ChainedExport{,In,Mutual}ScopedOpen`).
        (
            "repo_nested_ns_raw_io",
            "disallowed reference IO",
            "namespace SubWrap\nnamespace IO\ndef x : Nat := 0\nend IO\nend SubWrap\n",
        ),
        (
            "repo_export_raw_io_item",
            "disallowed reference IO.println",
            "namespace SubWrap\nexport Sub (IO.println)\nend SubWrap\n",
        ),
        (
            "repo_open_raw_dbg_trace",
            "disallowed reference dbgTrace",
            "open dbgTrace\n",
        ),
        (
            "repo_export_lean_root",
            "cannot export from forbidden namespace Lean.Parser",
            "export Lean.Parser (ident)\n",
        ),
        (
            "repo_unlisted_lean_loop_member",
            "disallowed reference Lean.Loop.fake",
            "def x := Lean.Loop.fake\n",
        ),
        (
            "repo_open_lean_loop",
            "cannot open forbidden namespace Lean.Loop",
            "open Lean.Loop\n",
        ),
        (
            "repo_export_lean_loop",
            "cannot export from forbidden namespace Lean.Loop",
            "export Lean.Loop (mk)\n",
        ),
    ];
    // 3. Defense in depth in Pass-1 `"audit"`: forged `.olean` modules
    //    audited directly against `TrustedBoundary.lean`. Reuse one
    //    admitted checker for the pure-identifier preflight matrix so the test
    //    stays well under CI's nextest timeout.
    let fix_audit = TempFixture::new(Some(HEADER));
    fs::create_dir_all(fix_audit.root.join("theory")).unwrap();
    fs::write(
        fix_audit.root.join("theory/Anneal.lean"),
        "prelude\nimport Init.NotationExtra\nimport Trusted\n",
    )
    .unwrap();
    let mut checker = fix_audit.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();
    let stage = checker.stage().to_path_buf();
    let theory_lib = stage.join("lib");
    let forged_src = stage.join("src/forged-auto");
    let pf_src = stage.join("src/auto-pf");
    fs::create_dir_all(&pf_src).unwrap();

    for (label, expected_msg, body) in pure_cases {
        let theory_p = pf_src.join(format!("theory_{label}.lean"));
        fs::write(
            &theory_p,
            format!("prelude\nimport Init.NotationExtra\nnamespace Anneal\n{body}end Anneal\n"),
        )
        .unwrap();
        let err = checker
            .inspect(InspectorRequest::Preflight {
                sources: vec![("Anneal".to_string(), theory_p)],
                base_trusted_sources: Vec::new(),
                allow_local_semireducible: true,
            })
            .expect_err(&format!("theory {label} must fail preflight"));
        assert_eq!((err.code, err.phase.as_str()), (1, "preflight"), "theory {label}: {err}");
        assert!(err.message.contains(expected_msg), "theory {label}: {err}");

        let trusted_p = pf_src.join(format!("trusted_{label}.lean"));
        fs::write(&trusted_p, format!("{HEADER}{body}")).unwrap();
        let err_t = checker
            .inspect(InspectorRequest::Preflight {
                sources: vec![("Trusted".to_string(), trusted_p)],
                base_trusted_sources: Vec::new(),
                allow_local_semireducible: false,
            })
            .expect_err(&format!("trusted {label} must fail preflight"));
        assert_eq!(
            (err_t.code, err_t.phase.as_str()),
            (1, "preflight"),
            "trusted {label}: {err_t}"
        );
        assert!(err_t.message.contains(expected_msg), "trusted {label}: {err_t}");
    }

    let checker = repo_lean_surface::checks_loop_allowlist_and_export_aliases(checker, pf_src);
    let checker = forged_autoparam::checks_forged_autoparam_modules(
        checker,
        forged_src.clone(),
        theory_lib.clone(),
    );
    let checker = forged_aliases_and_names::checks_forged_aliases_and_constant_names(
        checker,
        forged_src.clone(),
        theory_lib.clone(),
    );
    correspondence_autoparam::checks_correspondence_autoparam_isolation(
        checker, forged_src, stage, theory_lib,
    );
}
