// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 3 of the `autoParam` test: forged `.olean` modules with
//! `autoParam`, `Lean.Syntax`, and `_auto_<N>` constructions.

use super::*;

/// Runs the forged `autoParam` and `Lean.Syntax` module checks and returns
/// the checker.
pub(super) fn checks_forged_autoparam_modules(
    mut checker: Checker,
    forged_src: PathBuf,
    theory_lib: PathBuf,
) -> Checker {
    for (module, body, expected_msg) in [
        (
            "Anneal.ForgeNonAutoSyntax",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeNonAutoSyntax.s : Lean.Syntax := Lean.mkAtom \"x\"\n",
            "disallowed Lean.Syntax declaration Anneal.ForgeNonAutoSyntax.s",
        ),
        (
            "Anneal.ForgeObfAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeObfAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.node .none .anonymous (Array.mk (List.cons (Lean.mkAtom \"x\") List.nil))\n\
             def Anneal.ForgeObfAuto.f (_h : autoParam (0 = 0) Anneal.ForgeObfAuto.f._auto_1) : Nat := 0\n",
            "disallowed non-literal autoParam tactic Anneal.ForgeObfAuto.f._auto_1",
        ),
        (
            "Anneal.ForgeLetAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeLetAuto.f._auto_1 : Lean.Syntax :=\n  \
               let a := Lean.mkAtom \"x\"\n  a\n\
             def Anneal.ForgeLetAuto.f (_h : autoParam (0 = 0) Anneal.ForgeLetAuto.f._auto_1) : Nat := 0\n",
            "disallowed non-literal autoParam tactic Anneal.ForgeLetAuto.f._auto_1",
        ),
        (
            "Anneal.ForgeBadAutoTactic",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeBadAutoTactic.f (_h : 0 = 0 := by set_option maxHeartbeats 1 in exact rfl) : Nat := 0\n",
            "disallowed syntax",
        ),
        // Literal `Syntax.ident` with harmless `x` name and forbidden
        // `IO.println` preresolved entry passes `decodePureAutoSyntax?` and
        // `inspectSyntax`, specifically exercising
        // `inspectDecodedAutoPreresolved`.
        (
            "Anneal.ForgePreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgePreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.mkStr2 \"IO\" \"println\") List.nil) List.nil)\n\
             def Anneal.ForgePreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgePreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        // Private-mangled preresolved target
        // (`_private.Init.Core.0.IO.println`) using Lean's actual
        // `OfNat.ofNat` literal encoding (`0`, matching `ToExpr Name` /
        // `Lean.mkNatLit`) must be decoded and normalized via
        // `privateToUserName` before checking forbidden namespaces.
        (
            "Anneal.ForgePrivatePreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgePrivatePreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.str (Lean.Name.str (Lean.Name.num (Lean.Name.mkStr3 \"_private\" \"Init\" \"Core\") 0) \"IO\") \"println\") List.nil) List.nil)\n\
             def Anneal.ForgePrivatePreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgePrivatePreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        // Raw `.lit (.natVal 0)` encoding is also decoded and normalized.
        (
            "Anneal.ForgeRawNatLitPreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeRawNatLitPreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.str (Lean.Name.str (Lean.Name.num (Lean.Name.mkStr3 \"_private\" \"Init\" \"Core\") (nat_lit 0)) \"IO\") \"println\") List.nil) List.nil)\n\
             def Anneal.ForgeRawNatLitPreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgeRawNatLitPreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        // Custom `OfNat` instance (`{ ofNat := 99 }` instead of `instOfNatNat`)
        // is rejected as non-literal.
        (
            "Anneal.ForgeMismatchedOfNatAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeMismatchedOfNatAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.num .anonymous (@OfNat.ofNat Nat (nat_lit 0) { ofNat := 99 }))\n    \
                 List.nil\n\
             def Anneal.ForgeMismatchedOfNatAuto.f (_h : autoParam (0 = 0) Anneal.ForgeMismatchedOfNatAuto.f._auto_1) : Nat := 0\n",
            "disallowed non-literal autoParam tactic Anneal.ForgeMismatchedOfNatAuto.f._auto_1",
        ),
        // Private-mangled preresolved target in a forbidden module
        // (`_private.Init.System.IO.0.secret`) using `OfNat.ofNat` (`0`) must
        // also be rejected via its embedded module prefix.
        (
            "Anneal.ForgePrivateModPreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgePrivateModPreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.str (Lean.Name.num (Lean.Name.mkStr4 \"_private\" \"Init\" \"System\" \"IO\") 0) \"secret\") List.nil) List.nil)\n\
             def Anneal.ForgePrivateModPreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgePrivateModPreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        // `_root_`-prefixed and multi-`_root_` / embedded-`_root_` preresolved
        // targets (`OfNat.ofNat` `0`) must strip arbitrary leading `_root_`
        // segments via `stripLeadingRootPrefix` and reject embedded `_root_`.
        (
            "Anneal.ForgeRootPrivatePreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeRootPrivatePreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.str (Lean.Name.str (Lean.Name.num (Lean.Name.mkStr4 \"_root_\" \"_private\" \"Init\" \"Core\") 0) \"IO\") \"println\") List.nil) List.nil)\n\
             def Anneal.ForgeRootPrivatePreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgeRootPrivatePreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        (
            "Anneal.ForgeMultiRootPrivModPreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeMultiRootPrivModPreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.str (Lean.Name.num (Lean.Name.mkStr6 \"_root_\" \"_root_\" \"_private\" \"Init\" \"System\" \"IO\") 0) \"secret\") List.nil) List.nil)\n\
             def Anneal.ForgeMultiRootPrivModPreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgeMultiRootPrivModPreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        (
            "Anneal.ForgeMultiRootIoPreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeMultiRootIoPreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.mkStr6 \"_root_\" \"_root_\" \"_root_\" \"_root_\" \"IO\" \"println\") List.nil) List.nil)\n\
             def Anneal.ForgeMultiRootIoPreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgeMultiRootIoPreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        (
            "Anneal.ForgeMultiRootAutoParamPreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeMultiRootAutoParamPreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.mkStr4 \"_root_\" \"_root_\" \"_root_\" \"autoParam\") List.nil) List.nil)\n\
             def Anneal.ForgeMultiRootAutoParamPreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgeMultiRootAutoParamPreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        (
            "Anneal.ForgeMultiRootIncludeStrPreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeMultiRootIncludeStrPreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.mkStr4 \"_root_\" \"_root_\" \"_root_\" \"includeStr\") List.nil) List.nil)\n\
             def Anneal.ForgeMultiRootIncludeStrPreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgeMultiRootIncludeStrPreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        (
            "Anneal.ForgeEmbeddedRootPrivatePreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeEmbeddedRootPrivatePreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.num (Lean.Name.mkStr3 \"_private\" \"Init\" \"Core\") 0) \"_root_\") \"_root_\") \"_private\") \"Init\") \"System\") \"IO\") 0) \"secret\") List.nil) List.nil)\n\
             def Anneal.ForgeEmbeddedRootPrivatePreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgeEmbeddedRootPrivatePreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        // Nested `_private` preresolved target (`OfNat.ofNat` `0`) must be
        // rejected fail-closed.
        (
            "Anneal.ForgeNestedPrivatePreresolvedAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeNestedPrivatePreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.str (Lean.Name.num (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.str (Lean.Name.num (Lean.Name.mkStr2 \"_private\" \"Anneal\") 0) \"_private\") \"Init\") \"System\") \"IO\") 0) \"secret\") List.nil) List.nil)\n\
             def Anneal.ForgeNestedPrivatePreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgeNestedPrivatePreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        // Forged `.olean` `export` aliases in `theory/` creating `Trusted.*`,
        // reserved-root (`Expected.*`), or forbidden-namespace (`IO.*`) aliases
        // are rejected in Pass-1 `"audit"` (`validateRepoAliases`).
        (
            "Anneal.ForgeExportTrustedAlias",
            "prelude\nimport Init.Core\n\
             namespace Anneal.Foo.Trusted\ndef fake : Nat := 0\nend Anneal.Foo.Trusted\n\
             export Anneal.Foo (Trusted.fake)\n",
            "cannot export alias Trusted.fake in Trusted namespace",
        ),
        (
            "Anneal.ForgeExportReservedAlias",
            "prelude\nimport Init.Core\n\
             namespace Anneal.Foo.Expected\ndef claim : Prop := True\nend Anneal.Foo.Expected\n\
             export Anneal.Foo (Expected.claim)\n",
            "cannot export alias Expected.claim in reserved kernel namespace Expected",
        ),
        (
            "Anneal.ForgeExportIoAlias",
            "prelude\nimport Init.Core\n\
             namespace Anneal.Foo.IO\ndef fake : Nat := 0\nend Anneal.Foo.IO\n\
             export Anneal.Foo (IO.fake)\n",
            "cannot export alias IO.fake in reserved kernel namespace IO",
        ),
        (
            "Anneal.ForgeExportOptParamAlias",
            "prelude\nimport Init.Core\n\
             namespace Anneal.Foo\ndef optParam : Nat := 0\nend Anneal.Foo\n\
             export Anneal.Foo (optParam)\n",
            "disallowed export alias optParam in Anneal.ForgeExportOptParamAlias",
        ),
        (
            "Anneal.ForgeExportMetaTarget",
            "prelude\nimport Init.Core\n\
             namespace Anneal.ForgeExportMetaTarget\nexport Lean (ParserDescr)\n\
             end Anneal.ForgeExportMetaTarget\n",
            "disallowed export target Lean.ParserDescr in Anneal.ForgeExportMetaTarget",
        ),
        // Lean's type system requires `Lean.Syntax` in the binder/type of any
        // direct `_auto_<N>` or partial `autoParam` expression, so these hit
        // the `Lean.Syntax` reference/declaration guards upfront while the
        // `checkRepoExprAutoAndMeta` direct/malformed checks stay as
        // defense in depth for untyped forged `.olean` expressions.
        (
            "Anneal.ForgeDirectAutoRef",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeDirectAutoRef.h (_x : 0 = 0 := by rfl) : Nat := 0\n\
             def Anneal.ForgeDirectAutoRef.leak : Nat :=\n  \
               (fun (_ : Lean.Syntax) => 0) Anneal.ForgeDirectAutoRef.h._auto_1\n",
            "disallowed reference Lean.Syntax",
        ),
        (
            "Anneal.ForgePartialAuto",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgePartialAuto.bad : Lean.Syntax → Prop := @autoParam (0 = 0)\n",
            "disallowed Lean.Syntax declaration",
        ),
        (
            "Anneal.ForgeNameRef",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeNameRef.n : Lean.Name := Lean.Name.mkStr1 \"x\"\n",
            "disallowed reference Lean.Name",
        ),
        (
            "Anneal.ForgeMetaParserDescr",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeMetaParserDescr.pd : Type := Lean.ParserDescr\n",
            "disallowed reference Lean.ParserDescr",
        ),
        (
            "Anneal.ForgeDisallowedAutoTactic",
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeDisallowedAutoTactic.f (_h : autoParam (0 = 0) Lean.Syntax.missing) : Nat := 0\n",
            "disallowed autoParam tactic Lean.Syntax.missing",
        ),
    ] {
        compile_forged_module(&mut checker, &forged_src, &theory_lib, &[], module, body);
        let err = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: vec!["Anneal".to_string(), module.to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{module}: {err}");
        assert!(
            err.message.contains(expected_msg)
                || (expected_msg == "disallowed syntax"
                    && err.message.contains("unsupported syntax kind")),
            "{module}: {err}"
        );
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove(module);
        adm.graph.remove(module);
    }

    compile_forged_module(
        &mut checker,
        &forged_src,
        &theory_lib,
        &[],
        "Trusted.ForgeAutoHelper",
        "prelude\nimport Init.Core\n\
         def Trusted.ForgeAutoHelper.f (_h : 0 = 0 := by rfl) : Nat := 0\n",
    );
    let err_trusted_auto = checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string(), "Trusted.ForgeAutoHelper".to_string()],
            theory: vec!["Anneal".to_string()],
            module_tiers: BTreeMap::from([
                ("Trusted".to_string(), TrustTier::Vetted),
                ("Trusted.ForgeAutoHelper".to_string(), TrustTier::Vetted),
            ]),
        })
        .unwrap_err();
    assert_eq!((err_trusted_auto.code, err_trusted_auto.phase.as_str()), (1, "audit"));
    assert!(err_trusted_auto.message.contains("disallowed autoParam helper"), "{err_trusted_auto}");
    {
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove("Trusted.ForgeAutoHelper");
        adm.graph.remove("Trusted.ForgeAutoHelper");
    }
    checker
}
