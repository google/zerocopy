// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 3 of the `autoParam` test: the closed `Lean.Loop` /
//! `Lean.Order` allowlist and top-level `export` aliases.

use super::*;

/// Runs the `Lean.Loop` / `Lean.Order` allowlist and `export` alias checks
/// and returns the checker.
pub(super) fn checks_loop_allowlist_and_export_aliases(
    mut checker: Checker,
    pf_src: PathBuf,
) -> Checker {
    // Closed allowlist `allowedRepoSurfaceLeanDecls` admits the exact 7 pure
    // `Init.*` `Lean.Loop` / `Lean.Order` constants used by loop-unfolding
    // proofs in `theory/` and `correspondence/` term position while keeping
    // `Trusted` modules, top-level `Lean.*` declarations, and `open`/`export`/
    // other `Lean.*` identifiers blocked.
    let loop_pos_p = pf_src.join("theory_allowed_lean_loop_order.lean");
    fs::write(
        &loop_pos_p,
        "prelude\nimport Init.Control.Do\nnamespace Anneal\n\
         def loopRefs := (Lean.Loop, Lean.Loop.mk, Lean.Loop.forIn_eq_of_monadTail,\n  \
           Lean.Order.MonadTail, Lean.Order.instCCPOPi,\n  \
           Lean.Order.FlatOrder.instCCPO, Lean.Order.FlatOrder.rel.refl)\n\
         end Anneal\n",
    )
    .unwrap();
    checker
        .inspect(InspectorRequest::Preflight {
            sources: vec![("Anneal".to_string(), loop_pos_p)],
            base_trusted_sources: Vec::new(),
            allow_local_semireducible: true,
        })
        .expect("allowedRepoSurfaceLeanDecls must pass theory preflight");

    let trusted_loop_p = pf_src.join("trusted_disallowed_lean_loop.lean");
    fs::write(
        &trusted_loop_p,
        format!("{HEADER}import Init.Control.Do\nnamespace Trusted\ndef loopRef := Lean.Loop.mk\nend Trusted\n"),
    )
    .unwrap();
    let err_trusted_loop = checker
        .inspect(InspectorRequest::Preflight {
            sources: vec![("Trusted".to_string(), trusted_loop_p)],
            base_trusted_sources: Vec::new(),
            allow_local_semireducible: false,
        })
        .expect_err("Trusted modules must still reject Lean.Loop.mk in preflight");
    assert_eq!((err_trusted_loop.code, err_trusted_loop.phase.as_str()), (1, "preflight"));
    assert!(
        err_trusted_loop.message.contains("disallowed reference Lean.Loop.mk"),
        "trusted Lean.Loop.mk: {err_trusted_loop}"
    );

    let top_decl_loop_p = pf_src.join("theory_declare_lean_loop_mk.lean");
    fs::write(
        &top_decl_loop_p,
        "prelude\nimport Init.NotationExtra\n\
         def Lean.Loop.mk : Nat := 0\n",
    )
    .unwrap();
    let err_top_decl = checker
        .inspect(InspectorRequest::Preflight {
            sources: vec![("Anneal".to_string(), top_decl_loop_p)],
            base_trusted_sources: Vec::new(),
            allow_local_semireducible: true,
        })
        .expect_err("declaring top-level Lean.Loop.mk must fail preflight");
    assert_eq!((err_top_decl.code, err_top_decl.phase.as_str()), (1, "preflight"));
    assert!(
        err_top_decl.message.contains("cannot declare in namespace Lean with scoped syntax or extensions"),
        "top decl Lean.Loop.mk: {err_top_decl}"
    );

    // Top-level `export` in `theory/` and `Trusted` must validate the created
    // alias name `currNs ++ itemId` (`currNs = .anonymous`), rejecting
    // `Trusted.*` aliases outside `Trusted` and reserved/forbidden alias roots
    // (`Expected.*`, `IO.*`, `Lean.*`) everywhere.
    for (label, theory_only, expected_msg, src) in [
        (
            "top_export_trusted",
            true,
            "non-Trusted module cannot export alias Trusted.fake in Trusted namespace",
            "prelude\nimport Init.Core\n\
             namespace Anneal.Foo.Trusted\ndef fake : Nat := 0\nend Anneal.Foo.Trusted\n\
             export Anneal.Foo (Trusted.fake)\n",
        ),
        (
            "top_export_expected",
            false,
            "cannot export alias Expected.claim in reserved kernel namespace Expected",
            "prelude\nimport Init.Core\n\
             namespace Anneal.Foo.Expected\ndef claim : Prop := True\nend Anneal.Foo.Expected\n\
             export Anneal.Foo (Expected.claim)\n",
        ),
        (
            "top_export_io",
            false,
            "cannot export alias IO.println in reserved kernel namespace IO",
            "prelude\nimport Init.Core\n\
             namespace Anneal.Foo.IO\ndef println : Nat := 0\nend Anneal.Foo.IO\n\
             export Anneal.Foo (IO.println)\n",
        ),
        (
            "top_export_lean",
            false,
            "cannot export alias Lean.fake in reserved kernel namespace Lean",
            "prelude\nimport Init.Core\n\
             namespace Anneal.Foo.Lean\ndef fake : Nat := 0\nend Anneal.Foo.Lean\n\
             export Anneal.Foo (Lean.fake)\n",
        ),
    ] {
        let p_th = pf_src.join(format!("theory_{label}.lean"));
        fs::write(&p_th, src).unwrap();
        let err = checker
            .inspect(InspectorRequest::Preflight {
                sources: vec![("Anneal".to_string(), p_th)],
                base_trusted_sources: Vec::new(),
                allow_local_semireducible: true,
            })
            .expect_err(&format!("theory {label} must fail preflight"));
        assert_eq!((err.code, err.phase.as_str()), (1, "preflight"), "theory {label}: {err}");
        assert!(err.message.contains(expected_msg), "theory {label}: {err}");

        if !theory_only {
            let p_tr = pf_src.join(format!("trusted_{label}.lean"));
            fs::write(
                &p_tr,
                format!("-- anneal-trust-tier: vetted\n{src}"),
            )
            .unwrap();
            let err_t = checker
                .inspect(InspectorRequest::Preflight {
                    sources: vec![("Trusted".to_string(), p_tr)],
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
    }
    checker
}
