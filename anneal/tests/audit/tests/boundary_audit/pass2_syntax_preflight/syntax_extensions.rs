// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass 2 rejection of `Lean`/`Std` syntax extensions by
//! `"correspondence-preflight"`.

use super::*;

/// Verifies Pass 2 compile-environment syntactic preflight
/// (`"correspondence-preflight"`): syntax registered by `Lean`/`Std` (via
/// `Miri.*` importing `Lean`), such as `'!'`-free `throwError "x"`
/// (`Lean.termThrowError__`, which slips past foundation-only `"preflight"` as
/// a plain application) and `m! "x"` (`Lean.termM!_`), is rejected at the
/// syntax-kind level with policy exit code `1` by `"correspondence-preflight"`
/// in both `correspondence/` and `trusted/correspondence/` modules before
/// compilation.
#[test]
fn rejects_pass2_lean_syntax_extensions_in_correspondence_preflight() {
    let fix = TempFixture::new(None);
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();
    checker.ensure_sysroot_foundation().unwrap();

    let trusted_lib = checker.stage().join("lib");
    let vendor_src = checker.stage().join("src/lean-ext-miri");
    let vendor_lib = checker.stage().join("lean-ext-miri-lib");
    let miri_src = vendor_src.join("Miri/ImportLean.lean");
    let miri_out = vendor_lib.join("Miri/ImportLean.olean");
    fs::create_dir_all(miri_src.parent().unwrap()).unwrap();
    fs::create_dir_all(miri_out.parent().unwrap()).unwrap();
    fs::write(
        &miri_src,
        "import Lean.Exception\nnamespace Miri.ImportLean\ndef ok : Nat := 0\nend Miri.ImportLean\n",
    )
    .unwrap();
    checker
        .process(
            "compile-Miri.ImportLean",
            &[
                "-j1".to_string(),
                "-M4096".to_string(),
                "-t0".to_string(),
                "-DElab.async=false".to_string(),
                "-Ddebug.skipKernelTC=false".to_string(),
                "-R".to_string(),
                vendor_src.to_string_lossy().into_owned(),
                "-o".to_string(),
                miri_out.to_string_lossy().into_owned(),
                miri_src.to_string_lossy().into_owned(),
            ],
        )
        .unwrap();

    let corr_src = checker.stage().join("src/corr-preflight-test");
    fs::create_dir_all(corr_src.join("Anneal")).unwrap();
    fs::create_dir_all(corr_src.join("Trusted")).unwrap();

    let bad_throw_theory = corr_src.join("Anneal/BadThrowError.lean");
    fs::write(
        &bad_throw_theory,
        "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         namespace Anneal.BadThrowError\n\
         def f := throwError \"x\"\n\
         end Anneal.BadThrowError\n",
    )
    .unwrap();

    let bad_throw_trusted = corr_src.join("Trusted/BadThrowError.lean");
    fs::write(
        &bad_throw_trusted,
        "-- anneal-trust-tier: candidate:mir_semantics\n\
         prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         namespace Trusted.BadThrowError\n\
         def f := throwError \"x\"\n\
         end Trusted.BadThrowError\n",
    )
    .unwrap();

    let bad_msg_theory = corr_src.join("Anneal/BadMsgData.lean");
    fs::write(
        &bad_msg_theory,
        "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         namespace Anneal.BadMsgData\n\
         def f := m! \"x\"\n\
         end Anneal.BadMsgData\n",
    )
    .unwrap();

    let good_corr = corr_src.join("Anneal/GoodCorr.lean");
    fs::write(
        &good_corr,
        "prelude\nimport Init.Core\nimport Miri.ImportLean\n\
         namespace Anneal.GoodCorr\n\
         theorem ok : True := by exact True.intro\n\
         end Anneal.GoodCorr\n",
    )
    .unwrap();

    // Confirm that foundation-only `"preflight"` parses `throwError "x"` as a
    // plain function application without rejecting it.
    checker
        .inspect(InspectorRequest::Preflight {
            sources: vec![("Anneal.BadThrowError".to_string(), bad_throw_theory.clone())],
            base_trusted_sources: Vec::new(),
            allow_local_semireducible: false,
        })
        .expect("foundation-only preflight parses `throwError` as a plain identifier");

    let trusted_base_src = checker.modules()["Trusted"].clone();
    let run_corr_pf = |chk: &mut Checker, module: &str, path: &Path| {
        chk.inspect(InspectorRequest::CorrespondencePreflight {
            search_path: vec![trusted_lib.clone(), vendor_lib.clone()],
            trusted: vec!["Trusted".to_string()],
            theory: Vec::new(),
            vendor_miri: vec!["Miri.ImportLean".to_string()],
            base_trusted_sources: vec![("Trusted".to_string(), trusted_base_src.clone())],
            sources: vec![(module.to_string(), path.to_path_buf())],
        })
    };

    let err_throw =
        run_corr_pf(&mut checker, "Anneal.BadThrowError", &bad_throw_theory).unwrap_err();
    assert_eq!(err_throw.code, 1, "expected policy exit 1: {err_throw}");
    assert_eq!(err_throw.phase, "correspondence-preflight");
    assert!(
        err_throw.message.contains("unsupported syntax kind Lean.termThrowError__"),
        "expected Lean.termThrowError__ rejection, got: {err_throw}"
    );

    let err_trusted_throw =
        run_corr_pf(&mut checker, "Trusted.BadThrowError", &bad_throw_trusted).unwrap_err();
    assert_eq!(err_trusted_throw.code, 1, "expected policy exit 1: {err_trusted_throw}");
    assert_eq!(err_trusted_throw.phase, "correspondence-preflight");
    assert!(
        err_trusted_throw.message.contains("unsupported syntax kind Lean.termThrowError__"),
        "expected Lean.termThrowError__ rejection, got: {err_trusted_throw}"
    );

    let err_msg = run_corr_pf(&mut checker, "Anneal.BadMsgData", &bad_msg_theory).unwrap_err();
    assert_eq!(err_msg.code, 1, "expected policy exit 1: {err_msg}");
    assert_eq!(err_msg.phase, "correspondence-preflight");
    assert!(
        err_msg.message.contains("unsupported syntax kind Lean.termM!_"),
        "expected Lean.termM!_ rejection, got: {err_msg}"
    );

    // Benign correspondence proof module passes `"correspondence-preflight"`.
    run_corr_pf(&mut checker, "Anneal.GoodCorr", &good_corr)
        .expect("benign correspondence module must pass correspondence-preflight");
}
