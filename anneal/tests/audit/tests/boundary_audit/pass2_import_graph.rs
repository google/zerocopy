// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass 2 correspondence entry modules, external and foreign imports,
//! import cycles, and Pass 1 and Pass 2 module-name overlap.

use super::*;

/// Verifies `Checker::run` rejects correspondence setups that are missing the
/// required `Trusted/Correspondence.lean` umbrella or
/// `Anneal/MirCorrespondenceProof.lean` entry module with policy exit code `1`.
#[test]
fn rejects_missing_correspondence_entry_modules() {
    let checkout = repo_root();
    let fix = TempFixture::new(None);
    copy_cargo_workspace(&fix.root);
    copy_dir_all(&checkout.join("vendor/lean-miri"), &fix.root.join("vendor/lean-miri")).unwrap();
    fs::create_dir_all(fix.root.join("trusted/correspondence/Trusted")).unwrap();
    fs::create_dir_all(fix.root.join("correspondence/Anneal")).unwrap();

    // 1. Missing `Trusted/Correspondence.lean` umbrella.
    fs::write(
        fix.root.join("trusted/correspondence/Trusted/Other.lean"),
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("correspondence/Anneal/MirCorrespondenceProof.lean"),
        b"prelude\nimport Init.NotationExtra\n",
    )
    .unwrap();
    let mut checker1 = fix.checker();
    checker1.set_require_mir_wp(false);
    let err_missing_corr = checker1.run().unwrap_err();
    assert_eq!(err_missing_corr.code, 1);
    assert_eq!(err_missing_corr.phase, "snapshot");
    assert!(
        err_missing_corr
            .message
            .contains("missing Trusted/Correspondence.lean umbrella in trusted/correspondence"),
        "unexpected missing Trusted.Correspondence error: {err_missing_corr}"
    );

    // 2. Missing `Anneal/MirCorrespondenceProof.lean`.
    fs::write(
        fix.root.join("trusted/correspondence/Trusted/Correspondence.lean"),
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\n",
    )
    .unwrap();
    fs::remove_file(fix.root.join("correspondence/Anneal/MirCorrespondenceProof.lean")).unwrap();
    fs::write(
        fix.root.join("correspondence/Anneal/Other.lean"),
        b"prelude\nimport Init.NotationExtra\n",
    )
    .unwrap();
    let mut checker2 = fix.checker();
    checker2.set_require_mir_wp(false);
    let err_missing_proof = checker2.run().unwrap_err();
    assert_eq!(err_missing_proof.code, 1);
    assert_eq!(err_missing_proof.phase, "snapshot");
    assert!(
        err_missing_proof
            .message
            .contains("missing Anneal/MirCorrespondenceProof.lean in correspondence"),
        "unexpected missing Anneal.MirCorrespondenceProof error: {err_missing_proof}"
    );
}

/// Verifies Pass 2 preflight rejects import cycles in both
/// `trusted/correspondence/` (`"Trusted correspondence import cycle"`) and
/// `correspondence/` (`"Correspondence proof import cycle"`) with policy exit
/// code `1` before compiling Miri or any Pass 2 module.
#[test]
fn rejects_pass2_correspondence_import_cycles() {
    let checkout = repo_root();
    let fix = TempFixture::new(None);
    copy_cargo_workspace(&fix.root);
    copy_dir_all(&checkout.join("vendor/lean-miri"), &fix.root.join("vendor/lean-miri")).unwrap();
    fs::create_dir_all(fix.root.join("trusted/correspondence/Trusted")).unwrap();
    fs::create_dir_all(fix.root.join("correspondence/Anneal")).unwrap();

    // 1. Import cycle inside `trusted/correspondence/`.
    fs::write(
        fix.root.join("trusted/correspondence/Trusted/Correspondence.lean"),
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("trusted/correspondence/Trusted/CycleA.lean"),
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\nimport Trusted.CycleB\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("trusted/correspondence/Trusted/CycleB.lean"),
        b"-- anneal-trust-tier: candidate:mir_semantics\nprelude\nimport Init.NotationExtra\nimport Trusted.CycleA\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("correspondence/Anneal/MirCorrespondenceProof.lean"),
        b"prelude\nimport Trusted.Correspondence\n",
    )
    .unwrap();

    let mut checker1 = fix.checker();
    checker1.set_require_mir_wp(false);
    let err_trusted_cycle = checker1.run().unwrap_err();
    assert_eq!(err_trusted_cycle.code, 1);
    assert_eq!(err_trusted_cycle.phase, "preflight");
    assert!(
        err_trusted_cycle.message.contains("Trusted correspondence import cycle"),
        "unexpected trusted-correspondence cycle error: {err_trusted_cycle}"
    );

    // 2. Import cycle inside `correspondence/`.
    fs::remove_file(fix.root.join("trusted/correspondence/Trusted/CycleA.lean")).unwrap();
    fs::remove_file(fix.root.join("trusted/correspondence/Trusted/CycleB.lean")).unwrap();
    fs::write(
        fix.root.join("correspondence/Anneal/CycleA.lean"),
        b"prelude\nimport Init.NotationExtra\nimport Anneal.CycleB\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("correspondence/Anneal/CycleB.lean"),
        b"prelude\nimport Init.NotationExtra\nimport Anneal.CycleA\n",
    )
    .unwrap();

    let mut checker2 = fix.checker();
    checker2.set_require_mir_wp(false);
    let err_theory_cycle = checker2.run().unwrap_err();
    assert_eq!(err_theory_cycle.code, 1);
    assert_eq!(err_theory_cycle.phase, "preflight");
    assert!(
        err_theory_cycle.message.contains("Correspondence proof import cycle"),
        "unexpected correspondence-proof cycle error: {err_theory_cycle}"
    );
}

#[path = "pass2_import_graph/closure_and_overlap.rs"]
mod closure_and_overlap;
#[path = "pass2_import_graph/external_imports.rs"]
mod external_imports;
