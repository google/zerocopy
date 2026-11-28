// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Module import isolation and evaluator placement checks.

use super::*;

pub(super) fn module_isolation_and_placement(harness: &mut CorrespondenceHarness) {
    // 2c. Module import isolation: dead import in `Correspondence.Eval` fails.
    harness.compile_trusted(
        &["Trusted.MirSemantics"],
        "Trusted.Correspondence.Eval",
        "prelude\nimport Init.Core\nimport Trusted.MirSemantics\n\
         namespace Trusted.Correspondence\ndef deadImportMarker : Nat := 0\nend Trusted.Correspondence\n",
    );
    let dead_req = CorrAuditRequestBuilder::empty(harness.search_paths.clone())
        .with_trusted_vetted("Trusted")
        .with_trusted_candidate("Trusted.MirModel")
        .with_trusted_candidate("Trusted.MirHelper")
        .with_trusted_candidate("Trusted.MirSemantics")
        .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
        .with_corr_trusted_candidate("Trusted.Correspondence.Eval")
        .with_corr_trusted_candidate("Trusted.Correspondence")
        .with_corr_theory("Anneal.MirCorrespondenceProof")
        .with_vendor_miri("Miri.FakeStubs")
        .build();
    assert_policy_rejection(
        harness.run_audit(dead_req),
        "correspondence-audit",
        "reference evaluator module Trusted.Correspondence.Eval illegally imports disallowed module Trusted.MirSemantics",
    );

    // 2d. Transitive module import isolation via allowlisted module fails.
    harness.compile_trusted(
        &["Trusted.MirHelper"],
        "Trusted.MirAst.Decoy",
        "prelude\nimport Init.Core\nimport Trusted.MirHelper\n\
         namespace Trusted.MirAst\ndef decoyMarker : Nat := 0\nend Trusted.MirAst\n",
    );
    harness.compile_trusted(
        &["Trusted.MirAst.Decoy"],
        "Trusted.Correspondence.Eval",
        "prelude\nimport Init.Core\nimport Trusted.MirAst.Decoy\n\
         namespace Trusted.Correspondence\ndef transitiveDeadImportMarker : Nat := 0\nend Trusted.Correspondence\n",
    );
    let trans_req = CorrAuditRequestBuilder::empty(harness.search_paths.clone())
        .with_trusted_vetted("Trusted")
        .with_trusted_candidate("Trusted.MirModel")
        .with_trusted_candidate("Trusted.MirHelper")
        .with_trusted_candidate("Trusted.MirAst.Decoy")
        .with_trusted_candidate("Trusted.MirSemantics")
        .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
        .with_corr_trusted_candidate("Trusted.Correspondence.Eval")
        .with_corr_trusted_candidate("Trusted.Correspondence")
        .with_corr_theory("Anneal.MirCorrespondenceProof")
        .with_vendor_miri("Miri.FakeStubs")
        .build();
    assert_policy_rejection(
        harness.run_audit(trans_req),
        "correspondence-audit",
        "reference evaluator module Trusted.Correspondence.Eval illegally imports disallowed module Trusted.MirHelper (via Trusted.MirAst.Decoy)",
    );

    // 2e. Placement check rejects `evalRefStep` in `Trusted.Correspondence`.
    harness.compile_trusted(
        &[],
        "Trusted.Correspondence.Eval",
        "prelude\nimport Init.Core\n\
         namespace Trusted.Correspondence\ndef cleanEvalMarker : Nat := 0\nend Trusted.Correspondence\n",
    );
    let misplaced_req = CorrAuditRequestBuilder::empty(harness.search_paths.clone())
        .with_trusted_vetted("Trusted")
        .with_trusted_candidate("Trusted.MirModel")
        .with_trusted_candidate("Trusted.MirHelper")
        .with_trusted_candidate("Trusted.MirSemantics")
        .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
        .with_corr_trusted_candidate("Trusted.Correspondence.Eval")
        .with_corr_trusted_candidate("Trusted.Correspondence")
        .with_corr_theory("Anneal.MirCorrespondenceProof")
        .with_vendor_miri("Miri.FakeStubs")
        .build();
    assert_policy_rejection(
        harness.run_audit(misplaced_req),
        "correspondence-audit",
        "modular correspondence layout requires reference evaluator symbol Trusted.Correspondence.evalRefStep to be defined in an isolated evaluator module, found Trusted.Correspondence",
    );
}
