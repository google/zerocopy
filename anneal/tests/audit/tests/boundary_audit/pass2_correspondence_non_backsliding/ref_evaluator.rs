// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Reference-evaluator independence: required Miri primitives,
//! `RefAllowedStep` masking, and disallowed `Trusted` declarations.

use super::*;

pub(super) fn ref_evaluator_independence(
    harness: &mut CorrespondenceHarness,
    valid_proofs: ProofsSpec,
) {
    // 2b. `verifyRefEvaluatorIndependence` requires all 39 Miri primitives.
    harness.publish(&ClaimsSpec::valid(), &valid_proofs);
    harness.assert_default_rejected(
        "reference evaluator cone is missing required Miri primitive Miri.Interpreter.ExecutionMachine.step",
    );

    for missing_miri in [
        "Miri.Interpreter.ExecutionMachine.step",
        "Miri.Interpreter.OperandMachine.evalOperand",
        "Miri.Interpreter.ValidityVisitor.validatePlace",
        "Miri.Interpreter.Discriminant.readDiscriminant",
        "Miri.Interpreter.Discriminant.discriminantForVariant",
        "Miri.Interpreter.IntegerOps.binaryChar",
        "Miri.Interpreter.Cast.cast",
        "Miri.Interpreter.IntegerCast.cast",
        "Miri.Memory.ScalarInt.toChar",
        "Miri.Memory.ScalarInt.ofChar",
    ] {
        let kept = REQUIRED_MIRI_PRIMITIVES
            .iter()
            .copied()
            .filter(|prim| *prim != missing_miri)
            .collect::<Vec<_>>()
            .join(", ");
        harness.publish(
            &ClaimsSpec::valid().with_eval_ref_step(format!("let _ := ({kept}); 0")),
            &valid_proofs,
        );
        harness.assert_default_rejected(&format!(
            "reference evaluator cone is missing required Miri primitive {missing_miri}"
        ));
    }

    let all_miri_tuple = REQUIRED_MIRI_PRIMITIVES.join(", ");

    // 2b-ii. `RefAllowedStep` cannot mask omitting `ExecutionMachine.step`.
    harness.publish(
        &ClaimsSpec::valid().with_ref_allowed_step(format!(
            "let _ := ({all_miri_tuple}, Miri.Interpreter.ExecutionMachine.AllowedStep); 0"
        )),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator cone is missing required Miri primitive Miri.Interpreter.ExecutionMachine.step",
    );

    // 2b-iii. `RefAllowedStep` itself must reach `AllowedStep`.
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!("let _ := ({all_miri_tuple}); 0"))
            .with_ref_allowed_step("0"),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "RefAllowedStep cone is missing required Miri primitive Miri.Interpreter.ExecutionMachine.AllowedStep",
    );

    // Reference evaluator cone must not reference disallowed `Trusted` decls.
    for (init_expr, step_expr, expected_const, expected_mod) in [
        (
            "0",
            "Trusted.MirSemantics.evalStep",
            "Trusted.MirSemantics.evalStep",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.evalArithOp",
            "Trusted.MirSemantics.evalArithOp",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.evalShiftOp",
            "Trusted.MirSemantics.evalShiftOp",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.jumpToBlock",
            "Trusted.MirSemantics.jumpToBlock",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.enumAdmitted",
            "Trusted.MirSemantics.enumAdmitted",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.tagBitsToDiscrBits",
            "Trusted.MirSemantics.tagBitsToDiscrBits",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.isZstEnumTy",
            "Trusted.MirSemantics.isZstEnumTy",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.findDiscrVariant?",
            "Trusted.MirSemantics.findDiscrVariant?",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.unlistedAnnealHelper",
            "Trusted.MirSemantics.unlistedAnnealHelper",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.subEvalHelper",
            "Trusted.MirSemantics.subEvalHelper",
            "Trusted.MirSemantics.SubHelper",
        ),
        (
            "0",
            "Trusted.MirHelper.siblingHelper",
            "Trusted.MirHelper.siblingHelper",
            "Trusted.MirHelper",
        ),
        (
            "Trusted.MirSemantics.initState",
            "0",
            "Trusted.MirSemantics.initState",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "transitiveSubHelper",
            "Trusted.MirSemantics.subEvalHelper",
            "Trusted.MirSemantics.SubHelper",
        ),
    ] {
        harness.publish(
            &ClaimsSpec::valid()
                .with_init_ref_state(init_expr)
                .with_eval_ref_step(format!("let _ := ({all_miri_tuple}); {step_expr}")),
            &valid_proofs,
        );
        harness.assert_default_rejected(&format!(
            "reference evaluator cone illegally references disallowed Trusted declaration {expected_const} (defined in {expected_mod})"
        ));
    }

    // Referencing shared boundary data in `Trusted.MirModel` is admitted.
    harness.publish(
        &ClaimsSpec::valid().with_eval_ref_step(format!(
            "let _ := ({all_miri_tuple}); Trusted.MirSemantics.sharedModelData"
        )),
        &valid_proofs,
    );
    let ok_req = harness.base_request().build();
    harness
        .run_audit(ok_req)
        .expect("Trusted.MirModel boundary data should be admitted in reference evaluator cone");
}
