// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Axiom policy, compiler-override and initializer metadata, and the
//! classification of proof versus operational failures.

use super::*;

#[path = "axiom_metadata_and_failure_gates/failure_gates.rs"]
mod failure_gates;
#[path = "axiom_metadata_and_failure_gates/metadata_overrides.rs"]
mod metadata_overrides;

/// The inspector pins the original foundation's axiom list itself. A request
/// that widens, narrows or relabels that list is refused before any closure.
#[test]
fn rejects_axiom_policy_other_than_the_original_foundation() {
    let f = Fixture::new(PROOF);
    let mut checker = f.accepted_checker();
    let original = checker.admitted().unwrap().axioms.clone();
    let mut widened = original.clone();
    widened.push(("Lean.ofReduceBool".into(), "Init.Core".into()));
    let relabeled: Vec<(String, String)> = original
        .iter()
        .map(|(name, _)| (name.clone(), "Proof".to_string()))
        .collect();
    for axioms in [widened, original[1..].to_vec(), relabeled] {
        checker.admitted_mut().unwrap().axioms = axioms;
        reject_inspected(
            &mut checker,
            f.request.clone(),
            "target axiom policy differs from the original foundation",
        );
    }
}

#[test]
fn rejects_axiom_and_sorry_through_opaque_helpers() {
    Fixture::new("prelude\nimport Expected\naxiom hidden : Expected.claim\nopaque helper : Expected.claim := hidden\ntheorem Proof.verify : Expected.claim := helper\n").reject("unapproved axiom");
    Fixture::new("prelude\nimport Expected\nopaque helper : Expected.claim := by sorry\ntheorem Proof.verify : Expected.claim := helper\n").reject("sorryAx");
}

/// Lean v4.34.1 elaborates `native_decide` and `decide +native` into fresh
/// `._native.*` auxiliary axioms rather than referencing `Lean.ofReduceBool`
/// directly. Because `Checker::run_target` elaborates authored target proofs
/// without repository syntactic preflight, the target audit's foundation-axiom
/// allowlist is the defense that rejects both direct and opaque-helper
/// native-evaluation proofs.
#[test]
fn rejects_native_evaluation_auxiliary_axioms() {
    let decidable_goal = "(BitVec.ofNat 8 7).toNat = 7 ∧ \
        BitVec.and (BitVec.ofNat 8 7) (BitVec.ofNat 8 7) = BitVec.ofNat 8 7";
    for (body, expected_aux_prefix) in [
        (
            format!(
                "theorem Proof.verify : Expected.claim := \
                 by change {decidable_goal}; native_decide\n"
            ),
            "Proof.verify._native.native_decide.",
        ),
        (
            format!(
                "theorem Proof.verify : Expected.claim := \
                 by change {decidable_goal}; decide +native\n"
            ),
            "Proof.verify._native.decide.",
        ),
        (
            format!(
                "opaque helper : Expected.claim := \
                 by change {decidable_goal}; native_decide\n\
                 theorem Proof.verify : Expected.claim := helper\n"
            ),
            "helper._native.native_decide.",
        ),
        (
            format!(
                "opaque helper : Expected.claim := \
                 by change {decidable_goal}; decide +native\n\
                 theorem Proof.verify : Expected.claim := helper\n"
            ),
            "helper._native.decide.",
        ),
    ] {
        let source = format!("prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n{body}");
        let failure = Fixture::new(&source).run().unwrap_err();
        assert_eq!(failure.code, 1, "{failure}");
        assert_eq!(failure.phase, "target-audit", "{failure}");
        assert!(failure.message.contains("unapproved axiom"), "{failure}");
        assert!(
            failure.message.contains(expected_aux_prefix),
            "expected {expected_aux_prefix:?} in {failure}"
        );
    }
}

#[test]
fn rejects_authored_unchecked_compiler_override() {
    Fixture::new("prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\nunsafe def nativeHelper : Nat := 1\n@[implemented_by nativeHelper] def logicalHelper : Nat := 0\ntheorem Proof.verify : Expected.claim := And.intro rfl (by have h : logicalHelper = 0 := rfl; exact BitVec.and_self)\n")
        .reject("unchecked compiler override");
}
