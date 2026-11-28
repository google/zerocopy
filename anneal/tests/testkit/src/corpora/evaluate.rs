// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! MIR assertions and evaluation of a case against its run.

use super::*;

fn first_clean_line(diag: &str) -> String {
    diag.lines()
        .map(str::trim)
        .find(|l| !l.is_empty())
        .unwrap_or("verification failed")
        .to_owned()
}

/// Check `//@ mir-contains` and `//@ mir-not-contains` constraints.
pub fn check_mir_assertions(case: &FixtureCase, mir_lean: Option<&str>) -> TestResult {
    if case.mir_contains.is_empty() && case.mir_not_contains.is_empty() {
        return Ok(());
    }
    let Some(mir) = mir_lean else {
        return Err(
            "expected Captured.lean to be emitted for MIR assertions, but none was found"
                .to_owned(),
        );
    };
    for needle in &case.mir_contains {
        if !mir.contains(needle) {
            return Err(format!(
                "Captured.lean did not contain expected substring {needle:?}\n--- Captured.lean ---\n{mir}"
            ));
        }
    }
    for needle in &case.mir_not_contains {
        if mir.contains(needle) {
            return Err(format!(
                "Captured.lean unexpectedly contained forbidden substring {needle:?}\n--- Captured.lean ---\n{mir}"
            ));
        }
    }
    Ok(())
}

/// Evaluate a [`CaseExpectationResult`] against `case` while enforcing the
/// strict polarity-lock invariant (`ANNEAL_BLESS=1` can never flip
/// `pass <-> fail`).
pub fn evaluate_case(
    case: &FixtureCase,
    result: &CaseExpectationResult,
    bless: bool,
) -> CaseOutcome {
    match (&case.expectation, result) {
        (PrimaryExpectation::Pass, CaseExpectationResult::Passed { mir_lean, .. }) => {
            if let Err(e) = check_mir_assertions(case, mir_lean.as_deref()) {
                CaseOutcome::Failed(e)
            } else {
                CaseOutcome::Passed
            }
        }
        (PrimaryExpectation::Pass, CaseExpectationResult::Failed { message, .. }) => {
            // Polarity-locked: never auto-flip `//@ pass` to `//@ fail(...)`.
            CaseOutcome::Failed(format!("expected `//@ pass`, got failure:\n{message}"))
        }
        (
            PrimaryExpectation::Fail { .. },
            CaseExpectationResult::Passed { output_text, .. },
        ) => {
            // Polarity-locked: never auto-flip `//@ fail(...)` to `//@ pass`.
            CaseOutcome::Failed(format!(
                "expected failure, but verification succeeded:\n{output_text}"
            ))
        }
        (
            PrimaryExpectation::Fail {
                stage: exp_stage,
                substring,
            },
            CaseExpectationResult::Failed {
                message,
                failure,
                mir_lean,
            },
        ) => {
            let Some(actual) = failure else {
                return CaseOutcome::Failed(format!(
                    "expected structured failure, got operational error:\n{message}"
                ));
            };
            if let Err(e) = check_mir_assertions(case, mir_lean.as_deref()) {
                return CaseOutcome::Failed(e);
            }
            if &actual.stage == exp_stage && actual.diagnostic.contains(substring) {
                CaseOutcome::Passed
            } else if bless && &actual.stage == exp_stage {
                let quoted =
                    serde_json::to_string(&first_clean_line(&actual.diagnostic)).unwrap();
                CaseOutcome::Blessed(BlessPatch {
                    file_path: case.file_path.clone(),
                    line_idx: case.primary_line_idx,
                    replacement: format!("//@ fail({}): {quoted}", format_stage(&actual.stage)),
                })
            } else {
                CaseOutcome::Failed(format!(
                    "failure mismatch:\n  expected stage: {:?} containing {:?}\n  actual stage:   {:?}\n  diagnostic:     {}",
                    exp_stage, substring, actual.stage, actual.diagnostic
                ))
            }
        }
        (
            PrimaryExpectation::KnownBug { issue, .. },
            CaseExpectationResult::Passed {
                mir_lean,
                output_text,
            },
        ) => {
            if let Err(e) = check_mir_assertions(case, mir_lean.as_deref()) {
                return CaseOutcome::Failed(e);
            }
            if bless {
                CaseOutcome::Blessed(BlessPatch {
                    file_path: case.file_path.clone(),
                    line_idx: case.primary_line_idx,
                    replacement: "//@ pass".to_owned(),
                })
            } else {
                CaseOutcome::Failed(format!(
                    "`known_bug(#{issue})` now passes! Re-run with `ANNEAL_BLESS=1` to promote it to `//@ pass`.\nReceipt:\n{output_text}"
                ))
            }
        }
        (
            PrimaryExpectation::KnownBug {
                issue,
                stage: exp_stage,
                substring,
            },
            CaseExpectationResult::Failed {
                message,
                failure,
                mir_lean,
            },
        ) => {
            let Some(actual) = failure else {
                return CaseOutcome::Failed(format!(
                    "expected structured known_bug failure, got operational error:\n{message}"
                ));
            };
            if let Err(e) = check_mir_assertions(case, mir_lean.as_deref()) {
                return CaseOutcome::Failed(e);
            }
            if &actual.stage == exp_stage && actual.diagnostic.contains(substring) {
                CaseOutcome::Passed
            } else if bless {
                let quoted =
                    serde_json::to_string(&first_clean_line(&actual.diagnostic)).unwrap();
                CaseOutcome::Blessed(BlessPatch {
                    file_path: case.file_path.clone(),
                    line_idx: case.primary_line_idx,
                    replacement: format!(
                        "//@ known_bug(#{issue}, {}): {quoted}",
                        format_stage(&actual.stage)
                    ),
                })
            } else {
                CaseOutcome::Failed(format!(
                    "known_bug(#{issue}) mismatch:\n  expected stage: {:?} containing {:?}\n  actual stage:   {:?}\n  diagnostic:     {}",
                    exp_stage, substring, actual.stage, actual.diagnostic
                ))
            }
        }
    }
}
