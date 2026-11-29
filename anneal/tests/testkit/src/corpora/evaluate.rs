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
    diag.lines().map(str::trim).find(|l| !l.is_empty()).unwrap_or("verification failed").to_owned()
}

/// Check `//@ mir-contains` and `//@ mir-not-contains` constraints.
pub fn check_mir_assertions(case: &FixtureCase, mir_lean: Option<&str>) -> TestResult {
    if case.mir_contains.is_empty() && case.mir_not_contains.is_empty() {
        return Ok(());
    }
    let Some(mir) = mir_lean else {
        return Err("expected Captured.lean to be emitted for MIR assertions, but none was found"
            .to_owned());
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
        (PrimaryExpectation::Fail { .. }, CaseExpectationResult::Passed { output_text, .. }) => {
            // Polarity-locked: never auto-flip `//@ fail(...)` to `//@ pass`.
            CaseOutcome::Failed(format!(
                "expected failure, but verification succeeded:\n{output_text}"
            ))
        }
        (
            PrimaryExpectation::Fail { stage: exp_stage, substring },
            CaseExpectationResult::Failed { message, failure, mir_lean },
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
                let quoted = serde_json::to_string(&first_clean_line(&actual.diagnostic)).unwrap();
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
            CaseExpectationResult::Passed { mir_lean, output_text },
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
            PrimaryExpectation::KnownBug { issue, stage: exp_stage, substring },
            CaseExpectationResult::Failed { message, failure, mir_lean },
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
                let quoted = serde_json::to_string(&first_clean_line(&actual.diagnostic)).unwrap();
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

#[cfg(test)]
mod tests {
    use FailureStage::{Audit, Capture, Spec};
    use PrimaryExpectation::{Fail, KnownBug, Pass};

    use super::*;

    fn case(expectation: PrimaryExpectation, has: &[&str], not: &[&str]) -> FixtureCase {
        FixtureCase {
            suite: "s".into(),
            name: "n".into(),
            file_path: PathBuf::from("f.rs"),
            primary_line_idx: 7,
            expectation,
            kills_guard: None,
            mir_contains: has.iter().map(|s| (*s).to_owned()).collect(),
            mir_not_contains: not.iter().map(|s| (*s).to_owned()).collect(),
            source: String::new(),
        }
    }

    fn fail_r(stage: Option<FailureStage>, diag: &str, mir: Option<&str>) -> CaseExpectationResult {
        CaseExpectationResult::Failed {
            message: "op err".into(),
            failure: stage.map(|s| StageFailure { stage: s, diagnostic: diag.into() }),
            mir_lean: mir.map(str::to_owned),
        }
    }

    #[test]
    fn mir_assertions_and_known_bug_evaluation() {
        let pass_r = |mir: Option<&str>| CaseExpectationResult::Passed {
            mir_lean: mir.map(str::to_owned),
            output_text: "ok".into(),
        };
        let fmsg = |c: &FixtureCase, r: &CaseExpectationResult, bless: bool| match evaluate_case(
            c, r, bless,
        ) {
            CaseOutcome::Failed(m) => m,
            other => panic!("expected Failed, got {other:?}"),
        };
        let fail_cap = Fail { stage: Capture, substring: "boom".into() };
        let kb_spec = KnownBug { issue: 42, stage: Spec, substring: "old".into() };
        let miss = "expected Captured.lean to be emitted for MIR assertions, but none was found";

        assert!(check_mir_assertions(&case(Pass, &[], &[]), None).is_ok());
        assert_eq!(check_mir_assertions(&case(Pass, &["a"], &[]), None).unwrap_err(), miss);
        assert_eq!(check_mir_assertions(&case(Pass, &[], &["b"]), None).unwrap_err(), miss);
        assert!(check_mir_assertions(&case(Pass, &["ok"], &["bad"]), Some("ok")).is_ok());
        assert!(
            check_mir_assertions(&case(Pass, &["m"], &[]), Some("ok"))
                .unwrap_err()
                .contains("did not contain expected substring")
        );
        assert!(
            check_mir_assertions(&case(Pass, &[], &["b"]), Some("b"))
                .unwrap_err()
                .contains("unexpectedly contained forbidden substring")
        );

        let pass_c = case(Pass, &["need"], &[]);
        assert!(
            fmsg(&pass_c, &pass_r(Some("ok")), false)
                .contains("did not contain expected substring")
        );
        assert_eq!(evaluate_case(&pass_c, &pass_r(Some("need")), false), CaseOutcome::Passed);
        assert_eq!(
            fmsg(
                &case(fail_cap.clone(), &["need"], &[]),
                &fail_r(Some(Capture), "boom", None),
                false
            ),
            miss
        );
        assert!(
            fmsg(&case(kb_spec.clone(), &[], &["b"]), &pass_r(Some("b")), true)
                .contains("forbidden substring")
        );
        assert_eq!(
            fmsg(&case(kb_spec.clone(), &["need"], &[]), &fail_r(Some(Spec), "old", None), true),
            miss
        );

        assert!(
            fmsg(&case(fail_cap, &[], &[]), &fail_r(None, "", None), true)
                .contains("expected structured failure, got operational error")
        );
        let kb = case(kb_spec, &[], &[]);
        assert!(
            fmsg(&kb, &fail_r(None, "", None), true)
                .contains("expected structured known_bug failure, got operational error")
        );
        assert!(
            fmsg(&kb, &pass_r(None), false)
                .contains("`known_bug(#42)` now passes! Re-run with `ANNEAL_BLESS=1`")
        );
        assert_eq!(
            evaluate_case(&kb, &fail_r(Some(Spec), "hit old", None), false),
            CaseOutcome::Passed
        );
        let bless = |st, d| match evaluate_case(&kb, &fail_r(Some(st), d, None), true) {
            CaseOutcome::Blessed(p) => p.replacement,
            other => panic!("expected Blessed, got {other:?}"),
        };
        assert_eq!(
            bless(Audit, "\n  \n  first clean  \nmore"),
            "//@ known_bug(#42, audit): \"first clean\""
        );
        assert_eq!(bless(Spec, " \n\t "), "//@ known_bug(#42, spec): \"verification failed\"");
        assert!(fmsg(&kb, &fail_r(Some(Spec), "other", None), false).contains("mismatch:"));
        assert!(fmsg(&kb, &fail_r(Some(Audit), "old", None), false).contains("mismatch:"));
    }
}
