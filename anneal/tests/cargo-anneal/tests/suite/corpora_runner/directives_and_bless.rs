// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Directive parsing, `--bless`, and leading-comment preservation tests.

use super::*;

#[test]
fn rejects_malformed_fixture_directives() {
    let bad_inputs = [
        ("missing_expectation", "// === case: a ===\npub fn f() {}\n"),
        ("empty_fail_msg", "// === case: a ===\n//@ fail(capture): \"\"\npub fn f() {}\n"),
        (
            "unknown_stage",
            "// === case: a ===\n//@ fail(bogus): \"err\"\npub fn f() {}\n",
        ),
        (
            "duplicate_primary",
            "// === case: a ===\n//@ pass\n//@ fail(capture): \"err\"\npub fn f() {}\n",
        ),
        (
            "missing_issue",
            "// === case: a ===\n//@ known-bug(capture): \"err\"\npub fn f() {}\n",
        ),
    ];
    for (label, text) in bad_inputs {
        let err = DirectiveParser::parse("test", Path::new("bad.rs"), text)
            .expect_err(&format!("expected directive rejection for {label}"));
        let _ = err;
    }
}

#[test]
fn bless_updates_expectation_and_promotes_resolved_known_bug_without_flipping_polarity() {
    let dir = tempfile::tempdir().expect("tempdir");
    let file_path = dir.path().join("sample.rs");
    let content = "\
// === case: bug_fixed ===
//@ known_bug(#123, capture): \"old failure\"
pub fn f() {}
";
    fs::write(&file_path, content).unwrap();
    let cases = DirectiveParser::parse("test", &file_path, content).unwrap();
    let passed = CaseExpectationResult::Passed {
        mir_lean: None,
        output_text: String::new(),
    };
    let CaseOutcome::Blessed(patch) = evaluate_case(&cases[0], &passed, true) else {
        panic!("expected known-bug resolution to produce bless patch");
    };
    apply_bless_patches(&[patch]).unwrap();
    let updated = fs::read_to_string(&file_path).unwrap();
    assert!(updated.contains("//@ pass"), "expected promoted pass directive:\n{updated}");

    // Polarity lock: fail(...) must never be blessed into pass.
    let fail_content = "// === case: strict ===\n//@ fail(capture): \"x\"\npub fn f() {}\n";
    let fail_cases = DirectiveParser::parse("test", Path::new("strict.rs"), fail_content).unwrap();
    assert!(matches!(
        evaluate_case(&fail_cases[0], &passed, true),
        CaseOutcome::Failed(_)
    ));
}

#[test]
fn bless_does_not_promote_known_bug_with_failing_mir_assertion() {
    let content = "\
// === case: mir_check ===
//@ known_bug(#456, proof, f): \"err\"
//@ mir-contains: \"ExpectedToken\"
pub fn f() {}
";
    let cases = DirectiveParser::parse("test", Path::new("mir.rs"), content).unwrap();
    let passed_missing_mir = CaseExpectationResult::Passed {
        mir_lean: Some("def body_0 := ()".to_owned()),
        output_text: String::new(),
    };
    assert!(matches!(
        evaluate_case(&cases[0], &passed_missing_mir, true),
        CaseOutcome::Failed(_)
    ));
}

#[test]
fn single_case_fixture_preserves_leading_doc_comments() {
    let content = "\
// Copyright 2026 The Fuchsia Authors
//
//@ pass
//@ mir-contains: \"isize\"

/// Ordinary doc comment preserved.
#![no_std]
pub fn id(x: usize) -> usize { x }
";
    let cases = DirectiveParser::parse("scalar_specs", Path::new("doc_case.rs"), content).unwrap();
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0].name, "default");
    assert!(matches!(cases[0].expectation, PrimaryExpectation::Pass));
    assert!(cases[0].source.contains("/// Ordinary doc comment preserved."));
    assert!(cases[0].source.contains("#![no_std]"));
}
