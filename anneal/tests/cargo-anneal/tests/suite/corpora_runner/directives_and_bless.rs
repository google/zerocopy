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

// Verifies multi-case parsing, guard metadata, and parser error diagnostics.
#[test]
fn parses_multi_case_headers_guards_and_rejects_malformed_directives() {
    let multi = "\
// === case: alpha ===
//@ pass
//@ kills-guard: g_1-a.2
//@ mir-contains: \"fn a\"
//@ mir-not-contains: \"panic\"
fn a() {}
// === case: beta ===
//@ fail(proof, fn_b): \"bad\"
fn b() {}
";
    let cases = DirectiveParser::parse("s", Path::new("multi.rs"), multi).unwrap();
    assert_eq!(cases.len(), 2);
    assert_eq!(cases[0].full_name(), "s::alpha");
    assert_eq!(cases[0].kills_guard.as_deref(), Some("g_1-a.2"));
    assert_eq!(cases[0].mir_contains, ["fn a"]);
    assert_eq!(cases[0].mir_not_contains, ["panic"]);
    assert!(cases[0].source.contains("fn a()") && !cases[0].source.contains("fn b()"));
    assert_eq!(
        cases[1].expectation,
        PrimaryExpectation::Fail {
            stage: FailureStage::Proof { scope: "fn_b".into() },
            substring: "bad".into(),
        }
    );

    let bad = [
        ("// === case: no_end\n//@ pass\n", "malformed"),
        ("// === case: bad-name ===\n//@ pass\n", "invalid case name"),
        ("// === case: a ===\n//@ pass\n// === case: a ===\n//@ pass\n", "duplicate case name"),
        ("//@ pass\n// === case: a ===\n//@ pass\n", "appears before the first"),
        (
            "// === case: a ===\n//@ kills-guard: a\n//@ kills-guard: b\n//@ pass\n",
            "duplicate `kills-guard`",
        ),
        ("// === case: a ===\n//@ kills-guard: bad/id\n//@ pass\n", "invalid guard id"),
        (
            "// === case: a ===\n//@ fail(capture): \"e\"\n//@ mir-contains: \"x\"\n",
            "cannot be used on `capture`",
        ),
        ("// === case: a ===\n//@ fail(capture) \"e\"\n", "malformed `fail(...)`"),
        ("// === case: a ===\n//@ known_bug(#0, capture): \"e\"\n", "invalid issue reference"),
        ("// === case: a ===\n//@ fail(capture, extra): \"e\"\n", "does not take a scope"),
        ("// === case: a ===\n//@ fail(proof): \"e\"\n", "requires a scope"),
        ("// === case: a ===\n//@ fail(proof, bad-scope): \"e\"\n", "invalid proof scope"),
        ("// === case: a ===\n//@ bogus\n", "unknown directive"),
    ];
    for (text, needle) in bad {
        let err = DirectiveParser::parse("s", Path::new("bad.rs"), text).unwrap_err();
        assert!(err.contains(needle), "expected {needle:?}: {err}");
    }
}

// Verifies MIR assertions, operational errors, stage locks, and `known_bug`.
#[test]
fn evaluates_mir_assertions_stage_locks_and_known_bug_outcomes() {
    let mk =
        |src: &str| DirectiveParser::parse("s", Path::new("ev.rs"), src).unwrap().pop().unwrap();
    let mk_fail = |stage, diag: &str| CaseExpectationResult::Failed {
        message: "m".into(),
        failure: Some(StageFailure { stage, diagnostic: diag.into() }),
        mir_lean: None,
    };
    let chk_fail = |case: &FixtureCase, res: &CaseExpectationResult, bless: bool, needle: &str| {
        match evaluate_case(case, res, bless) {
            CaseOutcome::Failed(m) => assert!(m.contains(needle), "expected {needle:?}: {m}"),
            other => panic!("expected Failed({needle:?}), got {other:?}"),
        }
    };
    let pass_case = mk("//@ pass\n//@ mir-not-contains: \"secret\"\nfn f() {}\n");
    let passed_bad = CaseExpectationResult::Passed {
        mir_lean: Some("secret".into()),
        output_text: String::new(),
    };
    let passed_none = CaseExpectationResult::Passed { mir_lean: None, output_text: String::new() };
    let op_fail =
        CaseExpectationResult::Failed { message: "io".into(), failure: None, mir_lean: None };
    chk_fail(&pass_case, &passed_bad, true, "unexpectedly contained");
    chk_fail(&pass_case, &passed_none, true, "none was found");
    chk_fail(&pass_case, &op_fail, true, "expected `//@ pass`");

    let bp = |rep: &str| {
        CaseOutcome::Blessed(BlessPatch {
            file_path: PathBuf::from("ev.rs"),
            line_idx: 0,
            replacement: rep.into(),
        })
    };
    let fail_spec = mk("//@ fail(spec): \"old\"\nfn f() {}\n");
    chk_fail(&fail_spec, &op_fail, true, "operational error");
    let spec_new = mk_fail(FailureStage::Spec, "\n  first line \nsecond");
    chk_fail(&fail_spec, &spec_new, false, "failure mismatch");
    assert_eq!(evaluate_case(&fail_spec, &spec_new, true), bp("//@ fail(spec): \"first line\""));
    let audit_err = mk_fail(FailureStage::Audit, "a");
    chk_fail(&fail_spec, &audit_err, true, "failure mismatch");

    let kb = mk("//@ known_bug(#7, spec): \"old\"\nfn f() {}\n");
    chk_fail(&kb, &passed_none, false, "`known_bug(#7)` now passes");
    chk_fail(&kb, &op_fail, true, "operational error");
    chk_fail(&kb, &audit_err, false, "known_bug(#7) mismatch");
    assert_eq!(evaluate_case(&kb, &audit_err, true), bp("//@ known_bug(#7, audit): \"a\""));
}

// Verifies multi-patch atomic bless writes and stage/polarity/bounds guards.
#[test]
fn apply_bless_patches_writes_multi_case_atomically_and_enforces_locks() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("multi.rs");
    let src = "\
// === case: one ===
//@ known_bug(#1, spec): \"old\"
fn one() {}
// === case: two ===
//@ fail(spec): \"old\"
fn two() {}
// === case: three ===
//@ pass
fn three() {}
";
    fs::write(&path, src).unwrap();
    let cases = DirectiveParser::parse("s", &path, src).unwrap();
    let pass_res = CaseExpectationResult::Passed { mir_lean: None, output_text: String::new() };
    let spec_new = CaseExpectationResult::Failed {
        message: "m".into(),
        failure: Some(StageFailure { stage: FailureStage::Spec, diagnostic: "new".into() }),
        mir_lean: None,
    };
    let CaseOutcome::Blessed(p0) = evaluate_case(&cases[0], &pass_res, true) else { panic!() };
    let CaseOutcome::Blessed(p1) = evaluate_case(&cases[1], &spec_new, true) else { panic!() };
    apply_bless_patches(&[p0, p1]).unwrap();
    let after = fs::read_to_string(&path).unwrap();
    assert!(
        after.contains("//@ pass\nfn one()") && after.contains("//@ fail(spec): \"new\"\nfn two()")
    );
    assert!(after.contains("// === case: three ===\n//@ pass\nfn three()"));

    let mk_p = |line_idx, rep: &str| BlessPatch {
        file_path: path.clone(),
        line_idx,
        replacement: rep.into(),
    };
    let valid_patch = mk_p(4, "//@ fail(spec): \"x\"");
    for (idx, rep, needle) in [
        (4, "//@ fail(audit): \"x\"", "stage-lock refusal"),
        (7, "//@ fail(spec): \"x\"", "polarity-lock refusal"),
        (99, "//@ pass", "out of bounds"),
        (2, "//@ pass", "not a `//@` directive"),
        (7, "not_directive", "not a `//@` directive"),
    ] {
        let err = apply_bless_patches(&[valid_patch.clone(), mk_p(idx, rep)]).unwrap_err();
        assert!(err.contains(needle), "expected {needle:?}: {err}");
        assert_eq!(fs::read_to_string(&path).unwrap(), after);
    }
    apply_bless_patches(&[]).unwrap();
}
