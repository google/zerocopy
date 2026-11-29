// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Declarative corpora runners for `tests/corpora/{adversarial,scalar_specs}`.

use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
    thread,
};

use anneal_testkit::{
    VerifyReceipt,
    corpora::{
        BlessPatch, CaseExpectationResult, CaseOutcome, DirectiveParser, FailureStage,
        FixtureCase, PrimaryExpectation, StageFailure, apply_bless_patches, evaluate_case,
    },
};

use crate::helpers::{
    corpora_dir, new_workspace, run_parallel, run_verify_strs, sorted_dir_entries,
};

mod cases;
mod config;
mod diagnostics;
mod diagnostics_and_config;
mod directives_and_bless;

use cases::*;
use config::*;
use diagnostics::*;

#[test]
fn verifies_adversarial_capture_corpus() {
    let capture_dir = corpora_dir().join("adversarial/capture");
    let files: Vec<_> = sorted_dir_entries(&capture_dir)
        .into_iter()
        .filter(|p| p.extension().is_some_and(|e| e == "rs"))
        .collect();
    assert!(!files.is_empty(), "expected capture corpus files under {}", capture_dir.display());

    let mut cases = Vec::new();
    for path in &files {
        let content = fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        cases.extend(
            DirectiveParser::parse("adversarial/capture", path, &content)
                .unwrap_or_else(|e| panic!("parse {}: {e}", path.display())),
        );
    }

    let bless = bless_enabled();
    let results = run_parallel(cases.clone(), fixture_concurrency(), |c| run_capture_case(&c));
    let mut patches: Vec<BlessPatch> = Vec::new();
    let mut failures = Vec::new();
    for (case, res) in cases.iter().zip(results.iter()) {
        match evaluate_case(case, res, bless) {
            CaseOutcome::Passed => {}
            CaseOutcome::Blessed(patch) => patches.push(patch),
            CaseOutcome::Failed(err) => failures.push(format!("{}: {err}", case.name)),
        }
    }
    if bless && !patches.is_empty() {
        apply_bless_patches(&patches).expect("apply bless patches");
    }
    assert!(
        failures.is_empty(),
        "capture corpus failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn verifies_scalar_spec_corpus() {
    let specs_dir = corpora_dir().join("scalar_specs");
    let case_dirs: Vec<_> =
        sorted_dir_entries(&specs_dir).into_iter().filter(|p| p.is_dir()).collect();
    assert!(!case_dirs.is_empty(), "expected scalar spec directories under {}", specs_dir.display());

    let mut cases = Vec::new();
    for dir in &case_dirs {
        let lib_path = dir.join("lib.rs");
        let content = fs::read_to_string(&lib_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", lib_path.display()));
        let mut parsed = DirectiveParser::parse("scalar_specs", &lib_path, &content)
            .unwrap_or_else(|e| panic!("parse {}: {e}", lib_path.display()));
        assert_eq!(
            parsed.len(),
            1,
            "expected exactly 1 case in {}",
            lib_path.display()
        );
        cases.push((dir.clone(), parsed.remove(0)));
    }

    let bless = bless_enabled();
    let results = run_parallel(cases.clone(), fixture_concurrency(), |(dir, c)| {
        run_scalar_spec_case(&dir, &c)
    });
    let mut patches: Vec<BlessPatch> = Vec::new();
    let mut failures = Vec::new();
    for ((_, case), res) in cases.iter().zip(results.iter()) {
        match evaluate_case(case, res, bless) {
            CaseOutcome::Passed => {}
            CaseOutcome::Blessed(patch) => patches.push(patch),
            CaseOutcome::Failed(err) => failures.push(format!("{}: {err}", case.name)),
        }
    }
    if bless && !patches.is_empty() {
        apply_bless_patches(&patches).expect("apply bless patches");
    }
    assert!(
        failures.is_empty(),
        "scalar spec corpus failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}
