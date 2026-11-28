// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Expectation, case, and outcome types for corpus directives.

use super::*;

/// Pipeline stage at which a negative corpus case expects rejection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FailureStage {
    Capture,
    Preflight,
    Spec,
    Proof { scope: String },
    Audit,
}

/// Structured failure reported by executing a corpus case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageFailure {
    pub stage: FailureStage,
    pub diagnostic: String,
}

/// Primary pass/fail/known-bug expectation parsed from `//@ ...`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrimaryExpectation {
    Pass,
    Fail {
        stage: FailureStage,
        substring: String,
    },
    KnownBug {
        issue: u32,
        stage: FailureStage,
        substring: String,
    },
}

impl PrimaryExpectation {
    pub(super) fn polarity_kind(&self) -> PolarityKind {
        match self {
            Self::Pass => PolarityKind::Pass,
            Self::Fail { .. } => PolarityKind::Fail,
            Self::KnownBug { .. } => PolarityKind::KnownBug,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PolarityKind {
    Pass,
    Fail,
    KnownBug,
}

/// Parsed fixture case section from a corpus file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixtureCase {
    pub suite: String,
    pub name: String,
    pub file_path: PathBuf,
    pub primary_line_idx: usize,
    pub expectation: PrimaryExpectation,
    pub kills_guard: Option<String>,
    pub mir_contains: Vec<String>,
    pub mir_not_contains: Vec<String>,
    pub source: String,
}

impl FixtureCase {
    pub fn full_name(&self) -> String {
        format!("{}::{}", self.suite, self.name)
    }
}

/// Result of running a single corpus case before comparing against its
/// declared expectation.
#[derive(Clone, Debug)]
pub enum CaseExpectationResult {
    Passed {
        mir_lean: Option<String>,
        output_text: String,
    },
    Failed {
        message: String,
        failure: Option<StageFailure>,
        mir_lean: Option<String>,
    },
}

/// Targeted line patch generated under `ANNEAL_BLESS=1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlessPatch {
    pub file_path: PathBuf,
    pub line_idx: usize,
    pub replacement: String,
}

/// Evaluation outcome of a corpus case against its [`FixtureCase`] contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CaseOutcome {
    Passed,
    Blessed(BlessPatch),
    Failed(String),
}

/// Entry point wrapper for parsing declarative `//@` corpus files.
pub struct DirectiveParser;

impl DirectiveParser {
    /// Parse `content` belonging to `suite` at `file_path`.
    pub fn parse(
        suite: &str,
        file_path: &Path,
        content: &str,
    ) -> TestResult<Vec<FixtureCase>> {
        parse_fixture_file(suite, file_path, content)
    }
}

/// Format a [`FailureStage`] for human diagnostics and blessed `//@` lines.
pub fn format_stage(stage: &FailureStage) -> String {
    match stage {
        FailureStage::Capture => "capture".to_owned(),
        FailureStage::Preflight => "preflight".to_owned(),
        FailureStage::Spec => "spec".to_owned(),
        FailureStage::Proof { scope } => format!("proof, {scope}"),
        FailureStage::Audit => "audit".to_owned(),
    }
}
