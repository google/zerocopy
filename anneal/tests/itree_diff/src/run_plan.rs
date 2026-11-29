// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Differential report summaries and CLI run-plan / path validation helpers.

use std::{collections::BTreeMap, path::Path};

use serde::{Deserialize, Serialize};

use crate::outcome::{MetamorphicStatus, TraceVerdict};

/// Summary counts across a differential suite or fuzz campaign.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerdictCounts {
    pub total: usize,
    pub agree: usize,
    pub degraded_no_miri: usize,
    pub degraded_no_lean: usize,
    pub unsound_accept: usize,
    pub conservative_over_approx: usize,
    pub undeclared_ub_fault: usize,
    pub disclosed_gap_artifact: usize,
    pub tool_error: usize,
    #[serde(default)]
    pub expectation_mismatches: usize,
    pub metamorphic_checked: usize,
    pub metamorphic_passed: usize,
    pub metamorphic_skipped: usize,
    pub rustc_o0_o2_parity_checked: usize,
}

/// Full structured report emitted by library API and CLI (`--json-report`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DifferentialReport {
    pub miri_status: String,
    pub miri_available: bool,
    pub require_miri: bool,
    pub mir_eval_status: String,
    pub lean_mode: crate::lean_trace_runner::LeanTraceMode,
    pub counts: VerdictCounts,
    pub by_category: BTreeMap<crate::spec::CaseCategory, usize>,
    pub cases: Vec<crate::CaseReport>,
    pub witnesses: Vec<crate::shrink::WitnessArtifact>,
}

impl DifferentialReport {
    /// Compute canonical [`VerdictCounts`] and
    /// per-[`crate::spec::CaseCategory`] counts from [`crate::CaseReport`]s.
    pub fn expected_counts_and_categories(
        cases: &[crate::CaseReport],
    ) -> (VerdictCounts, BTreeMap<crate::spec::CaseCategory, usize>) {
        let mut counts = VerdictCounts { total: cases.len(), ..Default::default() };
        let mut by_category = BTreeMap::new();
        for c in cases {
            *by_category.entry(c.category).or_insert(0) += 1;
            if c.expectation_violation.is_some() {
                counts.expectation_mismatches += 1;
            }
            if !c.rustc_dual.skipped_for_ub
                && c.rustc_dual.o0.tool_error.is_none()
                && c.rustc_dual.o2.tool_error.is_none()
            {
                counts.rustc_o0_o2_parity_checked += 1;
            }
            if let Some(m) = &c.metamorphic {
                counts.metamorphic_checked += 1;
                match &m.status {
                    MetamorphicStatus::Passed => counts.metamorphic_passed += 1,
                    MetamorphicStatus::SkippedConservative { .. } => {
                        counts.metamorphic_skipped += 1;
                    }
                    MetamorphicStatus::Failed => {}
                }
            }
            match &c.verdict {
                TraceVerdict::Agree => counts.agree += 1,
                TraceVerdict::DegradedNoMiri { .. } => counts.degraded_no_miri += 1,
                TraceVerdict::DegradedNoLean { .. } => counts.degraded_no_lean += 1,
                TraceVerdict::UnsoundAccept { .. } => counts.unsound_accept += 1,
                TraceVerdict::ConservativeOverApprox { undeclared_ub_fault, .. } => {
                    counts.conservative_over_approx += 1;
                    if *undeclared_ub_fault {
                        counts.undeclared_ub_fault += 1;
                    }
                }
                TraceVerdict::DisclosedGapArtifact { .. } => counts.disclosed_gap_artifact += 1,
                TraceVerdict::ToolError { .. } => counts.tool_error += 1,
            }
        }
        (counts, by_category)
    }

    pub fn from_cases(
        miri_status: &str,
        miri_available: bool,
        require_miri: bool,
        mir_eval_status: &str,
        lean_mode: crate::lean_trace_runner::LeanTraceMode,
        cases: Vec<crate::CaseReport>,
        witnesses: Vec<crate::shrink::WitnessArtifact>,
    ) -> Self {
        let (counts, by_category) = Self::expected_counts_and_categories(&cases);
        Self {
            miri_status: miri_status.to_string(),
            miri_available,
            require_miri,
            mir_eval_status: mir_eval_status.to_string(),
            lean_mode,
            counts,
            by_category,
            cases,
            witnesses,
        }
    }

    pub fn has_critical_failures(&self) -> bool {
        self.counts.total == 0
            || self.counts.unsound_accept > 0
            || self.counts.undeclared_ub_fault > 0
            || self.counts.tool_error > 0
            || self.counts.expectation_mismatches > 0
            || (self.require_miri && (!self.miri_available || self.counts.degraded_no_miri > 0))
    }
}

/// Validate CLI / campaign selection flags before initializing any authorities,
/// rejecting orphaned `--filter` flags, vacuous `--fuzz 0` campaigns (whether
/// `--corpus` is also set or not), and empty test selections.
pub fn validate_run_plan(
    run_corpus: bool,
    filter: Option<&str>,
    fuzz: Option<usize>,
) -> Result<(), String> {
    validate_cli_run_plan(run_corpus, filter, fuzz, false, false)
}

/// Full CLI plan validator enforcing `--shrink` and `--witness-dir` coupling to
/// an active `--fuzz <N>` campaign in addition to [`validate_run_plan`] checks.
pub fn validate_cli_run_plan(
    run_corpus: bool,
    filter: Option<&str>,
    fuzz: Option<usize>,
    shrink: bool,
    has_witness_dir: bool,
) -> Result<(), String> {
    validate_cli_run_plan_with_corpus_dir(run_corpus, false, filter, fuzz, shrink, has_witness_dir)
}

/// Extended CLI plan validator that also recognizes `--corpus-dir` /
/// `ANNEAL_CORPUS_DIR` persisted [`crate::fuzzer::FuzzProgram`] seeds as a fuzz
/// target for `--shrink` and `--witness-dir`.
pub fn validate_cli_run_plan_with_corpus_dir(
    run_corpus: bool,
    has_corpus_dir: bool,
    filter: Option<&str>,
    fuzz: Option<usize>,
    shrink: bool,
    has_witness_dir: bool,
) -> Result<(), String> {
    if !run_corpus && filter.is_some() {
        return Err(
            "--filter requires corpus execution (pass --corpus alongside --fuzz, or omit --filter)"
                .to_string(),
        );
    }
    if fuzz == Some(0) {
        return Err("--fuzz count must be >= 1 (got 0)".to_string());
    }
    if !run_corpus && fuzz.is_none() && !has_corpus_dir {
        return Err(
            "no test cases selected (pass --corpus, --corpus-dir, or --fuzz <N>)".to_string()
        );
    }
    let has_fuzz_source = fuzz.is_some() || has_corpus_dir;
    if shrink && !has_fuzz_source {
        return Err(
            "--shrink requires a fuzz campaign (pass --fuzz <N> or --corpus-dir)".to_string()
        );
    }
    if has_witness_dir && (!shrink || !has_fuzz_source) {
        return Err(
            "--witness-dir requires both --shrink and a fuzz source (pass --fuzz <N> or --corpus-dir)"
                .to_string(),
        );
    }
    Ok(())
}

/// Reject colliding CLI report destinations (`outputs`) and managed directories
/// (`managed_dirs` such as `--corpus-dir`, `--witness-dir`, and `--cache-dir`)
/// before running any tests or writing outputs.
pub fn validate_distinct_output_paths_with_dirs(
    outputs: &[(&str, &Path)],
    managed_dirs: &[(&str, &Path)],
) -> Result<(), String> {
    for (i, (flag_a, path_a)) in outputs.iter().enumerate() {
        if path_a.as_os_str().is_empty() {
            return Err(format!("{flag_a} path must not be empty"));
        }
        let norm_a = crate::resolve_best_effort_path(path_a);
        for (flag_b, path_b) in &outputs[i + 1..] {
            let norm_b = crate::resolve_best_effort_path(path_b);
            if norm_a == norm_b || norm_a.starts_with(&norm_b) || norm_b.starts_with(&norm_a) {
                return Err(format!(
                    "output paths collide or nest: {flag_a} ({}) and {flag_b} ({}) resolve to `{}` vs `{}`",
                    path_a.display(),
                    path_b.display(),
                    norm_a.display(),
                    norm_b.display(),
                ));
            }
        }
    }
    for (dir_flag, dir_path) in managed_dirs {
        if dir_path.as_os_str().is_empty() {
            return Err(format!("{dir_flag} path must not be empty"));
        }
        let norm_dir = crate::resolve_best_effort_path(dir_path);
        for (out_flag, out_path) in outputs {
            let norm_out = crate::resolve_best_effort_path(out_path);
            if norm_out.starts_with(&norm_dir) || norm_dir.starts_with(&norm_out) {
                return Err(format!(
                    "output path {out_flag} ({}) collides with {dir_flag} ({})",
                    out_path.display(),
                    dir_path.display(),
                ));
            }
        }
    }
    for (i, (flag_a, path_a)) in managed_dirs.iter().enumerate() {
        let norm_a = crate::resolve_best_effort_path(path_a);
        for (flag_b, path_b) in &managed_dirs[i + 1..] {
            let norm_b = crate::resolve_best_effort_path(path_b);
            if norm_a.starts_with(&norm_b) || norm_b.starts_with(&norm_a) {
                return Err(format!(
                    "managed directory {flag_a} ({}) collides with {flag_b} ({})",
                    path_a.display(),
                    path_b.display(),
                ));
            }
        }
    }
    Ok(())
}

/// Reject colliding CLI report output paths (e.g. identical paths spelled via
/// `.`, `..`, relative prefixes, or symlinks) before running any tests.
pub fn validate_distinct_output_paths(outputs: &[(&str, &Path)]) -> Result<(), String> {
    validate_distinct_output_paths_with_dirs(outputs, &[])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn run_plan_and_output_path_validation() {
        let (p, vp) = (Path::new, validate_distinct_output_paths_with_dirs);
        assert!(validate_run_plan(false, Some("f"), Some(1)).is_err());
        assert!(validate_run_plan(true, None, Some(0)).is_err());
        assert!(validate_run_plan(false, None, None).is_err());
        validate_run_plan(true, Some("f"), Some(1)).unwrap();
        assert!(validate_cli_run_plan(true, None, None, true, false).is_err());
        assert!(validate_cli_run_plan(true, None, None, false, true).is_err());
        validate_cli_run_plan_with_corpus_dir(false, true, None, None, true, true).unwrap();
        assert!(validate_distinct_output_paths(&[("--a", p(""))]).is_err());
        assert!(validate_distinct_output_paths(&[("--a", p("p")), ("--b", p("p/s"))]).is_err());
        assert!(vp(&[], &[("--d", p(""))]).is_err());
        assert!(vp(&[("--o", p("d/x"))], &[("--d", p("d"))]).is_err());
        assert!(vp(&[], &[("--d1", p("d")), ("--d2", p("d/s"))]).is_err());
        vp(&[("--o", p("o"))], &[("--d", p("d"))]).unwrap();
    }
}
