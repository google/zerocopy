// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Suite-level summary metrics and anti-vacuity red-flag checks
//! ([`SuiteMetrics`]).

use serde::{Deserialize, Serialize};

use super::evaluate::Verdict;

/// Summary metrics and red-flag checks over a full differential suite run.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuiteMetrics {
    pub compared_count: usize,
    pub pass_agreed_count: usize,
    pub ub_agreed_count: usize,
    pub conservative_unsupported_count: usize,
    pub kernel_checked_pass_count: usize,
    pub kernel_checked_ub_count: usize,
    pub unsound_missed_fault_count: usize,
    pub value_mismatch_count: usize,
    pub unexpected_conservative_count: usize,
    pub leg_divergence_count: usize,
}

impl SuiteMetrics {
    /// Summarize case verdicts paired with whether each case passed a Lean
    /// kernel proof theorem (`wpProg_of_evalMirFuelTotal` /
    /// `wpFaultProg_of_evalMirFuelTotal`).
    pub fn from_outcomes<'a>(items: impl IntoIterator<Item = (&'a Verdict, bool)>) -> Self {
        let mut out = Self {
            compared_count: 0,
            pass_agreed_count: 0,
            ub_agreed_count: 0,
            conservative_unsupported_count: 0,
            kernel_checked_pass_count: 0,
            kernel_checked_ub_count: 0,
            unsound_missed_fault_count: 0,
            value_mismatch_count: 0,
            unexpected_conservative_count: 0,
            leg_divergence_count: 0,
        };
        for (v, kernel_checked) in items {
            out.compared_count += 1;
            match v {
                Verdict::AgreeValue { .. } => {
                    out.pass_agreed_count += 1;
                    if kernel_checked {
                        out.kernel_checked_pass_count += 1;
                    }
                }
                Verdict::AgreeUndefinedBehavior => {
                    out.ub_agreed_count += 1;
                    if kernel_checked {
                        out.kernel_checked_ub_count += 1;
                    }
                }
                Verdict::SoundConservativeAbstraction { .. } => {
                    out.conservative_unsupported_count += 1;
                }
                Verdict::UnsoundMissedFault { .. } => out.unsound_missed_fault_count += 1,
                Verdict::ValueMismatch { .. } => out.value_mismatch_count += 1,
                Verdict::ConservativeRejection { .. } => {
                    out.unexpected_conservative_count += 1;
                }
                Verdict::LegDivergence { .. } => out.leg_divergence_count += 1,
            }
        }
        out
    }

    /// Enforce anti-vacuity red flags preventing empty, UB-free, or
    /// kernel-unchecked runs.
    pub fn check_red_flags(&self) -> Result<usize, String> {
        let mut checks_passed = 0usize;
        if self.compared_count == 0 {
            return Err("red flag: compared_count == 0 (vacuous suite)".to_owned());
        }
        checks_passed += 1;
        if self.pass_agreed_count == 0 {
            return Err("red flag: pass_agreed_count == 0 (no verified pass cases)".to_owned());
        }
        checks_passed += 1;
        if self.ub_agreed_count == 0 {
            return Err("red flag: ub_agreed_count == 0 (no caught UB cases)".to_owned());
        }
        checks_passed += 1;
        if self.conservative_unsupported_count == 0 {
            return Err(
                "red flag: conservative_unsupported_count == 0 (no conservative control cases)"
                    .to_owned(),
            );
        }
        checks_passed += 1;
        if self.kernel_checked_pass_count == 0 {
            return Err(
                "red flag: kernel_checked_pass_count == 0 (no kernel-checked pass theorems)"
                    .to_owned(),
            );
        }
        checks_passed += 1;
        if self.kernel_checked_ub_count == 0 {
            return Err(
                "red flag: kernel_checked_ub_count == 0 (no kernel-checked UB theorems)".to_owned()
            );
        }
        checks_passed += 1;
        if self.unsound_missed_fault_count > 0
            || self.value_mismatch_count > 0
            || self.unexpected_conservative_count > 0
            || self.leg_divergence_count > 0
        {
            return Err(format!(
                "red flag: failing verdicts present (unsound={}, mismatch={}, conservative_rej={}, leg_div={})",
                self.unsound_missed_fault_count,
                self.value_mismatch_count,
                self.unexpected_conservative_count,
                self.leg_divergence_count
            ));
        }
        checks_passed += 1;
        Ok(checks_passed)
    }
}
