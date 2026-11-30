// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The 4-way differential verdict and its display.

use super::*;

/// Final differential classification across execution authorities.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum TraceVerdict {
    /// Full 4-way agreement with both Miri UB authority and Lean
    /// `Trusted.MirSemantics` active on `TerminalOutcome`, `ObservableSpine`,
    /// and `CallerFrameLaw`. Never emitted when Miri or Lean is unavailable or
    /// disabled.
    Agree,
    /// Degraded parity check without Miri (`miri == None`, e.g. inside trimmed
    /// archive `workspace-tests`): `rustc O0 == O2` and Lean agree (or Lean
    /// conservatively faults on an `expected_ub` case), but Miri UB oracle
    /// confirmation was not run. Excluded from clean `Agree` admission and
    /// fails closed when `--require-miri` / `ANNEAL_ITREE_REQUIRE_MIRI=1` is
    /// set.
    DegradedNoMiri { detail: String },
    /// Degraded parity check without Lean (`lean == None`, e.g. under
    /// `--no-lean`): `rustc O0 == O2` and Miri agreed without critical
    /// failures, but Lean semantic verification was disabled. Excluded from
    /// clean `Agree` admission.
    DegradedNoLean { detail: String },
    /// CRITICAL (P0): Reference authority reports UB or disagrees on terminal
    /// outcome, observable spine, or caller-frame preservation while Lean
    /// accepts.
    UnsoundAccept { detail: String },
    /// Valid forward-simulation conservative over-approximation (`forwardSim`
    /// holds; `biFaultEquiv` gap): Lean faults `.undefined`/`.unsupported`,
    /// exhausts step fuel, or capture refuses where Miri/rustc succeeds.
    /// Explicitly flagged as NEVER licensing UB refutation, and
    /// `undeclared_ub_fault` fails CI gates when Lean reports
    /// `.fault .undefined` on an accepting Miri run without a matching
    /// [`DisclosedGapSpec`] (`docs/contributing/testing-architecture.md` §4.2).
    ConservativeOverApprox {
        reason: String,
        ub_refutation_disallowed: bool,
        undeclared_ub_fault: bool,
    },
    /// Expected discrepancy matching an explicitly declared boundary gap.
    DisclosedGapArtifact { gap: DisclosedGapKind, detail: String },
    /// Harness, toolchain, timeout, or protocol failure (never silently
    /// downgraded to `Agree` or `ConservativeOverApprox`).
    ToolError { authority: String, detail: String },
}

impl TraceVerdict {
    pub fn is_critical_failure(&self) -> bool {
        matches!(
            self,
            Self::UnsoundAccept { .. }
                | Self::ToolError { .. }
                | Self::ConservativeOverApprox { undeclared_ub_fault: true, .. }
        )
    }

    pub fn label(&self) -> &'static str {
        match self {
            Self::Agree => "AGREE",
            Self::DegradedNoMiri { .. } => "DEGRADED_NO_MIRI",
            Self::DegradedNoLean { .. } => "DEGRADED_NO_LEAN",
            Self::UnsoundAccept { .. } => "UNSOUND_ACCEPT_P0",
            Self::ConservativeOverApprox { undeclared_ub_fault: true, .. } => {
                "UNDECLARED_UB_FAULT_REGRESSION"
            }
            Self::ConservativeOverApprox { undeclared_ub_fault: false, .. } => {
                "CONSERVATIVE_OVER_APPROX"
            }
            Self::DisclosedGapArtifact { .. } => "DISCLOSED_GAP_ARTIFACT",
            Self::ToolError { .. } => "TOOL_ERROR",
        }
    }
}

impl fmt::Display for TraceVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Agree => write!(f, "Agree"),
            Self::DegradedNoMiri { detail } => write!(f, "DegradedNoMiri: {detail}"),
            Self::DegradedNoLean { detail } => write!(f, "DegradedNoLean: {detail}"),
            Self::UnsoundAccept { detail } => write!(f, "UnsoundAccept(P0): {detail}"),
            Self::ConservativeOverApprox {
                reason,
                ub_refutation_disallowed,
                undeclared_ub_fault,
            } => write!(
                f,
                "ConservativeOverApprox(ub_refutation_disallowed={ub_refutation_disallowed}, undeclared_ub_fault={undeclared_ub_fault}): {reason}"
            ),
            Self::DisclosedGapArtifact { gap, detail } => {
                write!(f, "DisclosedGapArtifact({gap:?}): {detail}")
            }
            Self::ToolError { authority, detail } => {
                write!(f, "ToolError({authority}): {detail}")
            }
        }
    }
}
