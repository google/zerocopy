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

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_cases() -> Vec<(TraceVerdict, bool, &'static str, &'static str, String)> {
        vec![
            (TraceVerdict::Agree, false, "AGREE", "agree", "Agree".to_owned()),
            (
                TraceVerdict::DegradedNoMiri { detail: "no miri".to_owned() },
                false,
                "DEGRADED_NO_MIRI",
                "degraded_no_miri",
                "DegradedNoMiri: no miri".to_owned(),
            ),
            (
                TraceVerdict::DegradedNoLean { detail: "no lean".to_owned() },
                false,
                "DEGRADED_NO_LEAN",
                "degraded_no_lean",
                "DegradedNoLean: no lean".to_owned(),
            ),
            (
                TraceVerdict::UnsoundAccept { detail: "ub gap".to_owned() },
                true,
                "UNSOUND_ACCEPT_P0",
                "unsound_accept",
                "UnsoundAccept(P0): ub gap".to_owned(),
            ),
            (
                TraceVerdict::ConservativeOverApprox {
                    reason: "fuel".to_owned(),
                    ub_refutation_disallowed: true,
                    undeclared_ub_fault: false,
                },
                false,
                "CONSERVATIVE_OVER_APPROX",
                "conservative_over_approx",
                "ConservativeOverApprox(ub_refutation_disallowed=true, undeclared_ub_fault=false): fuel"
                    .to_owned(),
            ),
            (
                TraceVerdict::ConservativeOverApprox {
                    reason: "ub!".to_owned(),
                    ub_refutation_disallowed: false,
                    undeclared_ub_fault: true,
                },
                true,
                "UNDECLARED_UB_FAULT_REGRESSION",
                "conservative_over_approx",
                "ConservativeOverApprox(ub_refutation_disallowed=false, undeclared_ub_fault=true): ub!"
                    .to_owned(),
            ),
            (
                TraceVerdict::ConservativeOverApprox {
                    reason: "ub2".to_owned(),
                    ub_refutation_disallowed: true,
                    undeclared_ub_fault: true,
                },
                true,
                "UNDECLARED_UB_FAULT_REGRESSION",
                "conservative_over_approx",
                "ConservativeOverApprox(ub_refutation_disallowed=true, undeclared_ub_fault=true): ub2"
                    .to_owned(),
            ),
            (
                TraceVerdict::ConservativeOverApprox {
                    reason: "ok2".to_owned(),
                    ub_refutation_disallowed: false,
                    undeclared_ub_fault: false,
                },
                false,
                "CONSERVATIVE_OVER_APPROX",
                "conservative_over_approx",
                "ConservativeOverApprox(ub_refutation_disallowed=false, undeclared_ub_fault=false): ok2"
                    .to_owned(),
            ),
            (
                TraceVerdict::DisclosedGapArtifact {
                    gap: DisclosedGapKind::CallerRawPtrAliasing,
                    detail: "alias".to_owned(),
                },
                false,
                "DISCLOSED_GAP_ARTIFACT",
                "disclosed_gap_artifact",
                "DisclosedGapArtifact(CallerRawPtrAliasing): alias".to_owned(),
            ),
            (
                TraceVerdict::ToolError {
                    authority: "lean".to_owned(),
                    detail: "timeout".to_owned(),
                },
                true,
                "TOOL_ERROR",
                "tool_error",
                "ToolError(lean): timeout".to_owned(),
            ),
        ]
    }

    #[test]
    fn is_critical_failure_label_and_display_cover_all_variants() {
        for (verdict, crit, label, _, display) in sample_cases() {
            assert_eq!(verdict.is_critical_failure(), crit, "{verdict:?}");
            assert_eq!(verdict.label(), label, "{verdict:?}");
            assert_eq!(verdict.to_string(), display, "{verdict:?}");
        }
    }

    #[test]
    fn serde_json_round_trip_and_snake_case_tag_across_all_variants() {
        for (verdict, _, _, tag, _) in sample_cases() {
            let val = serde_json::to_value(&verdict).unwrap();
            assert_eq!(val["verdict"], tag, "{val}");
            let back: TraceVerdict = serde_json::from_value(val).unwrap();
            assert_eq!(back, verdict);
        }
        for gap in [
            DisclosedGapKind::CallerRawPtrAliasing,
            DisclosedGapKind::SelectedUnitScope,
            DisclosedGapKind::UnbridgedSemantics,
        ] {
            let v = TraceVerdict::DisclosedGapArtifact { gap, detail: "d".to_owned() };
            let raw = serde_json::to_string(&v).unwrap();
            assert_eq!(serde_json::from_str::<TraceVerdict>(&raw).unwrap(), v);
        }
    }
}
