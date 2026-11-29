// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Authority run results, spine comparison modes, disclosed gaps, and UB
//! fault classification.

use super::*;

mod ub_classification;

pub use self::ub_classification::{
    ExpectedUbSpec, UbFaultClass, classify_ub_fault_detail, is_rust_scheduled_return_decode_fault,
    ub_fault_causes_compatible,
};

/// How strictly observable spines should be compared between authorities.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SpineCompareMode {
    /// Compare full `CallEnter`/`CallReturn`/`CallUnwind`, `CallerFrameCheck`,
    /// AND `BranchTag` sequences.
    FullBranchesAndCalls,
    /// Compare branch-erased call events and `CallerFrameCheck` checkpoints in
    /// exact relative interleaving order (ignoring `BranchTag` transitions).
    ObsErasedCallsOnly,
    /// Compare only terminal outcome + caller-frame preservation flags.
    OutcomeOnly,
}

/// Complete receipt returned by a single execution authority (`rustc`, `miri`,
/// `lean`, or `anneal-mir-eval`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuthorityRunResult {
    pub authority: String,
    pub outcome: TerminalOutcome,
    pub spine: ObservableSpine,
    pub caller_frame_law: CallerFrameLaw,
    pub tool_error: Option<String>,
    pub raw_diagnostics: String,
    pub elapsed_ms: u64,
    #[serde(default)]
    pub post_only_mem_digest: bool,
    /// SHA-256 hex digest of entry-argument `boundary_slots` captured before
    /// executing the subject body (`None` only in value-only / synthetic unit
    /// fixtures omitting entry slots).
    #[serde(default)]
    pub entry_mem_digest: Option<String>,
}

impl AuthorityRunResult {
    pub fn tool_error(authority: impl Into<String>, detail: impl Into<String>) -> Self {
        let d = detail.into();
        Self {
            authority: authority.into(),
            outcome: TerminalOutcome::CaptureRefused { reason: d.clone() },
            spine: ObservableSpine::default(),
            caller_frame_law: CallerFrameLaw::all_satisfied(),
            tool_error: Some(d),
            raw_diagnostics: String::new(),
            elapsed_ms: 0,
            post_only_mem_digest: false,
            entry_mem_digest: None,
        }
    }

    pub fn skipped_for_ub(authority: impl Into<String>, reason: impl Into<String>) -> Self {
        Self {
            authority: authority.into(),
            outcome: TerminalOutcome::CaptureRefused { reason: reason.into() },
            spine: ObservableSpine::default(),
            caller_frame_law: CallerFrameLaw::all_satisfied(),
            tool_error: None,
            raw_diagnostics: String::new(),
            elapsed_ms: 0,
            post_only_mem_digest: false,
            entry_mem_digest: None,
        }
    }
}

/// Explicit disclosed semantic gap categories documented at Anneal's boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DisclosedGapKind {
    /// Caller-supplied raw pointer aliasing outside value-only entry memory.
    CallerRawPtrAliasing,
    /// Selected-unit scope (`VerificationScope.unit`) omitting external
    /// callees.
    SelectedUnitScope,
    /// Unbridged Rust construct intentionally outside the modeled MIR fragment.
    UnbridgedSemantics,
}

/// Specification pairing a [`DisclosedGapKind`] with the exact Lean or capture
/// boundary diagnostic marker required to admit a discrepancy as a
/// [`TraceVerdict::DisclosedGapArtifact`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DisclosedGapSpec {
    pub kind: DisclosedGapKind,
    pub expected_fault_marker: String,
}

impl DisclosedGapSpec {
    pub fn new(kind: DisclosedGapKind, expected_fault_marker: impl Into<String>) -> Self {
        Self { kind, expected_fault_marker: expected_fault_marker.into() }
    }

    /// Return `true` only when `outcome` is a Lean `CaptureRefused` or
    /// `FaultUb` whose diagnostic contains `self.expected_fault_marker` and
    /// carries no unrelated arithmetic, division, unreachable, or generic step
    /// UB markers.
    pub fn matches_lean_outcome(&self, outcome: &TerminalOutcome) -> bool {
        let marker = self.expected_fault_marker.trim();
        if marker.is_empty() {
            return false;
        }
        let detail = match outcome {
            TerminalOutcome::CaptureRefused { reason } => reason.as_str(),
            TerminalOutcome::FaultUb { detail } => detail.as_str(),
            TerminalOutcome::Returned { .. }
            | TerminalOutcome::Unwound { .. }
            | TerminalOutcome::Aborted { .. }
            | TerminalOutcome::Diverged { .. } => return false,
        };
        if !detail.contains(marker) {
            return false;
        }
        let lower = detail.to_ascii_lowercase();
        const UNRELATED_FAULT_MARKERS: &[&str] = &[
            "overflow",
            "division by zero",
            "div by zero",
            "divide by zero",
            "remainder by zero",
            "unreachable",
            "uninitialized return",
            "uninit return",
            "assert condition undefined",
            "diverging call",
            "trusted.mirsemantics.faultkind.undefined",
        ];
        if UNRELATED_FAULT_MARKERS.iter().any(|bad| lower.contains(bad)) {
            return false;
        }
        if self.kind == DisclosedGapKind::CallerRawPtrAliasing {
            let marker_lower = marker.to_ascii_lowercase();
            const PTR_MARKERS: &[&str] =
                &["*const", "*mut", "ptr", "pointer", "deref", "addr", "alias", "provenance"];
            if !PTR_MARKERS.iter().any(|p| marker_lower.contains(p)) {
                return false;
            }
        }
        true
    }
}

/// Expected reference outcome shape on
/// [`crate::spec::ExpectedCaseClass::ConservativeOverApprox`] cases.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConservativeRefKind {
    /// Reference (`rustc`/`miri`) returns normally (`Returned`).
    Returned,
    /// Reference (`rustc`/`miri`) panics/unwinds (`Unwound`).
    Unwound,
    /// Reference (`rustc`/`miri`) aborts (`Aborted`).
    Aborted,
}

impl ConservativeRefKind {
    /// Return `true` when `outcome` matches the expected reference kind.
    pub fn matches_outcome(self, outcome: Option<&TerminalOutcome>) -> bool {
        match self {
            Self::Returned => matches!(outcome, Some(TerminalOutcome::Returned { .. })),
            Self::Unwound => matches!(outcome, Some(TerminalOutcome::Unwound { .. })),
            Self::Aborted => matches!(outcome, Some(TerminalOutcome::Aborted { .. })),
        }
    }
}

/// Expected conservative refusal cause and reference outcome binding
/// required on [`crate::spec::ExpectedCaseClass::ConservativeOverApprox`]
/// cases so negative tests cannot pass vacuously via unrelated refusals or
/// step-fuel exhaustion.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExpectedConservativeSpec {
    pub ref_kind: ConservativeRefKind,
    pub lean_marker: String,
}

impl ExpectedConservativeSpec {
    pub fn new(ref_kind: ConservativeRefKind, lean_marker: impl Into<String>) -> Self {
        Self { ref_kind, lean_marker: lean_marker.into() }
    }
}

/// Disposition of a metamorphic multi-call vs source-inlined twin check.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum MetamorphicStatus {
    /// Both multi-call (`CompositionalITree`) and source-inlined
    /// (`StrictVerbatim`) Lean executions completed non-conservatively and
    /// matched across all active authorities.
    Passed,
    /// Either the multi-call or source-inlined Lean leg conservatively refused
    /// (`CaptureRefused`) or exhausted step fuel (`Diverged`), while all
    /// non-conservative compiler and Miri checks succeeded.
    SkippedConservative { reason: String },
    /// Semantic disagreement, `CallerFrameLaw` failure, or `ToolError` between
    /// the multi-call and source-inlined twins.
    Failed,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn gap(kind: DisclosedGapKind, m: &str) -> DisclosedGapSpec {
        DisclosedGapSpec::new(kind, m)
    }

    fn cr(r: &str) -> TerminalOutcome {
        TerminalOutcome::CaptureRefused { reason: r.into() }
    }

    fn ret_out() -> TerminalOutcome {
        TerminalOutcome::Returned { ret: TraceVal::Unit, mem_digest: "".into() }
    }

    #[test]
    fn authority_results_and_conservative_kind_matching() {
        let te = AuthorityRunResult::tool_error("lean", "boom");
        assert_eq!(te.outcome, cr("boom"));
        assert_eq!(te.tool_error.as_deref(), Some("boom"));

        let su = AuthorityRunResult::skipped_for_ub("lean", "ub");
        assert_eq!((&su.outcome, &su.tool_error), (&cr("ub"), &None));

        let ret = ret_out();
        let unw = TerminalOutcome::Unwound { mem_digest: String::new() };
        let abt = TerminalOutcome::Aborted { mem_digest: String::new() };
        assert!(ConservativeRefKind::Returned.matches_outcome(Some(&ret)));
        assert!(!ConservativeRefKind::Returned.matches_outcome(Some(&unw)));
        assert!(!ConservativeRefKind::Returned.matches_outcome(None));
        assert!(ConservativeRefKind::Unwound.matches_outcome(Some(&unw)));
        assert!(!ConservativeRefKind::Unwound.matches_outcome(Some(&abt)));
        assert!(!ConservativeRefKind::Unwound.matches_outcome(None));
        assert!(ConservativeRefKind::Aborted.matches_outcome(Some(&abt)));
        assert!(!ConservativeRefKind::Aborted.matches_outcome(Some(&ret)));
        assert!(!ConservativeRefKind::Aborted.matches_outcome(None));

        let k = ConservativeRefKind::Returned;
        let cs = ExpectedConservativeSpec::new(k, "m");
        assert_eq!((cs.ref_kind, cs.lean_marker.as_str()), (k, "m"));
    }

    #[test]
    fn disclosed_gap_matching_and_fault_filters() {
        let ub = |d: &str| TerminalOutcome::FaultUb { detail: d.into() };
        let ret = ret_out();
        let unw = TerminalOutcome::Unwound { mem_digest: String::new() };
        let abt = TerminalOutcome::Aborted { mem_digest: String::new() };
        let div = TerminalOutcome::Diverged { fuel: 5 };

        let us = DisclosedGapKind::SelectedUnitScope;
        let unb = DisclosedGapKind::UnbridgedSemantics;
        let alias = DisclosedGapKind::CallerRawPtrAliasing;
        assert!(!gap(us, "").matches_lean_outcome(&cr("any")));
        assert!(!gap(us, "   ").matches_lean_outcome(&cr("   ")));

        let custom = gap(us, "custom gap");
        assert!(custom.matches_lean_outcome(&cr("hit custom gap here")));
        assert!(custom.matches_lean_outcome(&ub("hit custom gap here")));
        assert!(!custom.matches_lean_outcome(&cr("unrelated")));
        for out in [&ret, &unw, &abt, &div] {
            assert!(!custom.matches_lean_outcome(out));
        }

        for bad in [
            "OVERFLOW",
            "Division By Zero",
            "unreachable",
            "trusted.mirsemantics.faultkind.undefined",
        ] {
            let s = format!("custom gap ({bad})");
            assert!(!custom.matches_lean_outcome(&cr(&s)));
            assert!(!custom.matches_lean_outcome(&ub(&s)));
        }

        let no_ptr = gap(alias, "custom gap");
        assert!(!no_ptr.matches_lean_outcome(&cr("custom gap")));
        assert!(gap(alias, "ALIAS_EX").matches_lean_outcome(&cr("ALIAS_EX")));
        let mut_ptr = gap(alias, "*mut ptr");
        assert!(mut_ptr.matches_lean_outcome(&ub("bad *mut ptr")));
        assert!(gap(unb, "custom gap").matches_lean_outcome(&cr("custom gap")));
    }
}
