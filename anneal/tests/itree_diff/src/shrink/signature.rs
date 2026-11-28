// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The shrink budget and the failure signature a shrink must preserve.

use super::*;

/// Evaluation and wall-clock budget for [`shrink_fuzz_program_with_budget`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShrinkBudget {
    pub max_evals: usize,
    pub max_duration: Duration,
}

impl Default for ShrinkBudget {
    fn default() -> Self {
        Self { max_evals: 256, max_duration: Duration::from_secs(120) }
    }
}

/// Structured failure signature pinning the exact semantic failure class during
/// shrinking so candidates can never drift from missed-UB into a value mismatch
/// or into a `ToolError`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShrinkFailureSignature {
    pub verdict_kind: &'static str,
    pub ref_outcome_kind: &'static str,
    pub lean_outcome_kind: &'static str,
    pub mismatch_category: &'static str,
    #[serde(default)]
    pub metamorphic_relations: Vec<String>,
    #[serde(default)]
    pub metamorphic_leg_kinds: String,
}

fn extract_metamorphic_relations_from_detail(detail: &str) -> Vec<String> {
    let mut rels = Vec::new();
    for part in detail.split("; ") {
        let trimmed = part.trim();
        let rel = if trimmed.contains("Lean multi-call vs source-inlined outcome mismatch") {
            Some("lean_called_vs_inlined")
        } else if trimmed.contains("original multi-call rustc O0 vs O2 mismatch") {
            Some("called_rustc_o0_vs_o2")
        } else if trimmed.contains("source-inlined twin rustc O0 vs O2 mismatch") {
            Some("inlined_rustc_o0_vs_o2")
        } else if trimmed.contains("rustc multi-call vs source-inlined mismatch") {
            Some("rustc_called_vs_inlined")
        } else if trimmed.contains("source-inlined twin rustc-O0 vs Lean StrictVerbatim mismatch") {
            Some("inlined_rustc_vs_lean")
        } else if trimmed
            .contains("original multi-call rustc-O0 vs Lean CompositionalITree mismatch")
        {
            Some("called_rustc_vs_lean")
        } else if trimmed.contains("source-inlined twin Miri detected UB") {
            Some("inlined_miri_vs_lean_ub")
        } else if trimmed.contains("original multi-call Miri detected UB") {
            Some("called_miri_vs_lean_ub")
        } else if trimmed.contains("source-inlined twin skipped host rustc") {
            Some("inlined_skipped_ub_lean_accept")
        } else if trimmed.contains("original multi-call skipped host rustc") {
            Some("called_skipped_ub_lean_accept")
        } else if trimmed.contains("Miri multi-call vs source-inlined mismatch") {
            Some("miri_called_vs_inlined")
        } else if trimmed.contains("CallerFrameLaw failed in metamorphic pair") {
            Some("metamorphic_caller_frame_law")
        } else {
            None
        };
        if let Some(r) = rel
            && !rels.iter().any(|x| x == r)
        {
            rels.push(r.to_string());
        }
    }
    if rels.is_empty() {
        rels.push("metamorphic_unspecified".to_string());
    }
    rels
}

impl ShrinkFailureSignature {
    /// Extract a shrinkable semantic failure signature from a full
    /// [`CaseReport`], pinning exact metamorphic failing relations and twin-leg
    /// outcome kinds whenever metamorphic duality failed.
    pub fn from_case_report(report: &CaseReport) -> Option<Self> {
        if let Some(m) = &report.metamorphic
            && m.tool_error.is_some()
        {
            return None;
        }
        let ref_leg = report.miri.as_ref().or(if report.rustc_dual.skipped_for_ub {
            None
        } else {
            Some(&report.rustc_dual.o0)
        });
        let mut sig = Self::from_verdict_and_legs(&report.verdict, ref_leg, report.lean.as_ref())?;
        if let Some(m) = &report.metamorphic
            && matches!(m.status, MetamorphicStatus::Failed)
        {
            if !m.failed_relations.is_empty() {
                sig.metamorphic_relations = m.failed_relations.clone();
            }
            sig.metamorphic_leg_kinds = m.twin_outcome_summary.clone();
        }
        Some(sig)
    }

    /// Extract a shrinkable semantic failure signature, returning `None` for
    /// non-failing verdicts AND for `ToolError` (so `ToolError` is never
    /// accepted as a valid shrink step).
    pub fn from_verdict_and_legs(
        verdict: &TraceVerdict,
        reference: Option<&AuthorityRunResult>,
        lean: Option<&AuthorityRunResult>,
    ) -> Option<Self> {
        if reference.is_some_and(|r| r.tool_error.is_some())
            || lean.is_some_and(|l| l.tool_error.is_some())
        {
            return None;
        }
        let ref_kind = reference.map(|r| r.outcome.kind_tag()).unwrap_or("none");
        let lean_kind = lean.map(|l| l.outcome.kind_tag()).unwrap_or("none");
        match verdict {
            TraceVerdict::UnsoundAccept { detail } => {
                // Check `metamorphic_duality:` / `source-inlined` BEFORE
                // compiler-leg substrings so twin O0/O2 or Miri mismatches are
                // never misbucketed as primary `rustc_o0_o2` / `miri_vs_rustc`.
                let is_metamorphic = detail.starts_with("metamorphic_duality:")
                    || detail.contains("source-inlined")
                    || detail.contains("metamorphic");
                let mismatch_category = if is_metamorphic {
                    "metamorphic_duality"
                } else if detail.contains("StrictVerbatim failed to conservatively refuse") {
                    "strict_probe_accepted_multicall"
                } else if detail.contains("CallerFrameLaw") {
                    "caller_frame_law"
                } else if detail.contains("rustc O0 vs O2") {
                    "rustc_o0_o2"
                } else if detail.contains("miri vs rustc-O0") {
                    "miri_vs_rustc"
                } else if detail.contains("UB fault cause mismatch") {
                    "ub_cause_mismatch"
                } else if detail.contains("detected UB") {
                    "missed_ub"
                } else if detail.contains("spine mismatch")
                    || detail.contains("event interleaving mismatch")
                {
                    "spine_mismatch"
                } else {
                    "terminal_outcome_mismatch"
                };
                let metamorphic_relations = if is_metamorphic {
                    extract_metamorphic_relations_from_detail(detail)
                } else {
                    Vec::new()
                };
                Some(Self {
                    verdict_kind: "unsound_accept",
                    ref_outcome_kind: ref_kind,
                    lean_outcome_kind: lean_kind,
                    mismatch_category,
                    metamorphic_relations,
                    metamorphic_leg_kinds: String::new(),
                })
            }
            TraceVerdict::ConservativeOverApprox { undeclared_ub_fault: true, .. } => Some(Self {
                verdict_kind: "undeclared_ub_fault",
                ref_outcome_kind: ref_kind,
                lean_outcome_kind: lean_kind,
                mismatch_category: "spurious_lean_ub",
                metamorphic_relations: Vec::new(),
                metamorphic_leg_kinds: String::new(),
            }),
            _ => None,
        }
    }
}
