// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Outcome classification, Miri UB bucketing, and failure signatures.

use super::FuzzCaseReport;
use crate::{
    r#gen::GenCategory,
    verdict::{
        FuzzCaseEvaluation, ObservedOutcome, OracleAgreementClass, RustcCheckStatus,
        TerminalOutcome, outcomes_agree_mir,
    },
};

/// Coarse discriminant tag for a [`TerminalOutcome`] used in
/// [`FailureSignature`] matching during counterexample shrinking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TerminalKindTag {
    Returned,
    Unwound,
    Aborted,
    UndefinedBehavior,
    Unsupported,
    OutOfFuel,
}

impl TerminalKindTag {
    fn from_terminal(t: &TerminalOutcome) -> Self {
        match t {
            TerminalOutcome::Returned { .. } => Self::Returned,
            TerminalOutcome::Unwound { .. } => Self::Unwound,
            TerminalOutcome::Aborted { .. } => Self::Aborted,
            TerminalOutcome::UndefinedBehavior { .. } => Self::UndefinedBehavior,
            TerminalOutcome::Unsupported { .. } => Self::Unsupported,
            TerminalOutcome::OutOfFuel { .. } => Self::OutOfFuel,
        }
    }
}

/// Normalized Miri UB cause bucket preserved during counterexample shrinking so
/// minimizing one UB mode (such as `MIN / -1` signed overflow) cannot drift
/// into a distinct UB mode (such as division by zero).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MiriUbBucket {
    DivisionByZero,
    SignedDivOverflow,
    ArithmeticOverflow,
    OversizedShift,
    Unreachable,
    InvalidValue,
    Uninitialized,
    Other,
}

impl MiriUbBucket {
    pub fn classify(detail: &str) -> Self {
        let lower = detail.to_ascii_lowercase();
        if lower.contains("dividing by zero") || lower.contains("divisor of zero") {
            Self::DivisionByZero
        } else if lower.contains("overflow in signed")
            || lower.contains("calculating the remainder with overflow")
            || lower.contains("dividing min by -1")
        {
            Self::SignedDivOverflow
        } else if lower.contains("arithmetic overflow")
            || lower.contains("overflowing add")
            || lower.contains("overflowing sub")
            || lower.contains("overflowing mul")
        {
            Self::ArithmeticOverflow
        } else if lower.contains("overflowing shift") {
            Self::OversizedShift
        } else if lower.contains("unreachable") {
            Self::Unreachable
        } else if lower.contains("invalid value") || lower.contains("discriminant") {
            Self::InvalidValue
        } else if lower.contains("uninitialized") || lower.contains("uninit") {
            Self::Uninitialized
        } else {
            Self::Other
        }
    }
}

/// Whether any active leg in `report` encountered an
/// [`ObservedOutcome::ToolError`] (ignoring a `rustc` `ToolError` when Miri
/// already established UB and marked Leg 0 `IgnoredDueToMiriUb`).
pub fn report_has_any_tool_error(report: &FuzzCaseReport) -> bool {
    let rustc_err = !matches!(report.evaluation.rustc_status, RustcCheckStatus::IgnoredDueToMiriUb)
        && matches!(report.rustc, Some(ObservedOutcome::ToolError { .. }));
    matches!(report.miri, ObservedOutcome::ToolError { .. })
        || rustc_err
        || matches!(report.mir_eval, Some(ObservedOutcome::ToolError { .. }))
        || (report.capture_rejected.is_none()
            && matches!(report.lean, ObservedOutcome::ToolError { .. }))
}

/// Normalized secondary-leg (`rustc` or `anneal-mir-eval`) disagreement
/// subtype preserved during counterexample shrinking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecondaryMismatchKind {
    /// Both the reference leg and the secondary leg returned concrete values,
    /// and the returned values differed (`Returned(v1)` vs `Returned(v2)`).
    ReturnedValue,
    /// At least one leg terminated without a matching return; pins the
    /// secondary leg's normalized outcome tag, init-rejection bit, and UB
    /// bucket so shrinking cannot drift across failure modes.
    OutcomeKind { kind: TerminalKindTag, init_unsupported: bool, ub_bucket: Option<MiriUbBucket> },
}

fn secondary_mismatch_kind(
    primary: &TerminalOutcome,
    secondary: &ObservedOutcome,
) -> Option<SecondaryMismatchKind> {
    let secondary_term = secondary.to_terminal_outcome().ok()?;
    if let (TerminalOutcome::Returned { value: lhs }, TerminalOutcome::Returned { value: rhs }) =
        (primary, &secondary_term)
        && lhs != rhs
    {
        return Some(SecondaryMismatchKind::ReturnedValue);
    }
    let ub_bucket = match &secondary_term {
        TerminalOutcome::UndefinedBehavior { detail } => Some(MiriUbBucket::classify(detail)),
        _ => None,
    };
    Some(SecondaryMismatchKind::OutcomeKind {
        kind: TerminalKindTag::from_terminal(&secondary_term),
        init_unsupported: matches!(secondary, ObservedOutcome::InitUnsupported { .. }),
        ub_bucket,
    })
}

/// Whether a case targets the admitted Profile v1 subset (`SafeAdmitted` or
/// `BoundaryEdgeCase`) yet triggered Miri Undefined Behavior (a
/// generator-safety invariant failure that must retain source and be shrunk).
pub const fn is_admitted_authority_ub(category: GenCategory, miri: &ObservedOutcome) -> bool {
    category.counts_toward_admission() && matches!(miri, ObservedOutcome::UndefinedBehavior { .. })
}

/// Whether a [`GenCategory::TargetedUbProbe`] failed to exhibit agreed
/// Undefined Behavior across Miri and Lean (e.g., Miri stopped hitting UB or
/// Lean conservatively refused the probe).
pub const fn is_missed_targeted_ub_probe(
    category: GenCategory,
    miri: &ObservedOutcome,
    evaluation: &FuzzCaseEvaluation,
) -> bool {
    matches!(category, GenCategory::TargetedUbProbe)
        && (!matches!(miri, ObservedOutcome::UndefinedBehavior { .. })
            || !matches!(evaluation.agreement, OracleAgreementClass::BiFaultEquivAgreement))
}

/// Whether `report` (or a candidate evaluation) is a shrinkable failure whose
/// source and counterexample trace should be retained.
pub const fn is_shrinkable_case(
    category: GenCategory,
    miri: &ObservedOutcome,
    evaluation: &FuzzCaseEvaluation,
) -> bool {
    evaluation.is_shrinkable_failure()
        || is_admitted_authority_ub(category, miri)
        || is_missed_targeted_ub_probe(category, miri, evaluation)
}

/// Exact failure signature preserved by counterexample shrinking.
///
/// Rejects any candidate where any active leg produced
/// [`ObservedOutcome::ToolError`] and pins `(agreement, miri_kind,
/// miri_ub_bucket, lean_kind, lean_ub_bucket, lean_init_unsupported,
/// rustc_mismatch, mir_eval_mismatch, is_spurious_lean_ub,
/// admitted_authority_ub, missed_targeted_ub_probe)` so shrinking never drifts
/// between value mismatch, distinct Miri or Lean UB causes, secondary-leg
/// mismatch subtypes, spurious Lean UB, accidental admitted-category UB,
/// targeted UB misses, or infrastructure errors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FailureSignature {
    pub agreement: OracleAgreementClass,
    pub miri_kind: TerminalKindTag,
    pub miri_ub_bucket: Option<MiriUbBucket>,
    pub lean_kind: Option<TerminalKindTag>,
    pub lean_ub_bucket: Option<MiriUbBucket>,
    pub lean_init_unsupported: bool,
    pub rustc_mismatch: Option<SecondaryMismatchKind>,
    pub mir_eval_mismatch: Option<SecondaryMismatchKind>,
    pub is_spurious_lean_ub: bool,
    pub admitted_authority_ub: bool,
    pub missed_targeted_ub_probe: bool,
}

/// Compute the shrinkable [`FailureSignature`] for `report`, returning `None`
/// if `report` is not a shrinkable failure or if any active leg hit a
/// `ToolError`.
pub fn failure_signature_of(report: &FuzzCaseReport) -> Option<FailureSignature> {
    let admitted_authority_ub = is_admitted_authority_ub(report.category, &report.miri);
    let missed_targeted_ub_probe =
        is_missed_targeted_ub_probe(report.category, &report.miri, &report.evaluation);
    if !is_shrinkable_case(report.category, &report.miri, &report.evaluation)
        || report_has_any_tool_error(report)
    {
        return None;
    }
    let miri_term = report.miri.to_terminal_outcome().ok()?;
    let miri_ub_bucket = match &miri_term {
        TerminalOutcome::UndefinedBehavior { detail } => Some(MiriUbBucket::classify(detail)),
        _ => None,
    };
    let lean_init_unsupported = report.capture_rejected.is_none()
        && matches!(report.lean, ObservedOutcome::InitUnsupported { .. });
    let lean_term = if report.capture_rejected.is_some() {
        None
    } else {
        Some(report.lean.to_terminal_outcome().ok()?)
    };
    let lean_kind = lean_term.as_ref().map(TerminalKindTag::from_terminal);
    let lean_ub_bucket = match &lean_term {
        Some(TerminalOutcome::UndefinedBehavior { detail }) => Some(MiriUbBucket::classify(detail)),
        _ => None,
    };
    let rustc_mismatch =
        if matches!(report.evaluation.rustc_status, RustcCheckStatus::Disagreement { .. }) {
            Some(secondary_mismatch_kind(&miri_term, report.rustc.as_ref()?)?)
        } else {
            None
        };
    let mir_eval_mismatch = match (&lean_term, report.mir_eval.as_ref()) {
        (Some(lt), Some(ev))
            if report.evaluation.agreement == OracleAgreementClass::AuthorityDisagreement
                && !outcomes_agree_mir(&report.lean, ev) =>
        {
            Some(secondary_mismatch_kind(lt, ev)?)
        }
        _ => None,
    };
    Some(FailureSignature {
        agreement: report.evaluation.agreement,
        miri_kind: TerminalKindTag::from_terminal(&miri_term),
        miri_ub_bucket,
        lean_kind,
        lean_ub_bucket,
        lean_init_unsupported,
        rustc_mismatch,
        mir_eval_mismatch,
        is_spurious_lean_ub: report.evaluation.is_spurious_lean_ub,
        admitted_authority_ub,
        missed_targeted_ub_probe,
    })
}

#[cfg(test)]
mod tests {
    use super::{GenCategory::*, MiriUbBucket::*, TerminalKindTag::*, *};
    use crate::verdict::{MirValue, TerminalOutcome as T};
    #[test]
    fn classification_edges() {
        let (s, c, k) = (String::new, MiriUbBucket::classify, TerminalKindTag::from_terminal);
        assert!(k(&T::Returned { value: MirValue::Unit }) == Returned);
        assert!(k(&T::Unwound { detail: s() }) == Unwound);
        assert!(k(&T::Aborted { detail: s() }) == Aborted);
        assert!(k(&T::UndefinedBehavior { detail: s() }) == UndefinedBehavior);
        assert!(k(&T::Unsupported { detail: s() }) == Unsupported);
        assert!(k(&T::OutOfFuel { detail: s() }) == OutOfFuel);
        assert!(c("DIVIDING BY ZERO") == DivisionByZero && c("other ub") == Other);
        assert!(c("dividing min by -1") == SignedDivOverflow && c("unreachable") == Unreachable);
        assert!(c("overflowing add") == ArithmeticOverflow && c("uninit") == Uninitialized);
        assert!(c("overflowing shift") == OversizedShift && c("discriminant") == InvalidValue);
        let ub = ObservedOutcome::UndefinedBehavior { detail: s() };
        let ret = ObservedOutcome::Returned { value: MirValue::Unit };
        let (a, m, t) = (is_admitted_authority_ub, is_missed_targeted_ub_probe, TargetedUbProbe);
        assert!(a(SafeAdmitted, &ub) && a(BoundaryEdgeCase, &ub) && !a(t, &ub));
        assert!(!a(ScopeControl, &ub) && !a(SafeAdmitted, &ret));
        let f = |l| crate::verdict::evaluate_fuzz_case(&ub, l, None, None, None);
        assert!(m(t, &ret, &f(&ub)) && !m(t, &ub, &f(&ub)) && !m(SafeAdmitted, &ret, &f(&ub)));
        assert!(m(t, &ub, &f(&ObservedOutcome::OutOfFuel { detail: s() })));
    }
}
