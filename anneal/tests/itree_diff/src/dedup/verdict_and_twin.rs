// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::borrow::Cow;

use super::*;

fn twin_outcomes_match(a: &AuthorityRunResult, b: &AuthorityRunResult) -> bool {
    if matches!(a.outcome, TerminalOutcome::FaultUb { .. })
        && matches!(b.outcome, TerminalOutcome::FaultUb { .. })
    {
        compare_ub_fault_results(a, b).is_ok()
    } else {
        a.outcome.semantically_eq(&b.outcome)
    }
}

fn format_twin_leg_token(auth: &AuthorityRunResult, is_miri: bool, eq_group: usize) -> String {
    let base = match &auth.outcome {
        TerminalOutcome::Returned { ret, .. } => {
            format!("returned({})@eq{eq_group}", trace_val_shape_tag(ret))
        }
        TerminalOutcome::Unwound { .. } => format!("unwound@eq{eq_group}"),
        TerminalOutcome::Aborted { .. } => format!("aborted@eq{eq_group}"),
        TerminalOutcome::Diverged { .. } => "diverged".to_string(),
        TerminalOutcome::FaultUb { .. } if is_miri => {
            format!("fault_ub:{}", normalize_miri_ub_cause(Some(auth)))
        }
        TerminalOutcome::FaultUb { .. } | TerminalOutcome::CaptureRefused { .. } => {
            normalize_non_miri_fault_or_refusal_tag(&auth.outcome)
        }
    };
    let mut extras = Vec::new();
    if !auth.caller_frame_law.is_satisfied() {
        let fl = &auth.caller_frame_law;
        let mut flags: String = [
            (!fl.caller_locals_preserved, 'L'),
            (!fl.untouched_alloc_bytes_preserved, 'M'),
            (!fl.padding_mask_respected, 'P'),
        ]
        .into_iter()
        .filter_map(|(bad, ch)| bad.then_some(ch))
        .collect();
        if flags.is_empty() {
            flags.push('V');
        }
        extras.push(format!("frame[{flags}]"));
    }
    let call_spine: Vec<&'static str> = auth
        .spine
        .erased_call_spine()
        .into_iter()
        .map(|ev| match ev {
            ObservableEvent::CallEnter { .. } => "enter",
            ObservableEvent::CallReturn { .. } => "ret",
            ObservableEvent::CallUnwind { .. } => "unwind",
            ObservableEvent::BranchTag { .. } => "branch",
            ObservableEvent::CallerFrameCheck { .. } => "chk",
        })
        .collect();
    if !call_spine.is_empty() {
        extras.push(format!("calls[{}]", call_spine.join(">")));
    }
    if extras.is_empty() { base } else { format!("{base}+{}", extras.join("+")) }
}

/// Format a deterministic summary of all metamorphic twin legs preserving
/// normalized UB/refusal fault causes, return shape tags, relative cross-leg
/// outcome equivalence groups, caller-frame violation flags, and call-spine
/// structure.
pub(crate) fn format_metamorphic_twin_summary(
    called_rustc: &RustcDualResult,
    called_miri: Option<&AuthorityRunResult>,
    twin_rustc: &RustcDualResult,
    twin_miri: Option<&AuthorityRunResult>,
    called_lean: &AuthorityRunResult,
    inlined_lean: &AuthorityRunResult,
) -> String {
    let legs: [(&str, bool, Option<&AuthorityRunResult>, bool); 8] = [
        ("called_o0", called_rustc.skipped_for_ub, Some(&called_rustc.o0), false),
        ("called_o2", called_rustc.skipped_for_ub, Some(&called_rustc.o2), false),
        ("called_miri", false, called_miri, true),
        ("inlined_o0", twin_rustc.skipped_for_ub, Some(&twin_rustc.o0), false),
        ("inlined_o2", twin_rustc.skipped_for_ub, Some(&twin_rustc.o2), false),
        ("inlined_miri", false, twin_miri, true),
        ("called_lean", false, Some(called_lean), false),
        ("inlined_lean", false, Some(inlined_lean), false),
    ];
    let mut eq_reps: Vec<&AuthorityRunResult> = Vec::new();
    let mut parts = Vec::with_capacity(legs.len());
    for (name, skipped, opt_auth, is_miri) in legs {
        let tok: Cow<'static, str> = if skipped {
            Cow::Borrowed("skipped")
        } else if let Some(auth) = opt_auth {
            let group_id =
                if let Some(idx) = eq_reps.iter().position(|rep| twin_outcomes_match(rep, auth)) {
                    idx
                } else {
                    eq_reps.push(auth);
                    eq_reps.len() - 1
                };
            Cow::Owned(format_twin_leg_token(auth, is_miri, group_id))
        } else {
            Cow::Borrowed("none")
        };
        parts.push(format!("{name}={tok}"));
    }
    parts.join(",")
}

pub(super) fn ub_fault_class_slug(cls: UbFaultClass) -> &'static str {
    match cls {
        UbFaultClass::ScheduledReturnDecode => "scheduled_return_decode",
        UbFaultClass::UnreachableOrNoUnwind => "unreachable_or_nounwind",
        UbFaultClass::UncheckedShiftOverflow => "unchecked_shift_overflow",
        UbFaultClass::UncheckedArithOrDivOverflow => "unchecked_arith_or_div_overflow",
        UbFaultClass::PointerOrMemoryAccess => "pointer_or_memory_access",
        UbFaultClass::InvalidValueOrUninit => "invalid_value_or_uninit",
        UbFaultClass::Unclassified => "unclassified",
    }
}

/// Normalize Lean outcome into a canonical `lean_fault_or_accept_kind` tag.
pub fn normalize_lean_fault_or_accept_kind(lean: Option<&AuthorityRunResult>) -> String {
    lean.map_or_else(|| "none".to_string(), |l| normalize_non_miri_fault_or_refusal_tag(&l.outcome))
}

/// Derive canonical `verdict_class` from [`ShrinkFailureSignature`], retaining
/// all minimized authority outcome tags even for non-UB divergences.
pub fn derive_verdict_class(sig: &ShrinkFailureSignature) -> String {
    let (r, l) = (&sig.ref_outcome_kind, &sig.lean_outcome_kind);
    match (sig.verdict_kind, sig.mismatch_category) {
        ("unsound_accept", "metamorphic_duality") if !sig.metamorphic_relations.is_empty() => {
            let rels: BTreeSet<&str> =
                sig.metamorphic_relations.iter().map(String::as_str).collect();
            let joined: Vec<&str> = rels.into_iter().collect();
            let legs = sig.metamorphic_leg_kinds.trim();
            let head = format!("unsound_accept:metamorphic_duality:{}", joined.join("+"));
            if legs.is_empty() { head } else { format!("{head}:{legs}") }
        }
        ("unsound_accept", "spine_mismatch")
            if sig.spine_relation.as_deref().is_some_and(|s| !s.is_empty()) =>
        {
            let rel = sig.spine_relation.as_deref().unwrap_or_default();
            format!("unsound_accept:spine_mismatch:{rel}:ref={r}:lean={l}")
        }
        ("undeclared_ub_fault", _) => {
            format!("undeclared_ub_fault:spurious_lean_ub:ref={r}:lean={l}")
        }
        (vk, mc) => format!("{vk}:{mc}:ref={r}:lean={l}"),
    }
}

/// Normalize optional `anneal-mir-eval` outcome and fault cause into a stable
/// fingerprint tag.
pub fn normalize_mir_eval_fault_or_accept_kind(mir_eval: Option<&AuthorityRunResult>) -> String {
    mir_eval
        .map_or_else(|| "none".to_string(), |m| normalize_non_miri_fault_or_refusal_tag(&m.outcome))
}

fn outcome_kind_or_none(auth: Option<&AuthorityRunResult>) -> &'static str {
    auth.map(|a| a.outcome.kind_tag()).unwrap_or("none")
}

pub(super) fn derive_verdict_class_for_authorities(
    sig: &ShrinkFailureSignature,
    rustc_dual: Option<&RustcDualResult>,
    miri: Option<&AuthorityRunResult>,
    lean: Option<&AuthorityRunResult>,
    mir_eval: Option<&AuthorityRunResult>,
) -> String {
    let base = derive_verdict_class(sig);
    let mir_eval_norm = normalize_mir_eval_fault_or_accept_kind(mir_eval);
    if sig.mismatch_category == "metamorphic_duality"
        && !sig.metamorphic_leg_kinds.trim().is_empty()
    {
        return if mir_eval.is_some() { format!("{base}|mir_eval:{mir_eval_norm}") } else { base };
    }
    let (o0_tag, o2_tag) = match rustc_dual {
        Some(dual) if dual.skipped_for_ub => ("skipped", "skipped"),
        Some(dual) => (dual.o0.outcome.kind_tag(), dual.o2.outcome.kind_tag()),
        None => ("none", "none"),
    };
    let miri_tag = outcome_kind_or_none(miri);
    let lean_tag = outcome_kind_or_none(lean);
    format!(
        "{base}|legs=o0:{o0_tag},o2:{o2_tag},miri:{miri_tag},lean:{lean_tag},mir_eval:{mir_eval_norm}"
    )
}

/// Derive canonical `witness_polarity` tag from a 1-minimal signature.
pub fn derive_witness_polarity(sig: &ShrinkFailureSignature) -> &'static str {
    match sig.mismatch_category {
        "spurious_lean_ub" => "spurious_lean_ub",
        "missed_ub" | "ub_cause_mismatch" => "unsound_missed_ub",
        "spine_mismatch" => "unsound_spine_mismatch",
        "caller_frame_law" => "unsound_caller_frame",
        "metamorphic_duality" => "unsound_metamorphic",
        _ => "unsound_value_mismatch",
    }
}

/// Derive canonical severity tier (`P0`/`P1`/`P2`) from a failure signature.
pub fn derive_severity(sig: &ShrinkFailureSignature) -> &'static str {
    match sig.verdict_kind {
        "unsound_accept" => "P0",
        "undeclared_ub_fault" => "P1",
        _ => "P2",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{outcome::CallerFrameLaw, trace_observer::ObservableSpine};

    #[test]
    fn verdict_polarity_severity_ub_slugs_and_norm_tags() {
        let mut sig = ShrinkFailureSignature {
            verdict_kind: "",
            ref_outcome_kind: "fault_ub",
            lean_outcome_kind: "returned",
            mismatch_category: "",
            ref_ub_class: None,
            lean_ub_class: None,
            lean_fault_site_kind: "returned".into(),
            metamorphic_relations: Vec::new(),
            metamorphic_leg_kinds: String::new(),
            spine_relation: None,
        };
        for (vk, mc, pol, sev) in [
            ("unsound_accept", "spurious_lean_ub", "spurious_lean_ub", "P0"),
            ("unsound_accept", "missed_ub", "unsound_missed_ub", "P0"),
            ("undeclared_ub_fault", "ub_cause_mismatch", "unsound_missed_ub", "P1"),
            ("other", "spine_mismatch", "unsound_spine_mismatch", "P2"),
            ("other", "caller_frame_law", "unsound_caller_frame", "P2"),
            ("other", "metamorphic_duality", "unsound_metamorphic", "P2"),
            ("other", "value_mismatch", "unsound_value_mismatch", "P2"),
        ] {
            (sig.verdict_kind, sig.mismatch_category) = (vk, mc);
            assert_eq!((derive_witness_polarity(&sig), derive_severity(&sig)), (pol, sev));
        }
        for (cls, slug) in [
            (UbFaultClass::ScheduledReturnDecode, "scheduled_return_decode"),
            (UbFaultClass::UnreachableOrNoUnwind, "unreachable_or_nounwind"),
            (UbFaultClass::UncheckedShiftOverflow, "unchecked_shift_overflow"),
            (UbFaultClass::UncheckedArithOrDivOverflow, "unchecked_arith_or_div_overflow"),
            (UbFaultClass::PointerOrMemoryAccess, "pointer_or_memory_access"),
            (UbFaultClass::InvalidValueOrUninit, "invalid_value_or_uninit"),
            (UbFaultClass::Unclassified, "unclassified"),
        ] {
            assert_eq!(ub_fault_class_slug(cls), slug);
        }
        let cap = AuthorityRunResult {
            authority: "a".into(),
            outcome: TerminalOutcome::CaptureRefused { reason: "r".into() },
            spine: ObservableSpine::default(),
            caller_frame_law: CallerFrameLaw::all_satisfied(),
            tool_error: None,
            raw_diagnostics: String::new(),
            elapsed_ms: 1,
            post_only_mem_digest: false,
            entry_mem_digest: None,
        };
        assert_eq!(normalize_lean_fault_or_accept_kind(None), "none");
        assert_eq!(normalize_mir_eval_fault_or_accept_kind(None), "none");
        assert!(normalize_lean_fault_or_accept_kind(Some(&cap)).starts_with("capture_refused:"));
        assert!(
            normalize_mir_eval_fault_or_accept_kind(Some(&cap)).starts_with("capture_refused:")
        );
    }
}
