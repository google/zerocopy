// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Observable spine comparison and the normalization it applies.

use super::*;

/// Compare two observable spines according to `mode`, checking call events,
/// `CallerFrameCheck` checkpoints, and (in `FullBranchesAndCalls`) `BranchTag`
/// transitions.
pub fn compare_spines(
    reference_name: &str,
    reference: &ObservableSpine,
    candidate_name: &str,
    candidate: &ObservableSpine,
    mode: SpineCompareMode,
) -> Result<(), String> {
    match mode {
        SpineCompareMode::OutcomeOnly => Ok(()),
        SpineCompareMode::ObsErasedCallsOnly => {
            let ref_stream = normalize_call_events(&reference.erased_branch_spine());
            let cand_stream = normalize_call_events(&candidate.erased_branch_spine());
            if ref_stream != cand_stream {
                return Err(format!(
                    "obs-erased observable spine mismatch: {reference_name}={ref_stream:?} vs {candidate_name}={cand_stream:?}"
                ));
            }
            Ok(())
        }
        SpineCompareMode::FullBranchesAndCalls => {
            let ref_calls = reference.erased_call_spine();
            let cand_calls = candidate.erased_call_spine();
            if ref_calls != cand_calls {
                return Err(format!(
                    "full call spine mismatch: {reference_name}={ref_calls:?} vs {candidate_name}={cand_calls:?}"
                ));
            }
            let ref_frames = reference.caller_frame_checks();
            let cand_frames = candidate.caller_frame_checks();
            if ref_frames != cand_frames {
                return Err(format!(
                    "caller-frame checkpoint spine mismatch: {reference_name}={ref_frames:?} vs {candidate_name}={cand_frames:?}"
                ));
            }
            let ref_branches = reference.branch_tags();
            let cand_branches = candidate.branch_tags();
            if ref_branches != cand_branches {
                return Err(format!(
                    "branch tag spine mismatch: {reference_name}={ref_branches:?} vs {candidate_name}={cand_branches:?}"
                ));
            }
            if reference.events != candidate.events {
                return Err(format!(
                    "full event interleaving spine mismatch: {reference_name}={:?} vs {candidate_name}={:?}",
                    reference.events, candidate.events
                ));
            }
            Ok(())
        }
    }
}

fn format_masked_bytes(bytes: &[Option<u8>]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2 + 2);
    out.push('[');
    for b in bytes {
        match b {
            Some(v) => {
                let _ = write!(out, "{v:02x}");
            }
            None => out.push_str("__"),
        }
    }
    out.push(']');
    out
}

fn normalize_call_events(events: &[ObservableEvent]) -> Vec<String> {
    events
        .iter()
        .map(|ev| match ev {
            ObservableEvent::CallEnter { callee, arg_bytes, arg_reprs } => {
                let bytes_part = arg_bytes
                    .iter()
                    .map(|slot| format_masked_bytes(slot))
                    .collect::<Vec<_>>()
                    .join(",");
                format!("ENTER:{callee}({})[{bytes_part}]", arg_reprs.join(","))
            }
            ObservableEvent::CallReturn { callee, ret_bytes, ret_repr } => {
                format!("RETURN:{callee}={ret_repr}@{}", format_masked_bytes(ret_bytes))
            }
            ObservableEvent::CallUnwind { callee, reason } => {
                format!("UNWIND:{callee}:{}", normalize_unwind_reason(reason))
            }
            ObservableEvent::BranchTag { block, discr, target } => {
                format!("BRANCH:bb{block}({discr})->bb{target}")
            }
            ObservableEvent::CallerFrameCheck {
                point,
                locals_preserved,
                allocs_preserved,
                preserved,
            } => {
                format!("FRAME:{point}:{locals_preserved}:{allocs_preserved}:{preserved}")
            }
        })
        .collect()
}

/// Normalize `CallUnwind.reason` across Rust/Miri panic messages, Lean MIR
/// `.assert` unwind tags, and scheduled `EnvAction::{Unwind,Abort}` payloads so
/// `ObsErasedCallsOnly` preserves unwind causes without coupling to dynamic
/// Rust bounds-check indices.
pub fn normalize_unwind_reason(reason: &str) -> String {
    let trimmed = reason.trim();
    if let Some(rest) = trimmed.strip_prefix("abort:") {
        format!("abort:{rest}")
    } else if trimmed == "assert:div_by_zero" || trimmed.contains("attempt to divide by zero") {
        "panic:div_by_zero".to_string()
    } else if trimmed == "assert:rem_by_zero"
        || trimmed.contains("attempt to calculate the remainder with a divisor of zero")
    {
        "panic:rem_by_zero".to_string()
    } else if trimmed == "assert:bounds_check" || trimmed.starts_with("index out of bounds:") {
        "panic:bounds_check".to_string()
    } else if trimmed == "assert:overflow"
        || (trimmed.starts_with("attempt to ") && trimmed.ends_with(" with overflow"))
    {
        "panic:overflow".to_string()
    } else {
        format!("unwind:{trimmed}")
    }
}
