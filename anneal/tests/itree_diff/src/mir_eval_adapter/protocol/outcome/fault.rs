// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fault-outcome exit-code and boundary-slot validation for `anneal-mir-eval`.

use super::*;

pub(super) fn parse_fault_outcome(
    f: RawEvalFault,
    exit_code: Option<i32>,
    explicit_slots: Option<&[Vec<Option<u8>>]>,
    expected_entry_slots: Option<usize>,
    entry_mem_digest: &mut Option<String>,
    post_only_mem_digest: &mut bool,
) -> Result<TerminalOutcome, String> {
    Ok(match f.kind.as_str() {
        "undefined" => {
            if exit_code != Some(2) {
                return Err(format!(
                    "protocol mismatch: undefined JSON with exit code {exit_code:?} (expected 2)"
                ));
            }
            if let Some(slots) = explicit_slots {
                validate_boundary_slots_for_outcome(
                    "anneal-mir-eval",
                    "fault_undefined",
                    None,
                    expected_entry_slots,
                    slots,
                )?;
                if expected_entry_slots.is_some() || !slots.is_empty() {
                    *entry_mem_digest = Some(compute_boundary_mem_digest(slots));
                }
            } else {
                *post_only_mem_digest = true;
            }
            TerminalOutcome::FaultUb { detail: f.reason }
        }
        "unsupported" => {
            if exit_code != Some(3) {
                return Err(format!(
                    "protocol mismatch: unsupported JSON with exit code {exit_code:?} (expected 3)"
                ));
            }
            if let Some(slots) = explicit_slots {
                validate_boundary_slots_for_outcome(
                    "anneal-mir-eval",
                    "fault_unsupported",
                    None,
                    expected_entry_slots,
                    slots,
                )?;
            }
            TerminalOutcome::CaptureRefused { reason: f.reason }
        }
        other => return Err(format!("unknown fault kind {other:?}")),
    })
}
