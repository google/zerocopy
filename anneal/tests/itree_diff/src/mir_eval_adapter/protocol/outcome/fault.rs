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

#[cfg(test)]
mod tests {
    use super::*;

    fn run_fault(
        kind: &str,
        reason: &str,
        code: Option<i32>,
        slots: Option<&[Vec<Option<u8>>]>,
        exp: Option<usize>,
    ) -> (Result<TerminalOutcome, String>, Option<String>, bool) {
        let (mut dig, mut post) = (None, false);
        let f = RawEvalFault { kind: kind.to_string(), reason: reason.to_string() };
        let res = parse_fault_outcome(f, code, slots, exp, &mut dig, &mut post);
        (res, dig, post)
    }

    #[test]
    fn undefined_fault_checks_exit_code_and_updates_slot_digests() {
        for bad in [Some(0), Some(3), None] {
            let (res, dig, post) = run_fault("undefined", "oob", bad, None, None);
            let err = res.unwrap_err();
            assert!(err.contains("undefined JSON") && err.contains("(expected 2)"), "{err}");
            assert!(!post && dig.is_none());
        }

        let (res, dig, post) = run_fault("undefined", "deref", Some(2), None, None);
        assert_eq!(res.unwrap(), TerminalOutcome::FaultUb { detail: "deref".to_string() });
        assert!(post && dig.is_none());

        let empty: &[Vec<Option<u8>>] = &[];
        let (res2, dig2, post2) = run_fault("undefined", "empty", Some(2), Some(empty), None);
        assert_eq!(res2.unwrap(), TerminalOutcome::FaultUb { detail: "empty".to_string() });
        assert!(!post2 && dig2.is_none());

        let slots = vec![vec![Some(1), None]];
        let (res3, dig3, post3) = run_fault("undefined", "slot", Some(2), Some(&slots), Some(1));
        assert_eq!(res3.unwrap(), TerminalOutcome::FaultUb { detail: "slot".to_string() });
        assert_eq!(dig3, Some(compute_boundary_mem_digest(&slots)));
        assert!(!post3);

        let (res4, _, _) = run_fault("undefined", "mismatch", Some(2), Some(&slots), Some(2));
        assert!(res4.unwrap_err().contains("fault_undefined"));
    }

    #[test]
    fn unsupported_fault_checks_exit_code_and_validates_slots_without_digest() {
        for bad in [Some(0), Some(2), None] {
            let (res, dig, post) = run_fault("unsupported", "rvalue", bad, None, None);
            let err = res.unwrap_err();
            assert!(err.contains("unsupported JSON") && err.contains("(expected 3)"), "{err}");
            assert!(dig.is_none() && !post);
        }

        let slots = vec![vec![Some(7)]];
        let (res, dig, post) = run_fault("unsupported", "unsupp", Some(3), Some(&slots), Some(1));
        assert_eq!(res.unwrap(), TerminalOutcome::CaptureRefused { reason: "unsupp".to_string() });
        assert!(dig.is_none() && !post);

        let (res2, _, _) = run_fault("unsupported", "bad_slots", Some(3), Some(&[]), Some(1));
        assert!(res2.unwrap_err().contains("fault_unsupported"));
    }

    #[test]
    fn unknown_or_empty_fault_kind_is_rejected() {
        for kind in ["internal", ""] {
            let (res, dig, post) = run_fault(kind, "msg", Some(2), None, None);
            let err = res.unwrap_err();
            assert!(err.contains("unknown fault kind") && err.contains(kind), "{err}");
            assert!(dig.is_none() && !post);
        }
    }
}
