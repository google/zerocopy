// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Terminal outcomes and boundary-slot digests and validation.

use super::*;

/// Canonical terminal outcome of an execution authority.
///
/// On terminating runs (`Returned`, `Unwound`, `Aborted`), `mem_digest` is the
/// 64-character SHA-256 hex digest of `boundary_slots` (the entry argument
/// byte encodings followed by the post-execution terminal boundary slot:
/// `[0x10, ...ret_bytes]` on `Returned`, `[0x20]` on `Unwound`, or `[0x30]` on
/// `Aborted`; for value-only single-body `anneal-mir-eval` runs whose JSON
/// omits `boundary_slots`, `mir_eval_adapter` hashes the post-execution
/// terminal slot parsed strictly from `mir_eval`'s own JSON output).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum TerminalOutcome {
    /// Normal return with boundary value and SHA-256 entry+post-state digest.
    Returned { ret: TraceVal, mem_digest: String },
    /// Unwound via panic propagation out of the root frame.
    Unwound { mem_digest: String },
    /// Aborted immediately via `std::process::abort()` / scheduled abort.
    Aborted { mem_digest: String },
    /// Reached deterministic step-fuel limit without terminating or faulting.
    Diverged { fuel: u64 },
    /// Detected Undefined Behavior (`FaultKind.undefined` or Miri UB).
    FaultUb { detail: String },
    /// Capture or strict single-body evaluator conservatively refused / faulted
    /// `.unsupported` on an unmodeled MIR feature.
    CaptureRefused { reason: String },
}

impl TerminalOutcome {
    pub fn is_accepting(&self) -> bool {
        matches!(
            self,
            Self::Returned { .. }
                | Self::Unwound { .. }
                | Self::Aborted { .. }
                | Self::Diverged { .. }
        )
    }

    pub fn kind_tag(&self) -> &'static str {
        match self {
            Self::Returned { .. } => "returned",
            Self::Unwound { .. } => "unwound",
            Self::Aborted { .. } => "aborted",
            Self::Diverged { .. } => "diverged",
            Self::FaultUb { .. } => "fault_ub",
            Self::CaptureRefused { .. } => "capture_refused",
        }
    }

    pub fn semantically_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (
                Self::Returned { ret: r1, mem_digest: m1 },
                Self::Returned { ret: r2, mem_digest: m2 },
            ) => r1.semantically_eq(r2) && m1 == m2,
            (Self::Unwound { mem_digest: m1 }, Self::Unwound { mem_digest: m2 }) => m1 == m2,
            (Self::Aborted { mem_digest: m1 }, Self::Aborted { mem_digest: m2 }) => m1 == m2,
            (Self::Diverged { fuel: f1 }, Self::Diverged { fuel: f2 }) => f1 == f2,
            (Self::FaultUb { detail: d1 }, Self::FaultUb { detail: d2 }) => {
                ub_fault_causes_compatible(d1, d2)
            }
            (Self::CaptureRefused { .. }, Self::CaptureRefused { .. }) => true,
            _ => false,
        }
    }

    /// Post-execution terminal boundary slot (`[0x10, ...ret_bytes]` on
    /// `Returned`, `[0x20]` on `Unwound`, `[0x30]` on `Aborted`).
    pub fn post_state_slot(&self) -> Option<Vec<Option<u8>>> {
        match self {
            Self::Returned { ret, .. } => {
                let rb = ret.encode_boundary_bytes();
                let mut slot = Vec::with_capacity(1 + rb.len());
                slot.push(Some(0x10));
                slot.extend(rb);
                Some(slot)
            }
            Self::Unwound { .. } => Some(vec![Some(0x20)]),
            Self::Aborted { .. } => Some(vec![Some(0x30)]),
            Self::Diverged { .. } | Self::FaultUb { .. } | Self::CaptureRefused { .. } => None,
        }
    }

    /// Compare `self` (full entry+post-state authority) against `other`
    /// (value-only `anneal-mir-eval` authority whose JSON omitted entry
    /// `boundary_slots`, so `other.mem_digest` hashes only its post-state).
    pub fn semantically_eq_post_only(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Returned { ret: r1, .. }, Self::Returned { ret: r2, mem_digest: m2 }) => {
                let expected = self
                    .post_state_slot()
                    .map(|s| compute_boundary_mem_digest(&[s]))
                    .unwrap_or_default();
                r1.semantically_eq(r2) && &expected == m2
            }
            (Self::Unwound { .. }, Self::Unwound { mem_digest: m2 })
            | (Self::Aborted { .. }, Self::Aborted { mem_digest: m2 }) => {
                let expected = self
                    .post_state_slot()
                    .map(|s| compute_boundary_mem_digest(&[s]))
                    .unwrap_or_default();
                &expected == m2
            }
            _ => self.semantically_eq(other),
        }
    }
}

/// Compute a canonical 64-character SHA-256 hex digest over observed boundary
/// byte slots (`Some(byte)` vs `None` padding).
pub fn compute_boundary_mem_digest(slots: &[Vec<Option<u8>>]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"anneal-itree-boundary-mem-v1:");
    hasher.update((slots.len() as u64).to_le_bytes());
    for slot in slots {
        hasher.update((slot.len() as u64).to_le_bytes());
        for b in slot {
            match b {
                Some(v) => {
                    hasher.update([1u8, *v]);
                }
                None => {
                    hasher.update([0u8, 0u8]);
                }
            }
        }
    }
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

/// Validate that terminating authority trace payloads carry the mandatory
/// post-execution terminal boundary slot (`[0x10, ...ret_bytes]` for
/// `"returned"`, `[0x20]` for `"unwound"`, `[0x30]` for `"aborted"`).
pub fn validate_terminal_boundary_slots(
    authority: &str,
    outcome_kind: &str,
    boundary_slots: &[Vec<Option<u8>>],
) -> Result<(), String> {
    validate_boundary_slots_for_outcome(authority, outcome_kind, None, None, boundary_slots)
}

/// Validate complete `boundary_slots` framing, including entry-argument slot
/// count (when `expected_entry_slots` is known) and exact post-return byte
/// parity against `parsed_ret` on `"returned"`.
pub fn validate_boundary_slots_for_outcome(
    authority: &str,
    outcome_kind: &str,
    parsed_ret: Option<&TraceVal>,
    expected_entry_slots: Option<usize>,
    boundary_slots: &[Vec<Option<u8>>],
) -> Result<(), String> {
    let check_total_slots = |expected_total: usize| -> Result<(), String> {
        if boundary_slots.len() != expected_total {
            return Err(format!(
                "{authority} `{outcome_kind}` trace boundary_slots count mismatch: expected {expected_total}, got {}",
                boundary_slots.len()
            ));
        }
        Ok(())
    };

    match outcome_kind {
        "returned" => {
            if let Some(n) = expected_entry_slots {
                check_total_slots(n + 1)?;
            }
            match (boundary_slots.last(), parsed_ret) {
                (Some(last), Some(ret)) => {
                    let expected_last: Vec<Option<u8>> =
                        std::iter::once(Some(0x10)).chain(ret.encode_boundary_bytes()).collect();
                    if last != &expected_last {
                        return Err(format!(
                            "{authority} `returned` trace post-return boundary slot mismatch: expected {expected_last:?}, got {last:?}"
                        ));
                    }
                    Ok(())
                }
                (Some(last), None) if last.first() == Some(&Some(0x10)) => Ok(()),
                (other, _) => Err(format!(
                    "{authority} `returned` trace missing post-return boundary slot tag 0x10 (last={other:?})"
                )),
            }
        }
        "unwound" => {
            if let Some(n) = expected_entry_slots {
                check_total_slots(n + 1)?;
            }
            match boundary_slots.last() {
                Some(last) if last.as_slice() == [Some(0x20)] => Ok(()),
                other => Err(format!(
                    "{authority} `unwound` trace missing post-unwind boundary slot [0x20] (last={other:?})"
                )),
            }
        }
        "aborted" => {
            if let Some(n) = expected_entry_slots {
                check_total_slots(n + 1)?;
            }
            match boundary_slots.last() {
                Some(last) if last.as_slice() == [Some(0x30)] => Ok(()),
                other => Err(format!(
                    "{authority} `aborted` trace missing post-abort boundary slot [0x30] (last={other:?})"
                )),
            }
        }
        "pre_entry" | "fault_ub" | "fault_undefined" | "fault_unsupported" | "diverged"
        | "init_unsupported" => {
            if let Some(n) = expected_entry_slots {
                check_total_slots(n)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}
