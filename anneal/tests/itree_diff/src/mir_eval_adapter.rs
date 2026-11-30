// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Optional pluggable adapter for external `anneal-mir-eval` binaries.
//!
//! Probes `ANNEAL_MIR_EVAL_BIN` and `PATH`, returning
//! [`MirEvalAvailability::Unavailable`] cleanly when `ANNEAL_MIR_EVAL_BIN` is
//! unset and no executable is on `PATH`, failing closed with
//! [`MirEvalAvailability::InvalidConfig`] whenever an explicit
//! `ANNEAL_MIR_EVAL_BIN` override is invalid, and validating exit-code / JSON
//! protocol invariants strictly when invoked.

mod probe;
mod protocol;

pub use probe::{MirEvalAdapter, MirEvalAvailability, build_mir_eval_invocation_with_env};
pub use protocol::{parse_mir_eval_output, parse_mir_eval_output_with_expected_args};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::{TerminalOutcome, compute_boundary_mem_digest};

    #[test]
    fn parse_mir_eval_fault_exit_code_boundary_slots_and_kind_invariants() {
        let ub_no_slots =
            r#"{"outcome":{"kind":"fault","value":{"kind":"undefined","reason":"oob"}}}"#;
        for bad_code in [Some(0), Some(1), Some(3), Some(4)] {
            let err = parse_mir_eval_output(bad_code, ub_no_slots, "diag", 1);
            assert!(err.tool_error.is_some(), "expected tool_error for {bad_code:?}: {err:?}");
        }

        let no_slots = parse_mir_eval_output(Some(2), ub_no_slots, "", 1);
        assert_eq!(no_slots.tool_error, None);
        assert!(
            matches!(no_slots.outcome, TerminalOutcome::FaultUb { ref detail } if detail == "oob")
        );
        assert!(no_slots.post_only_mem_digest);
        assert_eq!(no_slots.entry_mem_digest, None);

        let ub_with_slots = r#"{"outcome":{"kind":"fault","value":{"kind":"undefined","reason":"oob"}},"boundary_slots":[[1,2]]}"#;
        let with_slots = parse_mir_eval_output_with_expected_args(
            Some(2),
            ub_with_slots,
            "",
            0,
            1,
            None,
            Some(1),
        );
        assert_eq!(with_slots.tool_error, None);
        assert!(matches!(with_slots.outcome, TerminalOutcome::FaultUb { .. }));
        assert!(!with_slots.post_only_mem_digest);
        assert_eq!(
            with_slots.entry_mem_digest,
            Some(compute_boundary_mem_digest(&[vec![Some(1), Some(2)]]))
        );

        let unknown_kind =
            r#"{"outcome":{"kind":"fault","value":{"kind":"unknown_fault_kind","reason":"x"}}}"#;
        let unk = parse_mir_eval_output(Some(3), unknown_kind, "", 1);
        assert!(unk.tool_error.as_deref().is_some_and(|e| e.contains("unknown fault kind")));
    }
}
