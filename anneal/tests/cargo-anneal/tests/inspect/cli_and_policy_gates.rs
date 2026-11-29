// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `inspect` argument handling, strict JSON errors, and policy gates.

#[path = "cli_and_policy_gates/cli_errors_and_rendering.rs"]
mod cli_errors_and_rendering;
#[path = "cli_and_policy_gates/replay_and_invariants.rs"]
mod replay_and_invariants;

#[test]
fn cli_help_argument_conflicts_and_strict_json_errors() {
    cli_errors_and_rendering::cli_help_argument_conflicts_and_strict_json_errors();
}

#[test]
fn policy_gates_cross_checks_unknown_fields_and_sanitization() {
    let tmp = tempfile::tempdir().unwrap();
    cli_errors_and_rendering::strict_gates_extensions_sanitization_and_ledger(tmp.path());
    replay_and_invariants::envelope_replay_and_model_relation(tmp.path());
}
