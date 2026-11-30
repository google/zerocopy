// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end CLI tests for the `anneal-mir-eval` binary across `list`, `eval`,
//! and `probe` subcommands and exit codes (`0`, `1`, `2`, `3`).
//!
//! This file holds the shared helpers, submodule declarations, and thin
//! root `#[test]` wrappers. The modules under `cli/` hold the test bodies.

#![forbid(unsafe_code)]

use std::{fs, process::Command};

use anneal_mir_eval::{
    Counterexample, EvalConfig, Outcome, Program, TerminalOut, eval_body_with_config,
    trace_location,
};

#[path = "cli/args_and_fault_locations.rs"]
mod args_and_fault_locations;
#[path = "cli/list_eval_and_probe.rs"]
mod list_eval_and_probe;
#[path = "cli/manifest_v5.rs"]
mod manifest_v5;
#[path = "cli/probe_exit_codes.rs"]
mod probe_exit_codes;
#[path = "cli/profile_v2.rs"]
mod profile_v2;
#[path = "cli/zerocopy_captures.rs"]
mod zerocopy_captures;

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-mir-eval")
}

fn fixture_program_json() -> &'static str {
    r#"{
        "scope": { "kind": "selected_unit", "roots": ["demo::add", "demo::div"] },
        "pointer_width_bits": 64,
        "mir_profile_version": 1,
        "bodies": [
            {
                "arg_count": 2,
                "is_unsafe": false,
                "identity": "rust-path-v1::demo::add",
                "local_tys": [
                    { "kind": "int", "width": "i32", "signed": false },
                    { "kind": "int", "width": "i32", "signed": false },
                    { "kind": "int", "width": "i32", "signed": false }
                ],
                "blocks": [{
                    "statements": [{
                        "kind": "assign",
                        "local": 0,
                        "value": {
                            "kind": "binary",
                            "op": "add",
                            "left": { "kind": "copy", "local": 1 },
                            "right": { "kind": "copy", "local": 2 }
                        }
                    }],
                    "terminator": { "kind": "ret" }
                }]
            },
            {
                "arg_count": 2,
                "is_unsafe": false,
                "identity": "rust-path-v1::demo::div",
                "local_tys": [
                    { "kind": "int", "width": "i32", "signed": false },
                    { "kind": "int", "width": "i32", "signed": false },
                    { "kind": "int", "width": "i32", "signed": false }
                ],
                "blocks": [{
                    "statements": [{
                        "kind": "assign",
                        "local": 0,
                        "value": {
                            "kind": "binary",
                            "op": "div",
                            "left": { "kind": "copy", "local": 1 },
                            "right": { "kind": "copy", "local": 2 }
                        }
                    }],
                    "terminator": { "kind": "ret" }
                }]
            },
            {
                "arg_count": 0,
                "is_unsafe": false,
                "identity": "rust-path-v1::demo::unmodeled",
                "local_tys": [{ "kind": "unit" }],
                "blocks": [{
                    "statements": [{ "kind": "unsupported" }],
                    "terminator": { "kind": "ret" }
                }]
            }
        ]
    }"#
}

#[test]
fn cli_list_eval_probe_and_exit_codes() {
    list_eval_and_probe::cli_list_eval_probe_and_exit_codes();
}

#[test]
fn cli_signed_hex_range_and_unit_arg_type_checks() {
    args_and_fault_locations::cli_signed_hex_range_and_unit_arg_type_checks();
}

#[test]
fn cli_eval_and_probe_emit_structured_fault_locations() {
    args_and_fault_locations::cli_eval_and_probe_emit_structured_fault_locations();
}
