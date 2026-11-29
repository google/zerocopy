// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Specification preflight parse-tree round trips and negative guards.

#[path = "spec_preflight_parse_tree/command_vectors.rs"]
mod command_vectors;
#[path = "spec_preflight_parse_tree/round_trip_probe.rs"]
mod round_trip_probe;
#[path = "spec_preflight_parse_tree/term_vectors.rs"]
mod term_vectors;
#[path = "spec_preflight_parse_tree/wire_guards.rs"]
mod wire_guards;

/// Live parse-tree round-trip verification against the pinned Lean parser plus
/// comprehensive negative tests for `"spec-preflight"` covering commands,
/// modifiers, lexical scopes, attributes, deriving, `set_option`, tactics, and
/// term/quotation guards.
#[test]
fn spec_preflight_parse_tree_round_trip_and_negative_guards() {
    // 1. Live parse-tree round-trip probe + exhaustive negative-vector
    //    check against the real `TrustedBoundary.parseAndInspectSpecCommands`
    //    on one loaded `Init` + `Std` parser environment (fast in CI).
    let spec_base = "def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n";
    let vectors: Vec<(&str, &str, &str)> =
        command_vectors::vectors().iter().chain(term_vectors::vectors()).copied().collect();

    round_trip_probe::run(spec_base, &vectors);
    wire_guards::run(spec_base, &vectors);
}
