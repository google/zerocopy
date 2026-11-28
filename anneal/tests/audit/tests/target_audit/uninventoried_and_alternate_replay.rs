// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Uninventoried libraries, extra source helpers, and `sorry`-allowing
//! alternate proofs during replay.

use super::*;

#[path = "uninventoried_and_alternate_replay/sorry_alternates.rs"]
mod sorry_alternates;
#[path = "uninventoried_and_alternate_replay/uninventoried_helpers.rs"]
mod uninventoried_helpers;

/// Verifies `targetAudit` admission guards on uninventoried library and
/// source `extraConstNames` declarations using never-reached theorems so
/// downstream reach-time checks cannot mask regressions.
#[test]
fn target_audit_rejects_uninventoried_library_and_source_extra_helpers() {
    uninventoried_helpers::rejects_source_uninventoried_library();
    uninventoried_helpers::rejects_proof_uninventoried_libraries();
    uninventoried_helpers::rejects_source_extra_const_helper();
    uninventoried_helpers::rejects_reversed_extra_name_collisions();
}

/// Under `--allow-sorry-in-proof`, a `.source .proof` alternate body
/// referencing `sorryAx`:
/// 1. still enqueues non-`sorryAx` dependencies into `phase2Roots` (rejecting
///    unapproved axioms and tampered helpers fail-closed);
/// 2. still undergoes fresh kernel typechecking via `checkAlternateProofs`
///    (and `phase2Roots` replay when `idx == 0` across two `Proof` modules),
///    rejecting ill-typed `sorryAx`-bearing alternate proof bodies fail-closed;
/// 3. passes when the `sorryAx`-bearing alternate proof body is well-typed,
///    recording the theorem in `sorryDeclarations`.
#[test]
fn target_audit_allow_sorry_alternate_keeps_non_sorry_deps_in_phase2() {
    sorry_alternates::rejects_unapproved_axiom_dependency();
    sorry_alternates::rejects_tampered_helper_dependency();
    sorry_alternates::rejects_ill_typed_alternate();
    sorry_alternates::rejects_ill_typed_first_proof_module_alternate();
    sorry_alternates::accepts_well_typed_alternate();
    sorry_alternates::rejects_alternate_over_sorry_free_phase1_constant();
}
