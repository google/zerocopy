// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Real `v4.35.0` comparator runs on the scalar target: the default dual
//! kernels, paranoid quorum, ill-typed exports, and adversarial proofs.

use super::*;

#[path = "scalar_and_adversarial_proofs/adversarial_proofs.rs"]
mod adversarial_proofs;
#[path = "scalar_and_adversarial_proofs/ill_typed_export.rs"]
mod ill_typed_export;
#[path = "scalar_and_adversarial_proofs/scalar_dual_kernels.rs"]
mod scalar_dual_kernels;

#[test]
fn scalar_ndjson_comparator_default_dual_kernels_and_paranoid_quorum() {
    scalar_dual_kernels::run_scalar_default_dual_kernels_and_paranoid_quorum();
}

/// Every kernel the comparator route relies on (`nanoda_bin` and `con-ron`
/// by default, plus `con-leche` and `lean4lean` under `--paranoid-quorum`)
/// rejects an ill-typed export in its configured invocation and accepts the
/// well-typed export it came from, so no kernel can be a no-op.
#[test]
fn ndjson_kernels_reject_ill_typed_proof_export() {
    ill_typed_export::run_ndjson_kernels_reject_ill_typed_proof_export();
}

#[test]
fn scalar_ndjson_comparator_rejects_adversarial_proofs() {
    adversarial_proofs::run_scalar_ndjson_comparator_rejects_adversarial_proofs();
}

/// Pinned admission also runs every target through the comparator, so the
/// `opaque` stub and `partial def` that in-process `.olean` replay accepts
/// are rejected on the default pinned path too.
#[test]
fn pinned_ndjson_comparator_rejects_adversarial_proofs() {
    adversarial_proofs::run_pinned_ndjson_comparator_rejects_adversarial_proofs();
}
