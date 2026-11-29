// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Library inventory reconciliation, discarded alternates, and metadata
//! conflict tests.

use super::fixture::target_library_inventory_case;

#[test]
fn rejects_reached_library_name_missing_from_inventory() {
    target_library_inventory_case(
        "AAAAMissingInventory",
        "missing",
        Some("uninventoried target library dependency TargetInventoryWitness.logical"),
    );
}

#[test]
fn rejects_discarded_and_selected_library_proof_bodies() {
    for module in ["AAAAAlternate", "ZZZZAlternate"] {
        target_library_inventory_case(
            module,
            "bad",
            Some("alternate pinned theorem proof check List.drop.eq_def"),
        );
    }
}

#[test]
fn checks_alternate_only_dependencies_and_accepts_valid_proofs() {
    target_library_inventory_case("AAAAAlternate", "extra-axiom", Some("unapproved axiom"));
    target_library_inventory_case(
        "AAAAAlternate",
        "source-edge",
        Some("installed library List.drop.eq_def references target source Proof.verify"),
    );
    target_library_inventory_case("AAAAAlternate", "valid", None);
}

/// An IR-only reexport cannot replace the earlier foundation origin. Rejecting
/// this control would mistake harmless metadata for a missing library body.
#[test]
fn accepts_ir_extra_name_for_existing_foundation_declaration() {
    target_library_inventory_case("ZZZZFoundationExtra", "foundation-extra", None);
}

/// This is an importer-refusal control, not an importer-reachable false-proof
/// exploit. The direct helper regression in the parent module tests Anneal's
/// own invariant.
#[test]
fn pinned_importer_rejects_equal_body_metadata_conflicts() {
    for mode in ["metadata-all", "metadata-levels"] {
        target_library_inventory_case(
            "AAAAAlternate",
            mode,
            Some("environment already contains 'List.drop.eq_def'"),
        );
    }
}
