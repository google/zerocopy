// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Library inventory reconciliation, discarded proof bodies, and kernel
//! result channels.

use super::*;

#[path = "library_inventory/fixture.rs"]
mod fixture;
#[path = "library_inventory/reconciliation.rs"]
mod reconciliation;

/// The importer rejects conflicting duplicate metadata before inventory policy
/// runs. Probe the actual staged helper directly so that prerequisite cannot
/// mask an early-return regression. Appending a unit probe leaves the inspected
/// implementation intact and adds no inspector mode or production API.
#[test]
fn reconciles_equal_theorem_bodies_before_discarding_inventory_metadata() {
    let fixture = Fixture::new(PROOF);
    let mut checker = fixture.checker();
    let inspector = checker.tool_admission().unwrap().inspector.clone();
    let mut source = fs::read_to_string(inspector).unwrap();
    source.push_str(
        r#"

#eval do
  let original : Lean.TheoremVal := {
    name := `MetadataWitness, levelParams := [], type := Lean.mkConst `True,
    value := Lean.mkConst `True.intro, all := [`MetadataWitness] }
  let stored := Lean.ConstantInfo.thmInfo original
  let unchanged ← TrustedBoundary.inventoryAlternates stored stored
  unless unchanged.isEmpty do throw <| IO.userError "identical theorem produced alternates"
  let changedProof := Lean.Expr.letE `h original.type original.value (.bvar 0) false
  let alternate := Lean.ConstantInfo.thmInfo { original with value := changedProof }
  let proofs ← TrustedBoundary.inventoryAlternates stored alternate
  unless proofs.size == 2 && proofs[0]!.value? true == stored.value? true &&
      proofs[1]!.value? true == alternate.value? true do
    throw <| IO.userError "different pinned proofs were not both retained"
  let deps ← TrustedBoundary.declarationEdges (.thmInfo {
    original with all := original.all ++ [`UnapprovedMetadataDependency] })
  unless deps.contains `UnapprovedMetadataDependency do
    throw <| IO.userError "metadata witness does not add a dependency edge"
  let mut accepted : Array String := #[]
  for (label, changed) in #[
      ("all", { original with all := original.all ++ [`UnapprovedMetadataDependency] }),
      ("levelParams", { original with levelParams := [`u] })] do
    let ci := Lean.ConstantInfo.thmInfo changed
    unless stored.type == ci.type && stored.value? true == ci.value? true do
      throw <| IO.userError "metadata fixture also changed the theorem expression"
    for (a, b) in #[(stored, ci), (ci, stored)] do
      let rejected ← try
        let _ ← TrustedBoundary.inventoryAlternates a b
        pure false
      catch error =>
        unless error.toString.startsWith "policy:inconsistent theorem metadata" do
          throw error
        pure true
      unless rejected do accepted := accepted.push label
  unless accepted.isEmpty do
    throw <| IO.userError s!"equal-body metadata was accepted: {accepted}"
"#,
    );
    let probe = checker.stage().join("TheoremMetadata.lean");
    fs::write(&probe, source).unwrap();
    checker
        .process(
            "theorem-metadata-unit",
            &[probe.to_string_lossy().into_owned()],
        )
        .unwrap();
}

/// Exercise typed result handling without a resource race or large allocation.
/// Existing invalid-proof fixtures separately exercise actual kernel/replay
/// exceptions through the inspector protocol.
#[test]
fn kernel_result_channels_preserve_success_mismatch_and_operational_error() {
    let fixture = Fixture::new(PROOF);
    let mut checker = fixture.checker();
    let inspector = checker.tool_admission().unwrap().inspector.clone();
    let mut source = fs::read_to_string(inspector).unwrap();
    source.push_str(
        r#"

#eval do
  TrustedBoundary.requireKernelEquality "success" "mismatch" (.ok true)
  let policy ← try
    TrustedBoundary.requireKernelEquality "false" "mismatch" (.ok false)
    pure false
  catch error => pure (error.toString == "policy:mismatch")
  unless policy do throw <| IO.userError "completed false equality lost policy status"
  let operational ← try
    TrustedBoundary.requireKernelEquality "resource" "mismatch" (.error .excessiveMemory)
    pure false
  catch error => pure (error.toString.startsWith "kernel operation failed (resource):")
  unless operational do throw <| IO.userError "kernel exception lost operational status"
  let value ← TrustedBoundary.kernelResult "value" (α := Nat) (.ok 7)
  unless value == 7 do throw <| IO.userError "kernel success value changed"
"#,
    );
    let probe = checker.stage().join("KernelResultChannels.lean");
    fs::write(&probe, source).unwrap();
    checker
        .process(
            "kernel-result-channels",
            &[probe.to_string_lossy().into_owned()],
        )
        .unwrap();
}
