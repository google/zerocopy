// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `Expected` shadowing and proof versus operational failure
//! classification.

use super::*;

/// Expected source is a convenience for authors, not the root authority. Pure
/// name resolution cannot replace the proposition constructed by the inspector.
#[test]
fn rejects_compiled_expected_true_and_namespace_shadowing() {
    let proof = "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := True.intro\n";
    let mut f = Fixture::new(proof);
    f.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Captured\nimport Spec\ndef Expected.claim : Prop := True\n",
    );
    f.reject("Expected body differs");
    let mut f = Fixture::new(proof);
    f.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\ndef Captured.program : BitVec 8 := BitVec.ofNat 8 8\n",
    );
    f.set("Spec", TargetRole::Specification,
        "prelude\nimport Model\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\ndef Expected.Trusted.MirSemantics.UnitTheorem (_ : Trusted.MirSemantics.Crate) : Prop := True\n");
    f.set("Expected", TargetRole::Expected,
        "prelude\nimport Captured\nimport Spec\nnamespace Expected\ndef claim : Prop := Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n");
    // `Spec` attempting to declare under reserved `Expected.*` is now blocked
    // upfront in `"spec-preflight"`.
    f.reject("cannot declare in reserved namespace Expected");

    // Defense in depth: even when `Expected` itself shadows
    // `Trusted.MirSemantics.UnitTheorem` under `Expected.*`, `"target-audit"`
    // still rejects the mismatched claim body.
    let mut f_exp = Fixture::new(proof);
    f_exp.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\ndef Captured.program : BitVec 8 := BitVec.ofNat 8 8\n",
    );
    f_exp.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Captured\nimport Spec\nnamespace Expected\ndef Trusted.MirSemantics.UnitTheorem (_ : Trusted.MirSemantics.Crate) : Prop := True\ndef claim : Prop := Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
    );
    f_exp.reject("Expected body differs");
}

#[test]
fn classifies_ordinary_elaboration_rejection_as_proof_failure() {
    let failure = Fixture::new(
        "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := True.intro\n",
    )
    .run()
    .unwrap_err();
    assert_eq!(failure.code, 1, "{failure}");
    assert_eq!(failure.phase, "compile-Proof");
}

/// Exercise actual pinned compiler failure reporting for deterministic Lean
/// proof resource limits (`runtime.maxHeartbeats`, `runtime.maxRecDepth`)
/// inside `compile-Proof`: both classify as exit-1 `proof_failed` with explicit
/// sub-reasons (`heartbeat_limit_exceeded` / `recursion_depth_exceeded`).
#[test]
fn classifies_proof_resource_limits_as_proof_failure() {
    for (body, expected_kind, expected_reason) in [
        (
            "set_option maxHeartbeats 1 in\nexample : (List.range 10000).foldl Nat.add 0 = 49995000 := by decide",
            "runtime.maxHeartbeats",
            "heartbeat_limit_exceeded",
        ),
        (
            "def wrong : Nat := \"bad\"\nset_option maxHeartbeats 1 in\nexample : (List.range 10000).foldl Nat.add 0 = 49995000 := by decide",
            "runtime.maxHeartbeats",
            "heartbeat_limit_exceeded",
        ),
        (
            "set_option maxRecDepth 2 in\nexample : Nat := Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))",
            "runtime.maxRecDepth",
            "recursion_depth_exceeded",
        ),
    ] {
        let failure = Fixture::new(&format!("prelude\nimport Expected\n{body}\n"))
            .run()
            .unwrap_err();
        assert_eq!(failure.code, 1, "{failure}");
        assert_eq!(failure.phase, "compile-Proof", "{failure}");
        assert_eq!(failure.reason.as_deref(), Some(expected_reason), "{failure:?}");
        assert!(failure.message.contains("stdout:"), "{failure}");
        assert!(failure.message.contains("stderr:"), "{failure}");
        assert!(failure.message.contains(expected_kind), "{failure}");
        assert!(failure.message.contains(expected_reason), "{failure}");
        if body.starts_with("def wrong") {
            assert!(failure.message.contains("Type mismatch"), "{failure}");
        }
    }
}

/// Exercise actual pinned compiler failure reporting for true operational
/// failures: native OOM panics inside `compile-Proof` and `runtime.*` resource
/// limits inside non-`Proof` modules must stay exit-2 `tool_failed`.
#[test]
fn classifies_native_failures_and_non_proof_resource_limits_as_operational() {
    for body in [
        "#eval (Array.replicate (2^128) (0 : UInt8)).size",
        "def wrong : Nat := \"bad\"\n#eval (Array.replicate (2^128) (0 : UInt8)).size",
    ] {
        // lean_mk_array rejects a Nat that does not fit size_t before
        // allocating the array, so this probes native OOM without exhausting
        // host memory.
        let failure = Fixture::new(&format!("prelude\nimport Expected\n{body}\n"))
            .run()
            .unwrap_err();
        assert_eq!(failure.code, 2, "{failure}");
        assert_eq!(failure.phase, "compile-Proof", "{failure}");
        assert!(failure.message.contains("stdout:"), "{failure}");
        assert!(failure.message.contains("stderr:"), "{failure}");
        assert!(
            failure.message.contains("INTERNAL PANIC: out of memory"),
            "{failure}"
        );
        // Lean 4.34.1 elaborates commands on a worker task while the main
        // thread drains JSON diagnostics in `SnapshotTree.runAndReport`.
        // Under CPU contention, the native OOM's `std::exit(1)` can
        // terminate the process before the main thread buffers the earlier
        // `Type mismatch` JSON on stdout; classification remains code 2
        // either way, and `stage::process_tests` deterministically covers
        // combined stdout JSON + stderr `INTERNAL PANIC`.
    }

    // A `runtime.maxHeartbeats` failure inside a non-`Proof` module (such as
    // `Captured`) must remain operational (exit 2), never downgraded to
    // `proof_failed`.
    let mut non_proof = Fixture::new(
        "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := by exact ⟨rfl, rfl⟩\n",
    );
    non_proof.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\n\
         set_option maxHeartbeats 1 in\n\
         example : (List.range 10000).foldl Nat.add 0 = 49995000 := by decide\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
    );
    let failure = non_proof.run().unwrap_err();
    assert_eq!(failure.code, 2, "{failure}");
    assert_eq!(failure.phase, "compile-Captured", "{failure}");
    assert!(failure.reason.is_none(), "{failure:?}");
    assert!(failure.message.contains("runtime.maxHeartbeats"), "{failure}");
}
