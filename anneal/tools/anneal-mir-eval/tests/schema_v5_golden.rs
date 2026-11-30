// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verify Schema v5 decode, re-serialization, and evaluation parity against
//! the committed golden manifest in
//! `anneal/tools/anneal-mir-eval/tests/fixtures/schema_v5_golden.json` (pinned
//! by SHA-256 alongside the `anneal-rustc-capture-tests` fixture copy).

#[path = "schema_v5_golden/index_projection_and_metadata.rs"]
mod index_projection_and_metadata;

use anneal_mir_eval::{
    AllocByte, Allocation, CallerMemory, CaptureInput, EvalConfig, FaultKind, Mutability, Outcome,
    PtrVal, ScalarVal, TargetEndian, TerminalOut, Val, eval_body_by_identity,
    eval_body_with_caller_mem,
    ir::{IntWidth, Ty},
};
use serde_json::Value;

const GOLDEN_JSON: &str = include_str!("fixtures/schema_v5_golden.json");

// Keep in sync with `anneal/tests/rustc-capture/tests/schema_v5_golden.rs` and
// `anneal/tests/corpora/schema_v5_golden.json` until a follow-up CI
// configuration change mounts one shared fixture across both hermetic
// sandboxes.
const EXPECTED_SCHEMA_V5_GOLDEN_SHA256: &str =
    "056bf8b63b8f736d2d20f88ca9ea175446e5e36b9d4994b3a2bfe72d708acee0";

/// Minimal FIPS 180-4 SHA-256 helper for test-only fixture pinning without
/// adding crates to `anneal/tools/anneal-mir-eval/Cargo.toml`.
fn sha256_hex(msg: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut data = msg.to_vec();
    let bit_len = (msg.len() as u64).checked_mul(8).expect("message bit length");
    data.push(0x80);
    while data.len() % 64 != 56 {
        data.push(0);
    }
    data.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in data.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, &word) in chunk.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (slot, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(delta);
        }
    }
    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

#[test]
fn schema_v5_golden_round_trips_and_evaluates() {
    assert_eq!(sha256_hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(GOLDEN_JSON.as_bytes()),
        EXPECTED_SCHEMA_V5_GOLDEN_SHA256,
        "anneal/tools/anneal-mir-eval/tests/fixtures/schema_v5_golden.json digest changed; \
         update EXPECTED_SCHEMA_V5_GOLDEN_SHA256 and anneal/tests/corpora/schema_v5_golden.json \
         in lockstep"
    );

    let raw: Value =
        serde_json::from_str(GOLDEN_JSON).expect("parse committed schema_v5_golden.json");

    let CaptureInput::Manifest(manifest) =
        CaptureInput::from_json_str(GOLDEN_JSON).expect("decode schema_v5_golden.json")
    else {
        panic!("expected schema-v5 capture manifest");
    };
    assert_eq!(manifest.schema_version, 5);
    assert_eq!(manifest.program.mir_profile_version, 2);
    assert_eq!(manifest.program.entry_def_id, 0);
    assert_eq!(manifest.program.pointer_width_bits, manifest.configuration.pointer_bits);

    // Re-serialize the decoded `Manifest` and compare every field against the
    // committed capture JSON. Only the two evaluator-side `Program` metadata
    // fields synthesized by `anneal_mir_eval::ir::Program` (`entry_def_id` and
    // `pointer_width_bits`, already asserted above) are stripped before the
    // full structural comparison so any missing, renamed, or defaulted Schema
    // v5 field fails the test immediately.
    let mut round_tripped =
        serde_json::to_value(&*manifest).expect("re-serialize decoded Manifest");
    let prog = round_tripped
        .get_mut("program")
        .and_then(Value::as_object_mut)
        .expect("re-serialized manifest must contain `program` object");
    assert_eq!(prog.remove("entry_def_id"), Some(Value::from(0)));
    assert_eq!(
        prog.remove("pointer_width_bits"),
        Some(Value::from(manifest.configuration.pointer_bits))
    );
    assert_eq!(
        round_tripped, raw,
        "anneal-mir-eval Schema v5 decode/re-serialize drifted from \
         anneal/tools/anneal-mir-eval/tests/fixtures/schema_v5_golden.json"
    );

    // Exercise the decoded Schema v5 program through the concrete evaluator.
    let program = manifest.into_program();
    let tag_ty = match program.bodies[0].param_tys().expect("tag_add params")[0].clone() {
        Ty::Enum(enum_ty) => enum_ty,
        other => panic!("expected enum param 0 on tag_add, got {other:?}"),
    };
    let tag_zero = Val::EnumVal { ty: tag_ty.clone(), variant: 0 };
    let x = Val::Scalar(ScalarVal::new(IntWidth::I32, false, 41));
    let trace = eval_body_by_identity(&program, "rust-path-v1::tag_add", &[tag_zero, x], 1024)
        .expect("evaluate tag_add");
    assert_eq!(
        trace.outcome,
        Outcome::Returned(TerminalOut::Returned {
            ret: Val::OptionVal(Some(Box::new(Val::Scalar(ScalarVal::new(
                IntWidth::I32,
                false,
                82,
            ))))),
            caller_mem: CallerMemory::default(),
        })
    );

    let caller_mem = CallerMemory::default();
    let ptr = Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize });
    let ptr_idx = program
        .bodies
        .iter()
        .position(|b| b.identity == "rust-path-v1::ptr_add")
        .expect("locate ptr_add body");
    let ptr_trace = eval_body_with_caller_mem(
        &program,
        ptr_idx,
        &[ptr],
        caller_mem,
        1024,
        &EvalConfig::profile_v2(TargetEndian::Little),
    );
    // `p.add(1)` on a dangling null provenance pointer is UB in Profile v2.
    assert!(
        matches!(ptr_trace.outcome, Outcome::Fault(ref fault) if fault.kind == FaultKind::Undefined),
        "expected UB fault, got {:?}",
        ptr_trace.outcome
    );

    // `slice_byte` captures `[Deref, Index { local }]`, which decodes cleanly
    // in Schema v5 and fails closed as `Unsupported` at the chained-Deref
    // projection guard during evaluation. Single-element `ProjectionElem::Index`
    // refusal is tested separately below.
    let slice_idx = program
        .bodies
        .iter()
        .position(|b| b.identity == "rust-path-v1::slice_byte")
        .expect("locate slice_byte body");
    let slice_mem = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 1,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes: vec![AllocByte::Init { byte: 7, prov: None }],
            live: true,
        }],
    };
    let slice_arg = Val::SlicePtr {
        ptr: PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize },
        len: 1,
    };
    let slice_trace = eval_body_with_caller_mem(
        &program,
        slice_idx,
        &[slice_arg],
        slice_mem,
        1024,
        &EvalConfig::profile_v2(TargetEndian::Little),
    );
    assert!(
        matches!(
            slice_trace.outcome,
            Outcome::Fault(ref fault)
                if fault.kind == FaultKind::Unsupported
                    && fault.reason.contains("projection")
        ),
        "expected Unsupported projection fault for slice_byte, got {:?}",
        slice_trace.outcome
    );
}

#[test]
fn index_projection_single_element_fails_closed_as_unsupported() {
    index_projection_and_metadata::index_projection_single_element_fails_closed_as_unsupported();
}

#[test]
fn fake_ptr_metadata_local_rejects_index_projection_uses() {
    index_projection_and_metadata::fake_ptr_metadata_local_rejects_index_projection_uses();
}
