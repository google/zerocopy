// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Envelope invariants, multi-kernel replay, and model-system relation gates.

use super::super::*;

pub(super) fn envelope_replay_and_model_relation(tmp: &Path) {
    // Envelope invariant violation: replayedDeclarations == 0 exits 1.
    let (mut zero_decls, ..) = sample_receipt_bundle(&tmp.join("art_zero_decls"));
    zero_decls["audit"]["replayedDeclarations"] = json!(0);
    let zero_decls_path = tmp.join("zero_decls.json");
    fs::write(&zero_decls_path, serde_json::to_vec(&zero_decls).unwrap()).unwrap();
    assert_eq!(run_inspect(&[zero_decls_path.to_str().unwrap()], None).status.code(), Some(1));

    // Multi-kernel replay policy fails closed on 0 passing kernels even under
    // bare default `--check`, and on blank/duplicate kernel names.
    let (mut empty_kernels, ..) = sample_receipt_bundle(&tmp.join("art_empty_k"));
    let empty_audit = empty_kernels["audit"].as_object_mut().unwrap();
    empty_audit.remove("auditMode");
    empty_audit.remove("kernelsSkipped");
    empty_audit.remove("paranoidQuorum");
    empty_audit.insert("kernelsPassed".into(), json!([]));
    let empty_k_path = tmp.join("empty_k.json");
    fs::write(&empty_k_path, serde_json::to_vec(&empty_kernels).unwrap()).unwrap();
    assert_eq!(run_inspect(&[empty_k_path.to_str().unwrap()], None).status.code(), Some(1));
    assert_eq!(
        run_inspect(&[empty_k_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(0)
    );
    assert_eq!(
        run_inspect(&[empty_k_path.to_str().unwrap(), "--require-kernel-replay", "1"], None)
            .status
            .code(),
        Some(1)
    );

    let (mut skipped_only, ..) = sample_receipt_bundle(&tmp.join("art_skip_k"));
    let skip_audit = skipped_only["audit"].as_object_mut().unwrap();
    skip_audit.remove("kernelsPassed");
    skip_audit.insert("auditMode".into(), json!("strict"));
    skip_audit.insert("kernelsSkipped".into(), json!(["lean4"]));
    let skip_k_path = tmp.join("skip_k.json");
    fs::write(&skip_k_path, serde_json::to_vec(&skipped_only).unwrap()).unwrap();
    assert_eq!(run_inspect(&[skip_k_path.to_str().unwrap()], None).status.code(), Some(1));
    assert_eq!(
        run_inspect(&[skip_k_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(0)
    );
    assert_eq!(
        run_inspect(&[skip_k_path.to_str().unwrap(), "--require-kernel-replay", "1"], None)
            .status
            .code(),
        Some(1)
    );

    // `embedding` must not license `general_hyper`.
    let (mut bad_emb, ..) = sample_receipt_bundle(&tmp.join("art_bad_emb"));
    bad_emb["model_system_relation"] = json!({
        "kind": "embedding",
        "direction": "bidirectional",
        "licensed_claim_shapes": ["general_hyper"]
    });
    let bad_emb_path = tmp.join("bad_emb.json");
    fs::write(&bad_emb_path, serde_json::to_vec(&bad_emb).unwrap()).unwrap();
    let bad_emb_out = run_inspect(&[bad_emb_path.to_str().unwrap(), "--passive"], None);
    assert_eq!(bad_emb_out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad_emb_out.stdout).contains("general_hyper"));

    let (mut blank_kernels, ..) = sample_receipt_bundle(&tmp.join("art_blank_k"));
    blank_kernels["audit"]["kernelsPassed"] = json!(["", " "]);
    let blank_k_path = tmp.join("blank_k.json");
    fs::write(&blank_k_path, serde_json::to_vec(&blank_kernels).unwrap()).unwrap();
    assert_eq!(
        run_inspect(&[blank_k_path.to_str().unwrap(), "--require-kernel-replay", "2"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(
        run_inspect(&[blank_k_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(1)
    );

    let (mut dup_kernels, ..) = sample_receipt_bundle(&tmp.join("art_dup_k"));
    dup_kernels["audit"]["kernelsPassed"] = json!(["lean4", " lean4 "]);
    let dup_k_path = tmp.join("dup_k.json");
    fs::write(&dup_k_path, serde_json::to_vec(&dup_kernels).unwrap()).unwrap();
    assert_eq!(
        run_inspect(&[dup_k_path.to_str().unwrap(), "--require-kernel-replay", "2"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(
        run_inspect(&[dup_k_path.to_str().unwrap(), "--require-kernel-replay", "1"], None)
            .status
            .code(),
        Some(0)
    );
}
