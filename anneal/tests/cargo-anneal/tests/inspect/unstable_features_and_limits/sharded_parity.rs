// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sharded retained-artifact parity checks for `--max-receipt-bytes`.

use super::*;

pub(super) fn assert_sharded_artifact_parity(root: &Path, clean: &Value) {
    let shard0_lean = b"-- captured shard 0\n";
    let proof_shard0_lean = b"-- authored proof shard 0\n";
    let id_tree_lean = b"-- generated Proof.IdTree\n";
    let shard0_sha = sha256_hex(shard0_lean);
    let proof_shard0_sha = sha256_hex(proof_shard0_lean);
    let id_tree_sha = sha256_hex(id_tree_lean);
    let art_dir = root.join("artifacts");
    fs::create_dir_all(art_dir.join("capture/Captured")).unwrap();
    fs::create_dir_all(art_dir.join("authored/Proof")).unwrap();
    fs::create_dir_all(art_dir.join("generated/Proof")).unwrap();
    fs::write(art_dir.join("capture/Captured/Shard_000.lean"), shard0_lean).unwrap();
    fs::write(art_dir.join("authored/Proof/Shard_000.lean"), proof_shard0_lean).unwrap();
    fs::write(art_dir.join("generated/Proof/IdTree.lean"), id_tree_lean).unwrap();

    let shards_manifest = json!({
        "schema_version": 1,
        "scope": "crate",
        "total_bodies": 1,
        "total_sccs": 1,
        "cyclic_sccs": 0,
        "total_shards": 1,
        "is_lean_module": true,
        "id_tree_sha256": id_tree_sha,
        "shards": [{
            "shard_idx": 0,
            "capture_module": "Captured.Shard_000",
            "proof_module": "Proof.Shard_000",
            "capture_sha256": shard0_sha,
            "num_bodies": 1,
            "ast_nodes": 5,
            "has_cycle": false,
            "oversized_scc": false,
            "scc_ids": [0],
            "callee_shards": [],
            "global_def_id_range": [0, 0],
            "identities": ["rust-path-v1::zero"]
        }]
    });
    let mut padded_shards = vec![b' '; 16384];
    padded_shards.extend_from_slice(&serde_json::to_vec_pretty(&shards_manifest).unwrap());
    fs::write(art_dir.join("capture/capture_shards.json"), &padded_shards).unwrap();

    let mut stage_sharded = clean.clone();
    stage_sharded.as_object_mut().unwrap().remove("artifacts");
    stage_sharded["capture_shards_sha256"] = json!(sha256_hex(&padded_shards));
    stage_sharded["shards"] = shards_manifest;
    let sources = stage_sharded["audit"]["sources"].as_array_mut().unwrap();
    sources.push(json!({
        "module": "Captured.Shard_000",
        "role": "capture",
        "sourceSha256": shard0_sha
    }));
    sources.push(json!({
        "module": "Proof.IdTree",
        "role": "proof",
        "sourceSha256": id_tree_sha
    }));
    sources.push(json!({
        "module": "Proof.Shard_000",
        "role": "proof",
        "sourceSha256": proof_shard0_sha
    }));
    let mut padded_sharded_retained = vec![b' '; 16384];
    padded_sharded_retained.extend_from_slice(&serde_json::to_vec_pretty(&stage_sharded).unwrap());
    fs::write(art_dir.join("result.json"), &padded_sharded_retained).unwrap();

    let mut compact_stdout = stage_sharded;
    compact_stdout["artifacts"] = json!(art_dir.to_str().unwrap());
    let compact_stdout_bytes = serde_json::to_vec(&compact_stdout).unwrap();
    assert!(compact_stdout_bytes.len() < 8192, "compact len={}", compact_stdout_bytes.len());
    assert!(padded_shards.len() > 8192 && padded_sharded_retained.len() > 8192);
    let compact_stdout_path = root.join("compact_stdout.json");
    fs::write(&compact_stdout_path, &compact_stdout_bytes).unwrap();
    let retained_parity_ok = run_inspect(
        &[
            compact_stdout_path.to_str().unwrap(),
            "--max-receipt-bytes",
            "8192",
            "--unknown-fields",
            "deny",
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--require-exact-artifacts",
            "--check",
        ],
        None,
    );
    assert_eq!(
        retained_parity_ok.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&retained_parity_ok.stdout),
        String::from_utf8_lossy(&retained_parity_ok.stderr)
    );
}
