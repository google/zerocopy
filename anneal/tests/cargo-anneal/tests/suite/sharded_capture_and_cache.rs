// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cyclic Tarjan SCC sharding, cross-shard DAG imports, `Proof.IdTree`, and
//! incremental `OleanCache` end-to-end verification.

use std::{
    collections::BTreeMap,
    ffi::OsStr,
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_testkit::{Invocation, assertions::assert_outcome_exit};
use serde_json::{Value, json};

use crate::helpers::{
    expect_failed, expect_verified, lean_module_source, new_workspace, run_verify_inv,
    verify_invocation, with_host_cargo_env, workspace_tools,
};

mod cross_shard_dag;
#[path = "sharded_capture_and_cache/shard_proof.rs"]
mod shard_proof;
#[path = "sharded_capture_and_cache/transparent_unsharded.rs"]
mod transparent_unsharded;

use self::shard_proof::render_shard_proof;

struct NodeProof {
    tree_expr: String,
    bodies_eq: String,
    size_val: usize,
    size_eq: String,
    wf_proof: String,
    uniq_proof: String,
    ver_proof: String,
}

fn build_balanced_root_node(slice: &[&Value]) -> NodeProof {
    if slice.len() == 1 {
        let s_idx = slice[0]["shard_idx"].as_u64().unwrap() as usize;
        let count = slice[0]["num_bodies"].as_u64().unwrap() as usize;
        return NodeProof {
            tree_expr: format!("Proof.Shard_{s_idx:03}.shardTree"),
            bodies_eq: format!("Proof.Shard_{s_idx:03}.shardBodies_eq"),
            size_val: count,
            size_eq: format!("Proof.Shard_{s_idx:03}.shardSize"),
            wf_proof: format!("Proof.Shard_{s_idx:03}.shardWf"),
            uniq_proof: format!("Proof.Shard_{s_idx:03}.shardUniq"),
            ver_proof: format!("Proof.Shard_{s_idx:03}.shardVerified"),
        };
    }
    let mid = slice.len() / 2;
    let l = build_balanced_root_node(&slice[..mid]);
    let r = build_balanced_root_node(&slice[mid..]);
    let half = l.size_val;
    NodeProof {
        tree_expr: format!("(.branch {half} {} {})", l.tree_expr, r.tree_expr),
        bodies_eq: format!(
            "(BinChunkTree.toList_branch {half} {} {} {} {})",
            l.tree_expr, r.tree_expr, l.bodies_eq, r.bodies_eq
        ),
        size_val: l.size_val + r.size_val,
        size_eq: format!(
            "(BinChunkTree.size_branch {half} {} {} {} {} rfl)",
            l.tree_expr, r.tree_expr, l.size_eq, r.size_eq
        ),
        wf_proof: format!(
            "(BinChunkTree.wf_branch (by rw [{}]) {} {})",
            l.size_eq, l.wf_proof, r.wf_proof
        ),
        uniq_proof: format!(
            "(BinChunkTree.allIdx_branch rfl {} {})",
            l.uniq_proof, r.uniq_proof
        ),
        ver_proof: format!("(And.intro {} {})", l.ver_proof, r.ver_proof),
    }
}

fn collect_oleans(dir: &Path, out: &mut BTreeMap<PathBuf, std::time::SystemTime>) {
    if let Ok(entries) = fs::read_dir(dir) {
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_dir() {
                collect_oleans(&p, out);
            } else if p.extension().is_some_and(|e| e == "olean") {
                out.insert(p, entry.metadata().unwrap().modified().unwrap());
            }
        }
    }
}

#[test]
fn build_balanced_root_node_handles_single_even_odd_and_power_of_two_trees() {
    let mk = |idx: usize, bodies: usize| json!({ "shard_idx": idx, "num_bodies": bodies });
    let s0 = mk(0, 3);
    let s1 = mk(1, 5);
    let s2 = mk(2, 7);
    let s3 = mk(3, 2);

    let leaf = build_balanced_root_node(&[&s0]);
    assert_eq!(leaf.tree_expr, "Proof.Shard_000.shardTree");
    assert_eq!(leaf.bodies_eq, "Proof.Shard_000.shardBodies_eq");
    assert_eq!(leaf.size_val, 3);
    assert_eq!(leaf.size_eq, "Proof.Shard_000.shardSize");
    assert_eq!(leaf.wf_proof, "Proof.Shard_000.shardWf");
    assert_eq!(leaf.uniq_proof, "Proof.Shard_000.shardUniq");
    assert_eq!(leaf.ver_proof, "Proof.Shard_000.shardVerified");

    let even = build_balanced_root_node(&[&s0, &s1]);
    assert_eq!(even.size_val, 8);
    assert_eq!(even.tree_expr, "(.branch 3 Proof.Shard_000.shardTree Proof.Shard_001.shardTree)");
    assert_eq!(
        even.bodies_eq,
        "(BinChunkTree.toList_branch 3 Proof.Shard_000.shardTree Proof.Shard_001.shardTree Proof.Shard_000.shardBodies_eq Proof.Shard_001.shardBodies_eq)"
    );
    assert_eq!(
        even.size_eq,
        "(BinChunkTree.size_branch 3 Proof.Shard_000.shardTree Proof.Shard_001.shardTree Proof.Shard_000.shardSize Proof.Shard_001.shardSize rfl)"
    );
    assert_eq!(
        even.wf_proof,
        "(BinChunkTree.wf_branch (by rw [Proof.Shard_000.shardSize]) Proof.Shard_000.shardWf Proof.Shard_001.shardWf)"
    );
    assert_eq!(
        even.uniq_proof,
        "(BinChunkTree.allIdx_branch rfl Proof.Shard_000.shardUniq Proof.Shard_001.shardUniq)"
    );
    assert_eq!(
        even.ver_proof,
        "(And.intro Proof.Shard_000.shardVerified Proof.Shard_001.shardVerified)"
    );

    let odd = build_balanced_root_node(&[&s0, &s1, &s2]);
    assert_eq!(odd.size_val, 15);
    assert_eq!(
        odd.tree_expr,
        "(.branch 3 Proof.Shard_000.shardTree (.branch 5 Proof.Shard_001.shardTree Proof.Shard_002.shardTree))"
    );

    let pow2 = build_balanced_root_node(&[&s0, &s1, &s2, &s3]);
    assert_eq!(pow2.size_val, 17);
    assert_eq!(
        pow2.tree_expr,
        "(.branch 8 (.branch 3 Proof.Shard_000.shardTree Proof.Shard_001.shardTree) (.branch 7 Proof.Shard_002.shardTree Proof.Shard_003.shardTree))"
    );
}

#[test]
fn collect_oleans_discovers_nested_oleans_and_ignores_non_oleans_or_missing_dirs() {
    let tmp = tempfile::tempdir().unwrap();
    let missing = tmp.path().join("does_not_exist");
    let mut missing_out = BTreeMap::new();
    collect_oleans(&missing, &mut missing_out);
    assert!(missing_out.is_empty());

    let empty_dir = tmp.path().join("empty");
    fs::create_dir_all(&empty_dir).unwrap();
    let mut empty_out = BTreeMap::new();
    collect_oleans(&empty_dir, &mut empty_out);
    assert!(empty_out.is_empty());

    let root = tmp.path().join("cache");
    let nested = root.join("a/b");
    fs::create_dir_all(&nested).unwrap();
    let z = root.join("z.olean");
    let c = nested.join("c.olean");
    let a = root.join("a.olean");
    for p in [&z, &c, &a] {
        fs::write(p, b"olean").unwrap();
    }
    fs::write(root.join("ignore.lean"), b"-- lean").unwrap();
    fs::write(nested.join("ignore.olean.tmp"), b"tmp").unwrap();
    fs::write(root.join("no_ext"), b"raw").unwrap();
    fs::create_dir_all(root.join("dir_named.olean")).unwrap();

    let mut found = BTreeMap::new();
    collect_oleans(&root, &mut found);
    let keys: Vec<PathBuf> = found.keys().cloned().collect();
    assert_eq!(keys, vec![c, a, z]);
}
