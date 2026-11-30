// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The cyclic sharded crate: cross-shard DAG identities, the ID tree, and
//! the incremental cache.
//!
//! The test's steps 3 and 4 live in `first_verify_and_inspect`, and steps 5
//! through 7 live in `cache_and_prebuilt`.

use super::*;

mod cache_and_prebuilt;
mod first_verify_and_inspect;

#[test]
fn sharded_cyclic_crate_verifies_cross_shard_dag_id_tree_and_incremental_cache() {
    let tools = workspace_tools();
    let cli = tools.cli.as_deref().expect("workspace cli binary");
    let capture = tools.capture.as_deref().expect("workspace capture binary");

    let mut rust_src = String::from(
        "pub unsafe fn cycle_a(ok: bool) -> ! {\n\
             if ok { loop {} } else { unsafe { cycle_b(ok) } }\n\
         }\n\
         pub unsafe fn cycle_b(ok: bool) -> ! {\n\
             if ok { loop {} } else { unsafe { cycle_a(ok) } }\n\
         }\n\
         pub unsafe fn top_caller(ok: bool) -> u64 {\n\
             if ok { 1 } else { unsafe { cycle_a(false) } }\n\
         }\n",
    );
    for idx in 0..21usize {
        let _ = writeln!(rust_src, "pub fn leaf_{idx:02}() -> u64 {{ 0 }}");
    }

    let staged = new_workspace("anneal-sharded-cyclic-").stage().unwrap();
    let work = staged.work_dir();
    let crate_dir = work.join("crate");
    let proof_dir = work.join("proof");
    // The per-user cache lives outside the working directory (`work`), since
    // step 5 also names it as an explicit cache root, which must not overlap
    // the checkout.
    let cache_dir = staged.root_dir().join("olean-cache");
    let plan_path = work.join("anneal-shards.json");
    let manifest_path = crate_dir.join("Cargo.toml");

    fs::create_dir_all(crate_dir.join("src")).unwrap();
    fs::write(
        &manifest_path,
        "[package]\nname = \"sharded_cyclic\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(crate_dir.join("src/lib.rs"), &rust_src).unwrap();

    // 1. Generate static-DAG `anneal-shards.json` plan with max_bodies=2.
    let plan_inv = with_host_cargo_env(
        &staged,
        Invocation::new(
            cli,
            &["shard-plan", "--shard-min-bodies", "2", "--shard-max-bodies", "2", "--write"],
        )
        .arg(&plan_path)
        .arg("--manifest-path")
        .arg(&manifest_path)
        .arg("--capture")
        .arg(capture)
        .arg("--sysroot")
        .arg(&tools.sysroot),
    );
    let plan_run = staged.exec(&plan_inv).unwrap();
    assert_outcome_exit(&plan_run.process, 0).unwrap();
    let plan: Value = serde_json::from_slice(&fs::read(&plan_path).unwrap()).unwrap();
    assert_eq!(plan["sharded"], json!(true), "{plan}");
    assert_eq!(plan["total_bodies"], json!(24), "{plan}");
    let shards = plan["shards"].as_array().unwrap();
    assert!(shards.len() >= 10, "expected >=10 shards for max_bodies=2: {plan}");

    let cycle_shard = shards
        .iter()
        .find(|s| {
            s["identities"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v.as_str().unwrap().ends_with("::cycle_a"))
        })
        .expect("cycle_a shard must exist");
    let cycle_idx = cycle_shard["shard_idx"].as_u64().unwrap() as usize;
    assert_eq!(cycle_shard["has_cycle"], json!(true), "{cycle_shard}");
    assert_eq!(cycle_shard["num_bodies"], json!(2), "{cycle_shard}");
    assert!(
        cycle_shard["identities"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str().unwrap().ends_with("::cycle_b")),
        "cycle_a and cycle_b must share one cyclic SCC shard: {cycle_shard}"
    );

    let caller_shard = shards
        .iter()
        .find(|s| {
            s["identities"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v.as_str().unwrap().ends_with("::top_caller"))
        })
        .expect("top_caller shard must exist");
    let caller_idx = caller_shard["shard_idx"].as_u64().unwrap() as usize;
    assert!(
        caller_idx > cycle_idx,
        "top_caller shard {caller_idx} must follow cycle shard {cycle_idx}: {plan}"
    );
    assert!(
        caller_shard["callee_shards"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_u64() == Some(cycle_idx as u64)),
        "top_caller shard must list cycle shard {cycle_idx} in callee_shards: {caller_shard}"
    );

    // 2. Author `Spec.lean`, `Proof/Shard_*.lean`, and root `Proof.lean`.
    fs::create_dir_all(proof_dir.join("Proof")).unwrap();
    fs::write(
        proof_dir.join("Spec.lean"),
        lean_module_source(
            "public import Trusted.MirSemantics",
            concat!(
                "@[expose] public section\n\n",
                "namespace Spec\n",
                "open Trusted.MirAst Trusted.MirSemantics\n\n",
                "def cycleAId : String := \"rust-path-v1::cycle_a\"\n",
                "def cycleBId : String := \"rust-path-v1::cycle_b\"\n",
                "def topId : String := \"rust-path-v1::top_caller\"\n\n",
                "def safetyPre (id : String) (args : List Val) : Prop :=\n",
                "  (id = cycleAId ∨ id = cycleBId ∨ id = topId) ∧ args = [.bool true]\n\n",
                "def specs : Specs where\n",
                "  safety := safetyPre\n",
                "  property := fun p => p.bodies.length = 24\n",
                "end Spec\n\n",
                "end",
            ),
        ),
    )
    .unwrap();

    let mut leaf_00_shard = None;
    for shard in shards {
        let s_idx = shard["shard_idx"].as_u64().unwrap() as usize;
        if shard["identities"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str().unwrap().ends_with("::leaf_00"))
        {
            leaf_00_shard = Some(shard.clone());
        }
        fs::write(
            proof_dir.join(format!("Proof/Shard_{s_idx:03}.lean")),
            render_shard_proof(shard, cycle_idx, caller_idx, 0),
        )
        .unwrap();
    }
    let leaf_00_shard = leaf_00_shard.expect("leaf_00 shard must exist");
    let leaf_00_idx = leaf_00_shard["shard_idx"].as_u64().unwrap() as usize;

    let shard_refs: Vec<&Value> = shards.iter().collect();
    let root_node = build_balanced_root_node(&shard_refs);
    let mut root_imports =
        String::from("public import Expected\nimport Anneal.SccSharding\nimport Proof.IdTree");
    for s_idx in 0..shards.len() {
        let _ = write!(root_imports, "\nimport Proof.Shard_{s_idx:03}");
    }
    let root_body = format!(
        concat!(
            "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics Anneal.SccSharding\n",
            "private def rootTree : BinChunkTree Body := {tree}\n",
            "private theorem bodies_eq : Captured.program.bodies = BinChunkTree.toList rootTree :=\n",
            "  {beq}\n",
            "private theorem root_size : BinChunkTree.size rootTree = 24 :=\n",
            "  {seq}\n",
            "private theorem tree_wf : BinChunkTree.wf rootTree = true :=\n",
            "  {wf}\n",
            "private theorem tree_uniq :\n",
            "    BinChunkTree.allIdx (checkBodyIdentityAt Proof.IdTree.idDecisionTree) rootTree 0 = true :=\n",
            "  {uniq}\n",
            "public theorem verify : Expected.claim := by\n",
            "  have hLen : Captured.program.bodies.length = 24 := by\n",
            "    rw [bodies_eq, BinChunkTree.toList_length, root_size]\n",
            "  have hEntry : Nat.blt Captured.program.entryDefId (BinChunkTree.size rootTree) = true := by\n",
            "    rw [root_size]; rfl\n",
            "  have hPos : Nat.blt 0 (BinChunkTree.size rootTree) = true := by\n",
            "    rw [root_size]; rfl\n",
            "  exact crateTheorem_of_shardedTree Proof.IdTree.idDecisionTree\n",
            "    rfl bodies_eq rfl rfl tree_wf hEntry hPos tree_uniq\n",
            "    {ver} hLen\n",
            "end Proof",
        ),
        tree = root_node.tree_expr,
        beq = root_node.bodies_eq,
        seq = root_node.size_eq,
        wf = root_node.wf_proof,
        uniq = root_node.uniq_proof,
        ver = root_node.ver_proof,
    );
    fs::write(proof_dir.join("Proof.lean"), lean_module_source(&root_imports, &root_body)).unwrap();

    let (first_receipt_path, cache_before) =
        first_verify_and_inspect::run_first_sharded_verify_and_inspect_checks(
            first_verify_and_inspect::Steps {
                staged: &staged,
                cli,
                work,
                proof_dir: &proof_dir,
                cache_dir: &cache_dir,
                plan_path: &plan_path,
                manifest_path: &manifest_path,
            },
        );

    cache_and_prebuilt::checks_incremental_cache_and_prebuilt_bundles(cache_and_prebuilt::Steps {
        staged,
        cli,
        crate_dir,
        proof_dir,
        cache_dir,
        plan_path,
        manifest_path,
        first_receipt_path,
        cycle_idx,
        caller_idx,
        leaf_00_idx,
        leaf_00_shard,
        rust_src,
        cache_before,
    });
}
