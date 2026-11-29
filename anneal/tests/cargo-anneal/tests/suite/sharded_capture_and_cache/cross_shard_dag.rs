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
//! The test's steps 5 through 7 live in `cache_and_prebuilt`.

use super::*;

mod cache_and_prebuilt;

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

    // 3. First full sharded verification (`XDG_CACHE_HOME` cold) with retained
    //    artifacts, then verify the live sharded receipt and retained tree
    //    via `cargo anneal inspect --verify-artifacts --unknown-fields=deny`.
    let artifacts_dir = work.join("retained-artifacts");
    let first_verify = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest_path.as_os_str(),
            OsStr::new("--proof-dir"),
            proof_dir.as_os_str(),
            OsStr::new("--shard-min-bodies"),
            OsStr::new("2"),
            OsStr::new("--shard-max-bodies"),
            OsStr::new("2"),
            OsStr::new("--verify-shard-plan"),
            plan_path.as_os_str(),
            OsStr::new("--artifacts"),
            artifacts_dir.as_os_str(),
        ]),
    )
    .env("XDG_CACHE_HOME", &cache_dir);
    let verify_run = run_verify_inv(&staged, &first_verify);
    let ok = expect_verified(&verify_run, "crate_verified", true);
    let shards_val = ok.shards.as_ref().expect("shards metadata in receipt");
    assert_eq!(shards_val["total_bodies"], json!(24), "{shards_val}");
    assert_eq!(shards_val["is_lean_module"], json!(true), "{shards_val}");
    assert!(ok.capture_shards_sha256.is_some());

    let first_receipt_path = work.join("first_receipt.json");
    fs::write(&first_receipt_path, &verify_run.process.stdout).unwrap();
    for fmt in ["human", "ledger", "markdown", "json"] {
        let inspect_out = Command::new(cli)
            .args([
                "inspect",
                first_receipt_path.to_str().unwrap(),
                "--verify-artifacts",
                artifacts_dir.to_str().unwrap(),
                "--require-exact-artifacts",
                "--unknown-fields",
                "deny",
                "--format",
                fmt,
                "--color",
                "never",
            ])
            .output()
            .expect("run cargo anneal inspect on sharded receipt");
        assert!(
            inspect_out.status.success(),
            "sharded inspect ({fmt}) failed: code={:?}\nstdout={}\nstderr={}",
            inspect_out.status.code(),
            String::from_utf8_lossy(&inspect_out.stdout),
            String::from_utf8_lossy(&inspect_out.stderr)
        );
    }
    // Tampering retained `generated/Proof/IdTree.lean` or
    // `capture/capture_shards.json` must fail `inspect --verify-artifacts`.
    let id_tree_path = artifacts_dir.join("generated/Proof/IdTree.lean");
    let orig_id_tree = fs::read(&id_tree_path).unwrap();
    fs::write(&id_tree_path, b"-- tampered\n").unwrap();
    let bad_id_tree = Command::new(cli)
        .args([
            "inspect",
            first_receipt_path.to_str().unwrap(),
            "--verify-artifacts",
            artifacts_dir.to_str().unwrap(),
            "--unknown-fields",
            "deny",
        ])
        .output()
        .expect("run inspect with tampered Proof.IdTree");
    assert_eq!(bad_id_tree.status.code(), Some(1));
    fs::write(&id_tree_path, &orig_id_tree).unwrap();

    let shards_json_path = artifacts_dir.join("capture/capture_shards.json");
    let orig_shards_json = fs::read(&shards_json_path).unwrap();
    fs::write(&shards_json_path, b"{\"tampered\":true}").unwrap();
    let bad_shards_json = Command::new(cli)
        .args([
            "inspect",
            first_receipt_path.to_str().unwrap(),
            "--verify-artifacts",
            artifacts_dir.to_str().unwrap(),
            "--unknown-fields",
            "deny",
        ])
        .output()
        .expect("run inspect with tampered capture_shards.json");
    assert_eq!(bad_shards_json.status.code(), Some(1));
    fs::write(&shards_json_path, &orig_shards_json).unwrap();

    let mut cache_before = BTreeMap::new();
    collect_oleans(&cache_dir, &mut cache_before);
    assert!(!cache_before.is_empty(), "expected target shards in OleanCache");

    // 4. Reject authored `Proof.IdTree` shadow when sharding is active.
    let authored_id_tree = proof_dir.join("Proof/IdTree.lean");
    fs::write(&authored_id_tree, "-- shadow\n").unwrap();
    let shadow_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest_path.as_os_str(),
            OsStr::new("--proof-dir"),
            proof_dir.as_os_str(),
            OsStr::new("--shard-min-bodies"),
            OsStr::new("2"),
            OsStr::new("--shard-max-bodies"),
            OsStr::new("2"),
        ]),
    )
    .env("XDG_CACHE_HOME", &cache_dir);
    let shadow_run = run_verify_inv(&staged, &shadow_inv);
    expect_failed(&shadow_run, 1, "unsupported", Some("proof"), "reserved proof module");
    fs::remove_file(&authored_id_tree).unwrap();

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
