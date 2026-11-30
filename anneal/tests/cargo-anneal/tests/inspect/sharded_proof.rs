// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--verify-artifacts` with a sharded proof ID tree and capture shards.

use super::*;

#[test]
fn verify_artifacts_supports_sharded_proof_id_tree_and_capture_shards_json() {
    let tmp = tempfile::tempdir().unwrap();
    let art_dir = tmp.path().join("artifacts");
    let (mut receipt, _, _, _, _) = sample_receipt_bundle(&art_dir);

    let shard0_lean = b"-- captured shard 0\n";
    let proof_shard0_lean = b"-- authored proof shard 0\n";
    let id_tree_lean = b"-- generated Proof.IdTree\n";
    let shard0_sha = sha256_hex(shard0_lean);
    let proof_shard0_sha = sha256_hex(proof_shard0_lean);
    let id_tree_sha = sha256_hex(id_tree_lean);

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
    let shards_bytes = serde_json::to_vec_pretty(&shards_manifest).unwrap();
    let shards_sha = sha256_hex(&shards_bytes);
    fs::write(art_dir.join("capture/capture_shards.json"), &shards_bytes).unwrap();

    receipt["capture_shards_sha256"] = json!(shards_sha);
    receipt["shards"] = shards_manifest.clone();
    let sources = receipt["audit"]["sources"].as_array_mut().unwrap();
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

    let receipt_bytes = serde_json::to_vec_pretty(&receipt).unwrap();
    fs::write(art_dir.join("result.json"), &receipt_bytes).unwrap();
    let receipt_path = tmp.path().join("sharded_receipt.json");
    fs::write(&receipt_path, &receipt_bytes).unwrap();

    // 1. Sharded receipt + retained artifacts pass strictly under
    //    `--unknown-fields=deny --verify-artifacts --require-exact-artifacts`.
    for fmt in ["human", "ledger", "markdown", "json"] {
        let out = run_inspect(
            &[
                receipt_path.to_str().unwrap(),
                "--verify-artifacts",
                art_dir.to_str().unwrap(),
                "--require-exact-artifacts",
                "--unknown-fields",
                "deny",
                "--format",
                fmt,
                "--color",
                "never",
            ],
            None,
        );
        assert_eq!(
            out.status.code(),
            Some(0),
            "sharded inspect ({fmt}) failed: stdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Tampering `generated/Proof/IdTree.lean` fails `--verify-artifacts`.
    fs::write(art_dir.join("generated/Proof/IdTree.lean"), b"-- tampered id tree\n").unwrap();
    let bad_id_tree = run_inspect(
        &[
            receipt_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--unknown-fields",
            "deny",
        ],
        None,
    );
    assert_eq!(bad_id_tree.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&bad_id_tree.stdout).contains("generated/Proof/IdTree.lean"),
        "{}",
        String::from_utf8_lossy(&bad_id_tree.stdout)
    );
    fs::write(art_dir.join("generated/Proof/IdTree.lean"), id_tree_lean).unwrap();

    // 3. Tampering `capture/capture_shards.json` fails `--verify-artifacts`.
    fs::write(art_dir.join("capture/capture_shards.json"), b"{\"tampered\":true}").unwrap();
    let bad_shards = run_inspect(
        &[
            receipt_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--unknown-fields",
            "deny",
        ],
        None,
    );
    assert_eq!(bad_shards.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&bad_shards.stdout).contains("capture/capture_shards.json"),
        "{}",
        String::from_utf8_lossy(&bad_shards.stdout)
    );

    // 4. Split-brain: `capture_shards_sha256` updated to match mutated disk
    //    `capture_shards.json` while receipt `shards` stays unchanged fails.
    let mut alt_manifest = shards_manifest.clone();
    alt_manifest["shards"][0]["ast_nodes"] = json!(999);
    let alt_bytes = serde_json::to_vec_pretty(&alt_manifest).unwrap();
    fs::write(art_dir.join("capture/capture_shards.json"), &alt_bytes).unwrap();
    let mut split_receipt = receipt.clone();
    split_receipt["capture_shards_sha256"] = json!(sha256_hex(&alt_bytes));
    let split_path = tmp.path().join("split_receipt.json");
    fs::write(&split_path, serde_json::to_vec_pretty(&split_receipt).unwrap()).unwrap();
    let split_out = run_inspect(
        &[
            split_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--unknown-fields",
            "deny",
        ],
        None,
    );
    assert_eq!(split_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&split_out.stdout).contains("differ from receipt `shards`"),
        "{}",
        String::from_utf8_lossy(&split_out.stdout)
    );
}

#[test]
fn sharded_outputs_tampering_and_manifest_binding_checks() {
    let tmp = tempfile::tempdir().unwrap();
    let art = tmp.path().join("art");
    let (mut base_r, _, _, _, _) = sample_receipt_bundle(&art);
    let (s0, p0, idt) = (b"-- s0\n", b"-- p0\n", b"-- idt\n");
    let (sh0, ph0, ih) = (sha256_hex(s0), sha256_hex(p0), sha256_hex(idt));
    for d in ["capture/Captured", "authored/Proof", "generated/Proof"] {
        fs::create_dir_all(art.join(d)).unwrap();
    }
    fs::write(art.join("capture/Captured/Shard_000.lean"), s0).unwrap();
    fs::write(art.join("authored/Proof/Shard_000.lean"), p0).unwrap();
    fs::write(art.join("generated/Proof/IdTree.lean"), idt).unwrap();
    let shards = json!({"schema_version": 1, "scope": "crate", "total_bodies": 1, "total_sccs": 1, "cyclic_sccs": 0, "total_shards": 1, "is_lean_module": true, "id_tree_sha256": ih, "shards": [{"shard_idx": 0, "capture_module": "Captured.Shard_000", "proof_module": "Proof.Shard_000", "capture_sha256": sh0, "num_bodies": 1, "ast_nodes": 5, "has_cycle": false, "oversized_scc": false, "scc_ids": [0], "callee_shards": [], "global_def_id_range": [0, 0], "identities": ["demo::zero"]}]});
    let sb = serde_json::to_vec(&shards).unwrap();
    let ss = sha256_hex(&sb);
    fs::write(art.join("capture/capture_shards.json"), &sb).unwrap();
    base_r["capture_shards_sha256"] = json!(ss);
    base_r["shards"] = shards;
    let srcs = base_r["audit"]["sources"].as_array_mut().unwrap();
    srcs.push(json!({"module": "Captured.Shard_000", "role": "capture", "sourceSha256": sh0}));
    srcs.push(json!({"module": "Proof.IdTree", "role": "proof", "sourceSha256": ih}));
    srcs.push(json!({"module": "Proof.Shard_000", "role": "proof", "sourceSha256": ph0}));
    let (rb, tp) = (serde_json::to_vec(&base_r).unwrap(), tmp.path().join("t.json"));
    fs::write(art.join("result.json"), &rb).unwrap();
    fs::write(&tp, &rb).unwrap();
    let (ts, ad) = (tp.to_str().unwrap(), art.to_str().unwrap());
    let base = [ts, "--verify-artifacts", ad, "--require-exact-artifacts"];
    let go = |f| {
        let mut a = base.to_vec();
        a.extend(["--format", f]);
        String::from_utf8(run_inspect(&a, None).stdout).unwrap()
    };
    let v: Value = serde_json::from_str(&go("json")).unwrap();
    assert!(v["status"] == "crate_verified" && v["receipt"]["capture_shards_sha256"] == ss);
    assert!(v["receipt"]["shards"]["id_tree_sha256"] == ih);
    assert!(v["artifact_verification"]["checked_files"] == 13);
    let (l, h, m) = (go("ledger"), go("human"), go("markdown"));
    assert!(l.contains(&format!("digest.capture_shards_sha256={ss}\n")));
    assert!(l.contains(&format!("counts.shards=1\nshards.id_tree_sha256={ih}\n")));
    assert!(h.contains(&ss[..12]) && h.contains(&format!("0 cyclic), id_tree={}", &ih[..12])));
    assert!(m.contains("| Capture Shards | `1` shard(s), `1` SCC(s) (`0` cyclic) |"));
    for (rel, bad, pat) in [
        ("capture/Captured/Shard_000.lean", true, "capture/Captured/Shard_000.lean` SHA-256"),
        ("authored/Proof/Shard_000.lean", true, "authored/Proof/Shard_000.lean` SHA-256"),
        ("generated/Proof/IdTree.lean", false, "generated/Proof/IdTree.lean` check failed"),
        ("capture/capture_shards.json", false, "capture/capture_shards.json` check failed"),
        ("result.json", true, "artifact `result.json` SHA-256 mismatch"),
    ] {
        let (p, orig) = (art.join(rel), fs::read(art.join(rel)).unwrap());
        if bad { fs::write(&p, b"x") } else { fs::remove_file(&p) }.unwrap();
        let o = run_inspect(&base, None);
        assert!(o.status.code() == Some(1) && String::from_utf8_lossy(&o.stdout).contains(pat));
        fs::write(&p, orig).unwrap();
    }
    let va = |f: &dyn Fn(&mut Value), pat: &str| {
        let mut r = base_r.clone();
        f(&mut r);
        fs::write(&tp, serde_json::to_vec(&r).unwrap()).unwrap();
        let o = run_inspect(&[ts, "--verify-artifacts", ad, "--unknown-fields", "deny"], None);
        let out = String::from_utf8_lossy(&o.stdout);
        assert!(o.status.code() == Some(1) && pat.split('|').all(|p| out.contains(p)));
    };
    let rm_k = |r: &mut Value, k: &str| drop(r.as_object_mut().unwrap().remove(k));
    let tr = |r: &mut Value| r["audit"]["sources"].as_array_mut().unwrap().truncate(5);
    va(&|r| rm_k(r, "capture_shards_sha256"), "without `capture_shards_sha256`|and `shards`");
    va(&|r| rm_k(r, "shards"), "`capture_shards_sha256` and `shards`");
    va(&|r| r["shards"]["is_lean_module"] = json!(false), "shards.is_lean_module");
    va(&|r| r["shards"]["scope"] = json!("unit"), "shards.scope `unit` disagrees");
    va(&|r| r["shards"]["total_shards"] = json!(2), "shards.total_shards (2) disagrees");
    va(&|r| r["shards"]["id_tree_sha256"] = json!("0".repeat(64)), "from `shards.id_tree_sha256`");
    va(&|r| r["shards"]["shards"][0]["capture_sha256"] = json!("0".repeat(64)), "capture_sha256");
    va(&|r| r["audit"]["sources"][6]["role"] = json!("capture"), "has role `capture`");
    va(&tr, "missing `Proof.IdTree`|missing `Captured.Shard_000`");
    va(&|r| r["shards"]["shards"][0]["global_def_id_range"] = json!([1, 1]), "global_def_id_range");
    va(&|r| r["shards"]["shards"][0]["callee_shards"] = json!([0]), "non-earlier shard 0");
    va(&|r| r["shards"]["cyclic_sccs"] = json!(2), "shards.cyclic_sccs (2) exceeds");
    fs::write(art.join("capture/capture_shards.json"), b"{bad").unwrap();
    va(&|r| r["capture_shards_sha256"] = json!(sha256_hex(b"{bad")), "not valid strict JSON");
    fs::remove_file(art.join("generated/Proof/IdTree.lean")).unwrap();
    fs::remove_file(art.join("capture/Captured/Shard_000.lean")).unwrap();
    va(&tr, "IdTree.lean|Shard_000.lean");
    base_r["shards"]["extra"] = json!(1);
    fs::write(&tp, serde_json::to_vec(&base_r).unwrap()).unwrap();
    let eo = run_inspect(&[ts, "--unknown-fields", "deny"], None);
    assert!(eo.status.code() == Some(2) && String::from_utf8_lossy(&eo.stderr).contains("/shards"));
}
