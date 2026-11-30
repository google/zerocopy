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

fn make_sharded(root: &Path) -> (Value, Value) {
    let (clean, ..) = sample_receipt_bundle(&root.join("art"));
    let (h1, h2, h3) = ("1".repeat(64), "2".repeat(64), "3".repeat(64));
    let mk_s = |idx: u64, deps: Vec<u64>, name: &str| {
        json!({
            "shard_idx": idx, "capture_module": format!("Captured.Shard_{idx:03}"),
            "proof_module": format!("Proof.Shard_{idx:03}"), "capture_sha256": h2,
            "num_bodies": 1, "ast_nodes": 4, "has_cycle": false, "oversized_scc": false,
            "scc_ids": [idx], "callee_shards": deps, "global_def_id_range": [idx, idx],
            "identities": [name]
        })
    };
    let mut sh = clean.clone();
    sh["capture_shards_sha256"] = json!(h1);
    sh["shards"] = json!({
        "schema_version": 1, "scope": "crate", "total_bodies": 2, "total_sccs": 2,
        "cyclic_sccs": 0, "total_shards": 2, "is_lean_module": true, "id_tree_sha256": h3,
        "shards": [mk_s(0, vec![], "rust-path-v1::zero"), mk_s(1, vec![0], "rust-path-v1::one")]
    });
    let src = sh["audit"]["sources"].as_array_mut().unwrap();
    src.push(json!({"module": "Proof.IdTree", "role": "proof", "sourceSha256": h3}));
    for m in ["Captured.Shard_000", "Captured.Shard_001"] {
        src.push(json!({"module": m, "role": "capture", "sourceSha256": h2}));
    }
    (clean, sh)
}

fn chk_sh(dir: &Path, name: &str, v: &Value, args: &[&str], rc: i32, pat: &str) -> Output {
    let p = dir.join(name);
    fs::write(&p, serde_json::to_vec(v).unwrap()).unwrap();
    let mut a = vec![p.to_str().unwrap()];
    a.extend_from_slice(args);
    let o = run_inspect(&a, None);
    assert_eq!(o.status.code(), Some(rc), "{name}: {o:?}");
    let all =
        format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    assert!(all.contains(pat), "{name} missing {pat}: {all}");
    o
}

#[test]
fn sharded_manifest_counts_scopes_and_pairing_invariants() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, (_, sh)) = (tmp.path(), make_sharded(tmp.path()));
    chk_sh(d, "ok.json", &sh, &[], 0, "crate_verified");

    let run = |f: &dyn Fn(&mut Value), pat| {
        let mut v = sh.clone();
        f(&mut v);
        chk_sh(d, "m.json", &v, &["--passive"], 1, pat);
    };
    run(&|v| drop(v.as_object_mut().unwrap().remove("shards")), "capture_shards_sha256");
    run(&|v| drop(v.as_object_mut().unwrap().remove("capture_shards_sha256")), "must either both");
    run(&|v| v["shards"]["scope"] = json!("unit"), "disagrees with scope.kind");
    run(&|v| v["shards"]["schema_version"] = json!(2), "unsupported shards.schema_version");
    run(&|v| v["shards"]["is_lean_module"] = json!(false), "must be true");
    run(&|v| v["shards"]["total_shards"] = json!(1), "disagrees with shards array length");
    run(&|v| v["shards"]["total_sccs"] = json!(3), "invalid for total_bodies");
    run(&|v| v["shards"]["cyclic_sccs"] = json!(3), "exceeds shards.total_sccs");
    run(&|v| v["selected"][0]["body_index"] = json!(2), "out of range");
    let sel3: Vec<_> =
        (0..3).map(|i| json!({"def_id":i+1,"path":format!("d::{i}"),"body_index":0})).collect();
    run(&|v| v["selected"] = json!(sel3), "smaller than selected");
}

#[test]
fn sharded_entry_order_modules_ranges_callees_and_identities() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, (_, sh)) = (tmp.path(), make_sharded(tmp.path()));
    let run = |f: &dyn Fn(&mut Value), rc, pat| {
        let mut v = sh.clone();
        f(&mut v);
        chk_sh(d, "e.json", &v, &["--passive"], rc, pat);
    };
    let s = |v: &mut Value, i: usize, k: &str, x| v["shards"]["shards"][i][k] = x;
    run(&|v| s(v, 1, "shard_idx", json!(0)), 1, "out of order");
    run(&|v| s(v, 0, "capture_module", json!("Wrong")), 1, "Captured.Shard_000");
    run(&|v| s(v, 0, "proof_module", json!("Wrong")), 1, "Proof.Shard_000");
    run(&|v| s(v, 0, "num_bodies", json!(2)), 1, "identities length");
    run(&|v| s(v, 1, "identities", json!(["rust-path-v1::zero"])), 1, "duplicate identity");
    run(&|v| s(v, 0, "scc_ids", json!([])), 1, "scc_ids count");
    run(&|v| s(v, 0, "scc_ids", json!([9])), 1, "out-of-range scc_id");
    run(&|v| s(v, 1, "scc_ids", json!([0])), 1, "duplicates scc_id");
    let mut ov = sh.clone();
    s(&mut ov, 0, "oversized_scc", json!(true));
    s(&mut ov, 0, "scc_ids", json!([0, 1]));
    s(&mut ov, 0, "num_bodies", json!(2));
    chk_sh(d, "ov.json", &ov, &["--passive"], 1, "oversized_scc");
    run(&|v| s(v, 1, "callee_shards", json!([1])), 1, "non-earlier shard");
    run(&|v| s(v, 1, "callee_shards", json!([0, 0])), 1, "strictly sorted");
    run(&|v| s(v, 0, "global_def_id_range", json!([0, 5])), 1, "expected range");
    run(&|v| s(v, 0, "global_def_id_range", json!([0])), 2, "length 2");
    run(&|v| v["shards"]["cyclic_sccs"] = json!(1), 1, "cyclic shard capacities");
    run(&|v| s(v, 1, "scc_ids", json!([0])), 1, "distinct scc_id");
}

#[test]
fn sharded_audit_sources_render_and_diff_parity() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, (clean, sh)) = (tmp.path(), make_sharded(tmp.path()));
    let run = |f: &dyn Fn(&mut Value), pat| {
        let mut v = sh.clone();
        f(&mut v);
        chk_sh(d, "a.json", &v, &["--passive"], 1, pat);
    };
    let ed = |v: &mut Value, m: &str, k: &str, val: Value| {
        let arr = v["audit"]["sources"].as_array_mut().unwrap();
        arr.iter_mut().find(|x| x["module"] == m).unwrap()[k] = val;
    };
    let rm = |v: &mut Value, m: &str| {
        v["audit"]["sources"].as_array_mut().unwrap().retain(|x| x["module"] != m)
    };
    run(&|v| rm(v, "Proof.IdTree"), "missing `Proof.IdTree`");
    run(&|v| ed(v, "Proof.IdTree", "role", json!("capture")), "expected `proof`");
    run(&|v| ed(v, "Proof.IdTree", "sourceSha256", json!("0".repeat(64))), "shards.id_tree_sha256");
    run(&|v| rm(v, "Captured.Shard_000"), "missing `Captured.Shard_000`");
    run(&|v| ed(v, "Captured.Shard_000", "role", json!("proof")), "expected `capture`");
    run(&|v| ed(v, "Captured.Shard_000", "sourceSha256", json!("0".repeat(64))), "capture_sha256");

    let hp = "2 shard(s), 2 body(s), 2 SCC(s) (0 cyclic)";
    chk_sh(d, "sh.json", &sh, &["--format", "human"], 0, hp);
    let ldg = chk_sh(d, "sh.json", &sh, &["--format", "ledger"], 0, "counts.shards=2");
    let ds = format!("digest.capture_shards_sha256={}", "1".repeat(64));
    assert!(String::from_utf8_lossy(&ldg.stdout).contains(&ds));
    let mp = "| Capture Shards | `2` shard(s), `2` SCC(s) (`0` cyclic) |";
    chk_sh(d, "sh.json", &sh, &["--format", "markdown"], 0, mp);

    let cp = d.join("cl.json");
    fs::write(&cp, serde_json::to_vec(&clean).unwrap()).unwrap();
    let df = run_inspect(
        &["--diff", cp.to_str().unwrap(), d.join("sh.json").to_str().unwrap(), "--format", "json"],
        None,
    );
    assert_eq!(df.status.code(), Some(0));
    let dj: Value = serde_json::from_slice(&df.stdout).unwrap();
    let ch = dj["changes"].as_array().unwrap();
    let has = |f, t| ch.iter().any(|c| c["field"] == f && c["tier"] == t && c["base"] == "<none>");
    assert!(has("capture_shards_sha256", "tier_b") && has("shards", "tier_c"));
}
