// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Steps 3 and 4 of the cyclic sharded crate test: the first cold sharded
//! verification, `inspect --verify-artifacts` checks, and shadow rejection.

use super::*;

/// The inputs from steps 1 and 2 that steps 3 and 4 read.
pub(super) struct Steps<'a> {
    pub(super) staged: &'a anneal_testkit::StagedWorkspace,
    pub(super) cli: &'a Path,
    pub(super) work: &'a Path,
    pub(super) proof_dir: &'a Path,
    pub(super) cache_dir: &'a Path,
    pub(super) plan_path: &'a Path,
    pub(super) manifest_path: &'a Path,
}

pub(super) fn run_first_sharded_verify_and_inspect_checks(
    Steps { staged, cli, work, proof_dir, cache_dir, plan_path, manifest_path }: Steps<'_>,
) -> (PathBuf, BTreeMap<PathBuf, std::time::SystemTime>) {
    // 3. First full sharded verification (`XDG_CACHE_HOME` cold) with retained
    //    artifacts, then verify the live sharded receipt and retained tree
    //    via `cargo anneal inspect --verify-artifacts --unknown-fields=deny`.
    let artifacts_dir = work.join("retained-artifacts");
    let first_verify = with_host_cargo_env(
        staged,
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
    .env("XDG_CACHE_HOME", cache_dir);
    let verify_run = run_verify_inv(staged, &first_verify);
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
    collect_oleans(cache_dir, &mut cache_before);
    assert!(!cache_before.is_empty(), "expected target shards in OleanCache");

    // 4. Reject authored `Proof.IdTree` shadow when sharding is active.
    let authored_id_tree = proof_dir.join("Proof/IdTree.lean");
    fs::write(&authored_id_tree, "-- shadow\n").unwrap();
    let shadow_inv = with_host_cargo_env(
        staged,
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
    .env("XDG_CACHE_HOME", cache_dir);
    let shadow_run = run_verify_inv(staged, &shadow_inv);
    expect_failed(&shadow_run, 1, "unsupported", Some("proof"), "reserved proof module");
    fs::remove_file(&authored_id_tree).unwrap();

    (first_receipt_path, cache_before)
}
