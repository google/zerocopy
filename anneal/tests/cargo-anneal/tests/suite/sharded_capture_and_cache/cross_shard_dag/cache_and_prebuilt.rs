// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Steps 5 through 7 of the cyclic sharded crate test: incremental `.olean`
//! cache reuse, cache directory selection, and `--prebuilt-dir` bundles.

use super::*;

#[path = "cache_and_prebuilt/prebuilt_populated.rs"]
mod prebuilt_populated;
#[path = "cache_and_prebuilt/prebuilt_stale_and_empty.rs"]
mod prebuilt_stale_and_empty;

/// The values from steps 1 through 4 that steps 5 through 7 read.
pub(super) struct Steps<'a> {
    pub(super) staged: anneal_testkit::StagedWorkspace,
    pub(super) cli: &'a Path,
    pub(super) crate_dir: PathBuf,
    pub(super) proof_dir: PathBuf,
    pub(super) cache_dir: PathBuf,
    pub(super) plan_path: PathBuf,
    pub(super) manifest_path: PathBuf,
    pub(super) first_receipt_path: PathBuf,
    pub(super) cycle_idx: usize,
    pub(super) caller_idx: usize,
    pub(super) leaf_00_idx: usize,
    pub(super) leaf_00_shard: Value,
    pub(super) rust_src: String,
    pub(super) cache_before: BTreeMap<PathBuf, std::time::SystemTime>,
}

/// Runs steps 5 through 7.
pub(super) fn checks_incremental_cache_and_prebuilt_bundles(steps: Steps<'_>) {
    let Steps {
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
    } = steps;
    let work = staged.work_dir();

    // 5. Edit 1 body (`leaf_00` returns 42) and check OleanCache reuse. This
    //    run points `XDG_CACHE_HOME` at an empty directory and
    //    `ANNEAL_OLEAN_CACHE_DIR` at another one, then names the populated
    //    per-user cache with `--olean-cache-dir`, so it only reuses entries
    //    if the flag is wired through and overrides the environment variable.
    std::thread::sleep(std::time::Duration::from_millis(50));
    let edited_rust = rust_src.replacen(
        "pub fn leaf_00() -> u64 { 0 }",
        "pub fn leaf_00() -> u64 { 42 }",
        1,
    );
    fs::write(crate_dir.join("src/lib.rs"), &edited_rust).unwrap();
    fs::write(
        proof_dir.join(format!("Proof/Shard_{leaf_00_idx:03}.lean")),
        render_shard_proof(&leaf_00_shard, cycle_idx, caller_idx, 42),
    )
    .unwrap();
    let decoy_xdg = work.join("decoy-xdg");
    let decoy_env_cache = work.join("decoy-env-olean-cache");
    fs::create_dir_all(&decoy_xdg).unwrap();
    fs::create_dir_all(&decoy_env_cache).unwrap();
    let populated_cache = cache_dir.join("anneal/olean-cache");
    assert!(populated_cache.join("v2").is_dir(), "{}", populated_cache.display());
    let flag_inv = with_host_cargo_env(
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
            OsStr::new("--olean-cache-dir"),
            populated_cache.as_os_str(),
        ]),
    )
    .env("XDG_CACHE_HOME", &decoy_xdg)
    .env("ANNEAL_OLEAN_CACHE_DIR", &decoy_env_cache);
    let inc_run = run_verify_inv(&staged, &flag_inv);
    expect_verified(&inc_run, "crate_verified", true);
    let mut decoy_entries = BTreeMap::new();
    collect_oleans(&decoy_xdg, &mut decoy_entries);
    collect_oleans(&decoy_env_cache, &mut decoy_entries);
    assert!(decoy_entries.is_empty(), "decoy caches must stay unused: {decoy_entries:?}");

    let inc_receipt_path = work.join("inc_receipt.json");
    fs::write(&inc_receipt_path, &inc_run.process.stdout).unwrap();
    let diff_out = Command::new(cli)
        .args([
            "inspect",
            "--diff",
            first_receipt_path.to_str().unwrap(),
            inc_receipt_path.to_str().unwrap(),
            "--unknown-fields",
            "deny",
            "--format",
            "json",
        ])
        .output()
        .expect("run cargo anneal inspect --diff on sharded receipts");
    assert!(
        diff_out.status.success(),
        "sharded inspect --diff failed: code={:?}\nstdout={}\nstderr={}",
        diff_out.status.code(),
        String::from_utf8_lossy(&diff_out.stdout),
        String::from_utf8_lossy(&diff_out.stderr)
    );
    let diff_json: Value = serde_json::from_slice(&diff_out.stdout).unwrap();
    assert!(
        diff_json["changes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|c| c["field"] == "capture_shards_sha256" && c["tier"] == "tier_b"),
        "{diff_json}"
    );

    let mut cache_after = BTreeMap::new();
    collect_oleans(&cache_dir, &mut cache_after);
    // Untouched shards keep their exact cached `.olean` entries untouched, and
    // editing `leaf_00` creates strictly the 2 replacement entries
    // (`Captured.Shard_<leaf>` + `Proof.Shard_<leaf>`).
    assert_eq!(
        cache_after.len(),
        cache_before.len() + 2,
        "expected exactly 2 new OleanCache entries on 1-body edit (before={}, after={})",
        cache_before.len(),
        cache_after.len()
    );
    let untouched = cache_before
        .iter()
        .filter(|(p, t)| cache_after.get(*p) == Some(*t))
        .count();
    assert_eq!(
        untouched,
        cache_before.len(),
        "expected all existing OleanCache entries preserved untouched"
    );

    // 6. `ANNEAL_OLEAN_CACHE_DIR` alone (no flag) also selects the shared
    //    cache: with `XDG_CACHE_HOME` pointing at yet another empty directory,
    //    the unchanged rerun verifies without writing anything there.
    let env_decoy_xdg = work.join("env-decoy-xdg");
    fs::create_dir_all(&env_decoy_xdg).unwrap();
    let env_inv = with_host_cargo_env(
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
        ]),
    )
    .env("XDG_CACHE_HOME", &env_decoy_xdg)
    .env("ANNEAL_OLEAN_CACHE_DIR", &populated_cache);
    let env_run = run_verify_inv(&staged, &env_inv);
    expect_verified(&env_run, "crate_verified", true);
    let mut env_decoy_entries = BTreeMap::new();
    collect_oleans(&env_decoy_xdg, &mut env_decoy_entries);
    assert!(env_decoy_entries.is_empty(), "XDG cache must stay unused: {env_decoy_entries:?}");
    let mut cache_final = BTreeMap::new();
    collect_oleans(&cache_dir, &mut cache_final);
    assert_eq!(cache_final, cache_after, "the unchanged rerun must only hit the shared cache");

    prebuilt_stale_and_empty::check_stale_and_empty_prebuilt(
        &staged,
        &proof_dir,
        &manifest_path,
        &plan_path,
        &populated_cache,
        &cache_dir,
    );
    prebuilt_populated::check_populated_prebuilt_bundle(
        &staged,
        &proof_dir,
        &manifest_path,
        &plan_path,
        &populated_cache,
    );
}
