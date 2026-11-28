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

    // 7. An explicit `--prebuilt-dir` must match the run. A bundle whose
    //    `TrustedBoundary` inspector entry was built from other inputs fails
    //    verification instead of recompiling the inspector, while a bundle
    //    that lists nothing defers to the shared cache, which stays unchanged.
    let bundle = staged.root_dir().join("prebuilt");
    fs::create_dir_all(&bundle).unwrap();
    let zeros = "0".repeat(64);
    let stale_manifest = json!({
        "schema_version": 2,
        "entries": [{
            "kind": "inspector",
            "module": "TrustedBoundary",
            "lean_sha256": zeros,
            "sysroot_manifest_sha256": zeros,
            "source_sha256": zeros,
            "is_module": false,
            "flags": [],
            "imports": [],
            "parts": [{ "suffix": "olean", "path": "TrustedBoundary.olean", "sha256": zeros }]
        }]
    });
    let prebuilt_inv = || {
        with_host_cargo_env(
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
                OsStr::new("--prebuilt-dir"),
                bundle.as_os_str(),
            ]),
        )
    };
    fs::write(bundle.join("manifest.json"), serde_json::to_vec(&stale_manifest).unwrap()).unwrap();
    let stale_run = run_verify_inv(&staged, &prebuilt_inv());
    expect_failed(&stale_run, 2, "tool_failed", Some("audit"), "built from different inputs");
    fs::write(bundle.join("manifest.json"), br#"{"schema_version":2,"entries":[]}"#).unwrap();
    let empty_bundle_run = run_verify_inv(&staged, &prebuilt_inv());
    expect_verified(&empty_bundle_run, "crate_verified", true);
    // On runners whose Lean toolchain ships `share/anneal/prebuilt`, steps 1-6
    // read bundled modules from that toolchain bundle rather than populating
    // `cache_dir`; `empty_bundle_run` above replaces it and warms `cache_dir`,
    // so a repeat run with the empty bundle must leave `cache_dir` untouched.
    let mut cache_after_empty = BTreeMap::new();
    collect_oleans(&cache_dir, &mut cache_after_empty);
    assert!(!cache_after_empty.is_empty(), "empty bundle run must populate the shared cache");
    let empty_bundle_rerun = run_verify_inv(&staged, &prebuilt_inv());
    expect_verified(&empty_bundle_rerun, "crate_verified", true);
    let mut cache_prebuilt = BTreeMap::new();
    collect_oleans(&cache_dir, &mut cache_prebuilt);
    assert_eq!(
        cache_prebuilt, cache_after_empty,
        "an empty bundle must defer to the shared cache on repeat runs"
    );

    // Build a real populated `--prebuilt-dir` bundle containing the bundled
    // `Trusted.*`, `Anneal.*`, and inspector entries from `populated_cache`
    // (excluding crate-local `Captured`/`Proof` shards that have pre-edit and
    // post-edit versions), and verify against a fresh empty `--olean-cache-dir`
    // that none of the bundle's modules are recompiled or written to disk.
    let populated_bundle = staged.root_dir().join("prebuilt-populated");
    fs::create_dir_all(&populated_bundle).unwrap();
    let mut bundle_entries = Vec::new();
    let mut bundled_keys = std::collections::BTreeSet::new();
    let v2_root = populated_cache.join("v2");
    let mut entry_dirs: Vec<PathBuf> = fs::read_dir(&v2_root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("metadata.json").is_file())
        .collect();
    entry_dirs.sort();
    for entry_dir in entry_dirs {
        let key_name = entry_dir.file_name().unwrap().to_string_lossy().into_owned();
        let meta: serde_json::Value =
            serde_json::from_slice(&fs::read(entry_dir.join("metadata.json")).unwrap()).unwrap();
        let kind = meta["input"]["kind"].as_str().unwrap();
        let module = meta["input"]["module"].as_str().unwrap();
        let is_bundled = kind == "inspector"
            || module == "Trusted"
            || module.starts_with("Trusted.")
            || module == "Anneal"
            || module.starts_with("Anneal.");
        if !is_bundled {
            continue;
        }
        bundled_keys.insert(key_name.clone());
        let mut entry_obj = meta["input"].as_object().unwrap().clone();
        let mut new_parts = Vec::new();
        for part in meta["parts"].as_array().unwrap() {
            let rel_src = part["path"].as_str().unwrap();
            let rel_dst = format!("{key_name}/{rel_src}");
            let dst = populated_bundle.join(&rel_dst);
            fs::create_dir_all(dst.parent().unwrap()).unwrap();
            fs::copy(entry_dir.join(rel_src), &dst).unwrap();
            new_parts.push(json!({
                "suffix": part["suffix"],
                "path": rel_dst,
                "sha256": part["sha256"],
            }));
        }
        entry_obj.insert("parts".to_owned(), serde_json::Value::Array(new_parts));
        bundle_entries.push(serde_json::Value::Object(entry_obj));
    }
    assert!(
        bundle_entries.iter().any(|e| e["kind"] == "inspector"),
        "expected inspector entry in populated bundle: {bundle_entries:?}"
    );
    fs::write(
        populated_bundle.join("manifest.json"),
        serde_json::to_vec(&json!({
            "schema_version": 2,
            "entries": bundle_entries,
        }))
        .unwrap(),
    )
    .unwrap();
    let fresh_cache = staged.root_dir().join("fresh-olean-cache");
    let populated_inv = with_host_cargo_env(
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
            fresh_cache.as_os_str(),
            OsStr::new("--prebuilt-dir"),
            populated_bundle.as_os_str(),
        ]),
    );
    let populated_run = run_verify_inv(&staged, &populated_inv);
    expect_verified(&populated_run, "crate_verified", true);
    let fresh_v2 = fresh_cache.join("v2");
    for key in &bundled_keys {
        assert!(
            !fresh_v2.join(key).exists(),
            "bundled entry {key} must hit --prebuilt-dir rather than compiling into fresh disk cache"
        );
    }
}
