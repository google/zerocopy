// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Step 7 (part 1): stale and empty `--prebuilt-dir` manifest checks.

use super::*;

/// Verifies that a mismatched `--prebuilt-dir` inspector fails closed and
/// an empty `--prebuilt-dir` manifest defers to the shared cache.
pub(super) fn check_stale_and_empty_prebuilt(
    staged: &anneal_testkit::StagedWorkspace,
    proof_dir: &Path,
    manifest_path: &Path,
    plan_path: &Path,
    populated_cache: &Path,
    cache_dir: &Path,
) {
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
                OsStr::new("--olean-cache-dir"),
                populated_cache.as_os_str(),
                OsStr::new("--prebuilt-dir"),
                bundle.as_os_str(),
            ]),
        )
    };
    fs::write(bundle.join("manifest.json"), serde_json::to_vec(&stale_manifest).unwrap()).unwrap();
    let stale_run = run_verify_inv(staged, &prebuilt_inv());
    expect_failed(&stale_run, 2, "tool_failed", Some("audit"), "built from different inputs");
    fs::write(bundle.join("manifest.json"), br#"{"schema_version":2,"entries":[]}"#).unwrap();
    let empty_bundle_run = run_verify_inv(staged, &prebuilt_inv());
    expect_verified(&empty_bundle_run, "crate_verified", true);
    // On runners whose Lean toolchain ships `share/anneal/prebuilt`, steps 1-6
    // read bundled modules from that toolchain bundle rather than populating
    // `cache_dir`; `empty_bundle_run` above replaces it and warms `cache_dir`,
    // so a repeat run with the empty bundle must leave `cache_dir` untouched.
    let mut cache_after_empty = BTreeMap::new();
    collect_oleans(cache_dir, &mut cache_after_empty);
    assert!(!cache_after_empty.is_empty(), "empty bundle run must populate the shared cache");
    let empty_bundle_rerun = run_verify_inv(staged, &prebuilt_inv());
    expect_verified(&empty_bundle_rerun, "crate_verified", true);
    let mut cache_prebuilt = BTreeMap::new();
    collect_oleans(cache_dir, &mut cache_prebuilt);
    assert_eq!(
        cache_prebuilt, cache_after_empty,
        "an empty bundle must defer to the shared cache on repeat runs"
    );
}
