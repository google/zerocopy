// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Reference-oracle runner invoking Miri on staged differential fixtures.
//!
//! Uses a file-locked offline `cargo miri setup` cache configured with
//! `CARGO_NET_OFFLINE=true` and vendored crates from
//! `<rust_sysroot>/lib/rustlib/src/rust/library/vendor` inside an isolated
//! scratch `CARGO_HOME/config.toml` unless `ANNEAL_MIRI_SYSROOT` explicitly
//! provides a valid prepared non-symlink sysroot.

use std::{
    collections::{BTreeMap, BTreeSet, hash_map::RandomState},
    env,
    ffi::OsString,
    fmt::Write as _,
    fs::{self, File},
    hash::{BuildHasher as _, Hasher as _},
    io::Read as _,
    path::{Component, Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

use anneal_testkit::{Invocation, ProcessOutcome, ProcessSupervisor, Termination};
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::{
    corpus::LitmusCase,
    lean_runner::{effective_timeout_secs, sha256_bytes_hex, sha256_file_hex},
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome, OrderingKind},
};

mod build;
mod harness;
mod invoke;
mod parse;
mod sysroot;

use build::*;
use harness::*;
use invoke::*;
use parse::*;
pub use parse::{parse_miri_output, parse_miri_ret_line};
use sysroot::*;

const MIRI_RET_STEM: &str = "ANNEAL_MIRI_RET";
const MIRI_RET_PREFIX: &str = "ANNEAL_MIRI_RET=";
static MIRI_MARKER_SEQ: AtomicU64 = AtomicU64::new(0);
const PINNED_MIRI_TARGET: &str = "x86_64-unknown-linux-gnu";
const MIRI_SETUP_TIMEOUT_SECS: u64 = 300;
const MIRI_CASE_TIMEOUT_SECS: u64 = 120;
const RUSTC_PROBE_TIMEOUT_SECS: u64 = 30;

/// Prepared Miri binary and sysroot coordinates for executing reference checks.
#[derive(Clone, Debug)]
pub struct MiriSession {
    pub miri_bin: PathBuf,
    pub rust_sysroot: PathBuf,
    pub miri_sysroot: PathBuf,
}

impl MiriSession {
    /// Locate `miri` alongside `rust_sysroot` and resolve or offline-prepare
    /// a Miri target sysroot under `cache_root`.
    pub fn prepare(rust_sysroot: &Path, cache_root: &Path) -> Result<Self, String> {
        Self::prepare_with_env(rust_sysroot, cache_root, |k| env::var_os(k))
    }

    pub fn prepare_with_env(
        rust_sysroot: &Path,
        cache_root: &Path,
        get_env: impl Fn(&str) -> Option<OsString>,
    ) -> Result<Self, String> {
        let rust_sysroot = fs::canonicalize(rust_sysroot)
            .map_err(|e| format!("canonicalize rust_sysroot: {e}"))?;
        let miri_bin = rust_sysroot.join("bin/miri");
        if !miri_bin.is_file() {
            return Err(format!("pinned sysroot lacks `bin/miri`: {}", miri_bin.display()));
        }

        if let Some(explicit) =
            get_env("ANNEAL_MIRI_SYSROOT").filter(|v| !v.is_empty()).map(PathBuf::from)
        {
            if fs::symlink_metadata(&explicit)
                .map_err(|e| format!("stat ANNEAL_MIRI_SYSROOT={}: {e}", explicit.display()))?
                .file_type()
                .is_symlink()
            {
                return Err(format!(
                    "ANNEAL_MIRI_SYSROOT={} must not be a symlink",
                    explicit.display()
                ));
            }
            if !explicit.join("lib/rustlib").is_dir() {
                return Err(format!(
                    "ANNEAL_MIRI_SYSROOT={} does not contain `lib/rustlib`",
                    explicit.display()
                ));
            }
            let miri_sysroot = fs::canonicalize(&explicit)
                .map_err(|e| format!("canonicalize ANNEAL_MIRI_SYSROOT: {e}"))?;
            let ver_tag = rustc_version_tag(&rust_sysroot)?;
            let setup_sha = compute_miri_setup_input_sha256(&rust_sysroot, &ver_tag)?;
            verify_explicit_miri_sysroot_stamp(&miri_sysroot, &ver_tag, &setup_sha)?;
            return Ok(Self { miri_bin, rust_sysroot, miri_sysroot });
        }

        let ver_tag = rustc_version_tag(&rust_sysroot)?;
        let setup_sha = compute_miri_setup_input_sha256(&rust_sysroot, &ver_tag)?;
        let cache_id = format!("{ver_tag}-{}", &setup_sha[..16]);
        let expected_stamp = expected_miri_ready_stamp(&ver_tag, &setup_sha);
        fs::create_dir_all(cache_root)
            .map_err(|e| format!("create cache dir {}: {e}", cache_root.display()))?;
        let target_dir = cache_root.join(format!("miri-sysroot-{cache_id}"));
        let lock_path = cache_root.join(format!("miri-sysroot-{cache_id}.setup.lock"));
        let lock_file = File::options()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&lock_path)
            .map_err(|e| format!("open Miri lock {}: {e}", lock_path.display()))?;
        lock_file
            .lock()
            .map_err(|e| format!("acquire Miri setup lock {}: {e}", lock_path.display()))?;

        let ready_stamp = target_dir.join(".anneal-miri-ready");
        let stamp_matches = fs::symlink_metadata(&ready_stamp)
            .ok()
            .is_some_and(|m| !m.file_type().is_symlink() && m.is_file())
            && fs::read_to_string(&ready_stamp).ok().as_deref() == Some(expected_stamp.as_str());
        if !stamp_matches || !target_dir.join("lib/rustlib").is_dir() {
            build_offline_miri_sysroot(&rust_sysroot, &miri_bin, &target_dir)?;
            fs::write(&ready_stamp, &expected_stamp)
                .map_err(|e| format!("write Miri ready stamp: {e}"))?;
        }
        drop(lock_file);

        let miri_sysroot = fs::canonicalize(&target_dir)
            .map_err(|e| format!("canonicalize Miri sysroot {}: {e}", target_dir.display()))?;
        Ok(Self { miri_bin, rust_sysroot, miri_sysroot })
    }

    /// Execute all litmus cases under Miri, grouping harness generation by
    /// fixture source file and running cases across bounded worker threads.
    pub fn run_cases(
        &self,
        cases: &[LitmusCase],
    ) -> Result<BTreeMap<String, ObservedOutcome>, String> {
        let mut by_source: BTreeMap<PathBuf, Vec<&LitmusCase>> = BTreeMap::new();
        for case in cases {
            by_source.entry(case.source_abs.clone()).or_default().push(case);
        }

        let workers = thread::available_parallelism().map(|n| n.get().clamp(1, 4)).unwrap_or(1);
        let ld_path = join_library_path(&self.rust_sysroot.join("lib"));
        let path_env = build_child_path(&self.rust_sysroot.join("bin"))?;
        let rustc_bin = fs::canonicalize(self.rust_sysroot.join("bin/rustc"))
            .map_err(|e| format!("canonicalize rustc in {}: {e}", self.rust_sysroot.display()))?;
        let setup_timeout = effective_timeout_secs(MIRI_SETUP_TIMEOUT_SECS)?;

        let work_root = tempfile::tempdir()
            .map_err(|e| format!("create temporary Miri harness workspace: {e}"))?;
        let mut results = BTreeMap::new();
        struct MiriWorkItem {
            case_id: String,
            harness_path: PathBuf,
            bridge_rlib: PathBuf,
            corpus_dir: PathBuf,
            selector: String,
            token: String,
        }
        let mut work_items: Vec<MiriWorkItem> = Vec::with_capacity(cases.len());

        for (group_idx, (source_abs, group_cases)) in by_source.iter().enumerate() {
            let source_text = fs::read_to_string(source_abs)
                .map_err(|e| format!("read fixture {}: {e}", source_abs.display()))?;
            let bundle_res = build_isolated_miri_group(
                work_root.path(),
                group_idx,
                &source_text,
                group_cases,
                &rustc_bin,
                &self.miri_sysroot,
                &ld_path,
                &path_env,
                Duration::from_secs(setup_timeout),
            );
            match bundle_res {
                Ok(bundle) => {
                    for case in group_cases {
                        work_items.push(MiriWorkItem {
                            case_id: case.id.clone(),
                            harness_path: bundle.harness_path.clone(),
                            bridge_rlib: bundle.bridge_rlib.clone(),
                            corpus_dir: bundle.corpus_dir.clone(),
                            selector: case.id.clone(),
                            token: bundle.token.clone(),
                        });
                    }
                }
                Err(detail) => {
                    for case in group_cases {
                        results.insert(
                            case.id.clone(),
                            ObservedOutcome::ToolError { detail: detail.clone() },
                        );
                    }
                }
            }
        }

        for chunk in work_items.chunks(workers) {
            let outcomes = thread::scope(|scope| {
                let mut handles = Vec::with_capacity(chunk.len());
                for item in chunk {
                    let miri_bin = &self.miri_bin;
                    let miri_sysroot = &self.miri_sysroot;
                    let ld_path = &ld_path;
                    let path_env = &path_env;
                    handles.push(scope.spawn(move || {
                        let out = run_single_miri(
                            miri_bin,
                            miri_sysroot,
                            ld_path,
                            path_env,
                            &item.harness_path,
                            &item.bridge_rlib,
                            &item.corpus_dir,
                            &item.selector,
                            Some(item.token.as_str()),
                        );
                        (item.case_id.clone(), out)
                    }));
                }
                handles
                    .into_iter()
                    .map(|h| {
                        h.join().unwrap_or_else(|_| {
                            (
                                "<panicked>".to_owned(),
                                ObservedOutcome::ToolError {
                                    detail: "Miri worker thread panicked".to_owned(),
                                },
                            )
                        })
                    })
                    .collect::<Vec<_>>()
            });
            for (case_id, outcome) in outcomes {
                results.insert(case_id, outcome);
            }
        }

        Ok(results)
    }
}

#[cfg(test)]
mod tests;
