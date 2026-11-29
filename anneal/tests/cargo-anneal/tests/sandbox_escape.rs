// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end containment and negative escape tests for `ExecSeal` Tier 1
//! (`linux_bwrap`) and Tier 2 (`linux_landlock_seccomp`).
//!
//! Some tests live in domain submodules under `tests/sandbox_escape/`, which
//! share this file's helpers and imports through `use super::*`. The three
//! tests that `ci/run_anneal_check.sh` selects by exact name keep thin
//! `#[test]` wrappers here (delegating to submodules) so that their names keep
//! no module prefix.

#![cfg(target_os = "linux")]

use std::collections::BTreeMap;
use std::env;
use std::ffi::CString;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anneal_testkit::{ToolchainEnv, lean_prefix};
use cargo_anneal::sandbox::{
    ActiveSandbox, MountSpec, PathMapper, SandboxPolicy, SandboxRuntime, create_dir_mode,
    force_tier1_runtime, force_tier2_runtime, make_tree_writable, set_mode,
    validate_and_promote_olean, validate_inspector_result,
};
use cargo_anneal::{Checker, SandboxMode, default_lean_path};

use self::escape_probe::run_child_escape_probe;

const PROBE_ENV: &str = "ANNEAL_SANDBOX_ESCAPE_PROBE";

fn repo_root() -> PathBuf {
    ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))
        .expect("resolve anneal repo root")
}

fn installed_lean() -> PathBuf {
    if let Some(p) = env::var_os("ANNEAL_LEAN") {
        let path = PathBuf::from(p);
        if path.is_file() {
            return path;
        }
    }
    // Keep `cargo_anneal::default_lean_path()` so fallback selection stays
    // pinned to `LOCKED_LEAN_SHA256`.
    default_lean_path()
}

#[test]
fn sandbox_escape_vectors_blocked_in_tier1_and_tier2() {
    vectors::sandbox_escape_vectors_blocked_in_tier1_and_tier2();
}

#[test]
fn wall_clock_timeout_kills_process_group_in_tier1_and_tier2() {
    timeout_and_pid1::wall_clock_timeout_kills_process_group_in_tier1_and_tier2();
}

#[test]
fn tier1_as_pid1_prevents_post_exit_out_writes() {
    timeout_and_pid1::tier1_as_pid1_prevents_post_exit_out_writes();
}

#[path = "sandbox_escape/escape_probe.rs"]
mod escape_probe;
#[path = "sandbox_escape/live_lean.rs"]
mod live_lean;
#[path = "sandbox_escape/prefix_and_seccomp.rs"]
mod prefix_and_seccomp;
#[path = "sandbox_escape/timeout_and_pid1.rs"]
mod timeout_and_pid1;
#[path = "sandbox_escape/vectors.rs"]
mod vectors;
