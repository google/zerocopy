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
//! tests that `ci/run_anneal_check.sh` selects by exact name stay here so
//! that their names keep no module prefix.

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
    if let Ok(tier) = env::var(PROBE_ENV) {
        let ro_file = PathBuf::from(env::var("ANNEAL_PROBE_RO").unwrap());
        let canary = PathBuf::from(env::var("ANNEAL_PROBE_CANARY").unwrap());
        let leaked_fd: i32 = env::var("ANNEAL_PROBE_FD").unwrap().parse().unwrap();
        let tmp_dir = PathBuf::from(env::var("ANNEAL_PROBE_TMP").unwrap());
        run_child_escape_probe(&tier, &ro_file, &canary, leaked_fd, &tmp_dir);
        return;
    }

    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap().to_path_buf();
    let base_dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(base_dir.path()).unwrap();

    let canary = base.join("host_canary.txt");
    fs::write(&canary, b"secret-host-data\n").unwrap();

    let in_dir = base.join("in");
    let out_dir = base.join("out");
    let tmp_dir = base.join("tmp");
    create_dir_mode(&in_dir, 0o700).unwrap();
    create_dir_mode(&out_dir, 0o700).unwrap();
    create_dir_mode(&tmp_dir, 0o700).unwrap();

    let ro_file = in_dir.join("ro.txt");
    fs::write(&ro_file, b"ro-sentinel\n").unwrap();
    set_mode(&ro_file, 0o444).unwrap();
    set_mode(&in_dir, 0o500).unwrap();

    // Open a file descriptor WITHOUT `O_CLOEXEC` to verify `close_range`.
    let c_canary = CString::new(canary.as_os_str().as_bytes()).unwrap();
    // SAFETY: `c_canary` is a valid NUL-terminated path.
    let leaked_fd = unsafe { libc::open(c_canary.as_ptr(), libc::O_RDONLY) };
    assert!(leaked_fd >= 3, "expected fd >= 3, got {leaked_fd}");

    let runtimes: Vec<(&str, SandboxRuntime)> = vec![
        (
            "tier1",
            force_tier1_runtime(&exe, &exe_dir).expect("Tier 1 bwrap runtime"),
        ),
        (
            "tier2",
            force_tier2_runtime(&exe, &exe_dir).expect("Tier 2 landlock+seccomp runtime"),
        ),
    ];

    for (tier, runtime) in runtimes {
        let ro_mounts = vec![MountSpec {
            host: in_dir.clone(),
            child: PathBuf::from("/work/in"),
        }];
        let rw_out = MountSpec {
            host: out_dir.clone(),
            child: PathBuf::from("/work/out"),
        };
        let rw_tmp = MountSpec {
            host: tmp_dir.clone(),
            child: PathBuf::from("/work/tmp"),
        };
        let mapper = PathMapper::new(&runtime, &ro_mounts, &rw_out, &rw_tmp);

        let mut extra_env = BTreeMap::new();
        extra_env.insert(PROBE_ENV.to_string(), tier.to_string());
        extra_env.insert(
            "ANNEAL_PROBE_RO".to_string(),
            mapper.map_str(&ro_file).unwrap(),
        );
        extra_env.insert(
            "ANNEAL_PROBE_CANARY".to_string(),
            canary.to_string_lossy().into_owned(),
        );
        extra_env.insert("ANNEAL_PROBE_FD".to_string(), leaked_fd.to_string());
        extra_env.insert(
            "ANNEAL_PROBE_TMP".to_string(),
            mapper.map_str(&tmp_dir).unwrap(),
        );

        let policy = SandboxPolicy {
            exec_bin: exe.clone(),
            args: vec![
                "--exact".to_string(),
                "sandbox_escape_vectors_blocked_in_tier1_and_tier2".to_string(),
                "--nocapture".to_string(),
            ],
            ro_mounts,
            rw_out,
            rw_tmp,
            child_cwd: None,
            extra_env,
            timeout: Duration::from_secs(30),
        };
        let out = runtime.execute(&policy).expect("sandbox execute");
        assert!(
            out.status.success(),
            "{tier} escape probe failed (exit {:?}):\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        // Confirm RO file bytes were never truncated.
        assert_eq!(fs::read(&ro_file).unwrap(), b"ro-sentinel\n");
    }

    // SAFETY: closing our owned leaked_fd test descriptor.
    unsafe { libc::close(leaked_fd) };
    make_tree_writable(&base);
}

#[test]
fn wall_clock_timeout_kills_process_group_in_tier1_and_tier2() {
    const SLEEP_ENV: &str = "ANNEAL_SANDBOX_SLEEP_PROBE";
    if env::var_os(SLEEP_ENV).is_some() {
        std::thread::sleep(Duration::from_secs(30));
        return;
    }

    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap().to_path_buf();
    let base_dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(base_dir.path()).unwrap();
    let out_dir = base.join("out");
    let tmp_dir = base.join("tmp");
    create_dir_mode(&out_dir, 0o700).unwrap();
    create_dir_mode(&tmp_dir, 0o700).unwrap();

    for runtime in [
        force_tier1_runtime(&exe, &exe_dir).unwrap(),
        force_tier2_runtime(&exe, &exe_dir).unwrap(),
    ] {
        let mut extra_env = BTreeMap::new();
        extra_env.insert(SLEEP_ENV.to_string(), "1".to_string());
        let policy = SandboxPolicy {
            exec_bin: exe.clone(),
            args: vec![
                "--exact".to_string(),
                "wall_clock_timeout_kills_process_group_in_tier1_and_tier2".to_string(),
            ],
            ro_mounts: Vec::new(),
            rw_out: MountSpec {
                host: out_dir.clone(),
                child: PathBuf::from("/work/out"),
            },
            rw_tmp: MountSpec {
                host: tmp_dir.clone(),
                child: PathBuf::from("/work/tmp"),
            },
            child_cwd: None,
            extra_env,
            timeout: Duration::from_millis(250),
        };
        let start = Instant::now();
        let err = runtime.execute(&policy).unwrap_err();
        assert_eq!(err.phase, "sandbox-timeout", "{err}");
        assert!(
            start.elapsed() < Duration::from_secs(5),
            "timeout took {:?}",
            start.elapsed()
        );
    }
}

#[test]
fn tier1_as_pid1_prevents_post_exit_out_writes() {
    if let Ok(out_file) = env::var("ANNEAL_PID1_LATE_WRITE") {
        // Fork a grandchild that sleeps 15 ms then writes to `/work/out` while
        // PID 1 exits immediately. Under `--as-pid-1`, kernel PID-ns teardown
        // kills and reaps the grandchild synchronously before `bwrap` returns.
        // SAFETY: child immediately sleeps/writes and `_exit`s.
        let pid = unsafe { libc::fork() };
        if pid == 0 {
            std::thread::sleep(Duration::from_millis(15));
            let _ = fs::write(&out_file, b"late-write");
            unsafe { libc::_exit(0) };
        }
        return;
    }

    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap().to_path_buf();
    let runtime = force_tier1_runtime(&exe, &exe_dir).unwrap();
    for trial in 0..10 {
        let base_dir = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(base_dir.path()).unwrap();
        let out_dir = base.join("out");
        let tmp_dir = base.join("tmp");
        create_dir_mode(&out_dir, 0o700).unwrap();
        create_dir_mode(&tmp_dir, 0o700).unwrap();

        let ro_mounts = Vec::new();
        let rw_out = MountSpec {
            host: out_dir.clone(),
            child: PathBuf::from("/work/out"),
        };
        let rw_tmp = MountSpec {
            host: tmp_dir.clone(),
            child: PathBuf::from("/work/tmp"),
        };
        let mut extra_env = BTreeMap::new();
        extra_env.insert(
            "ANNEAL_PID1_LATE_WRITE".to_string(),
            "/work/out/late.txt".to_string(),
        );
        let policy = SandboxPolicy {
            exec_bin: exe.clone(),
            args: vec![
                "--exact".to_string(),
                "tier1_as_pid1_prevents_post_exit_out_writes".to_string(),
                "--nocapture".to_string(),
            ],
            ro_mounts,
            rw_out,
            rw_tmp,
            child_cwd: None,
            extra_env,
            timeout: Duration::from_secs(30),
        };
        let output = runtime.execute(&policy).unwrap();
        assert!(
            output.status.success(),
            "trial {trial}: child failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        std::thread::sleep(Duration::from_millis(40));
        assert!(
            !out_dir.join("late.txt").exists(),
            "trial {trial}: descendant outlived Tier 1 bwrap and wrote out/late.txt"
        );
    }
}

#[path = "sandbox_escape/escape_probe.rs"]
mod escape_probe;
#[path = "sandbox_escape/live_lean.rs"]
mod live_lean;
#[path = "sandbox_escape/prefix_and_seccomp.rs"]
mod prefix_and_seccomp;
