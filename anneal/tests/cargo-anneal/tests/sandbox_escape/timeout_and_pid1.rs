// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Root integration tests for sandbox wall-clock timeout and Tier 1 PID 1
//! reaping.

use super::*;

pub(super) fn wall_clock_timeout_kills_process_group_in_tier1_and_tier2() {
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

pub(super) fn tier1_as_pid1_prevents_post_exit_out_writes() {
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
