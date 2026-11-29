// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Root integration test verifying Tier 1 and Tier 2 sandbox escape vectors.

use super::*;

pub(super) fn sandbox_escape_vectors_blocked_in_tier1_and_tier2() {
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
