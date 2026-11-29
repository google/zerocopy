// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tier 1 seccomp-BPF filter and nested user-namespace checks.

use super::*;

#[test]
fn tier1_bwrap_enforces_seccomp_and_disables_nested_userns() {
    const CHECK_ENV: &str = "ANNEAL_TIER1_SECCOMP_CHECK";
    if env::var_os(CHECK_ENV).is_some() {
        let status = fs::read_to_string("/proc/self/status").expect("read /proc/self/status");
        assert!(
            status.lines().any(|l| l.trim() == "Seccomp:\t2"),
            "expected Seccomp: 2 (SECCOMP_MODE_FILTER) inside Tier 1 bwrap, got:\n{status}"
        );
        // SAFETY: probe syscalls with valid constants; failure with EPERM is
        // asserted.
        unsafe {
            let sock = libc::socket(libc::AF_INET, libc::SOCK_STREAM, 0);
            assert_eq!(sock, -1, "AF_INET socket must be blocked by Tier 1 seccomp");
            assert_eq!(
                std::io::Error::last_os_error().raw_os_error(),
                Some(libc::EPERM),
                "expected EPERM from Tier 1 seccomp on socket()"
            );

            let unshare_rc = libc::unshare(libc::CLONE_NEWUSER);
            assert_eq!(
                unshare_rc, -1,
                "unshare(CLONE_NEWUSER) must be blocked inside Tier 1 bwrap"
            );
            assert_eq!(
                std::io::Error::last_os_error().raw_os_error(),
                Some(libc::EPERM),
                "expected EPERM from Tier 1 seccomp/disable-userns on unshare()"
            );

            let fork_rc = libc::fork();
            assert_eq!(fork_rc, -1, "fork() must be blocked by Tier 1 seccomp");
            assert_eq!(
                std::io::Error::last_os_error().raw_os_error(),
                Some(libc::EPERM),
                "expected EPERM from Tier 1 seccomp on fork()"
            );
        }
        return;
    }

    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap().to_path_buf();
    let runtime = force_tier1_runtime(&exe, &exe_dir).unwrap();
    assert!(
        runtime.bwrap_seccomp_active,
        "Tier 1 runtime must enable seccomp-BPF on x86_64/aarch64 Linux"
    );

    let base_dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(base_dir.path()).unwrap();
    let out_dir = base.join("out");
    let tmp_dir = base.join("tmp");
    create_dir_mode(&out_dir, 0o700).unwrap();
    create_dir_mode(&tmp_dir, 0o700).unwrap();

    let test_name = match module_path!().split_once("::") {
        Some((_, sub)) => {
            format!("{sub}::tier1_bwrap_enforces_seccomp_and_disables_nested_userns")
        }
        None => "tier1_bwrap_enforces_seccomp_and_disables_nested_userns".to_string(),
    };
    let mut extra_env = BTreeMap::new();
    extra_env.insert(CHECK_ENV.to_string(), "1".to_string());
    let policy = SandboxPolicy {
        exec_bin: exe.clone(),
        args: vec!["--exact".to_string(), test_name.clone(), "--nocapture".to_string()],
        ro_mounts: Vec::new(),
        rw_out: MountSpec { host: out_dir, child: PathBuf::from("/work/out") },
        rw_tmp: MountSpec { host: tmp_dir, child: PathBuf::from("/work/tmp") },
        child_cwd: None,
        extra_env,
        timeout: Duration::from_secs(30),
    };
    let output = runtime.execute(&policy).unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success() && stdout.contains("1 passed; 0 failed"),
        "Tier 1 seccomp/disable-userns probe failed or matched 0 tests (filter={test_name}):\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}
