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

fn run_seccomp_probe_in_both_tiers(test_fn: &str, env_key: &str, ro_stream: bool) {
    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap().to_path_buf();
    let t1 = force_tier1_runtime(&exe, &exe_dir).unwrap();
    let t2 = force_tier2_runtime(&exe, &exe_dir).unwrap();
    assert!(t1.bwrap_seccomp_active && !t2.bwrap_seccomp_active && t2.landlock_abi >= 1);

    let base_dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(base_dir.path()).unwrap();
    let canary = base.join("canary.txt");
    fs::write(&canary, b"secret\n").unwrap();
    let (in_dir, out_dir, tmp_dir) = (base.join("in"), base.join("out"), base.join("tmp"));
    for d in [&in_dir, &out_dir, &tmp_dir] {
        create_dir_mode(d, 0o700).unwrap();
    }
    let ro_file = in_dir.join("ro.txt");
    fs::write(&ro_file, b"ro-ok\n").unwrap();
    set_mode(&ro_file, 0o600).unwrap();
    set_mode(&in_dir, 0o700).unwrap();

    let sub = module_path!().split_once("::").unwrap().1;
    let test_name = format!("{sub}::{test_fn}");
    for (label, rt) in [("tier1", t1), ("tier2", t2)] {
        let ro_mounts = vec![MountSpec { host: in_dir.clone(), child: PathBuf::from("/work/in") }];
        let rw_out = MountSpec { host: out_dir.clone(), child: PathBuf::from("/work/out") };
        let rw_tmp = MountSpec { host: tmp_dir.clone(), child: PathBuf::from("/work/tmp") };
        let m = PathMapper::new(&rt, &ro_mounts, &rw_out, &rw_tmp);
        let mut extra_env = BTreeMap::new();
        extra_env.insert(env_key.to_string(), label.to_string());
        extra_env.insert("ANNEAL_SC_CANARY".into(), canary.to_string_lossy().into_owned());
        extra_env.insert("ANNEAL_SC_RO".into(), m.map_str(&ro_file).unwrap());
        extra_env.insert("ANNEAL_SC_OUT".into(), m.map_str(&out_dir).unwrap());
        extra_env.insert("ANNEAL_SC_TMP".into(), m.map_str(&tmp_dir).unwrap());
        let policy = SandboxPolicy {
            exec_bin: exe.clone(),
            args: vec!["--exact".into(), test_name.clone(), "--nocapture".into()],
            ro_mounts,
            rw_out,
            rw_tmp,
            child_cwd: None,
            extra_env,
            timeout: Duration::from_secs(30),
        };
        if ro_stream {
            let sp = base.join(format!("{label}.stdout"));
            let prof = cargo_anneal::sandbox::SeccompProfile::ReadOnlyStream;
            let out = rt.execute_stdout_to_file_with_profile(&policy, &sp, 1 << 20, prof).unwrap();
            assert!(out.status.success() && fs::read_to_string(&sp).unwrap().contains("1 passed"));
            assert!(!out_dir.join("w.txt").exists() && !out_dir.join("d").exists());
        } else {
            let out = rt.execute(&policy).unwrap();
            let s = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.success() && s.contains("1 passed; 0 failed"), "{label}");
            assert_eq!(fs::read(out_dir.join("ok.txt")).unwrap(), b"ok");
            fs::remove_file(out_dir.join("ok.txt")).unwrap();
            assert_eq!(fs::read(&ro_file).unwrap(), b"ro-ok\n");
        }
    }
    make_tree_writable(&base);
}

#[test]
fn tier1_and_tier2_enforce_seccomp_landlock_and_isolation_parity() {
    const ENV: &str = "ANNEAL_SECCOMP_PARITY_PROBE";
    if let Ok(tier) = env::var(ENV) {
        if tier == "tier1" {
            let st = fs::read_to_string("/proc/self/status").unwrap();
            for t in ["Seccomp:\t2", "NoNewPrivs:\t1", "CapEff:\t0000000000000000"] {
                assert!(st.lines().any(|l| l.trim() == t), "{t}");
            }
        } else {
            assert!(!fs::read_to_string("/proc/self/statm").unwrap().is_empty());
            assert!(fs::read("/proc/self/status").is_err() && fs::read("/proc/1/statm").is_err());
        }
        assert_eq!(std::thread::spawn(|| 7usize).join().unwrap(), 7);
        let chk = |rc: libc::c_long, e: i32| {
            assert_eq!((rc, std::io::Error::last_os_error().raw_os_error()), (-1, Some(e)));
        };
        let ep = |rc: libc::c_long| chk(rc, libc::EPERM);
        // SAFETY: probing seccomp-blocked and benign self-targeted syscalls.
        unsafe {
            let (me, tid) = (libc::getpid(), libc::syscall(libc::SYS_gettid) as libc::c_int);
            let mut old = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
            assert_eq!(libc::prlimit(0, libc::RLIMIT_NOFILE, std::ptr::null(), &mut old), 0);
            assert_eq!(libc::kill(me, 0), 0);
            assert_eq!(libc::syscall(libc::SYS_tgkill, me, tid, 0), 0);
            assert!(libc::fcntl(1, libc::F_GETFD) >= 0);

            let mut cl3 = [0u64; 11];
            chk(libc::syscall(libc::SYS_clone3, cl3.as_mut_ptr(), 88usize), libc::ENOSYS);
            ep(libc::fork() as _);
            ep(libc::syscall(libc::SYS_clone, libc::SIGCHLD as libc::c_long, 0, 0, 0, 0));
            ep(libc::unshare(libc::CLONE_NEWUSER) as _);
            ep(libc::socket(libc::AF_INET6, libc::SOCK_STREAM, 0) as _);
            ep(libc::socket(libc::AF_UNIX, libc::SOCK_STREAM, 0) as _);
            let mut sp = [0i32; 2];
            ep(libc::socketpair(libc::AF_UNIX, libc::SOCK_STREAM, 0, sp.as_mut_ptr()) as _);
            ep(libc::prlimit(0, libc::RLIMIT_NOFILE, &old, std::ptr::null_mut()) as _);
            ep(libc::kill(me + 1, 0) as _);
            ep(libc::syscall(libc::SYS_tgkill, me + 1, tid, 0));
            let mut fl: libc::flock = std::mem::zeroed();
            fl.l_type = libc::F_RDLCK as i16;
            ep(libc::fcntl(1, libc::F_SETLK, &fl) as _);
            ep(libc::ioctl(0, libc::FIONREAD, &mut 0i32) as _);
            ep(libc::prctl(libc::PR_GET_NO_NEW_PRIVS, 0, 0, 0, 0) as _);
            let nm = CString::new("m").unwrap();
            ep(libc::syscall(libc::SYS_memfd_create, nm.as_ptr(), 0u32));
            ep(libc::syscall(libc::SYS_ptrace, 0, 0, 0, 0));
            ep(libc::syscall(libc::SYS_process_vm_readv, me as libc::c_long, 0, 0, 0, 0, 0));
            ep(libc::syscall(libc::SYS_bpf, 0, 0, 0));
            ep(libc::syscall(libc::SYS_io_uring_setup, 0, 0));
            ep(libc::syscall(libc::SYS_keyctl, 0, 0, 0, 0, 0));
            ep(libc::syscall(libc::SYS_add_key, 0, 0, 0, 0, 0));
        }
        let ro = env::var("ANNEAL_SC_RO").unwrap();
        assert!(fs::read(env::var("ANNEAL_SC_CANARY").unwrap()).is_err());
        assert_eq!(fs::read(&ro).unwrap(), b"ro-ok\n");
        assert!(fs::write(&ro, b"bad").is_err());
        fs::write(Path::new(&env::var("ANNEAL_SC_OUT").unwrap()).join("ok.txt"), b"ok").unwrap();
        fs::write(Path::new(&env::var("ANNEAL_SC_TMP").unwrap()).join("t.txt"), b"t").unwrap();
        return;
    }
    run_seccomp_probe_in_both_tiers(
        "tier1_and_tier2_enforce_seccomp_landlock_and_isolation_parity",
        ENV,
        false,
    );
}

#[test]
fn readonly_stream_profile_blocks_writes_even_in_rw_out() {
    const ENV: &str = "ANNEAL_RO_STREAM_PROBE";
    if env::var_os(ENV).is_some() {
        assert_eq!(fs::read(env::var("ANNEAL_SC_RO").unwrap()).unwrap(), b"ro-ok\n");
        let out = PathBuf::from(env::var("ANNEAL_SC_OUT").unwrap());
        assert_eq!(
            fs::write(out.join("w.txt"), b"x").unwrap_err().raw_os_error(),
            Some(libc::EPERM)
        );
        assert_eq!(fs::create_dir(out.join("d")).unwrap_err().raw_os_error(), Some(libc::EPERM));
        return;
    }
    run_seccomp_probe_in_both_tiers(
        "readonly_stream_profile_blocks_writes_even_in_rw_out",
        ENV,
        true,
    );
}
