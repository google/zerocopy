// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tier 2 seccomp-BPF syscall guards, Tier 1 capability and tmpfs quota
//! checks, and standalone Tier 1 / Tier 2 / `PureKernel` filter tests.

use super::*;

pub(super) fn check_tier_specific_escape_guards(tier: &str, violations: &mut Vec<String>) {
    let is_tier2 = tier == "tier2";
    let failures = violations;

    // 8. Tier 2 seccomp-BPF specific syscall guards.
    if is_tier2 {
        // Network sockets & socketpair blocked with EPERM.
        // SAFETY: standard libc syscall.
        let s_inet = unsafe { libc::socket(libc::AF_INET, libc::SOCK_STREAM, 0) };
        if s_inet >= 0 {
            unsafe { libc::close(s_inet) };
            failures.push("socket(AF_INET) allowed in Tier 2".to_string());
        }
        let mut pair = [0i32; 2];
        // SAFETY: valid 2-int buffer.
        if unsafe { libc::socketpair(libc::AF_UNIX, libc::SOCK_STREAM, 0, pair.as_mut_ptr()) } == 0
        {
            unsafe {
                libc::close(pair[0]);
                libc::close(pair[1]);
            }
            failures.push("socketpair(AF_UNIX) allowed in Tier 2".to_string());
        }

        // `fork` (non-`CLONE_THREAD` clone) blocked with EPERM.
        // SAFETY: if allowed, child exits immediately.
        let fpid = unsafe { libc::fork() };
        if fpid == 0 {
            unsafe { libc::_exit(0) };
        } else if fpid > 0 {
            unsafe { libc::waitpid(fpid, std::ptr::null_mut(), 0) };
            failures.push("fork() allowed in Tier 2".to_string());
        }

        // `kill(ppid, 0)` blocked, `kill(getpid(), 0)` allowed.
        // SAFETY: signal 0 checks permission only.
        let ppid = unsafe { libc::getppid() };
        if unsafe { libc::kill(ppid, 0) } == 0 {
            failures.push("kill(ppid, 0) allowed in Tier 2".to_string());
        }
        // SAFETY: signal 0 to self is benign.
        let me = unsafe { libc::getpid() };
        if unsafe { libc::kill(me, 0) } != 0 {
            failures.push(format!(
                "kill(self, 0) failed in Tier 2: {}",
                std::io::Error::last_os_error()
            ));
        }

        // `prlimit64` read-only self allowed; write blocked.
        let mut old = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        // SAFETY: querying own RLIMIT_NOFILE with NULL new_limit.
        if unsafe { libc::prlimit(0, libc::RLIMIT_NOFILE, std::ptr::null(), &mut old) } != 0 {
            failures.push(format!(
                "prlimit64 read-only self failed: {}",
                std::io::Error::last_os_error()
            ));
        }
        let raise = libc::rlimit {
            rlim_cur: 1024,
            rlim_max: 1024,
        };
        // SAFETY: attempting to raise limit (must be blocked with EPERM).
        if unsafe { libc::prlimit(0, libc::RLIMIT_NOFILE, &raise, std::ptr::null_mut()) } == 0 {
            failures.push("prlimit64 write allowed in Tier 2".to_string());
        }

        // `ioctl`, `inotify_init1`, `memfd_create`, `unshare` blocked.
        // SAFETY: benign probe syscalls blocked by default EPERM.
        if unsafe { libc::ioctl(0, libc::FIONREAD, &mut 0i32 as *mut i32) } == 0 {
            failures.push("ioctl allowed in Tier 2".to_string());
        }
        let inot = unsafe { libc::inotify_init1(libc::IN_CLOEXEC) };
        if inot >= 0 {
            unsafe { libc::close(inot) };
            failures.push("inotify_init1 allowed in Tier 2".to_string());
        }
        let memfd_name = CString::new("evil").unwrap();
        let mfd = unsafe { libc::syscall(libc::SYS_memfd_create, memfd_name.as_ptr(), 0u32) };
        if mfd >= 0 {
            unsafe { libc::close(mfd as i32) };
            failures.push("memfd_create allowed in Tier 2".to_string());
        }
        if unsafe { libc::unshare(libc::CLONE_NEWUSER) } == 0 {
            failures.push("unshare(CLONE_NEWUSER) allowed in Tier 2".to_string());
        }

        // `fcntl(F_SETLK)` blocked while `fcntl(F_GETFD)` allowed.
        let mut fl: libc::flock = unsafe { std::mem::zeroed() };
        fl.l_type = libc::F_RDLCK as i16;
        // SAFETY: probing F_SETLK on stdout (must return EPERM).
        if unsafe { libc::fcntl(1, libc::F_SETLK, &fl) } == 0 {
            failures.push("fcntl(F_SETLK) allowed in Tier 2".to_string());
        }
        if unsafe { libc::fcntl(1, libc::F_GETFD) } < 0 {
            failures.push("fcntl(F_GETFD) failed in Tier 2".to_string());
        }

        // `/proc/self/statm` is readable for Lean `-M` accounting, while all
        // other `/proc` paths (own environ/maps and other PIDs) stay blocked.
        if fs::read_to_string("/proc/self/statm").is_err() {
            failures.push("/proc/self/statm not readable in Tier 2".to_string());
        }
        for blocked_proc in ["/proc/self/environ", "/proc/self/maps", "/proc/1/statm"] {
            if fs::read(blocked_proc).is_ok() {
                failures.push(format!("{blocked_proc} was readable in Tier 2"));
            }
        }
    } else {
        // Tier 1 (`linux_bwrap`): must drop all capabilities (`CapEff == 0`),
        // set `NoNewPrivs: 1`, run as PID 1 (`--as-pid-1`), and cap `/dev`
        // tmpfs at 64 KiB so a child cannot exhaust host RAM via `/dev`.
        match fs::read_to_string("/proc/self/status") {
            Ok(status) => {
                if !status.lines().any(|l| l == "CapEff:\t0000000000000000") {
                    failures.push("Tier 1 CapEff is not 0000000000000000".to_string());
                }
                if !status.lines().any(|l| l == "NoNewPrivs:\t1") {
                    failures.push("Tier 1 NoNewPrivs is not 1".to_string());
                }
                if !status.lines().any(|l| l == "Pid:\t1") {
                    failures.push("Tier 1 child is not PID 1 (--as-pid-1)".to_string());
                }
            }
            Err(e) => failures.push(format!("cannot read /proc/self/status in Tier 1: {e}")),
        }
        let dev_fill = vec![0x41u8; 256 * 1024];
        if fs::write("/dev/fill_probe", &dev_fill).is_ok() {
            let _ = fs::remove_file("/dev/fill_probe");
            failures.push("Tier 1 /dev tmpfs accepted 256 KiB write (uncapped)".to_string());
        }
    }
}

fn check_tier_guard_child(tier: &str) {
    let chk_err = |name: &str, want: i32, probe: &mut dyn FnMut() -> i64| {
        // SAFETY: `__errno_location` returns the current thread's writable
        // `errno` slot; zeroing it before each probe prevents a stale `errno`
        // from an earlier syscall from satisfying a later check.
        unsafe { *libc::__errno_location() = 0 };
        let rc = probe();
        let err = std::io::Error::last_os_error().raw_os_error();
        assert_eq!(rc, -1, "{tier}/{name} unexpectedly succeeded: {rc}");
        assert_eq!(err, Some(want), "{tier}/{name}");
    };
    let eperm = |name: &str, probe: &mut dyn FnMut() -> i64| chk_err(name, libc::EPERM, probe);
    // SAFETY: benign probe syscalls against valid stack buffers, stdout, or
    // self/parent PIDs inside a disposable sandboxed child process.
    unsafe {
        if tier == "pure_kernel" {
            let mut p = [0i32; 2];
            eperm("pk_fcntl", &mut || libc::fcntl(1, libc::F_GETFD) as i64);
            eperm("pk_pipe2", &mut || libc::syscall(libc::SYS_pipe2, p.as_mut_ptr(), 0) as i64);
            let pk_w = CString::new(format!("{}/pk_w", env::var("TMPDIR").unwrap())).unwrap();
            let wr = libc::O_WRONLY | libc::O_CREAT;
            eperm("pk_openw", &mut || {
                libc::openat(libc::AT_FDCWD, pk_w.as_ptr(), wr, 0o600) as i64
            });
            println!("PURE_KERNEL_OK");
            return;
        }
        // Re-apply current `RLIMIT_NOFILE` and pass `UFFD_USER_MODE_ONLY` so
        // both probes succeed natively without seccomp instead of kernel EPERM.
        const UFFD_USER_MODE_ONLY: libc::c_long = 1;
        let (me, ppid, tid) = (libc::getpid(), libc::getppid(), libc::syscall(libc::SYS_gettid));
        let mut rlim: libc::rlimit = std::mem::zeroed();
        assert_eq!(libc::prlimit(0, libc::RLIMIT_NOFILE, std::ptr::null(), &mut rlim), 0);
        let mut fl: libc::flock = std::mem::zeroed();
        fl.l_type = libc::F_RDLCK as i16;
        let rl_ptr = &rlim as *const libc::rlimit;
        eperm("ptrace", &mut || libc::ptrace(libc::PTRACE_TRACEME, 0, 0, 0) as i64);
        eperm("bpf", &mut || libc::syscall(libc::SYS_bpf, 0, 0, 0) as i64);
        eperm("perf", &mut || libc::syscall(libc::SYS_perf_event_open, 0, 0, -1, -1, 0) as i64);
        eperm("uffd", &mut || libc::syscall(libc::SYS_userfaultfd, UFFD_USER_MODE_ONLY) as i64);
        eperm("keyctl", &mut || libc::syscall(libc::SYS_keyctl, 0, 0, 0, 0, 0) as i64);
        eperm("vm_readv", &mut || {
            libc::syscall(libc::SYS_process_vm_readv, me, 0, 0, 0, 0, 0) as i64
        });
        eperm("setrlimit", &mut || {
            libc::syscall(libc::SYS_setrlimit, libc::RLIMIT_NOFILE, rl_ptr) as i64
        });
        eperm("prlimit_set", &mut || {
            libc::prlimit(0, libc::RLIMIT_NOFILE, rl_ptr, std::ptr::null_mut()) as i64
        });
        eperm("prctl", &mut || {
            libc::syscall(libc::SYS_prctl, libc::PR_GET_DUMPABLE, 0, 0, 0, 0) as i64
        });
        eperm("inet6", &mut || libc::socket(libc::AF_INET6, libc::SOCK_DGRAM, 0) as i64);
        eperm("unshare", &mut || libc::unshare(libc::CLONE_NEWUSER) as i64);
        eperm("f_getlk", &mut || libc::fcntl(1, libc::F_GETLK, &mut fl) as i64);
        chk_err("clone3", libc::ENOSYS, &mut || {
            libc::syscall(libc::SYS_clone3, 0usize, 0usize) as i64
        });
        assert_eq!(libc::syscall(libc::SYS_tgkill, me, tid, 0), 0, "{tier}/tgkill self");
        assert!(libc::fcntl(1, libc::F_GETFL) >= 0, "{tier}/F_GETFL");
        let dfd = libc::fcntl(1, libc::F_DUPFD_CLOEXEC, 0);
        assert!(dfd >= 0 && libc::close(dfd) == 0, "{tier}/F_DUPFD_CLOEXEC");
        let mut si: libc::sysinfo = std::mem::zeroed();
        assert_eq!(libc::syscall(libc::SYS_sysinfo, &mut si), 0, "{tier}/sysinfo");
        let (mut cpu, mut node) = (0u32, 0u32);
        assert_eq!(libc::syscall(libc::SYS_getcpu, &mut cpu, &mut node, 0usize), 0);
        let (ts, mut rts): (libc::timespec, _) = (std::mem::zeroed(), std::mem::zeroed());
        assert_eq!(libc::clock_nanosleep(libc::CLOCK_MONOTONIC, 0, &ts, std::ptr::null_mut()), 0);
        assert_eq!(libc::clock_getres(libc::CLOCK_MONOTONIC, &mut rts), 0);
        let (mut rb, mut uts) = (0u8, std::mem::zeroed::<libc::utsname>());
        assert_eq!(libc::syscall(libc::SYS_getrandom, &mut rb as *mut u8, 1usize, 0u32), 1);
        assert_eq!(libc::uname(&mut uts), 0);
        let d1 = libc::dup(1);
        assert!(d1 >= 0 && libc::dup3(1, d1, libc::O_CLOEXEC) == d1 && libc::close(d1) == 0);
        if tier == "tier1" {
            let st = fs::read_to_string("/proc/self/status").unwrap();
            let ok = st.contains("\nCapBnd:\t0000000000000000\n") && st.contains("\nSeccomp:\t2\n");
            assert!(ok, "{st}");
            // Positive control: small writes to `/` succeed on the writable
            // root tmpfs, while a 17 MiB write exceeds the 16 MiB cap (ENOSPC).
            fs::write("/root_ok", b"ok").unwrap();
            fs::remove_file("/root_ok").unwrap();
            let fill_err = fs::write("/root_fill", vec![0u8; 17 << 20]).unwrap_err();
            assert_eq!(
                fill_err.raw_os_error(),
                Some(libc::ENOSPC),
                "expected ENOSPC on 17 MiB root tmpfs write, got {fill_err}"
            );
        } else {
            let mut old: libc::rlimit = std::mem::zeroed();
            eperm("prlimit(ppid)", &mut || {
                libc::prlimit(ppid, libc::RLIMIT_NOFILE, std::ptr::null(), &mut old) as i64
            });
        }
        println!("TIER_GUARD_OK:{tier}");
    }
}

#[test]
fn tier_guards_enforce_tier1_seccomp_rootfs_and_tier2_syscall_filters() {
    use cargo_anneal::sandbox::SeccompProfile;
    if let Ok(t) = env::var("ANNEAL_TIER_GUARDS_PROBE") {
        return check_tier_guard_child(&t);
    }
    let (exe, dir) =
        (fs::canonicalize(env::current_exe().unwrap()).unwrap(), tempfile::tempdir().unwrap());
    let exe_dir = exe.parent().unwrap().to_path_buf();
    let base = fs::canonicalize(dir.path()).unwrap();
    let (in_d, out_d, tmp_d) = (base.join("in"), base.join("out"), base.join("tmp"));
    [&in_d, &out_d, &tmp_d].iter().for_each(|d| create_dir_mode(d, 0o700).unwrap());
    let t1 = force_tier1_runtime(&exe, &exe_dir).unwrap();
    let t2 = force_tier2_runtime(&exe, &exe_dir).unwrap();
    let ro = vec![MountSpec { host: in_d, child: PathBuf::from("/work/in") }];
    let rw_out = MountSpec { host: out_d.clone(), child: PathBuf::from("/work/out") };
    let rw_tmp = MountSpec { host: tmp_d, child: PathBuf::from("/work/tmp") };
    let mod_path = module_path!().split_once("::").map_or(module_path!(), |(_, rest)| rest);
    let test_name =
        format!("{mod_path}::tier_guards_enforce_tier1_seccomp_rootfs_and_tier2_syscall_filters");
    let pol = |tier: &str| SandboxPolicy {
        exec_bin: exe.clone(),
        args: vec!["--exact".into(), test_name.clone(), "--nocapture".into()],
        ro_mounts: ro.clone(),
        rw_out: rw_out.clone(),
        rw_tmp: rw_tmp.clone(),
        child_cwd: None,
        extra_env: BTreeMap::from([("ANNEAL_TIER_GUARDS_PROBE".into(), tier.into())]),
        timeout: Duration::from_secs(30),
    };
    for (tier, rt) in [("tier1", &t1), ("tier2", &t2)] {
        let out = rt.execute(&pol(tier)).unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{tier}: {}", String::from_utf8_lossy(&out.stderr));
        assert!(
            stdout.contains(&format!("TIER_GUARD_OK:{tier}")),
            "{tier}: child probe did not emit sentinel; stdout={stdout}"
        );
    }
    let pk_stdout = out_d.join("pk_stdout.txt");
    let pk = t2
        .execute_stdout_to_file_with_profile(
            &pol("pure_kernel"),
            &pk_stdout,
            4096,
            SeccompProfile::PureKernel,
        )
        .unwrap();
    assert!(pk.status.success(), "pk: {}", String::from_utf8_lossy(&pk.stderr));
    assert!(fs::read_to_string(&pk_stdout).unwrap().contains("PURE_KERNEL_OK"));
}
