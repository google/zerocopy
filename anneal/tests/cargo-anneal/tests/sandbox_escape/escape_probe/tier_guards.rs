// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tier 2 seccomp-BPF syscall guards and Tier 1 capability and `/dev` tmpfs
//! quota checks exercised by the child escape probe.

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
