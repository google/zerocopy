// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for sandbox wall-clock timeout, output sanitization,
//! Tier 1 PID 1 reaping, and unsandboxed process-group descendant reaping.
//!
//! `wall_clock_timeout_kills_process_group_in_tier1_and_tier2` and
//! `tier1_as_pid1_prevents_post_exit_out_writes` are invoked through root
//! `#[test]` wrappers in `sandbox_escape.rs` so CI exact-name selection stays
//! prefix-free; the remaining `#[test]` items run under `timeout_and_pid1::` in
//! workspace test runs.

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

/// Verifies that Tier 1 `bwrap --as-pid-1` runs the confined child as PID 1
/// and synchronously reaps descendants on PID 1 exit — even a
/// `setsid()`-detached grandchild that escapes outer process-group signaling.
///
/// Production Tier 1 seccomp-BPF denies `fork()` with `EPERM` on
/// `x86_64`/`aarch64` (verified separately by
/// `timeout_reaps_sigterm_ignoring_child_and_sanitizes_output` and
/// `tier1_bwrap_enforces_seccomp_and_disables_nested_userns`). This test first
/// confirms seccomp is enabled by default, then disables
/// `runtime.bwrap_seccomp_active` strictly for these defense-in-depth PID 1
/// trials so `fork()` succeeds and exercises `--as-pid-1` directly.
pub(super) fn tier1_as_pid1_prevents_post_exit_out_writes() {
    if let Ok(spec) = env::var("ANNEAL_PID1_LATE_WRITE") {
        use std::{io::Read as _, os::fd::FromRawFd as _};

        let (forked_path, late_path) = spec
            .split_once('|')
            .expect("ANNEAL_PID1_LATE_WRITE must be '<forked_path>|<late_path>'");
        // SAFETY: `getpid()` has no preconditions.
        let self_pid = unsafe { libc::getpid() };
        assert_eq!(
            self_pid, 1,
            "expected Tier 1 child to run as PID 1 under bwrap --as-pid-1, got {self_pid}"
        );

        // Pre-allocate path and pipes before `fork()` so the grandchild invokes
        // strictly POSIX async-signal-safe libc syscalls.
        let c_late = CString::new(late_path.as_bytes()).expect("valid late path");
        let mut ready_fds = [-1 as libc::c_int; 2];
        let mut exit_fds = [-1 as libc::c_int; 2];
        // SAFETY: both arrays are valid writable 2-element `c_int` buffers.
        assert_eq!(
            unsafe { libc::pipe2(ready_fds.as_mut_ptr(), libc::O_CLOEXEC) },
            0,
            "pipe2(ready) failed: {}",
            std::io::Error::last_os_error()
        );
        assert_eq!(
            unsafe { libc::pipe2(exit_fds.as_mut_ptr(), libc::O_CLOEXEC) },
            0,
            "pipe2(exit) failed: {}",
            std::io::Error::last_os_error()
        );

        // SAFETY: grandchild executes strictly POSIX async-signal-safe libc
        // syscalls (`close`, `setsid`, `write`, `read`, `clock_gettime`,
        // `nanosleep`, `open`, `write`, `close`, `_exit`) with zero
        // allocations or Rust stdlib locks.
        let pid = unsafe { libc::fork() };
        assert!(
            pid >= 0,
            "fork() failed in Tier 1 PID 1 test: {}",
            std::io::Error::last_os_error()
        );
        if pid == 0 {
            unsafe {
                let _ = libc::close(ready_fds[0]);
                let _ = libc::close(exit_fds[1]);
                // Detach from PID 1's session and process group so only
                // kernel PID-namespace teardown (not host
                // `kill(-pgid, SIGKILL)`) can reap this grandchild on PID 1
                // exit.
                let ok: u8 = if libc::setsid() >= 0 { b'1' } else { b'0' };
                let _ = libc::write(ready_fds[1], (&ok as *const u8).cast(), 1);
                let _ = libc::close(ready_fds[1]);
                // Close inherited stdio so that if PID-ns reaping ever broke,
                // `runtime.execute()` returns promptly instead of stalling on
                // pipe EOF and the host catches the late write.
                let _ = libc::close(libc::STDIN_FILENO);
                let _ = libc::close(libc::STDOUT_FILENO);
                let _ = libc::close(libc::STDERR_FILENO);
                // Block until PID 1 closes `exit_fds[1]` during exit so host
                // scheduling jitter before `_exit(0)` cannot trigger a
                // pre-exit write.
                let mut byte = 0u8;
                loop {
                    let n = libc::read(exit_fds[0], (&mut byte as *mut u8).cast(), 1);
                    if n >= 0 {
                        break;
                    }
                    if std::io::Error::last_os_error().raw_os_error() != Some(libc::EINTR) {
                        break;
                    }
                }
                let _ = libc::close(exit_fds[0]);
                let target_ms = mono_now_ms_raw().saturating_add(100);
                forked_child_sleep_until_and_write(target_ms, c_late.as_ptr(), false);
            }
        }

        // SAFETY: `ready_fds[1]` and `exit_fds[0]` are valid open pipe FDs
        // owned by this process; `ready_fds[0]` is handed to `File` for safe
        // reading and automatic close.
        let mut ready_reader = unsafe {
            let _ = libc::close(ready_fds[1]);
            let _ = libc::close(exit_fds[0]);
            fs::File::from_raw_fd(ready_fds[0])
        };
        let mut ready_byte = [0u8; 1];
        ready_reader.read_exact(&mut ready_byte).expect("read grandchild readiness byte");
        drop(ready_reader);
        assert_eq!(ready_byte[0], b'1', "grandchild setsid() failed inside Tier 1 PID namespace");
        fs::write(forked_path, b"pid1-forked-setsid\n").expect("write forked marker");
        // Exit PID 1 immediately without libtest teardown delay; kernel
        // `do_exit()` closes `exit_fds[1]` and synchronously zaps the PID
        // namespace before `bwrap` returns.
        // SAFETY: `_exit(0)` terminates PID 1 cleanly.
        unsafe { libc::_exit(0) };
    }

    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap().to_path_buf();
    let mut runtime = force_tier1_runtime(&exe, &exe_dir).unwrap();
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    assert!(
        runtime.bwrap_seccomp_active,
        "default Tier 1 runtime must enable seccomp-BPF on x86_64/aarch64"
    );
    runtime.bwrap_seccomp_active = false;

    for trial in 0..10 {
        let base_dir = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(base_dir.path()).unwrap();
        let out_dir = base.join("out");
        let tmp_dir = base.join("tmp");
        create_dir_mode(&out_dir, 0o700).unwrap();
        create_dir_mode(&tmp_dir, 0o700).unwrap();

        let ro_mounts = Vec::new();
        let rw_out = MountSpec { host: out_dir.clone(), child: PathBuf::from("/work/out") };
        let rw_tmp = MountSpec { host: tmp_dir.clone(), child: PathBuf::from("/work/tmp") };
        let mut extra_env = BTreeMap::new();
        extra_env.insert(
            "ANNEAL_PID1_LATE_WRITE".to_string(),
            "/work/out/forked.txt|/work/out/late.txt".to_string(),
        );
        let policy = SandboxPolicy {
            exec_bin: exe.clone(),
            args: vec![
                "--exact".to_string(),
                "tier1_as_pid1_prevents_post_exit_out_writes".to_string(),
                "--nocapture".to_string(),
                "--test-threads=1".to_string(),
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
        assert!(
            out_dir.join("forked.txt").exists(),
            "trial {trial}: child did not confirm PID 1 and fork()"
        );
        std::thread::sleep(Duration::from_millis(250));
        assert!(
            !out_dir.join("late.txt").exists(),
            "trial {trial}: descendant outlived Tier 1 bwrap and wrote out/late.txt"
        );
    }
}

fn mono_now_ms() -> u64 {
    let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    // SAFETY: `ts` is a valid writable `timespec` pointer for
    // `CLOCK_MONOTONIC`.
    let rc = unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts) };
    assert_eq!(rc, 0, "clock_gettime(CLOCK_MONOTONIC) failed");
    let secs = u64::try_from(ts.tv_sec).unwrap_or(0);
    let nanos = u64::try_from(ts.tv_nsec).unwrap_or(0);
    secs.saturating_mul(1_000).saturating_add(nanos / 1_000_000)
}

fn sleep_until_mono_ms(target_ms: u64) {
    loop {
        let now = mono_now_ms();
        if now >= target_ms {
            return;
        }
        std::thread::sleep(Duration::from_millis(target_ms - now));
    }
}

/// Strictly async-signal-safe `CLOCK_MONOTONIC` reader in milliseconds for use
/// inside post-`fork()` child paths.
unsafe fn mono_now_ms_raw() -> u64 {
    let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts) } != 0 {
        unsafe { libc::_exit(99) };
    }
    if ts.tv_sec < 0 {
        0
    } else {
        (ts.tv_sec as u64)
            .saturating_mul(1_000)
            .saturating_add((ts.tv_nsec.max(0) as u64) / 1_000_000)
    }
}

/// Strictly async-signal-safe late-writer routine for a post-`fork()` child in
/// a multithreaded `libtest` process: uses only POSIX async-signal-safe libc
/// syscalls (`clock_gettime`, `nanosleep`, `open`, `write`, `close`, `_exit`)
/// with zero allocations or Rust stdlib locks.
///
/// # Safety
/// `c_path` must be a valid NUL-terminated path allocated before `fork()`.
unsafe fn forked_child_sleep_until_and_write(
    target_ms: u64,
    c_path: *const libc::c_char,
    hold_after_write: bool,
) -> ! {
    loop {
        let now_ms = unsafe { mono_now_ms_raw() };
        if now_ms >= target_ms {
            break;
        }
        let rem_ms = target_ms - now_ms;
        let req = libc::timespec {
            tv_sec: (rem_ms / 1_000) as libc::time_t,
            tv_nsec: ((rem_ms % 1_000) * 1_000_000) as libc::c_long,
        };
        let _ = unsafe { libc::nanosleep(&req, std::ptr::null_mut()) };
    }
    let fd = unsafe {
        libc::open(c_path, libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC, 0o600 as libc::c_uint)
    };
    if fd >= 0 {
        let payload = b"escaped";
        let _ = unsafe { libc::write(fd, payload.as_ptr().cast(), payload.len()) };
        let _ = unsafe { libc::close(fd) };
    }
    if hold_after_write {
        let hold = libc::timespec { tv_sec: 30, tv_nsec: 0 };
        let _ = unsafe { libc::nanosleep(&hold, std::ptr::null_mut()) };
    }
    unsafe { libc::_exit(0) };
}

fn make_work_dirs(name: &str) -> (tempfile::TempDir, PathBuf, PathBuf, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let out = base.join("out");
    let tmp = base.join("tmp");
    create_dir_mode(&out, 0o700).unwrap();
    create_dir_mode(&tmp, 0o700).unwrap();
    let late = out.join(name);
    (dir, out, tmp, late)
}

fn run_self(
    rt: &SandboxRuntime,
    out_dir: &Path,
    tmp_dir: &Path,
    test_fn: &str,
    (k, v): (&str, &str),
    timeout: Duration,
) -> Result<std::process::Output, cargo_anneal::Failure> {
    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    rt.execute(&SandboxPolicy {
        exec_bin: exe,
        args: vec![
            format!("timeout_and_pid1::{test_fn}"),
            "--exact".into(),
            "--nocapture".into(),
            "--test-threads=1".into(),
        ],
        ro_mounts: Vec::new(),
        rw_out: MountSpec { host: out_dir.to_path_buf(), child: "/work/out".into() },
        rw_tmp: MountSpec { host: tmp_dir.to_path_buf(), child: "/work/tmp".into() },
        child_cwd: None,
        extra_env: BTreeMap::from([(k.into(), v.into())]),
        timeout,
    })
}

/// Verifies clean stream pass-through, `SIGTERM`-ignoring wall-clock timeout
/// enforcement (`code == 2`, `phase == "sandbox-timeout"`), ANSI/control/bidi
/// output sanitization, and late-writer reaping across Tier 1, Tier 2, and
/// `SandboxMode::Unsandboxed`.
///
/// Tier 1 and Tier 2 install the seccomp-BPF filter on `x86_64`/`aarch64`,
/// which denies `fork()` with `EPERM` while permitting `clone(CLONE_THREAD)`;
/// those legs assert `fork()` is denied and spawn a background thread as the
/// late writer, whereas `SandboxMode::Unsandboxed` asserts `fork()` succeeds
/// and verifies process-group reaping of the forked descendant.
#[test]
fn timeout_reaps_sigterm_ignoring_child_and_sanitizes_output() {
    use std::{io::Write as _, sync::mpsc};

    if let Ok(mode) = env::var("ANNEAL_TIMEOUT_MODE") {
        if mode == "clean" {
            println!("clean_out");
            eprintln!("clean_err");
            let _ = std::io::stdout().flush();
            let _ = std::io::stderr().flush();
            return;
        }
        let mut parts = mode.splitn(3, '|');
        let kind = parts.next().expect("mode kind");
        let ready_path = parts.next().expect("ready_path");
        let late_path = parts.next().expect("late_path").to_string();

        // SAFETY: installing `SIG_IGN` for `SIGTERM` is async-signal-safe.
        unsafe { libc::signal(libc::SIGTERM, libc::SIG_IGN) };

        // Sample the target write time *inside the spawned child* 3000 ms
        // ahead (1000 ms longer than the 2 s post-spawn timeout), so neither
        // pre-spawn sandbox setup nor child startup latency or host poll
        // jitter can move the write ahead of SIGKILL, and persist it to
        // `ready_path` so the host always waits past the actual target
        // instant.
        let write_at_ms = mono_now_ms() + 3_000;
        fs::write(ready_path, write_at_ms.to_string()).expect("write ready_at");

        match kind {
            "thread" => {
                #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
                {
                    // SAFETY: seccomp denies `fork()` with `EPERM`; if a bug
                    // ever allowed it, the child exits immediately.
                    let pid = unsafe { libc::fork() };
                    if pid == 0 {
                        unsafe { libc::_exit(0) };
                    }
                    assert_eq!(pid, -1, "expected seccomp to deny fork() in sandboxed tier");
                    assert_eq!(
                        std::io::Error::last_os_error().raw_os_error(),
                        Some(libc::EPERM),
                        "expected EPERM from seccomp-denied fork()"
                    );
                }
                let (tx, rx) = mpsc::channel();
                std::thread::spawn(move || {
                    let _ = tx.send(());
                    sleep_until_mono_ms(write_at_ms);
                    let _ = fs::write(&late_path, b"escaped");
                    std::thread::sleep(Duration::from_secs(30));
                });
                rx.recv().expect("late-writer thread started");
            }
            "fork" => {
                // Allocate the C path before `fork()` so the child invokes
                // strictly async-signal-safe syscalls.
                let c_path = CString::new(late_path.as_bytes()).expect("valid late path");
                // SAFETY: child executes strictly async-signal-safe syscalls
                // via `forked_child_sleep_until_and_write` and `_exit`s.
                let pid = unsafe { libc::fork() };
                assert!(
                    pid >= 0,
                    "fork failed in unsandboxed mode: {}",
                    std::io::Error::last_os_error()
                );
                if pid == 0 {
                    // SAFETY: `c_path` was allocated before `fork()`.
                    unsafe {
                        forked_child_sleep_until_and_write(write_at_ms, c_path.as_ptr(), true)
                    };
                }
            }
            other => panic!("unexpected ANNEAL_TIMEOUT_MODE kind: {other}"),
        }

        // Emit markers only after the late writer is live so the timeout
        // excerpt proves startup and thread/descendant creation completed
        // before SIGKILL fired.
        println!("out_ok \x1b[31mred\x1b[0m\x1b]0;t\x07\u{202e}");
        eprintln!("err_ok \x1b[32mgrn\x1b[0m\x01");
        let _ = std::io::stdout().flush();
        let _ = std::io::stderr().flush();
        std::thread::sleep(Duration::from_secs(30));
        return;
    }

    let (_dir, out, tmp, late) = make_work_dirs("late_timeout.txt");
    let ready = out.join("ready_at.txt");
    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap();
    let rts = [
        (
            "tier1",
            force_tier1_runtime(&exe, exe_dir).unwrap(),
            "thread",
            "/work/out/ready_at.txt".to_string(),
            "/work/out/late_timeout.txt".to_string(),
        ),
        (
            "tier2",
            force_tier2_runtime(&exe, exe_dir).unwrap(),
            "thread",
            ready.to_str().unwrap().to_string(),
            late.to_str().unwrap().to_string(),
        ),
        (
            "unsandboxed",
            SandboxRuntime::probe(SandboxMode::Unsandboxed, &exe, exe_dir, &tmp).unwrap(),
            "fork",
            ready.to_str().unwrap().to_string(),
            late.to_str().unwrap().to_string(),
        ),
    ];

    let t = "timeout_reaps_sigterm_ignoring_child_and_sanitizes_output";
    for (label, rt, kind, child_ready, child_late) in &rts {
        let _ = fs::remove_file(&ready);
        let ok =
            run_self(rt, &out, &tmp, t, ("ANNEAL_TIMEOUT_MODE", "clean"), Duration::from_secs(5))
                .unwrap();
        assert!(ok.status.success(), "{label}: clean run failed");
        assert_eq!(ok.stderr, b"clean_err\n", "{label}: unexpected clean stderr");
        assert!(
            String::from_utf8_lossy(&ok.stdout).contains("clean_out\n"),
            "{label}: missing clean stdout"
        );

        let start = Instant::now();
        let mode = format!("{kind}|{child_ready}|{child_late}");
        let err =
            run_self(rt, &out, &tmp, t, ("ANNEAL_TIMEOUT_MODE", &mode), Duration::from_secs(2))
                .unwrap_err();
        assert!(
            start.elapsed() < Duration::from_secs(15),
            "{label}: timeout took {:?}",
            start.elapsed()
        );
        assert!(err.code == 2 && err.phase == "sandbox-timeout", "{label}: {err}");
        for nd in [
            "sandboxed child exceeded wall-clock timeout of 2s",
            "partial output (stdout+stderr, middle-elided):",
            "out_ok red\n",
            "[stderr]\nerr_ok grn\n",
        ] {
            assert!(err.message.contains(nd), "{label}: missing {nd:?}: {}", err.message);
        }
        assert!(
            !err.message.contains(['\x1b', '\x01', '\u{202e}']),
            "{label}: unsanitized control/bidi char in {}",
            err.message
        );
        let write_at_ms: u64 = fs::read_to_string(&ready)
            .unwrap_or_else(|e| panic!("{label}: missing ready_at.txt: {e}"))
            .trim()
            .parse()
            .expect("valid write_at_ms");
        sleep_until_mono_ms(write_at_ms + 300);
        assert!(!late.exists(), "{label}: late writer survived timeout");
    }
}

/// Verifies that in `SandboxMode::Unsandboxed` (where `fork()` is permitted;
/// Tier 1 and Tier 2 seccomp-deny `fork()` with `EPERM`, verified above), an
/// early-exiting leader's process group is reaped promptly so a pipe-holding
/// forked descendant neither stalls pipe EOF nor survives to write later.
#[test]
fn early_parent_exit_reaps_pipe_holding_descendants_unsandboxed() {
    if let Ok(spec) = env::var("ANNEAL_EXIT_DESC") {
        let (forked_path, out_file) =
            spec.split_once('|').expect("ANNEAL_EXIT_DESC must be '<forked_path>|<late_path>'");
        // Pre-allocate path and compute target instant before `fork()` so the
        // child invokes strictly async-signal-safe syscalls. The 500 ms delay
        // is 20x the 25 ms leader-exit poll ceiling; afterwards the child holds
        // inherited pipes open for 30 s so an unkilled descendant both stalls
        // `execute()` and creates the file.
        let c_path = CString::new(out_file.as_bytes()).expect("valid out_file");
        let target_ms = mono_now_ms() + 500;
        // SAFETY: child executes strictly async-signal-safe syscalls via
        // `forked_child_sleep_until_and_write` and `_exit`s.
        let pid = unsafe { libc::fork() };
        assert!(pid >= 0, "fork failed in unsandboxed mode: {}", std::io::Error::last_os_error());
        if pid == 0 {
            // SAFETY: `c_path` was allocated before `fork()`.
            unsafe { forked_child_sleep_until_and_write(target_ms, c_path.as_ptr(), true) };
        }
        // Record `target_ms` after confirming `fork()` succeeded so the host
        // both proves this test body ran and waits past the actual write
        // deadline.
        fs::write(forked_path, target_ms.to_string()).expect("write forked_exit marker");
        // Exit immediately without libtest teardown delay so the leader-exit
        // reap fires well before the descendant's 500 ms sleep elapses.
        // SAFETY: `_exit(0)` terminates this test-runner child cleanly.
        unsafe { libc::_exit(0) };
    }

    let (_dir, out, tmp, late) = make_work_dirs("late_exit.txt");
    let forked = out.join("forked_exit.txt");
    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap();
    let rt = SandboxRuntime::probe(SandboxMode::Unsandboxed, &exe, exe_dir, &tmp).unwrap();

    let t = "early_parent_exit_reaps_pipe_holding_descendants_unsandboxed";
    let env_val = format!("{}|{}", forked.to_str().unwrap(), late.to_str().unwrap());
    let start = Instant::now();
    let res = run_self(&rt, &out, &tmp, t, ("ANNEAL_EXIT_DESC", &env_val), Duration::from_secs(10))
        .unwrap();
    assert!(res.status.success(), "child failed: {}", String::from_utf8_lossy(&res.stderr));
    assert!(
        start.elapsed() < Duration::from_secs(3),
        "early exit stalled on pipe-holding descendant: {:?}",
        start.elapsed()
    );
    let target_ms: u64 = fs::read_to_string(&forked)
        .unwrap_or_else(|e| panic!("child did not confirm fork(): missing forked_exit.txt: {e}"))
        .trim()
        .parse()
        .expect("valid target_ms");
    sleep_until_mono_ms(target_ms + 300);
    assert!(!late.exists(), "descendant survived early parent exit");
}
