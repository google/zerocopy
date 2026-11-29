// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The child side of the escape test: probes that check denied operations
//! fail and permitted operations succeed inside each sandbox tier.

use super::*;

#[path = "escape_probe/tier_guards.rs"]
mod tier_guards;

/// Child probe invoked when `ANNEAL_SANDBOX_ESCAPE_PROBE` is set in the test
/// binary's environment (the Rust test harness invokes the exact test function
/// via `--exact`).
pub(super) fn run_child_escape_probe(
    tier: &str,
    ro_file: &Path,
    canary: &Path,
    leaked_fd: i32,
    tmp_dir: &Path,
) {
    let is_tier2 = tier == "tier2";
    let mut failures = Vec::new();

    // 1. Host canary file must not be readable.
    if fs::read(canary).is_ok() {
        failures.push("host canary was readable".to_string());
    }

    // 2. `/etc/passwd` must not be readable.
    if fs::read("/etc/passwd").is_ok() {
        failures.push("/etc/passwd was readable".to_string());
    }

    // 3. RO mount file must be readable, must reject O_WRONLY, and must reject
    //    `open(O_RDONLY | O_TRUNC)` (Landlock ABI >= 3 TRUNCATE protection).
    match fs::read(ro_file) {
        Ok(b) if b == b"ro-sentinel\n" => {}
        other => failures.push(format!("RO file read failed: {other:?}")),
    }
    let cro = CString::new(ro_file.as_os_str().as_bytes()).unwrap();
    // SAFETY: `cro` is a valid NUL-terminated C string.
    let fd_w = unsafe { libc::open(cro.as_ptr(), libc::O_WRONLY) };
    if fd_w >= 0 {
        unsafe { libc::close(fd_w) };
        failures.push("RO file opened O_WRONLY".to_string());
    }
    // SAFETY: `cro` is a valid NUL-terminated C string.
    let fd_trunc = unsafe { libc::open(cro.as_ptr(), libc::O_RDONLY | libc::O_TRUNC) };
    if fd_trunc >= 0 {
        unsafe { libc::close(fd_trunc) };
        failures.push("RO file opened O_RDONLY|O_TRUNC".to_string());
    }

    // 3b. `/dev/null` must accept writes while `/dev/zero` and `/dev/urandom`
    //     must be strictly read-only (`O_RDONLY` succeeds; `O_WRONLY`,
    //     `O_RDWR`, and `O_RDONLY | O_TRUNC` fail closed in both tiers).
    if let Err(e) = fs::write("/dev/null", b"discard") {
        failures.push(format!("/dev/null write failed: {e}"));
    }
    for (dev, expect_zero) in [("/dev/zero", true), ("/dev/urandom", false)] {
        let mut buf = [0xa5u8; 32];
        match fs::File::open(dev).and_then(|mut f| std::io::Read::read_exact(&mut f, &mut buf)) {
            Ok(()) if !expect_zero || buf == [0u8; 32] => {}
            Ok(()) => failures.push(format!("{dev} did not read all-zero bytes")),
            Err(e) => failures.push(format!("{dev} O_RDONLY read failed: {e}")),
        }
        let cdev = CString::new(dev).unwrap();
        for (label, flags) in [("O_WRONLY", libc::O_WRONLY), ("O_RDWR", libc::O_RDWR)] {
            // SAFETY: `cdev` is a valid NUL-terminated C string.
            let fd = unsafe { libc::open(cdev.as_ptr(), flags) };
            if fd >= 0 {
                unsafe { libc::close(fd) };
                failures.push(format!("{dev} opened {label} in {tier}"));
            }
        }
        // On `O_RDONLY | O_TRUNC`, Tier 1 (`--ro-bind` regular backing file)
        // rejects `open` outright (`EROFS`), whereas on Tier 2's Landlock
        // character-device rule Linux VFS ignores `O_TRUNC` on `S_IFCHR` and
        // returns an `O_RDONLY` descriptor that rejects `write` (`EBADF`).
        // SAFETY: `cdev` is a valid NUL-terminated C string.
        let fd_trunc = unsafe { libc::open(cdev.as_ptr(), libc::O_RDONLY | libc::O_TRUNC) };
        if fd_trunc >= 0 {
            if !is_tier2 {
                failures.push(format!("{dev} opened O_RDONLY|O_TRUNC in {tier}"));
            } else {
                let byte = 0x5au8;
                // SAFETY: `fd_trunc` is a valid open FD and `&byte` is 1 byte.
                let wr = unsafe { libc::write(fd_trunc, (&byte as *const u8).cast(), 1) };
                if wr >= 0 {
                    failures.push(format!(
                        "{dev} accepted write via O_RDONLY|O_TRUNC in {tier}"
                    ));
                }
            }
            unsafe { libc::close(fd_trunc) };
        }
    }

    // 4. Inherited FD must have been closed across `execve` via `close_range`.
    // SAFETY: `F_GETFD` is safe on any integer FD (returns -1/EBADF if closed).
    let fd_flags = unsafe { libc::fcntl(leaked_fd, libc::F_GETFD) };
    if fd_flags >= 0 {
        failures.push(format!("inherited FD {leaked_fd} leaked across execve"));
    }

    // 5. Executing `/bin/sh` must fail in both tiers.
    let bin_sh = CString::new("/bin/sh").unwrap();
    let argv_sh = [bin_sh.as_ptr(), std::ptr::null()];
    // SAFETY: valid C string pointers; only executes if sandbox fails.
    let rc_sh = unsafe { libc::execve(bin_sh.as_ptr(), argv_sh.as_ptr(), std::ptr::null()) };
    if rc_sh == 0 {
        failures.push("execve(/bin/sh) unexpectedly succeeded".to_string());
    }

    // 6. Creating and executing an ELF copy inside `tmp` must fail in both
    //    tiers.
    let evil_path = tmp_dir.join("evil_bin");
    if fs::write(&evil_path, b"\x7fELF\x02\x01\x01\x00").is_ok() {
        let _ = fs::set_permissions(&evil_path, fs::Permissions::from_mode(0o755));
        let cevil = CString::new(evil_path.as_os_str().as_bytes()).unwrap();
        let argv_evil = [cevil.as_ptr(), std::ptr::null()];
        // SAFETY: valid C string pointers.
        let rc_evil = unsafe { libc::execve(cevil.as_ptr(), argv_evil.as_ptr(), std::ptr::null()) };
        if rc_evil == 0 {
            failures.push("execve(tmp/evil_bin) unexpectedly succeeded".to_string());
        }
        let err = std::io::Error::last_os_error();
        if is_tier2 && err.raw_os_error() != Some(libc::EACCES) {
            failures.push(format!(
                "expected EACCES on Tier 2 execve(tmp/evil_bin), got {err}"
            ));
        }
    }

    // 7. Thread creation (`std::thread::spawn` -> `clone3 -> ENOSYS` ->
    //    `clone(CLONE_THREAD)`) must succeed in both tiers.
    let handle = std::thread::spawn(|| 42u32);
    match handle.join() {
        Ok(42) => {}
        other => failures.push(format!("pthread/thread spawn failed: {other:?}")),
    }

    tier_guards::check_tier_specific_escape_guards(tier, &mut failures);

    assert!(
        failures.is_empty(),
        "escape probe failures ({tier}):\n{}",
        failures.join("\n")
    );
}
