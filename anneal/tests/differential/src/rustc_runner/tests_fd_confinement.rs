// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit tests for `/proc/self/fd` confinement, multihop symlink resolution, and
//! tight `RLIMIT_NOFILE` staging bounds.

use super::*;

#[cfg(target_os = "linux")]
pub(super) fn open_pinned_proc_dir_fd_and_child_open_reject_parent_traversal() {
    use std::os::fd::{AsFd as _, AsRawFd as _};

    let tmp = tempfile::tempdir().expect("tempdir");
    let base = fs::canonicalize(tmp.path()).expect("canon root");
    let inner = base.join("inner");
    let sub = inner.join("sub");
    let outside = base.join("outside");
    for d in [&sub, &outside] {
        fs::create_dir_all(d).unwrap();
    }
    let inner_fd = open_dir_handle_no_symlinks(&inner, None, "inner").unwrap();
    let raw = inner_fd.as_raw_fd();

    for bad_seg in [c"", c".", c"..", c"sub/x"] {
        let err = open_child_dir_nofollow(inner_fd.as_fd(), bad_seg, None, "child").unwrap_err();
        assert!(err.contains("traverse"), "{bad_seg:?} -> {err}");
    }

    let valid_sub =
        open_pinned_proc_dir_fd(Path::new(&format!("/proc/self/fd/{raw}/sub")), "valid proc sub")
            .expect("direct child dir via /proc/self/fd must open");
    drop(valid_sub);

    let esc_path = PathBuf::from(format!("/proc/self/fd/{raw}/../outside"));
    let err = open_pinned_proc_dir_fd(&esc_path, "escaped proc path").unwrap_err();
    assert!(err.contains("traversal"), "{err}");
}

#[cfg(unix)]
pub(super) fn confined_subdir_multihop_symlink_via_root_resolves_against_root_fd() {
    use std::os::{fd::AsFd as _, unix::fs::symlink};

    let tmp = tempfile::tempdir().expect("tempdir");
    let base = fs::canonicalize(tmp.path()).expect("canon root");
    let lib = base.join("lib");
    let dst = base.join("dst");
    let lib_neg = base.join("lib-neg");
    for d in [lib.join("sub"), lib.join("sub2"), lib.join("sub3"), lib_neg.join("sub")] {
        fs::create_dir_all(d).unwrap();
    }

    // Hop 1 returns to `lib/` (`sub/a.so -> ../b.so`, `b.so -> real.so`)
    // while a decoy `sub/b.so` exists inside `cur_fd`.
    fs::write(lib.join("real.so"), b"genuine-from-root").unwrap();
    fs::write(lib.join("sub/b.so"), b"wrong-subdir-decoy").unwrap();
    symlink("real.so", lib.join("b.so")).unwrap();
    symlink("../b.so", lib.join("sub/a.so")).unwrap();

    // Hop 2 from `lib/` enters another subdir (`sub2/c.so -> ../d.so`,
    // `d.so -> sub3/e.so`).
    fs::write(lib.join("sub3/e.so"), b"hop-via-root-to-sub3").unwrap();
    symlink("sub3/e.so", lib.join("d.so")).unwrap();
    symlink("../d.so", lib.join("sub2/c.so")).unwrap();

    assert!(
        inspect_sysroot_lib_dir_tree(&lib, true, "confined multihop lib")
            .expect("subdir symlink hopping back to root must pass inspection")
    );
    let root_fd = open_dir_handle_no_symlinks(&lib, None, "confined multihop lib").unwrap();
    copy_validated_subtree_from_fd_with_filter(
        root_fd.as_fd(),
        &lib,
        &dst,
        Some(&lib),
        false,
        "confined multihop lib",
        |_, _, _| false,
    )
    .expect("copy_validated_subtree must read hop 2 from root_fd");
    assert_eq!(fs::read(dst.join("sub/a.so")).unwrap(), b"genuine-from-root");
    assert_eq!(fs::read(dst.join("sub2/c.so")).unwrap(), b"hop-via-root-to-sub3");

    // Ensure hop 2 returning to `root_fd` never falls back to `cur_fd`:
    // `only_in_sub.so` exists only in `sub/`, not in `lib_neg/`.
    fs::write(lib_neg.join("sub/only_in_sub.so"), b"decoy").unwrap();
    symlink("only_in_sub.so", lib_neg.join("root_hop.so")).unwrap();
    symlink("../root_hop.so", lib_neg.join("sub/bad.so")).unwrap();
    let neg_err = inspect_sysroot_lib_dir_tree(&lib_neg, true, "neg lib").unwrap_err();
    assert!(!neg_err.is_empty());
}

#[cfg(unix)]
pub(super) fn freeze_staging_dir_bounded_fds_under_tight_rlimit_nofile() {
    use std::os::unix::fs::PermissionsExt as _;

    if env::var_os("ANNEAL_TEST_RLIMIT_NOFILE_CHILD").is_none() {
        let exe = env::current_exe().expect("current test exe");
        let status = std::process::Command::new(exe)
            .env("ANNEAL_TEST_RLIMIT_NOFILE_CHILD", "1")
            .args([
                "--exact",
                "rustc_runner::tests::freeze_staging_dir_bounded_fds_under_tight_rlimit_nofile",
                "--test-threads=1",
            ])
            .status()
            .expect("spawn isolated RLIMIT_NOFILE child test");
        assert!(status.success(), "child test exited with {status}");
        return;
    }

    // Isolated child test process: safe to lower process `RLIMIT_NOFILE`.
    let mut cur_lim = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    // SAFETY: `cur_lim` is valid writable storage for `getrlimit`.
    assert_eq!(unsafe { libc::getrlimit(libc::RLIMIT_NOFILE, &mut cur_lim) }, 0);
    let live_fds = fs::read_dir("/proc/self/fd")
        .or_else(|_| fs::read_dir("/dev/fd"))
        .map(|it| u64::try_from(it.count()).unwrap_or(64))
        .unwrap_or(32);
    let tight_soft = cur_lim.rlim_cur.min(live_fds.saturating_add(48).max(96));
    let num_dirs = usize::try_from(tight_soft).unwrap_or(1024).saturating_add(120).max(300);
    let new_lim = libc::rlimit { rlim_cur: tight_soft, rlim_max: cur_lim.rlim_max };
    // SAFETY: `tight_soft <= cur_lim.rlim_cur <= cur_lim.rlim_max`.
    assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &new_lim) }, 0);

    let tmp = tempfile::tempdir().expect("tempdir");
    let (_, staging) =
        ImmutableStagingDir::build_and_pin(tmp, "many dirs staging", |_, pinned_root| {
            for i in 0..num_dirs {
                let d = pinned_root.join(format!("d{}", i / 40)).join(format!("leaf-{i}"));
                fs::create_dir_all(&d).map_err(|e| format!("mkdir {}: {e}", d.display()))?;
                fs::write(d.join("f.txt"), b"ok")
                    .map_err(|e| format!("write {}: {e}", d.display()))?;
            }
            Ok(())
        })
        .expect("bounded-FD freeze must succeed under tight RLIMIT_NOFILE");

    let root_mode = fs::metadata(staging.pin_path(Path::new("")))
        .expect("stat staging root")
        .permissions()
        .mode()
        & 0o777;
    assert_eq!(root_mode, 0o555);
    let sample = staging.pin_path(Path::new("d0/leaf-0"));
    assert_eq!(fs::metadata(&sample).unwrap().permissions().mode() & 0o777, 0o555);
    assert_eq!(fs::read(sample.join("f.txt")).unwrap(), b"ok");
}
