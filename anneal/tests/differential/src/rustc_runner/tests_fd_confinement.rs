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

#[test]
fn lean_compiler_entry_filter_and_etxtbsy_classify_variants() {
    let sub = [OsString::from("Sub")];
    let c = |s, n, d| is_lean_compiler_or_static_entry(s, OsStr::new(n), d);
    assert!(c(&[], "libfoo.a", false) && c(&sub, "libbar.a", false) && !c(&[], "Init", true));
    assert!(["dir.a", "Std", "Lean", "Lake", "LeanIR"].iter().all(|n| c(&[], n, true)));
    let kf =
        ["Init.ilean", "Std.olean", "Lean.c", "Lake.olean", "LeanIR.c", "LeanChecker", "Leanc"];
    assert!(kf.iter().all(|n| c(&[], n, false)));
    let nf = ["Std", "Lake", "LeanIR", "StdX.olean", "libleanshared.so"];
    assert!(nf.iter().all(|n| !c(&[], n, false)));
    assert!(["Lake", "Std.olean", "Core.ilean", "Leanc"].iter().all(|n| !c(&sub, n, *n == "Lake")));
    let et = is_transient_etxtbsy;
    let lf = |m: &str| et(&Termination::LaunchFailed(m.into()));
    assert!(lf("Text file busy") && lf("spawn: os error 26") && !lf("Permission denied"));
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        assert!(!et(&Termination::Exited(ExitStatus::from_raw(26 << 8))));
    }
}

#[test]
fn path_normalization_canonical_match_and_child_path_filter() {
    let pn = Path::new;
    let np = |s| normalize_no_parent_dirs(pn(s), "t");
    let ps = |p: &Path| path_slashes_utf8(p, "t");
    assert_eq!((np("./a/./b"), np("/a/./b/.")), (Ok("a/b".into()), Ok("/a/b".into())));
    assert!(np("a/../b").unwrap_err().contains("..") && np("/a/..").unwrap_err().contains(".."));
    assert_eq!(ps(pn("a/b/c.rs")), Ok("a/b/c.rs".into()));
    assert!(["./a", "a/../b", "/abs/a"].iter().all(|s| ps(pn(s)).is_err()));
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let j = |s: &str| base.join(s);
    for d in ["w/rel", "o", "p", "l", "t", "s/b", "s/l"] {
        fs::create_dir_all(j(d)).unwrap();
    }
    let (w, o, p, l, t, s, sb, sl) =
        (j("w"), j("o"), j("p"), j("l"), j("t"), j("s"), j("s/b"), j("s/l"));
    let (lc, n, m) = (l.join("cc"), j("n"), j("m"));
    let crel = fs::canonicalize(j("w/rel")).unwrap();
    let cm = canonical_dir_matches_any;
    assert!(cm(&crel, &[&o, pn("rel")], &w) && !cm(&crel, &[&o], &w));
    let sp = |out: OsString| env::split_paths(&out).collect::<Vec<_>>();
    let bcp = build_child_path_with_bins;
    let p1 = bcp(&[&p, &o, &p], Some(&lc), &n, &[&m, &t, &p], Some(sl.as_os_str()), &w).unwrap();
    assert_eq!(sp(p1), vec![p.clone(), o.clone(), l, t.clone()]);
    let amb = env::join_paths([pn("rel"), &sb.join("../l"), &s.join("x"), &o, &sl]).unwrap();
    let p2 = bcp(&[&sb], None, &s, &[&t], Some(&amb), &w).unwrap();
    assert_eq!(sp(p2), vec![sb, sl, t.clone()]);
    #[cfg(unix)]
    {
        use std::os::unix::{ffi::OsStringExt as _, fs::symlink};
        let bad = PathBuf::from(OsString::from_vec(b"a/\xff".to_vec()));
        assert!(ps(&bad).unwrap_err().contains("non-UTF-8"));
        let sym = j("sym");
        symlink(&t, &sym).unwrap();
        assert!(!cm(&fs::canonicalize(&t).unwrap(), &[&sym], &w));
        assert!(bcp(&[&p], None, &s, &[&sym], None, &w).unwrap_err().contains("symlink"));
    }
}

#[test]
fn opened_file_sha256_copy_and_dir_tree_link_validation() {
    use std::io::{Seek as _, SeekFrom};
    let sha = |b: &[u8]| format!("{:x}", Sha256::digest(b));
    let (cp, vdt) = (copy_opened_file_to_new_dst, validate_dir_tree_no_links);
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let j = |s: &str| base.join(s);
    for d in ["cl/sub", "hl", "symd", "fifod"] {
        fs::create_dir_all(j(d)).unwrap();
    }
    fs::write(j("e"), b"").unwrap();
    assert_eq!(sha256_opened_file_hex(&mut File::open(j("e")).unwrap(), "e").unwrap(), sha(b""));
    let payload = vec![b'x'; 70_000];
    fs::write(j("big"), [b"SKIP", payload.as_slice()].concat()).unwrap();
    let mut sf = File::open(j("big")).unwrap();
    sf.seek(SeekFrom::Start(4)).unwrap();
    assert_eq!(sha256_opened_file_hex(&mut sf, "big").unwrap(), sha(&payload));
    for (n, se, fe) in [("ro", false, false), ("ex", false, true), ("ex2", true, false)] {
        sf.seek(SeekFrom::Start(4)).unwrap();
        cp(&mut sf, se, &j(n), fe, n).unwrap();
    }
    assert_eq!(fs::read(j("ro")).unwrap(), payload);
    assert!(cp(&mut sf, false, &j("e"), false, "dup").is_err());
    let clean = j("cl");
    for (r, b) in [("top.txt", &b"top"[..]), ("skip.txt", b"skip"), ("sub/leaf.rs", b"leaf")] {
        fs::write(clean.join(r), b).unwrap();
    }
    vdt(&clean, "cl").unwrap();
    assert_eq!(hardlink_count(&fs::metadata(clean.join("top.txt")).unwrap()), 1);
    #[cfg(unix)]
    {
        use std::os::unix::fs::{self as ufs, PermissionsExt as _};
        let as_fd = std::os::fd::AsFd::as_fd;
        let mode = |n: &str| fs::metadata(j(n)).unwrap().permissions().mode() & 0o777;
        assert_eq!((mode("ro"), mode("ex"), mode("ex2")), (0o444, 0o555, 0o555));
        let fd = open_dir_handle_no_symlinks(&clean, None, "hash").unwrap();
        let crs = collect_rel_file_sha256s_from_fd;
        let got = crs(as_fd(&fd), Some(Path::new("skip.txt")), "h").unwrap();
        let kv = |r: &str, d: &[u8]| (r.to_owned(), sha(d));
        assert_eq!(got, BTreeMap::from([kv("sub/leaf.rs", b"leaf"), kv("top.txt", b"top")]));
        let ha = j("hl/a");
        fs::write(&ha, b"1").unwrap();
        fs::hard_link(&ha, j("hl/b")).unwrap();
        assert_eq!(hardlink_count(&fs::metadata(&ha).unwrap()), 2);
        assert!(vdt(&j("hl"), "hl").unwrap_err().contains("hardlink"));
        ufs::symlink("missing", j("symd/l")).unwrap();
        let fifo_c = CString::new(j("fifod/p").to_str().unwrap()).unwrap();
        // SAFETY: `fifo_c` is a valid NUL-terminated path inside `fifod`.
        assert_eq!(unsafe { libc::mkfifo(fifo_c.as_ptr(), 0o600) }, 0);
        for (d, pat) in [("symd", "symlink"), ("fifod", "non-regular")] {
            let dfd = open_dir_handle_no_symlinks(&j(d), None, "d").unwrap();
            assert!(crs(as_fd(&dfd), None, "d").unwrap_err().contains(pat));
            assert!(vdt(&j(d), "d").unwrap_err().contains(pat));
        }
    }
}
