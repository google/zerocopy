// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests: `/proc` and `rustc -vV` parsers, sysroot matching, loader env guards,
//! and `PT_INTERP` resolution.

use super::*;

#[test]
fn parse_maps_preserves_trailing_spaces_handles_non_utf8_and_decodes_dev() {
    let normal = parse_maps_line(
        b"7f1234560000-7f1234570000 r-xp 00000000 fd:01 12345   /usr/lib/librustc_driver-abc.so",
    )
    .unwrap();
    assert_eq!(normal.start, 0x7f12_3456_0000);
    assert_eq!(normal.end, 0x7f12_3457_0000);
    assert_eq!(normal.perms, b"r-xp");
    assert_eq!(normal.dev, linux_makedev(0xfd, 0x01));
    assert_eq!(normal.inode, 12345);
    assert_eq!(
        normal.pathname,
        Some(b"/usr/lib/librustc_driver-abc.so".as_slice())
    );

    let trailing_space = parse_maps_line(
        b"7f1234560000-7f1234570000 r-xp 00000000 08:01 12345   /opt/my rust dir/librustc_driver-a.so ",
    )
    .unwrap();
    assert_eq!(
        trailing_space.pathname,
        Some(b"/opt/my rust dir/librustc_driver-a.so ".as_slice())
    );

    let trailing_cr = parse_maps_line(
        b"7f1234560000-7f1234570000 r-xp 00000000 08:01 12345   /opt/librustc_driver-a.so\r",
    )
    .unwrap();
    assert_eq!(
        trailing_cr.pathname,
        Some(b"/opt/librustc_driver-a.so\r".as_slice())
    );

    let non_utf8 =
        parse_maps_line(b"7f1234560000-7f1234570000 r-xp 00000000 08:01 99   /tmp/\xff/blob")
            .unwrap();
    assert_eq!(non_utf8.inode, 99);
    assert_eq!(non_utf8.pathname, Some(b"/tmp/\xff/blob".as_slice()));

    let anon = parse_maps_line(b"7f1234560000-7f1234570000 rw-p 00000000 00:00 0   ").unwrap();
    assert_eq!(anon.pathname, None);
}

#[test]
fn address_residency_ignores_decoys_and_rejects_deleted_non_exec_and_anonymous() {
    let addr: usize = 0x7f00_0025_0000;
    let maps = b"\
555555554000-555555558000 r--p 00000000 08:01 100   /usr/bin/anneal-rustc-capture\n\
7f0000000000-7f0000100000 r--p 00000000 08:01 200   /sysroot/lib/librustc_driver-decoy.so\n\
7f0000100000-7f0000200000 r-xp 00000000 08:01 201   /lib/x86_64-linux-gnu/libc.so.6\n\
7f0000200000-7f0000500000 r-xp 00100000 fd:01 300   /cas/blob-non-utf8-\xff\n\
7fff00000000-7fff00010000 rw-p 00000000 00:00 0     [stack]\n";
    assert_eq!(
        resolve_driver_mapping_dev_ino(maps, addr).unwrap(),
        (linux_makedev(0xfd, 0x01), 300)
    );

    let deleted =
        b"7f0000200000-7f0000500000 r-xp 00100000 fd:01 300   /opt/librustc_driver-1.so (deleted)\n";
    let err = resolve_driver_mapping_dev_ino(deleted, addr).unwrap_err();
    assert!(err.diagnostics[0].contains("deleted"), "{err:?}");

    let non_exec =
        b"7f0000200000-7f0000500000 r--p 00100000 fd:01 300   /opt/librustc_driver-1.so\n";
    let err = resolve_driver_mapping_dev_ino(non_exec, addr).unwrap_err();
    assert!(err.diagnostics[0].contains("not executable"), "{err:?}");

    let anon = b"7f0000200000-7f0000500000 r-xp 00000000 00:00 0\n";
    let err = resolve_driver_mapping_dev_ino(anon, addr).unwrap_err();
    assert!(err.diagnostics[0].contains("not file-backed"), "{err:?}");

    let missing = b"7fff00000000-7fff00010000 rw-p 00000000 00:00 0 [stack]\n";
    let err = resolve_driver_mapping_dev_ino(missing, addr).unwrap_err();
    assert!(err.diagnostics[0].contains("cannot locate"), "{err:?}");
}

#[cfg(unix)]
#[test]
fn symlinked_sysroot_matches_by_dev_ino_and_rejects_decoy_and_host_traversal() {
    use std::os::unix::fs::symlink;

    let dir = tempfile::tempdir().unwrap();
    let cas = dir.path().join("cas");
    let sysroot = dir.path().join("runfiles-sysroot");
    fs::create_dir_all(&cas).unwrap();
    fs::create_dir_all(sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();

    let real_driver = cas.join("blob-driver");
    fs::write(&real_driver, b"driver-elf-bytes").unwrap();
    let real_dev_ino = regular_file_dev_ino(&real_driver).unwrap();
    let link_driver = sysroot.join("lib/librustc_driver-deadbeef.so");
    symlink(&real_driver, &link_driver).unwrap();

    // Decoy file symlinked to an unrelated file does not satisfy residency
    // when the executing driver address maps `real_dev_ino`.
    let decoy_target = cas.join("libc.so.6");
    fs::write(&decoy_target, b"decoy-libc").unwrap();
    let decoy_sysroot = dir.path().join("decoy-sysroot");
    fs::create_dir_all(decoy_sysroot.join("lib")).unwrap();
    symlink(
        &decoy_target,
        decoy_sysroot.join("lib/librustc_driver-0123.so"),
    )
    .unwrap();

    let process = LiveProcess::default();
    let maps = MapsView {
        bytes: b"",
        process: &process,
    };
    let digest =
        match_and_hash_sysroot_driver(&sysroot, "x86_64-unknown-linux-gnu", real_dev_ino, maps)
            .unwrap()
            .1;
    assert_eq!(digest, sha256_bytes(b"driver-elf-bytes"));

    let err = match_and_hash_sysroot_driver(
        &decoy_sysroot,
        "x86_64-unknown-linux-gnu",
        real_dev_ino,
        maps,
    )
    .unwrap_err();
    assert!(err.diagnostics[0].contains("does not match"), "{err:?}");

    // Host path traversal must be rejected before joining paths.
    for bad_host in ["", ".", "..", "/tmp/evil", "../../tmp/evil", "a/b"] {
        let err =
            match_and_hash_sysroot_driver(&sysroot, bad_host, real_dev_ino, maps).unwrap_err();
        assert!(
            err.diagnostics[0].contains("invalid rustc host triple"),
            "{bad_host:?}: {err:?}"
        );
    }
}

#[test]
fn pinned_compiler_version_embeds_pinned_commit_prefix() {
    assert_eq!(ir::COMPILER_COMMIT.len(), 40);
    assert!(ir::COMPILER_COMMIT.bytes().all(|b| b.is_ascii_hexdigit()));
    let prefix = &ir::COMPILER_COMMIT[..9];
    assert!(
        ir::COMPILER_VERSION.contains(prefix),
        "ir::COMPILER_VERSION ({}) must contain pinned commit prefix ({prefix})",
        ir::COMPILER_VERSION
    );
}

#[test]
fn parses_rustc_version_verbose_and_rejects_incomplete_output() {
    let valid = "\
rustc 1.98.0-nightly (f8a08b688 2026-05-30)\n\
binary: rustc\n\
commit-hash: f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\n\
commit-date: 2026-05-30\n\
host: x86_64-unknown-linux-gnu\n\
release: 1.98.0-nightly\n\
LLVM version: 22.1.6\n";
    let parsed = parse_rustc_version_verbose(valid).unwrap();
    assert_eq!(parsed.version, "1.98.0-nightly (f8a08b688 2026-05-30)");
    assert_eq!(parsed.commit, "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1");
    assert_eq!(parsed.host, "x86_64-unknown-linux-gnu");

    assert!(parse_rustc_version_verbose("rustc 1.98.0\n").is_err());
    assert!(parse_rustc_version_verbose("commit-hash: abc\nhost: x\n").is_err());
}

#[test]
fn loader_env_guards_behave_as_specified() {
    // Ambient loader injection variables must fail closed on presence
    // (including empty strings for presence-triggered flags such as
    // `LD_DYNAMIC_WEAK=""` and `DYLD_FORCE_FLAT_NAMESPACE=""`), while clean
    // environments pass.
    assert!(reject_loader_env_in([("PATH", "/usr/bin"), ("LANG", "C")]).is_ok());
    for bad in FORBIDDEN_LOADER_ENV_VARS {
        for val in ["", "/tmp/injected.so"] {
            let err = reject_loader_env_in([(*bad, val)]).unwrap_err();
            assert!(
                err.diagnostics[0].contains(bad),
                "{bad}={val:?}: {err:?}"
            );
        }
    }
}

#[cfg(unix)]
#[test]
fn pt_interp_resolution_handles_explicit_loader_and_filters_broad_dirs() {
    let make_elf64 = |pt_interp: Option<&[u8]>| {
        let mut bytes = vec![0u8; 64 + 56];
        bytes[0..4].copy_from_slice(b"\x7fELF");
        bytes[4] = 2; // ELFCLASS64
        bytes[5] = 1; // ELFDATA2LSB
        bytes[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        bytes[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        bytes[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
        if let Some(interp) = pt_interp {
            let offset = bytes.len() as u64;
            let mut nul_terminated = interp.to_vec();
            nul_terminated.push(0);
            let filesz = nul_terminated.len() as u64;
            bytes[64..68].copy_from_slice(&3u32.to_le_bytes()); // PT_INTERP
            bytes[64 + 8..64 + 16].copy_from_slice(&offset.to_le_bytes());
            bytes[64 + 32..64 + 40].copy_from_slice(&filesz.to_le_bytes());
            bytes.extend_from_slice(&nul_terminated);
        } else {
            // Single PT_LOAD segment, zero PT_INTERP segments (as on
            // ld-linux.so).
            bytes[64..68].copy_from_slice(&1u32.to_le_bytes());
        }
        bytes
    };

    let dir = tempfile::tempdir().unwrap();
    let custom_lib = dir.path().join("custom-glibc/lib64");
    let capture_dir = dir.path().join("bin");
    fs::create_dir_all(&custom_lib).unwrap();
    fs::create_dir_all(&capture_dir).unwrap();

    let custom_loader = custom_lib.join("ld-linux-x86-64.so.2");
    fs::write(&custom_loader, make_elf64(None)).unwrap();

    let capture_with_custom_interp = capture_dir.join("capture-custom");
    fs::write(
        &capture_with_custom_interp,
        make_elf64(Some(custom_loader.to_str().unwrap().as_bytes())),
    )
    .unwrap();

    let capture_with_std_interp = capture_dir.join("capture-std");
    fs::write(
        &capture_with_std_interp,
        make_elf64(Some(b"/lib64/ld-linux-x86-64.so.2")),
    )
    .unwrap();

    let capture_with_broad_interp = capture_dir.join("capture-broad");
    fs::write(
        &capture_with_broad_interp,
        make_elf64(Some(b"/tmp/ld-linux-x86-64.so.2")),
    )
    .unwrap();

    // 1. Broad directories and traversal paths are filtered out.
    for bad in [
        Path::new("/"),
        Path::new("/tmp"),
        Path::new("/home"),
        Path::new("/nix/store"),
        Path::new("/usr"),
        Path::new("/usr/local"),
        Path::new("/opt"),
        Path::new("/var/tmp"),
        Path::new("/opt/foo/../bar"),
        Path::new("relative/lib"),
    ] {
        assert!(!is_allowed_pt_interp_dir(bad), "expected broad dir rejected: {}", bad.display());
    }
    // Arbitrary unauthenticated `/nix/store/` DSOs are refused unless
    // their specific store directory is authenticated via `PT_INTERP` or
    // `DT_RUNPATH`.
    assert!(!is_allowed_system_runtime_path(
        b"/nix/store/attacker-evil-zlib/lib/libz.so.1",
        &[]
    ));
    assert!(is_allowed_system_runtime_path(
        b"/nix/store/pinned-zlib/lib/libz.so.1",
        &[PathBuf::from("/nix/store/pinned-zlib/lib")]
    ));

    // Verify `DT_RUNPATH` extraction (including `$ORIGIN/../rust/lib` and
    // pinned `/nix/store/<pkg>/lib`, while still filtering `/nix/store`).
    let runpath_elf = capture_dir.join("capture-runpath");
    let runpath_str = b"/nix/store/pinned-zlib/lib:$ORIGIN/../custom-glibc/lib64:/nix/store:/tmp\0";
    let mut elf = vec![0u8; 64 + 56 * 2];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum
    let dyn_offset = elf.len() as u64;
    let dyn_size = (4 * 16) as u64;
    let strtab_offset = dyn_offset + dyn_size;
    let strtab_size = runpath_str.len() as u64;
    let total_size = strtab_offset + strtab_size;
    // PHDR 0: PT_LOAD covering the entire file at vaddr == file offset.
    elf[64..68].copy_from_slice(&1u32.to_le_bytes());
    elf[64 + 8..64 + 16].copy_from_slice(&0u64.to_le_bytes());
    elf[64 + 16..64 + 24].copy_from_slice(&0u64.to_le_bytes());
    elf[64 + 32..64 + 40].copy_from_slice(&total_size.to_le_bytes());
    // PHDR 1: PT_DYNAMIC
    let p1 = 64 + 56;
    elf[p1..p1 + 4].copy_from_slice(&2u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&dyn_offset.to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&dyn_size.to_le_bytes());
    // Dynamic table entries: DT_STRTAB(5), DT_STRSZ(10), DT_RUNPATH(29),
    // DT_NULL(0)
    for (tag, val) in [
        (5i64, strtab_offset),
        (10i64, strtab_size),
        (29i64, 0u64),
        (0i64, 0u64),
    ] {
        elf.extend_from_slice(&tag.to_le_bytes());
        elf.extend_from_slice(&val.to_le_bytes());
    }
    elf.extend_from_slice(runpath_str);
    fs::write(&runpath_elf, &elf).unwrap();
    let runpath_info = inspect_elf64_pt_interp(&runpath_elf, None).unwrap();
    assert!(
        runpath_info
            .dirs
            .contains(&PathBuf::from("/nix/store/pinned-zlib/lib")),
        "expected pinned nix store runpath dir in {:?}",
        runpath_info.dirs
    );
    assert!(
        runpath_info.dirs.contains(&fs::canonicalize(&custom_lib).unwrap()),
        "expected $ORIGIN-expanded dir in {:?}",
        runpath_info.dirs
    );
    assert!(!runpath_info.dirs.contains(&PathBuf::from("/nix/store")));
    assert!(!runpath_info.dirs.contains(&PathBuf::from("/tmp")));
    assert!(is_allowed_pt_interp_dir(&custom_lib));
    let broad_info = inspect_elf64_pt_interp(&capture_with_broad_interp, None).unwrap();
    assert!(broad_info.has_pt_interp);
    assert!(broad_info.dirs.is_empty());

    let fmt_dev_ino = |p: &Path| {
        let (dev, ino) = regular_file_dev_ino(p).unwrap();
        let major = ((dev >> 8) & 0xfff) | ((dev >> 32) & !0xfff);
        let minor = (dev & 0xff) | ((dev >> 12) & !0xff);
        format!("{major:02x}:{minor:02x} {ino}")
    };

    // 2. Explicit dynamic-loader launch (`/proc/self/exe` = custom loader
    //    without `PT_INTERP`, `self_vma_path` = capture binary with
    //    standard `PT_INTERP`) discovers `custom_lib` and passes residency.
    let std_cap_id = fmt_dev_ino(&capture_with_std_interp);
    let loader_id = fmt_dev_ino(&custom_loader);
    let explicit_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {std_cap_id}   {}\n\
         7f0000300000-7f0000400000 r-xp 00000000 {loader_id}   {}\n\
         7f0000400000-7f0000500000 r-xp 00000000 08:01 778   {}/libc.so.6\n",
        capture_with_std_interp.display(),
        custom_loader.display(),
        custom_lib.display(),
    );
    let resolved_dirs = resolve_runtime_pt_interp_dirs(
        explicit_maps.as_bytes(),
        0x5555_5555_5000,
        &custom_loader,
    );
    let canon_custom_lib = fs::canonicalize(&custom_lib).unwrap();
    assert!(
        resolved_dirs.contains(&canon_custom_lib),
        "expected explicit loader dir in {resolved_dirs:?}"
    );

    let static_sysroot = dir.path().join("static-sysroot");
    fs::create_dir_all(static_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib"))
        .unwrap();
    let id = verify_maps_residency(
        explicit_maps.as_bytes(),
        &static_sysroot,
        "x86_64-unknown-linux-gnu",
        0x5555_5555_5000,
        0x5555_5555_6000,
        &custom_loader,
        &resolved_dirs,
    )
    .unwrap();
    assert_eq!(id.linkage, DriverLinkage::StaticExe);

    // 3. Explicit launch via a different loader where `self_vma_path` has a
    //    custom `PT_INTERP` still extracts `self_vma_path`'s `PT_INTERP`
    //    directory even when `self_exe` itself has no `PT_INTERP`.
    let other_loader = dir.path().join("alt-loader/ld-linux.so");
    fs::create_dir_all(other_loader.parent().unwrap()).unwrap();
    fs::write(&other_loader, make_elf64(None)).unwrap();
    let custom_cap_id = fmt_dev_ino(&capture_with_custom_interp);
    let custom_vma_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {custom_cap_id}   {}\n",
        capture_with_custom_interp.display(),
    );
    let vma_dirs = resolve_runtime_pt_interp_dirs(
        custom_vma_maps.as_bytes(),
        0x5555_5555_5000,
        &other_loader,
    );
    assert!(
        vma_dirs.contains(&canon_custom_lib),
        "expected capture VMA PT_INTERP dir in {vma_dirs:?}"
    );

    // 4. A direct launch whose `/proc/self/maps` device is the superblock
    //    device (as on Btrfs) is still classified as a direct launch, so a
    //    capture binary without `PT_INTERP` does not get its own directory
    //    admitted as a dynamic-loader directory.
    let static_dir = dir.path().join("static-capture");
    fs::create_dir_all(&static_dir).unwrap();
    let static_capture = static_dir.join("capture-static");
    fs::write(&static_capture, make_elf64(None)).unwrap();
    let (static_dev, static_ino) = regular_file_dev_ino(&static_capture).unwrap();
    let superblock_minor = if static_dev == linux_makedev(0, 0x57) { 0x58 } else { 0x57 };
    let process = FakeProcess {
        superblock_dev: linux_makedev(0, superblock_minor),
        memory: Vec::new(),
        modified_pages: BTreeSet::new(),
    };
    let superblock_maps = format!(
        "555555554000-555555558000 r-xp 00000000 00:{superblock_minor:02x} {static_ino}   {}\n",
        static_capture.display(),
    );
    assert!(is_allowed_pt_interp_dir(&fs::canonicalize(&static_dir).unwrap()));
    let static_dirs = resolve_runtime_pt_interp_dirs_with(
        superblock_maps.as_bytes(),
        0x5555_5555_5000,
        &static_capture,
        &process,
    );
    assert!(static_dirs.is_empty(), "{static_dirs:?}");
}

#[test]
fn parses_fdinfo_mount_ids_mountinfo_devices_and_auxv_page_size() {
    assert_eq!(
        parse_fdinfo_mnt_id(b"pos:\t0\nflags:\t02100000\nmnt_id:\t965\nino:\t151003\n"),
        Some(965)
    );
    assert_eq!(parse_fdinfo_mnt_id(b"pos:\t0\nflags:\t02100000\n"), None);

    // Recorded from a host whose home directory is a Btrfs subvolume.
    // `/proc/self/maps` printed `00:57` for a file under `/home/user`,
    // while `fstat(2)` reported `0:59`. `mountinfo` prints `major:minor`
    // in decimal, so `0:87` is the `0x57` device that maps reports.
    let mountinfo = b"\
919 391 0:49 / / rw,relatime shared:755 - overlay overlay rw,lowerdir=/l1:/l2,upperdir=/u,workdir=/w,uuid=on\n\
943 919 7:0 /tmp /tmp rw,relatime shared:780 - ext4 /dev/loop0 rw\n\
964 919 0:87 / /var/lib/pool rw,nosuid,nodev,noatime shared:800 - btrfs /dev/loop1 rw,subvolid=5,subvol=/\n\
965 919 0:87 /@home /home/user rw,nosuid,nodev,noatime shared:801 - btrfs /dev/loop1 rw,subvolid=256,subvol=/@home\n";
    let maps_dev = parse_maps_line(
        b"7f0000100000-7f0000101000 r--p 00000000 00:57 151003   /home/user/f",
    )
    .unwrap()
    .dev;
    assert_eq!(parse_mountinfo_dev(mountinfo, 965), Some(maps_dev));
    assert_eq!(parse_mountinfo_dev(mountinfo, 964), Some(maps_dev));
    assert_eq!(parse_mountinfo_dev(mountinfo, 943), Some(linux_makedev(7, 0)));
    assert_eq!(parse_mountinfo_dev(mountinfo, 1), None);
    // A duplicated mount ID is ambiguous and must not resolve.
    let duplicated = b"5 1 0:40 / /a rw - ext4 a rw\n5 1 0:41 / /b rw - ext4 b rw\n";
    assert_eq!(parse_mountinfo_dev(duplicated, 5), None);

    let word = size_of::<usize>();
    let mut auxv = Vec::new();
    for (key, value) in [(33usize, 0x7fffusize), (6, 16384), (0, 0)] {
        auxv.extend_from_slice(&key.to_ne_bytes());
        auxv.extend_from_slice(&value.to_ne_bytes());
    }
    assert_eq!(parse_auxv_page_size(&auxv), Some(16384));
    assert_eq!(parse_auxv_page_size(&auxv[2 * word..][..2 * word]), Some(16384));
    assert_eq!(parse_auxv_page_size(&auxv[..2 * word]), None);
    let mut bad_page = Vec::new();
    for (key, value) in [(6usize, 4095usize), (0, 0)] {
        bad_page.extend_from_slice(&key.to_ne_bytes());
        bad_page.extend_from_slice(&value.to_ne_bytes());
    }
    assert_eq!(parse_auxv_page_size(&bad_page), None);

    let present = 1u64 << 63;
    let swapped = 1u64 << 62;
    let file_page = 1u64 << 61;
    assert!(pagemap_entry_reflects_file(0));
    assert!(pagemap_entry_reflects_file(present | file_page));
    assert!(!pagemap_entry_reflects_file(present));
    assert!(!pagemap_entry_reflects_file(swapped));
    assert!(!pagemap_entry_reflects_file(swapped | file_page));
}
