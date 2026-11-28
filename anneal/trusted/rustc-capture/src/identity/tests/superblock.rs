// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests: Superblock device matching against mapped file contents.

use super::*;

#[cfg(unix)]
#[test]
fn superblock_device_matches_require_mapped_contents_to_equal_hashed_file() {
    use std::os::unix::fs::MetadataExt;

    const DRIVER_ADDR: usize = 0x7f00_0010_0000;
    const DRIVER_RODATA_ADDR: usize = 0x7f00_0011_0000;
    const DRIVER_DATA_ADDR: usize = 0x7f00_0012_0000;
    const LLVM_ADDR: usize = 0x7f00_0020_0000;
    const SELF_ADDR: usize = 0x5555_5555_4000;

    let dir = tempfile::tempdir().unwrap();
    let sysroot = dir.path().join("sysroot");
    fs::create_dir_all(sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
    let self_bin = dir.path().join("anneal-rustc-capture");
    let driver_so = sysroot.join("lib/librustc_driver-abc.so");
    let llvm_so = sysroot.join("lib/libLLVM.so.22.1-rust-1.98.0-nightly");

    // Three pages: text, read-only data, and writable data.
    let driver_bytes: Vec<u8> = (0..3 * FAKE_PAGE - 100).map(|i| (i % 251) as u8).collect();
    let llvm_bytes: Vec<u8> = (0..FAKE_PAGE + 7).map(|i| (i % 241) as u8).collect();
    let self_bytes: Vec<u8> = (0..FAKE_PAGE / 2).map(|i| (i % 239) as u8).collect();
    fs::write(&driver_so, &driver_bytes).unwrap();
    fs::write(&llvm_so, &llvm_bytes).unwrap();
    fs::write(&self_bin, &self_bytes).unwrap();

    // Report every file under a superblock device that differs from what
    // `fstat(2)` returns, as on a Btrfs subvolume.
    let stat_dev = fs::metadata(&driver_so).unwrap().dev();
    let superblock_dev = if stat_dev == linux_makedev(0, 0x57) {
        linux_makedev(0, 0x58)
    } else {
        linux_makedev(0, 0x57)
    };
    let fmt_id = |p: &Path| {
        let ino = fs::metadata(p).unwrap().ino();
        let major = ((superblock_dev >> 8) & 0xfff) | ((superblock_dev >> 32) & !0xfff);
        let minor = (superblock_dev & 0xff) | ((superblock_dev >> 12) & !0xff);
        format!("{major:02x}:{minor:02x} {ino}")
    };
    let maps_for = |driver_id: &str, llvm_id: &str, self_id: &str| {
        format!(
            "555555554000-555555555000 r-xp 00000000 {self_id}   {self}\n\
             7f0000100000-7f0000101000 r-xp 00000000 {driver_id}   {driver}\n\
             7f0000110000-7f0000111000 r--p 00001000 {driver_id}   {driver}\n\
             7f0000120000-7f0000121000 rw-p 00002000 {driver_id}   {driver}\n\
             7f0000200000-7f0000202000 r-xp 00000000 {llvm_id}   {llvm}\n\
             7f0000300000-7f0000400000 r-xp 00000000 08:01 777   /usr/lib/x86_64-linux-gnu/libc.so.6\n",
            self = self_bin.display(),
            driver = driver_so.display(),
            llvm = llvm_so.display(),
        )
    };
    let driver_id = fmt_id(&driver_so);
    let llvm_id = fmt_id(&llvm_so);
    let self_id = fmt_id(&self_bin);
    let maps = maps_for(&driver_id, &llvm_id, &self_id);

    let padded_driver = page_padded(&driver_bytes);
    let genuine_memory = |driver_text: &[u8], driver_rodata: &[u8]| {
        // The writable page holds relocated data that differs from the
        // file and is marked as a private copy below.
        let relocated = vec![0xa5u8; FAKE_PAGE];
        vec![
            (SELF_ADDR, page_padded(&self_bytes)),
            (DRIVER_ADDR, driver_text.to_vec()),
            (DRIVER_RODATA_ADDR, driver_rodata.to_vec()),
            (DRIVER_DATA_ADDR, relocated),
            (LLVM_ADDR, page_padded(&llvm_bytes)),
        ]
    };
    let process = |memory: Vec<(usize, Vec<u8>)>, modified: &[usize]| FakeProcess {
        superblock_dev,
        memory,
        modified_pages: modified.iter().copied().collect(),
    };
    let verify = |maps: &str, process: &FakeProcess| {
        verify_maps_residency_with(
            MapsView {
                bytes: maps.as_bytes(),
                process,
            },
            &sysroot,
            "x86_64-unknown-linux-gnu",
            SELF_ADDR,
            DRIVER_ADDR + 0x10,
            &self_bin,
            &[],
        )
    };
    let text = &padded_driver[..FAKE_PAGE];
    let rodata = &padded_driver[FAKE_PAGE..2 * FAKE_PAGE];

    // 1. The genuine sysroot files pass even though no `fstat(2)` device
    //    equals the device printed in `/proc/self/maps`.
    let genuine = process(genuine_memory(text, rodata), &[DRIVER_DATA_ADDR]);
    let id = verify(&maps, &genuine).unwrap();
    assert_eq!(id.linkage, DriverLinkage::DynamicDso);
    assert_eq!(id.driver_sha256, sha256_bytes(&driver_bytes));
    assert_eq!(
        id.dso_digests
            .get("libLLVM.so.22.1-rust-1.98.0-nightly")
            .map(String::as_str),
        Some(sha256_bytes(&llvm_bytes).as_str())
    );

    // 2. A writable page that still shares the page cache must match too.
    let unmodified_data = process(genuine_memory(text, rodata), &[]);
    let err = verify(&maps, &unmodified_data).unwrap_err();
    assert!(err.diagnostics[0].contains("does not match"), "{err:?}");

    // 3. A different inode with the same superblock and inode number (a
    //    file in another Btrfs subvolume) mapped in place of the driver
    //    fails, whether it differs in code or only in read-only data.
    let mut evil_text = text.to_vec();
    evil_text[17] ^= 0xff;
    let swapped_text = process(genuine_memory(&evil_text, rodata), &[DRIVER_DATA_ADDR]);
    let err = verify(&maps, &swapped_text).unwrap_err();
    assert!(err.diagnostics[0].contains("does not match"), "{err:?}");
    let mut evil_rodata = rodata.to_vec();
    evil_rodata[FAKE_PAGE - 1] ^= 0x01;
    let swapped_rodata = process(genuine_memory(text, &evil_rodata), &[DRIVER_DATA_ADDR]);
    let err = verify(&maps, &swapped_rodata).unwrap_err();
    assert!(err.diagnostics[0].contains("does not match"), "{err:?}");

    // 4. A privately modified executable page fails even if its contents
    //    happen to equal the file.
    let patched_text = process(
        genuine_memory(text, rodata),
        &[DRIVER_ADDR, DRIVER_DATA_ADDR],
    );
    let err = verify(&maps, &patched_text).unwrap_err();
    assert!(err.diagnostics[0].contains("does not match"), "{err:?}");

    // 5. A swapped toolchain DSO fails.
    let mut memory = genuine_memory(text, rodata);
    memory[4].1[3] ^= 0xff;
    let swapped_llvm = process(memory, &[DRIVER_DATA_ADDR]);
    let err = verify(&maps, &swapped_llvm).unwrap_err();
    assert!(err.diagnostics[0].contains("sysroot toolchain DSO"), "{err:?}");

    // 6. A file on a different superblock fails without comparing memory.
    let other_superblock = FakeProcess {
        superblock_dev: superblock_dev + 1,
        ..process(genuine_memory(text, rodata), &[DRIVER_DATA_ADDR])
    };
    let err = verify(&maps, &other_superblock).unwrap_err();
    assert!(
        err.diagnostics[0].contains("loaded rustc driver does not match"),
        "{err:?}"
    );

    // 7. A different file at the sysroot path fails even with identical
    //    contents. The displaced file stays alive so its inode number is
    //    not reused.
    let displaced = dir.path().join("displaced-driver");
    fs::rename(&driver_so, &displaced).unwrap();
    fs::write(&driver_so, &driver_bytes).unwrap();
    let err = verify(&maps, &genuine).unwrap_err();
    assert!(err.diagnostics[0].contains("does not match"), "{err:?}");
    fs::rename(&displaced, &driver_so).unwrap();
    verify(&maps, &genuine).unwrap();

    // 8. Two same-named non-toolchain sysroot libraries are each confirmed
    //    by their own contents; digesting one never vouches for the other,
    //    and the manifest cannot record both if their contents differ.
    const HELPER_ADDR: usize = 0x7f00_0050_0000;
    const HOST_HELPER_ADDR: usize = 0x7f00_0060_0000;
    let helper = sysroot.join("lib/libhelper.so.1");
    let host_helper = sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib/libhelper.so.1");
    let helper_bytes = vec![0x11u8; 64];
    let evil_bytes = vec![0x22u8; 64];
    fs::write(&helper, &helper_bytes).unwrap();
    fs::write(&host_helper, &helper_bytes).unwrap();
    let helper_maps = format!(
        "{maps}\
         7f0000500000-7f0000501000 r-xp 00000000 {}   {}\n\
         7f0000600000-7f0000601000 r-xp 00000000 {}   {}\n",
        fmt_id(&helper),
        helper.display(),
        fmt_id(&host_helper),
        host_helper.display(),
    );
    let with_helpers = |host_helper_memory: &[u8]| {
        let mut memory = genuine_memory(text, rodata);
        memory.push((HELPER_ADDR, page_padded(&helper_bytes)));
        memory.push((HOST_HELPER_ADDR, page_padded(host_helper_memory)));
        process(memory, &[DRIVER_DATA_ADDR])
    };
    let id = verify(&helper_maps, &with_helpers(&helper_bytes)).unwrap();
    assert_eq!(
        id.dso_digests.get("libhelper.so.1").map(String::as_str),
        Some(sha256_bytes(&helper_bytes).as_str())
    );
    // A mapping that no candidate backs is then judged as a non-sysroot
    // mapping, which this path is not allowed to be.
    let err = verify(&helper_maps, &with_helpers(&evil_bytes)).unwrap_err();
    assert!(
        err.diagnostics[0].contains("does not belong to verified sysroot"),
        "{err:?}"
    );
    fs::write(&host_helper, &evil_bytes).unwrap();
    let err = verify(&helper_maps, &with_helpers(&evil_bytes)).unwrap_err();
    assert!(err.diagnostics[0].contains("different contents"), "{err:?}");
    fs::remove_file(&helper).unwrap();
    fs::remove_file(&host_helper).unwrap();

    // 9. A mapping whose pathname opens to a different inode fails even if
    //    its contents match, so a substitute that stays at its own path is
    //    rejected regardless of what its skipped pages hold.
    let driver_copy = dir.path().join("driver-copy");
    fs::write(&driver_copy, &driver_bytes).unwrap();
    let moved_rodata_maps = maps.replacen(
        &format!("00001000 {driver_id}   {}", driver_so.display()),
        &format!("00001000 {driver_id}   {}", driver_copy.display()),
        1,
    );
    assert_ne!(moved_rodata_maps, maps);
    let err = verify(&moved_rodata_maps, &genuine).unwrap_err();
    assert!(
        err.diagnostics[0].contains("loaded rustc driver does not match"),
        "{err:?}"
    );
    // The same holds for the writable range, whose modified page is never
    // compared.
    let moved_data_maps = maps.replacen(
        &format!("00002000 {driver_id}   {}", driver_so.display()),
        &format!("00002000 {driver_id}   {}", driver_copy.display()),
        1,
    );
    assert_ne!(moved_data_maps, maps);
    let err = verify(&moved_data_maps, &genuine).unwrap_err();
    assert!(
        err.diagnostics[0].contains("loaded rustc driver does not match"),
        "{err:?}"
    );
    let driver_meta = fs::metadata(&driver_so).unwrap();
    let driver_path = driver_so.as_os_str().as_encoded_bytes().to_vec();
    assert!(maps_pathname_opens_to(Some(&driver_path), &driver_meta));
    let mut deleted = driver_path.clone();
    deleted.extend_from_slice(b" (deleted)");
    let copy_path = driver_copy.as_os_str().as_encoded_bytes().to_vec();
    let dir_path = dir.path().as_os_str().as_encoded_bytes().to_vec();
    // A printed `\012` may stand for a newline in the mapped file's name,
    // so a pathname with a backslash is rejected even when the literal
    // name (here a symlink) opens to the candidate.
    let escaped = dir.path().join("lib\\012x.so");
    std::os::unix::fs::symlink(&driver_so, &escaped).unwrap();
    let escaped_path = escaped.as_os_str().as_encoded_bytes().to_vec();
    for rejected in [
        None,
        Some(b"sysroot/lib/librustc_driver-abc.so".as_slice()),
        Some(deleted.as_slice()),
        Some(copy_path.as_slice()),
        Some(dir_path.as_slice()),
        Some(escaped_path.as_slice()),
    ] {
        assert!(!maps_pathname_opens_to(rejected, &driver_meta), "{rejected:?}");
    }
    fs::remove_file(&escaped).unwrap();
    // A trailing carriage return is likewise part of the printed name, so
    // a mapping of `evil\r` is not confused with a sibling `evil` that
    // links to the candidate.
    let evil = dir.path().join("evil");
    std::os::unix::fs::symlink(&driver_so, &evil).unwrap();
    let cr_maps = maps.replacen(
        &format!("00001000 {driver_id}   {}\n", driver_so.display()),
        &format!("00001000 {driver_id}   {}\r\n", evil.display()),
        1,
    );
    assert_ne!(cr_maps, maps);
    let err = verify(&cr_maps, &genuine).unwrap_err();
    assert!(
        err.diagnostics[0].contains("loaded rustc driver does not match"),
        "{err:?}"
    );
    fs::remove_file(&evil).unwrap();

    // 10a. A rogue executable sharing an admitted system library's
    //      identity is checked under its own pathname rather than hidden
    //      behind the library's.
    let rogue_maps = format!(
        "{maps}7f0000800000-7f0000801000 r-xp 00000000 08:01 777   {}\n",
        driver_copy.display()
    );
    let err = verify(&rogue_maps, &genuine).unwrap_err();
    assert!(
        err.diagnostics[0].contains("does not belong to verified sysroot"),
        "{err:?}"
    );

    let maps_id = |p: &Path| (superblock_dev, fs::metadata(p).unwrap().ino());
    let genuine_view = MapsView {
        bytes: maps.as_bytes(),
        process: &genuine,
    };

    // 10b. A system library whose identity collides with an unmapped
    //      sysroot file is not mistaken for that file; it is admitted by
    //      the ordinary system-library rule.
    let unmapped = sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib/libunmapped.rlib");
    fs::write(&unmapped, b"unmapped rlib").unwrap();
    let colliding_maps = format!(
        "{maps}7f0000900000-7f0000901000 r-xp 00000000 {}   /usr/lib/x86_64-linux-gnu/libz.so.1\n",
        fmt_id(&unmapped)
    );
    let id = verify(&colliding_maps, &genuine).unwrap();
    assert!(!id.dso_digests.contains_key("libunmapped.rlib"), "{:?}", id.dso_digests);
    // A colliding mapping outside the system library directories is
    // still rejected, wherever its pathname sorts.
    let colliding_rogue_maps = format!(
        "{colliding_maps}7f0000a00000-7f0000a01000 r-xp 00000000 {}   /var/evil.so\n",
        fmt_id(&unmapped)
    );
    let err = verify(&colliding_rogue_maps, &genuine).unwrap_err();
    assert!(
        err.diagnostics[0].contains("does not belong to verified sysroot"),
        "{err:?}"
    );
    // An exact identity that no longer confirms is a sysroot file that
    // changed during verification, never a system library.
    let exact_libs: SysrootLibMap = [(
        maps_id(&unmapped),
        vec![SysrootCandidate {
            name: "libunmapped.rlib".to_owned(),
            path: driver_copy.clone(),
            exact: true,
        }],
    )]
    .into_iter()
    .collect();
    let exact_exec: ExecMappings =
        [(maps_id(&unmapped), b"/usr/lib/x86_64-linux-gnu/libz.so.1".to_vec())]
            .into_iter()
            .collect();
    let err = verify_exec_mappings_residency(
        genuine_view,
        &exact_exec,
        &exact_libs,
        &RuntimeClosure {
            dirs: Vec::new(),
            symlink_dev_inos: BTreeSet::new(),
        },
        (0, 0),
        (0, 1),
        &sysroot,
        &mut BTreeSet::new(),
        &mut BTreeMap::new(),
    )
    .unwrap_err();
    assert!(err.diagnostics[0].contains("changed during residency"), "{err:?}");
    fs::remove_file(&unmapped).unwrap();

    // 10. Mappings sharing the capture executable's identity are exempt
    //     from the closed-world checks, so each must be confirmed as the
    //     capture executable by path and contents.
    const SHADOW_ADDR: usize = 0x7f00_0070_0000;
    let shadow_maps = |path: &Path| {
        format!(
            "{maps}7f0000700000-7f0000701000 r-xp 00000000 {self_id}   {}\n",
            path.display()
        )
    };
    let with_shadow = |bytes: &[u8]| {
        let mut memory = genuine_memory(text, rodata);
        memory.push((SHADOW_ADDR, page_padded(bytes)));
        process(memory, &[DRIVER_DATA_ADDR])
    };
    verify(&shadow_maps(&self_bin), &with_shadow(&self_bytes)).unwrap();
    let err = verify(&shadow_maps(&driver_copy), &with_shadow(&self_bytes)).unwrap_err();
    assert!(err.diagnostics[0].contains("capture executable failed"), "{err:?}");
    let mut evil_self = self_bytes.clone();
    evil_self[0] ^= 0xff;
    let err = verify(&shadow_maps(&self_bin), &with_shadow(&evil_self)).unwrap_err();
    assert!(err.diagnostics[0].contains("capture executable failed"), "{err:?}");

    // 11. Every sysroot candidate sharing an identity is tried, and the
    //     driver's digest is recorded under the driver's own name even
    //     when another name for the same inode exists.
    let candidates = vec![
        SysrootCandidate {
            name: "libother.so".to_owned(),
            path: driver_copy.clone(),
            exact: false,
        },
        SysrootCandidate {
            name: "librustc_driver-abc.so".to_owned(),
            path: driver_so.clone(),
            exact: false,
        },
    ];
    let (name, digest) =
        hash_matching_sysroot_candidate(&candidates, maps_id(&driver_so), genuine_view)
            .unwrap()
            .unwrap();
    assert_eq!(name, "librustc_driver-abc.so");
    assert_eq!(digest, sha256_bytes(&driver_bytes));
    let alias = sysroot.join("lib/libother.so");
    fs::hard_link(&driver_so, &alias).unwrap();
    let id = verify(&maps, &genuine).unwrap();
    assert_eq!(
        id.dso_digests.get("librustc_driver-abc.so").map(String::as_str),
        Some(sha256_bytes(&driver_bytes).as_str())
    );
    assert!(!id.dso_digests.contains_key("libother.so"), "{:?}", id.dso_digests);
    fs::remove_file(&alias).unwrap();

    // 12. A statically linked driver hashes the capture executable under
    //     the same rule.
    let static_sysroot = dir.path().join("static-sysroot");
    fs::create_dir_all(static_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib"))
        .unwrap();
    let static_maps = format!(
        "555555554000-555555555000 r-xp 00000000 {self_id}   {}\n",
        self_bin.display()
    );
    let verify_static = |process: &FakeProcess| {
        verify_maps_residency_with(
            MapsView {
                bytes: static_maps.as_bytes(),
                process,
            },
            &static_sysroot,
            "x86_64-unknown-linux-gnu",
            SELF_ADDR,
            SELF_ADDR + 0x10,
            &self_bin,
            &[],
        )
    };
    let id = verify_static(&genuine).unwrap();
    assert_eq!(id.linkage, DriverLinkage::StaticExe);
    assert_eq!(id.driver_sha256, sha256_bytes(&self_bytes));
    let mut memory = genuine_memory(text, rodata);
    memory[0].1[0] ^= 0xff;
    let err = verify_static(&process(memory, &[])).unwrap_err();
    assert!(err.diagnostics[0].contains("capture executable failed"), "{err:?}");
}
