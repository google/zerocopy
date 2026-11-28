// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests: Mapped page comparison and the live process view.

use super::*;

#[cfg(unix)]
#[test]
fn mapped_page_comparison_rejects_vacuous_and_out_of_bounds_mappings() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("lib.so");
    let bytes: Vec<u8> = (0..FAKE_PAGE + 1).map(|i| (i % 253) as u8).collect();
    fs::write(&path, &bytes).unwrap();
    let process = FakeProcess {
        superblock_dev: 0,
        memory: vec![(0x10000, page_padded(&bytes))],
        modified_pages: BTreeSet::new(),
    };
    let compare = |maps: &str| {
        let segments = collect_mapped_segments(
            MapsView {
                bytes: maps.as_bytes(),
                process: &process,
            },
            (linux_makedev(0, 0x57), 42),
            FAKE_PAGE,
        )
        .unwrap();
        let mut file = fs::File::open(&path).unwrap();
        hash_and_compare_mapped_pages(
            &mut file,
            bytes.len() as u64,
            &segments,
            FAKE_PAGE,
            &process,
        )
        .unwrap()
    };

    let process_memory_with = |text: &[u8], extra: &[(usize, Vec<u8>)]| FakeProcess {
        superblock_dev: 0,
        memory: std::iter::once((0x10000, text.to_vec()))
            .chain(extra.iter().cloned())
            .collect(),
        modified_pages: BTreeSet::new(),
    };
    let compare_with = |process: &FakeProcess, maps: &str| {
        let segments = collect_mapped_segments(
            MapsView {
                bytes: maps.as_bytes(),
                process,
            },
            (linux_makedev(0, 0x57), 42),
            FAKE_PAGE,
        )
        .unwrap();
        hash_and_compare_mapped_pages(
            &mut fs::File::open(&path).unwrap(),
            bytes.len() as u64,
            &segments,
            FAKE_PAGE,
            process,
        )
        .unwrap()
    };

    assert_eq!(
        compare("10000-12000 r-xp 00000000 00:57 42   /lib.so\n"),
        Some(sha256_bytes(&bytes))
    );
    // Without an executable mapping nothing ties the code to the file.
    assert_eq!(compare("10000-12000 r--p 00000000 00:57 42   /lib.so\n"), None);
    assert_eq!(compare(""), None);
    // A mapping extending a whole page past end-of-file cannot be
    // accessed by the process and is rejected.
    assert_eq!(compare("10000-13000 r-xp 00000000 00:57 42   /lib.so\n"), None);
    // A privately modified executable page fails even when another
    // executable page of the same mapping matches.
    let partly_patched = FakeProcess {
        superblock_dev: 0,
        memory: vec![(0x10000, page_padded(&bytes))],
        modified_pages: [0x11000].into_iter().collect(),
    };
    let segments = collect_mapped_segments(
        MapsView {
            bytes: b"10000-12000 r-xp 00000000 00:57 42   /lib.so\n",
            process: &partly_patched,
        },
        (linux_makedev(0, 0x57), 42),
        FAKE_PAGE,
    )
    .unwrap();
    let digest = hash_and_compare_mapped_pages(
        &mut fs::File::open(&path).unwrap(),
        bytes.len() as u64,
        &segments,
        FAKE_PAGE,
        &partly_patched,
    )
    .unwrap();
    assert_eq!(digest, None);
    // An execute-only range of the same identity is compared too.
    let exec_only_memory = [(0x20000, vec![0xccu8; FAKE_PAGE])];
    let with_exec_only = process_memory_with(&page_padded(&bytes), &exec_only_memory);
    assert_eq!(
        compare_with(
            &with_exec_only,
            "10000-12000 r-xp 00000000 00:57 42   /lib.so\n\
             20000-21000 --xp 00000000 00:57 42   /lib.so\n"
        ),
        None
    );
    // Bytes past end-of-file in the final partial page must be zero.
    let mut dirty_tail = page_padded(&bytes);
    dirty_tail[bytes.len()] = 1;
    let with_dirty_tail = process_memory_with(&dirty_tail, &[]);
    assert_eq!(
        compare_with(
            &with_dirty_tail,
            "10000-12000 r-xp 00000000 00:57 42   /lib.so\n"
        ),
        None
    );
    // A range whose file offsets overflow is malformed.
    let overflowing = collect_mapped_segments(
        MapsView {
            bytes: b"10000-12000 r-xp fffffffffffff000 00:57 42   /lib.so\n",
            process: &process,
        },
        (linux_makedev(0, 0x57), 42),
        FAKE_PAGE,
    );
    assert!(overflowing.is_err());
    // Inaccessible guard mappings are ignored.
    assert_eq!(
        compare(
            "10000-12000 r-xp 00000000 00:57 42   /lib.so\n\
             20000-30000 ---p 00002000 00:57 42   /lib.so\n"
        ),
        Some(sha256_bytes(&bytes))
    );
    // Misaligned ranges are malformed.
    let misaligned = collect_mapped_segments(
        MapsView {
            bytes: b"10000-12000 r-xp 00000010 00:57 42   /lib.so\n",
            process: &process,
        },
        (linux_makedev(0, 0x57), 42),
        FAKE_PAGE,
    );
    assert!(misaligned.is_err());
}

/// Check the live `/proc/self` view against the kernel's own mapping of
/// this test executable. On any filesystem, including Btrfs subvolumes
/// where `fstat(2)` reports a different device, the superblock device of
/// the opened executable must equal the device `/proc/self/maps` prints.
#[cfg(target_os = "linux")]
#[test]
fn live_process_view_agrees_with_kernel_maps_for_test_executable() {
    use std::os::unix::ffi::OsStrExt;

    let maps = fs::read("/proc/self/maps").unwrap();
    let addr = live_process_view_agrees_with_kernel_maps_for_test_executable as *const ()
        as usize;
    let (maps_id, pathname) = resolve_mapping_dev_ino(&maps, addr, "test executable").unwrap();
    let exe = Path::new(OsStr::from_bytes(pathname)).to_path_buf();
    let process = LiveProcess::default();
    let file = fs::File::open(&exe).unwrap();
    assert_eq!(process.superblock_dev(&file).unwrap(), maps_id.0);

    let page_size = process.page_size().unwrap();
    // Compare only non-writable ranges: other test threads may write this
    // executable's data pages between sampling the pagemap and reading
    // memory, which the production check rightly treats as a mismatch.
    let read_only_maps: Vec<u8> = maps
        .split(|&b| b == b'\n')
        .filter(|line| {
            parse_maps_line(line).is_some_and(|entry| !entry.perms.contains(&b'w'))
        })
        .flat_map(|line| line.iter().copied().chain(std::iter::once(b'\n')))
        .collect();
    let view = MapsView {
        bytes: &read_only_maps,
        process: &process,
    };
    let segments = collect_mapped_segments(view, maps_id, page_size).unwrap();
    let file_len = file.metadata().unwrap().len();
    let expected = sha256_reader(fs::File::open(&exe).unwrap()).unwrap();
    let digest = hash_and_compare_mapped_pages(
        &mut fs::File::open(&exe).unwrap(),
        file_len,
        &segments,
        page_size,
        &process,
    )
    .unwrap();
    assert_eq!(digest, Some(expected));

    // A copy differing in one byte of a page-cache-backed executable page
    // is rejected.
    let text = segments.iter().find(|s| s.executable).unwrap();
    let page = text
        .pagemap
        .iter()
        .position(|&entry| pagemap_entry_reflects_file(entry))
        .unwrap();
    let mut tampered = fs::read(&exe).unwrap();
    tampered[text.file_offset as usize + page * page_size] ^= 0xff;
    let dir = tempfile::tempdir().unwrap();
    let tampered_path = dir.path().join("tampered");
    fs::write(&tampered_path, &tampered).unwrap();
    let digest = hash_and_compare_mapped_pages(
        &mut fs::File::open(&tampered_path).unwrap(),
        file_len,
        &segments,
        page_size,
        &process,
    )
    .unwrap();
    assert_eq!(digest, None);
}
