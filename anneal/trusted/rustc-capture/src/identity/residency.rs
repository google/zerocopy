// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Closed-world `/proc/self/maps` residency verification.

use super::*;

/// Verify closed-world executable DSO residency across `/proc/self/maps` for
/// both dynamically linked (`librustc_driver-*.so` + transitive toolchain
/// DSOs such as `libLLVM*.so*`) and statically linked (`rustc_driver` linked
/// directly into the capture executable) `rustc_private` drivers.
///
/// Self identity is resolved by function-pointer VMA lookup (`self_addr`)
/// rather than pathname string matching so explicit dynamic-loader launches
/// and flat-CAS symlink forests authenticate strictly by kernel
/// `(st_dev, st_ino)` and open-FD SHA-256.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn verify_maps_residency(
    maps_bytes: &[u8],
    sysroot: &Path,
    host: &str,
    self_addr: usize,
    driver_addr: usize,
    self_exe_path: &Path,
    pt_interp_dirs: &[PathBuf],
) -> Result<DriverIdentity, Failure> {
    let process = LiveProcess::default();
    verify_maps_residency_with(
        MapsView {
            bytes: maps_bytes,
            process: &process,
        },
        sysroot,
        host,
        self_addr,
        driver_addr,
        self_exe_path,
        pt_interp_dirs,
    )
}

/// [`verify_maps_residency`] against an explicit [`MapsView`].
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn verify_maps_residency_with(
    maps: MapsView<'_>,
    sysroot: &Path,
    host: &str,
    self_addr: usize,
    driver_addr: usize,
    self_exe_path: &Path,
    pt_interp_dirs: &[PathBuf],
) -> Result<DriverIdentity, Failure> {
    let maps_bytes = maps.bytes;
    let (self_dev_ino, self_vma_path) =
        resolve_mapping_dev_ino(maps_bytes, self_addr, "capture executable")?;
    let (driver_dev_ino, _) = resolve_mapping_dev_ino(maps_bytes, driver_addr, "rustc driver")?;
    let sysroot_libs = collect_sysroot_library_entries(sysroot, host, maps.process)?;

    // Collect every file-backed executable mapping and any file-backed
    // toolchain-DSO mapping across `/proc/self/maps`.
    let mut exec_mappings = ExecMappings::new();
    let mut toolchain_mappings: BTreeMap<(u64, u64), Vec<u8>> = BTreeMap::new();
    for raw_line in maps_bytes.split(|&b| b == b'\n') {
        let Some(entry) = parse_maps_line(raw_line) else {
            continue;
        };
        if entry.inode == 0 {
            continue;
        }
        let dev_ino = (entry.dev, entry.inode);
        let is_exec = entry.perms.contains(&b'x');
        let is_toolchain_named = entry
            .pathname
            .and_then(maps_pathname_basename)
            .is_some_and(is_toolchain_dso_filename);
        if is_exec {
            let Some(pathname) = entry.pathname else {
                return Err(Failure::tool(
                    "loaded executable mapping has no backing pathname",
                ));
            };
            if pathname.ends_with(b" (deleted)") {
                return Err(Failure::tool(format!(
                    "loaded executable mapping is deleted: {}",
                    String::from_utf8_lossy(pathname)
                )));
            }
            exec_mappings.insert((dev_ino, pathname.to_vec()));
        }
        if is_toolchain_named {
            let pathname = entry.pathname.unwrap_or_default();
            if pathname.ends_with(b" (deleted)") {
                return Err(Failure::tool(format!(
                    "loaded toolchain DSO mapping is deleted: {}",
                    String::from_utf8_lossy(pathname)
                )));
            }
            toolchain_mappings
                .entry(dev_ino)
                .or_insert_with(|| pathname.to_vec());
        }
    }

    let mut dso_digests = BTreeMap::new();
    let runtime_closure = RuntimeClosure::resolve(
        pt_interp_dirs,
        &exec_mappings,
        &sysroot_libs,
        self_dev_ino,
        driver_dev_ino,
    );

    if driver_dev_ino == self_dev_ino {
        // Static-linked `rustc_private` driver: `rustc_driver::run_compiler`
        // resides inside the capture executable itself. Refuse any stray
        // dynamically loaded toolchain DSO (`librustc_*`, `libLLVM*`, etc.),
        // validate all remaining executable mappings against sysroot or
        // standard/authenticated runtime paths, and hash the capture
        // executable via an open-FD `(st_dev, st_ino)` match.
        if let Some((_, stray_path)) = toolchain_mappings.iter().next() {
            return Err(Failure::tool(format!(
                "statically linked capture driver unexpectedly mapped toolchain DSO: {}",
                String::from_utf8_lossy(stray_path)
            )));
        }
        verify_exec_mappings_residency(
            maps,
            &exec_mappings,
            &sysroot_libs,
            &runtime_closure,
            self_dev_ino,
            driver_dev_ino,
            sysroot,
            &mut BTreeSet::new(),
            &mut dso_digests,
        )?;
        let exe_sha256 = hash_capture_executable(self_exe_path, self_vma_path, self_dev_ino, maps)?;
        return Ok(DriverIdentity {
            linkage: DriverLinkage::StaticExe,
            driver_sha256: exe_sha256,
            dso_digests,
        });
    }

    // Dynamic `librustc_driver-*.so` mode: authenticate `driver_dev_ino`
    // against `<sysroot>` and verify the closed-world set of every executable
    // and toolchain-named mapping in `/proc/self/maps`.
    let (driver_name, driver_sha256) =
        match_and_hash_sysroot_driver(sysroot, host, driver_dev_ino, maps)?;
    record_dso_digest(&mut dso_digests, &driver_name, driver_sha256.clone())?;

    // Mappings that share the capture executable's identity are exempt from
    // the closed-world checks below. That identity is unique only if it is the
    // executable's own `fstat(2)` identity; otherwise confirm that every such
    // mapping is the capture executable.
    if regular_file_dev_ino(self_exe_path).ok() != Some(self_dev_ino) {
        hash_capture_executable(self_exe_path, self_vma_path, self_dev_ino, maps)?;
    }

    let mut verified_ids = BTreeSet::new();
    for (&dev_ino, pathname) in &toolchain_mappings {
        if dev_ino == self_dev_ino || dev_ino == driver_dev_ino {
            continue;
        }
        let Some(candidates) = sysroot_libs.get(&dev_ino) else {
            return Err(Failure::tool(format!(
                "loaded toolchain DSO {} does not match any library in sysroot {}",
                String::from_utf8_lossy(pathname),
                sysroot.display()
            )));
        };
        let (name, digest) =
            hash_matching_sysroot_candidate(candidates, dev_ino, maps)?.ok_or_else(|| {
                Failure::tool(format!(
                    "sysroot toolchain DSO mapping {} does not match its sysroot file",
                    String::from_utf8_lossy(pathname)
                ))
            })?;
        record_dso_digest(&mut dso_digests, name, digest)?;
        verified_ids.insert(dev_ino);
    }

    verify_exec_mappings_residency(
        maps,
        &exec_mappings,
        &sysroot_libs,
        &runtime_closure,
        self_dev_ino,
        driver_dev_ino,
        sysroot,
        &mut verified_ids,
        &mut dso_digests,
    )?;

    Ok(DriverIdentity {
        linkage: DriverLinkage::DynamicDso,
        driver_sha256,
        dso_digests,
    })
}

/// Open the regular file at `path` and, if a mapping reported by
/// `/proc/self/maps` as `expected` is backed by it, return the SHA-256 of its
/// contents read from that same handle; return `Ok(None)` otherwise.
///
/// A file whose `fstat(2)` `(st_dev, st_ino)` equals `expected` matches
/// outright, because the kernel guarantees that identity is unique.
///
/// On Btrfs, `fstat(2)` reports a per-subvolume anonymous device while
/// `/proc/self/maps` reports the filesystem's superblock device, and inode
/// numbers repeat across subvolumes; OverlayFS over several filesystems
/// without `xino` behaves likewise across layers. There, `expected` names the
/// superblock and inode number but not which of possibly several inodes was
/// mapped, so an `(st_ino, superblock)` match alone would accept a different
/// file that happens to share both. Such a match is accepted only if every
/// page of every accessible mapping of `expected` that still shares the kernel
/// page cache equals the bytes hashed from this handle at the same file
/// offset, and at least one executable page was compared. Comparing in the
/// same pass that hashes makes the digest describe exactly the bytes found to
/// be mapped. Non-executable pages that the process has privately modified
/// (relocated `PT_GNU_RELRO` data, written `.data`) are skipped, since their
/// mapped contents no longer come from the file; executable pages are never
/// expected to be modified, so any such page fails the match.
///
/// Because skipped pages leave a substitute's initialized data unchecked,
/// every such mapping's pathname must also open, at the time of the check, to
/// this same inode by full `fstat(2)` identity, which is unique. The kernel
/// prints a mapping's current pathname, so a substitute that stays put fails
/// this check. Defeating it requires replacing the substitute's path (for
/// example, moving the substitute aside and putting a symlink to the candidate
/// in its place) between reading `/proc/self/maps` and opening the pathname,
/// and the substitute must still match the candidate's code and read-only
/// data.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn open_and_hash_if_dev_ino_matches(
    path: &Path,
    expected: (u64, u64),
    maps: MapsView<'_>,
) -> io::Result<Option<String>> {
    use std::os::unix::fs::MetadataExt;

    let mut file = fs::File::open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "path is not a regular file",
        ));
    }
    if (meta.dev(), meta.ino()) == expected {
        let digest = sha256_reader(&mut file)?;
        return Ok(Some(digest));
    }
    if meta.ino() != expected.1 || maps.process.superblock_dev(&file).ok() != Some(expected.0) {
        return Ok(None);
    }
    let page_size = maps.process.page_size()?;
    let segments = collect_mapped_segments(maps, expected, page_size)?;
    if !segments
        .iter()
        .all(|segment| maps_pathname_opens_to(segment.pathname.as_deref(), &meta))
    {
        return Ok(None);
    }
    hash_and_compare_mapped_pages(&mut file, meta.len(), &segments, page_size, maps.process)
}

/// Return whether a `/proc/self/maps` pathname currently opens to a regular
/// file with the same `fstat(2)` `(st_dev, st_ino)` as `meta`.
///
/// The kernel prints a newline in a mapped file's name as the four bytes
/// `\012` without escaping backslashes, so a printed pathname containing a
/// backslash may name a different file than the one mapped; such pathnames
/// are rejected rather than unescaped.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn maps_pathname_opens_to(pathname: Option<&[u8]>, meta: &fs::Metadata) -> bool {
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::MetadataExt;

    let Some(pathname) = pathname else {
        return false;
    };
    if !pathname.starts_with(b"/")
        || pathname.ends_with(b" (deleted)")
        || pathname.contains(&b'\\')
    {
        return false;
    }
    fs::File::open(Path::new(OsStr::from_bytes(pathname)))
        .and_then(|file| file.metadata())
        .is_ok_and(|opened| {
            opened.is_file() && (opened.dev(), opened.ino()) == (meta.dev(), meta.ino())
        })
}

#[cfg(all(test, not(unix)))]
pub(super) fn open_and_hash_if_dev_ino_matches(
    _path: &Path,
    _expected: (u64, u64),
    _maps: MapsView<'_>,
) -> io::Result<Option<String>> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "residency hashing requires unix metadata",
    ))
}
