// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `/proc/<pid>/maps` parsing, mapping identity resolution, and sysroot driver
//! matching.

use super::*;

/// Encode Linux kernel `(major, minor)` device numbers into the userspace
/// `st_dev` (`dev_t`) representation returned by `MetadataExt::dev()`.
#[cfg(any(target_os = "linux", test))]
pub(super) fn linux_makedev(major: u64, minor: u64) -> u64 {
    ((major & 0xffff_f000) << 32)
        | ((major & 0x0000_0fff) << 8)
        | ((minor & 0xffff_ff00) << 12)
        | (minor & 0x0000_00ff)
}

#[cfg(any(target_os = "linux", test))]
#[derive(Debug, PartialEq, Eq)]
pub(super) struct MapsEntry<'a> {
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) perms: &'a [u8],
    pub(super) offset: u64,
    pub(super) dev: u64,
    pub(super) inode: u64,
    pub(super) pathname: Option<&'a [u8]>,
}

/// Parse one raw `/proc/self/maps` line without requiring UTF-8 or trimming
/// trailing bytes from file paths.
///
/// The kernel escapes only newlines in printed pathnames, so trailing spaces
/// and carriage returns are part of the file's name and must be kept.
#[cfg(any(target_os = "linux", test))]
pub(super) fn parse_maps_line(raw_line: &[u8]) -> Option<MapsEntry<'_>> {
    let mut rest = strip_leading_ascii_ws(raw_line);
    let mut fields: [&[u8]; 5] = [b""; 5];
    for (idx, slot) in fields.iter_mut().enumerate() {
        let end = rest
            .iter()
            .position(|b| b.is_ascii_whitespace())
            .unwrap_or(rest.len());
        if end == 0 {
            return None;
        }
        *slot = &rest[..end];
        rest = strip_leading_ascii_ws(&rest[end..]);
        if idx < 4 && rest.is_empty() {
            return None;
        }
    }
    let (start_hex, end_hex) = split_once_byte(fields[0], b'-')?;
    let start = parse_hex_usize(start_hex)?;
    let end = parse_hex_usize(end_hex)?;
    if start >= end {
        return None;
    }
    let offset = parse_hex_u64(fields[2])?;
    let (maj_hex, min_hex) = split_once_byte(fields[3], b':')?;
    let major = parse_hex_u64(maj_hex)?;
    let minor = parse_hex_u64(min_hex)?;
    let inode = parse_dec_u64(fields[4])?;
    let pathname = if rest.is_empty() { None } else { Some(rest) };
    Some(MapsEntry {
        start,
        end,
        perms: fields[1],
        offset,
        dev: linux_makedev(major, minor),
        inode,
        pathname,
    })
}

#[cfg(any(target_os = "linux", test))]
fn strip_leading_ascii_ws(mut bytes: &[u8]) -> &[u8] {
    while let Some((first, tail)) = bytes.split_first() {
        if first.is_ascii_whitespace() {
            bytes = tail;
        } else {
            break;
        }
    }
    bytes
}

#[cfg(any(target_os = "linux", test))]
pub(super) fn split_once_byte(bytes: &[u8], needle: u8) -> Option<(&[u8], &[u8])> {
    let pos = bytes.iter().position(|&b| b == needle)?;
    Some((&bytes[..pos], &bytes[pos + 1..]))
}

#[cfg(any(target_os = "linux", test))]
fn parse_hex_usize(bytes: &[u8]) -> Option<usize> {
    let text = std::str::from_utf8(bytes).ok()?;
    usize::from_str_radix(text, 16).ok()
}

#[cfg(any(target_os = "linux", test))]
fn parse_hex_u64(bytes: &[u8]) -> Option<u64> {
    let text = std::str::from_utf8(bytes).ok()?;
    u64::from_str_radix(text, 16).ok()
}

#[cfg(any(target_os = "linux", test))]
pub(super) fn parse_dec_u64(bytes: &[u8]) -> Option<u64> {
    let text = std::str::from_utf8(bytes).ok()?;
    text.parse::<u64>().ok()
}

/// Locate the executable, file-backed, non-deleted `/proc/self/maps` mapping
/// containing `target_addr` and return its kernel `(st_dev, st_ino)` together
/// with its backing pathname slice.
#[cfg(any(target_os = "linux", test))]
pub(super) fn resolve_mapping_dev_ino<'a>(
    maps_bytes: &'a [u8],
    target_addr: usize,
    role: &str,
) -> Result<((u64, u64), &'a [u8]), Failure> {
    let mut found: Option<((u64, u64), &'a [u8])> = None;
    for raw_line in maps_bytes.split(|&b| b == b'\n') {
        let Some(entry) = parse_maps_line(raw_line) else {
            continue;
        };
        if !(entry.start <= target_addr && target_addr < entry.end) {
            continue;
        }
        if !entry.perms.contains(&b'x') {
            return Err(Failure::tool(format!(
                "loaded {role} mapping is not executable"
            )));
        }
        if entry.inode == 0 {
            return Err(Failure::tool(format!(
                "loaded {role} mapping is not file-backed"
            )));
        }
        let Some(pathname) = entry.pathname else {
            return Err(Failure::tool(format!(
                "loaded {role} mapping has no backing pathname"
            )));
        };
        if pathname.ends_with(b" (deleted)") {
            return Err(Failure::tool(format!(
                "loaded {role} mapping is deleted: {}",
                String::from_utf8_lossy(pathname)
            )));
        }
        let dev_ino = (entry.dev, entry.inode);
        match found {
            None => found = Some((dev_ino, pathname)),
            Some((prev, _)) if prev == dev_ino => {}
            Some(_) => {
                return Err(Failure::tool(format!(
                    "multiple overlapping {role} mappings match target address"
                )));
            }
        }
    }
    found.ok_or_else(|| {
        Failure::tool(format!(
            "cannot locate loaded {role} mapping for target address"
        ))
    })
}

/// Locate the executable, file-backed, non-deleted `/proc/self/maps` mapping
/// containing `driver_addr` and return its kernel `(st_dev, st_ino)`.
#[cfg(test)]
pub(super) fn resolve_driver_mapping_dev_ino(
    maps_bytes: &[u8],
    driver_addr: usize,
) -> Result<(u64, u64), Failure> {
    resolve_mapping_dev_ino(maps_bytes, driver_addr, "rustc driver").map(|(dev_ino, _)| dev_ino)
}

/// Map from a `/proc/self/maps` identity to every sysroot library that may
/// back it. A superblock identity can be shared by several files on Btrfs and
/// multi-filesystem OverlayFS, so every candidate is kept and confirmed
/// individually.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) type SysrootLibMap = BTreeMap<DevIno, Vec<SysrootCandidate>>;

/// A sysroot library file indexed under some identity in [`SysrootLibMap`].
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) struct SysrootCandidate {
    pub(super) name: String,
    pub(super) path: PathBuf,
    /// Whether the identity is the file's own `fstat(2)` identity, which no
    /// other file shares, rather than its superblock identity.
    pub(super) exact: bool,
}

/// Every distinct `(identity, pathname)` pair of the file-backed executable
/// mappings in `/proc/self/maps`. Pathnames are kept per identity, not just
/// the first, because on Btrfs and multi-filesystem OverlayFS one identity
/// can name several files, and admission by pathname must hold for each.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) type ExecMappings = BTreeSet<(DevIno, Vec<u8>)>;

/// Collect all regular library files under `<sysroot>/lib` and
/// `<sysroot>/lib/rustlib/<host>/lib`, indexed by every `(st_dev, st_ino)`
/// under which `/proc/self/maps` may report a mapping of them (see
/// [`regular_file_maps_ids`]). Symlinks (such as virtual CAS symlink forests)
/// are followed so their backing inode matches `/proc/self/maps`.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn collect_sysroot_library_entries(
    sysroot: &Path,
    host: &str,
    process: &dyn ProcessView,
) -> Result<SysrootLibMap, Failure> {
    if !is_valid_host_triple(host) {
        return Err(Failure::tool(format!(
            "invalid rustc host triple: {host:?}"
        )));
    }
    let mut search_dirs = vec![sysroot.join("lib")];
    let host_lib = sysroot.join("lib/rustlib").join(host).join("lib");
    if host_lib.is_dir() {
        search_dirs.push(host_lib);
    }
    let mut entries_by_id = BTreeMap::new();
    for dir in search_dirs {
        let entries = match fs::read_dir(&dir) {
            Ok(entries) => entries,
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(error) => return Err(Failure::io(error)),
        };
        for entry in entries {
            let entry = entry.map_err(Failure::io)?;
            let path = entry.path();
            let Some(name) = path.file_name().and_then(|n| n.to_str()).map(str::to_owned) else {
                continue;
            };
            let Ok((stat_id, superblock_id)) = regular_file_maps_ids(&path, process) else {
                continue;
            };
            let ids = std::iter::once((stat_id, true)).chain(superblock_id.map(|id| (id, false)));
            for (id, exact) in ids {
                entries_by_id.entry(id).or_insert_with(Vec::new).push(SysrootCandidate {
                    name: name.clone(),
                    path: path.clone(),
                    exact,
                });
            }
        }
    }
    Ok(entries_by_id)
}

/// Return the `(st_dev, st_ino)` that `fstat(2)` reports for the regular file
/// at `path`, plus the distinct superblock identity `(s_dev, st_ino)` when the
/// two differ.
///
/// `/proc/self/maps` prints the device of the inode's superblock. `fstat(2)`
/// instead reports a per-subvolume anonymous device on Btrfs, and a per-layer
/// device on an OverlayFS whose layers span several filesystems without
/// `xino` (where `/proc/self/maps` reports the overlay's device since Linux
/// 6.8). A mapping of the file may therefore appear in `/proc/self/maps`
/// under either identity. Only the `fstat(2)` identity is unique; a match on
/// the superblock identity must be confirmed by
/// [`open_and_hash_if_dev_ino_matches`].
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn regular_file_maps_ids(
    path: &Path,
    process: &dyn ProcessView,
) -> io::Result<(DevIno, Option<DevIno>)> {
    use std::os::unix::fs::MetadataExt;

    // Check the type before opening so a FIFO or device node in a library
    // directory is skipped instead of blocking or being opened.
    if !fs::metadata(path)?.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "path is not a regular file",
        ));
    }
    let file = fs::File::open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "path is not a regular file",
        ));
    }
    let stat_id = (meta.dev(), meta.ino());
    let superblock_id = process
        .superblock_dev(&file)
        .ok()
        .map(|dev| (dev, meta.ino()))
        .filter(|id| *id != stat_id);
    Ok((stat_id, superblock_id))
}

/// Open each `librustc_driver-*.so` under `<sysroot>/lib` or
/// `<sysroot>/lib/rustlib/<host>/lib` once, match it against the loaded
/// driver's `/proc/self/maps` identity `loaded_dev_ino` via
/// [`open_and_hash_if_dev_ino_matches`], and return the matching file's name
/// and the digest hashed from that same handle.
#[cfg(any(target_os = "linux", test))]
pub(super) fn match_and_hash_sysroot_driver(
    sysroot: &Path,
    host: &str,
    loaded_dev_ino: (u64, u64),
    maps: MapsView<'_>,
) -> Result<(String, String), Failure> {
    if !is_valid_host_triple(host) {
        return Err(Failure::tool(format!(
            "invalid rustc host triple: {host:?}"
        )));
    }
    let mut search_dirs = vec![sysroot.join("lib")];
    let host_lib = sysroot.join("lib/rustlib").join(host).join("lib");
    if host_lib.is_dir() {
        search_dirs.push(host_lib);
    }
    let mut saw_candidate = false;
    for dir in search_dirs {
        let entries = match fs::read_dir(&dir) {
            Ok(entries) => entries,
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(error) => return Err(Failure::io(error)),
        };
        for entry in entries {
            let entry = entry.map_err(Failure::io)?;
            let path = entry.path();
            let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if !is_rustc_driver_filename(name) {
                continue;
            }
            let Ok(matched_digest) = open_and_hash_if_dev_ino_matches(&path, loaded_dev_ino, maps)
            else {
                continue;
            };
            saw_candidate = true;
            if let Some(digest) = matched_digest {
                return Ok((name.to_owned(), digest));
            }
        }
    }
    if !saw_candidate {
        return Err(Failure::tool(format!(
            "no librustc_driver-*.so found in sysroot {}",
            sysroot.display()
        )));
    }
    Err(Failure::tool(format!(
        "loaded rustc driver does not match any librustc_driver-*.so in sysroot {}",
        sysroot.display()
    )))
}
