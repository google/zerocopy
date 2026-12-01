// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! System runtime allowlists, ELF64 `PT_INTERP`/`DT_RUNPATH` inspection, and
//! runtime loader directory resolution.

use super::*;

/// Standard OS C/loader library roots allowed for non-toolchain runtime DSOs
/// (`libc`, `libm`, `libdl`, `libgcc_s`, `libz`, `ld-linux`, etc.).
///
/// Blanket `/nix/store/` is intentionally excluded so unrelated user-added Nix
/// store paths cannot shadow non-toolchain DSOs (`libz.so.1`, `libgcc_s.so.1`,
/// etc.); Nix-packaged binaries authenticate their exact store library
/// directories via `PT_INTERP` and `DT_RUNPATH`/`DT_RPATH`.
#[cfg(any(target_os = "linux", test))]
pub(super) const ALLOWED_SYSTEM_RUNTIME_PREFIXES: &[&[u8]] = &[
    b"/lib/",
    b"/lib64/",
    b"/usr/lib/",
    b"/usr/lib64/",
];

/// Return `true` if a non-deleted `/proc/self/maps` pathname refers to a
/// standard system C/loader runtime library (or sibling of a custom ELF
/// `PT_INTERP` loader directory) and is strictly NOT a Rust/LLVM toolchain
/// DSO.
#[cfg(any(target_os = "linux", test))]
pub(super) fn is_allowed_system_runtime_path(pathname: &[u8], pt_interp_dirs: &[PathBuf]) -> bool {
    if pathname.ends_with(b" (deleted)") || !pathname.starts_with(b"/") {
        return false;
    }
    if maps_pathname_basename(pathname).is_some_and(is_toolchain_dso_filename) {
        return false;
    }
    if ALLOWED_SYSTEM_RUNTIME_PREFIXES
        .iter()
        .any(|prefix| pathname.starts_with(prefix))
    {
        return true;
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let path = Path::new(OsStr::from_bytes(pathname));
        pt_interp_dirs.iter().any(|dir| path.starts_with(dir))
    }
    #[cfg(not(unix))]
    {
        let _ = pt_interp_dirs;
        false
    }
}

/// Broad host directories that must never be admitted as custom `PT_INTERP`
/// runtime library prefixes (mirroring `cargo-anneal`'s
/// `validate_toolchain_mount_dir` guard).
#[cfg(any(target_os = "linux", test))]
const FORBIDDEN_BROAD_PT_INTERP_DIRS: &[&str] = &[
    "/bin",
    "/boot",
    "/dev",
    "/etc",
    "/home",
    "/mnt",
    "/media",
    "/nix/store",
    "/opt",
    "/proc",
    "/root",
    "/run",
    "/sbin",
    "/srv",
    "/sys",
    "/tmp",
    "/usr",
    "/usr/bin",
    "/usr/local",
    "/usr/local/bin",
    "/usr/share",
    "/Users",
    "/var",
    "/var/tmp",
];

/// Return `true` if `dir` is a dedicated, normalized absolute directory that
/// does not match a broad host prefix or encompass `$HOME` or the current
/// working directory.
#[cfg(any(target_os = "linux", test))]
pub(super) fn is_allowed_pt_interp_dir(dir: &Path) -> bool {
    use std::path::Component;

    if !dir.is_absolute() {
        return false;
    }
    if dir
        .components()
        .any(|c| matches!(c, Component::CurDir | Component::ParentDir))
    {
        return false;
    }
    let normal_count = dir
        .components()
        .filter(|c| matches!(c, Component::Normal(_)))
        .count();
    if normal_count < 2
        || FORBIDDEN_BROAD_PT_INTERP_DIRS
            .iter()
            .any(|bad| dir == Path::new(bad))
    {
        return false;
    }
    if let Some(home_os) = std::env::var_os("HOME")
        && !home_os.is_empty()
    {
        let home_raw = PathBuf::from(home_os);
        let canon_home = fs::canonicalize(&home_raw).unwrap_or(home_raw);
        if canon_home.starts_with(dir) {
            return false;
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        let canon_cwd = fs::canonicalize(&cwd).unwrap_or(cwd);
        if canon_cwd.starts_with(dir) {
            return false;
        }
    }
    true
}

/// Translate an ELF64 virtual address range `[vaddr, vaddr + len)` into a file
/// offset using the binary's `PT_LOAD` program headers.
#[cfg(all(any(target_os = "linux", test), unix))]
fn elf64_vaddr_to_offset(loads: &[(u64, u64, u64)], vaddr: u64, len: u64) -> Option<u64> {
    for &(p_vaddr, p_offset, p_filesz) in loads {
        let Some(rel) = vaddr.checked_sub(p_vaddr) else {
            continue;
        };
        let Some(end) = rel.checked_add(len) else {
            continue;
        };
        if end <= p_filesz {
            return p_offset.checked_add(rel);
        }
    }
    None
}

/// Expand ELF `$ORIGIN` / `${ORIGIN}` tokens in a single `DT_RUNPATH` /
/// `DT_RPATH` entry relative to `origin_dir`, lexically normalizing any
/// `..` segments (such as `$ORIGIN/../rust/lib`) without touching the
/// filesystem, and insert validated logical and canonical directories.
#[cfg(all(any(target_os = "linux", test), unix))]
fn insert_validated_runpath_dir(entry: &str, origin_dir: Option<&Path>, dirs: &mut BTreeSet<PathBuf>) {
    if entry.is_empty() {
        return;
    }
    let expanded = if entry.contains("$ORIGIN") || entry.contains("${ORIGIN}") {
        let Some(origin_str) = origin_dir.and_then(|p| p.to_str()) else {
            return;
        };
        entry
            .replace("${ORIGIN}", origin_str)
            .replace("$ORIGIN", origin_str)
    } else {
        entry.to_owned()
    };
    let candidate = Path::new(&expanded);
    if !candidate.is_absolute() {
        return;
    }
    if let Ok(normalized) = candidate.normalize_lexically()
        && is_allowed_pt_interp_dir(&normalized)
    {
        dirs.insert(normalized);
    }
    if let Ok(canon) = fs::canonicalize(candidate)
        && is_allowed_pt_interp_dir(&canon)
    {
        dirs.insert(canon);
    }
}

/// Result of inspecting an ELF64 little-endian binary's `PT_INTERP` and
/// `DT_RUNPATH`/`DT_RPATH` headers.
#[cfg(any(target_os = "linux", test))]
pub(super) struct Elf64PtInterp {
    pub(super) has_pt_interp: bool,
    pub(super) dirs: Vec<PathBuf>,
}

/// Parse an ELF64 little-endian binary's `PT_INTERP` and `PT_DYNAMIC`
/// (`DT_RUNPATH` / `DT_RPATH`) headers (optionally authenticating the opened
/// descriptor against `expected_dev_ino`) and return whether a `PT_INTERP`
/// segment exists together with the validated runtime library directories
/// (logical and canonical, deduplicated).
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn inspect_elf64_pt_interp(
    exec_path: &Path,
    expected_dev_ino: Option<DevIno>,
) -> Option<Elf64PtInterp> {
    use std::io::{Read, Seek, SeekFrom};
    use std::os::unix::fs::MetadataExt;

    let mut file = fs::File::open(exec_path).ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() {
        return None;
    }
    if let Some(expected) = expected_dev_ino
        && (meta.dev(), meta.ino()) != expected
    {
        return None;
    }
    let file_len = meta.len();
    if file_len < 64 {
        return None;
    }
    let mut ehdr = [0u8; 64];
    if file.read_exact(&mut ehdr).is_err()
        || &ehdr[0..4] != b"\x7fELF"
        || ehdr[4] != 2
        || ehdr[5] != 1
    {
        return None;
    }
    let e_phoff = u64::from_le_bytes(ehdr[32..40].try_into().unwrap());
    let e_phentsize = u16::from_le_bytes(ehdr[54..56].try_into().unwrap()) as u64;
    let e_phnum = u16::from_le_bytes(ehdr[56..58].try_into().unwrap()) as u64;
    if e_phnum == 0 || e_phentsize < 56 {
        return None;
    }
    let ph_table_bytes = e_phentsize.checked_mul(e_phnum)?;
    let ph_end = e_phoff.checked_add(ph_table_bytes)?;
    if ph_end > file_len || ph_table_bytes > 4 * 1024 * 1024 {
        return None;
    }
    if file.seek(SeekFrom::Start(e_phoff)).is_err() {
        return None;
    }
    let mut table = vec![0u8; ph_table_bytes as usize];
    if file.read_exact(&mut table).is_err() {
        return None;
    }
    const PT_LOAD: u32 = 1;
    const PT_DYNAMIC: u32 = 2;
    const PT_INTERP: u32 = 3;
    let mut has_pt_interp = false;
    let mut dirs = BTreeSet::new();
    let mut loads: Vec<(u64, u64, u64)> = Vec::new();
    let mut dynamic_seg: Option<(u64, u64)> = None;
    for i in 0..(e_phnum as usize) {
        let base = i * (e_phentsize as usize);
        let p_type = u32::from_le_bytes(table[base..base + 4].try_into().unwrap());
        let p_offset = u64::from_le_bytes(table[base + 8..base + 16].try_into().unwrap());
        let p_vaddr = u64::from_le_bytes(table[base + 16..base + 24].try_into().unwrap());
        let p_filesz = u64::from_le_bytes(table[base + 32..base + 40].try_into().unwrap());
        match p_type {
            PT_LOAD => loads.push((p_vaddr, p_offset, p_filesz)),
            PT_DYNAMIC => {
                if dynamic_seg.is_none() {
                    dynamic_seg = Some((p_offset, p_filesz));
                }
            }
            PT_INTERP if !has_pt_interp => {
                has_pt_interp = true;
                if p_filesz == 0 || p_filesz > 4096 {
                    continue;
                }
                let Some(end) = p_offset.checked_add(p_filesz) else {
                    continue;
                };
                if end > file_len || file.seek(SeekFrom::Start(p_offset)).is_err() {
                    continue;
                }
                let mut raw = vec![0u8; p_filesz as usize];
                if file.read_exact(&mut raw).is_err() {
                    continue;
                }
                let nul_pos = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
                let Ok(interp_str) = std::str::from_utf8(&raw[..nul_pos]) else {
                    continue;
                };
                if interp_str.is_empty() {
                    continue;
                }
                let interp_path = Path::new(interp_str);
                if let Some(parent) = interp_path.parent()
                    && is_allowed_pt_interp_dir(parent)
                {
                    dirs.insert(parent.to_path_buf());
                }
                if let Ok(canon) = fs::canonicalize(interp_path)
                    && let Some(parent) = canon.parent()
                    && is_allowed_pt_interp_dir(parent)
                {
                    dirs.insert(parent.to_path_buf());
                }
            }
            _ => {}
        }
    }

    // Parse `DT_RUNPATH` (preferred per ELF spec) or `DT_RPATH` from
    // `PT_DYNAMIC` so Nix-packaged and `$ORIGIN`-relative binaries authenticate
    // their pinned C runtime library directories without opening all of
    // `/nix/store/`.
    if let Some((dyn_off, dyn_sz)) = dynamic_seg
        && (16..=1024 * 1024).contains(&dyn_sz)
        && let Some(dyn_end) = dyn_off.checked_add(dyn_sz)
        && dyn_end <= file_len
        && file.seek(SeekFrom::Start(dyn_off)).is_ok()
    {
        let mut dyn_bytes = vec![0u8; dyn_sz as usize];
        if file.read_exact(&mut dyn_bytes).is_ok() {
            const DT_NULL: i64 = 0;
            const DT_STRTAB: i64 = 5;
            const DT_STRSZ: i64 = 10;
            const DT_RPATH: i64 = 15;
            const DT_RUNPATH: i64 = 29;
            let mut strtab_vaddr = None;
            let mut strsz = None;
            let mut rpath_off = None;
            let mut runpath_off = None;
            for chunk in dyn_bytes.chunks_exact(16) {
                let d_tag = i64::from_le_bytes(chunk[0..8].try_into().unwrap());
                let d_val = u64::from_le_bytes(chunk[8..16].try_into().unwrap());
                match d_tag {
                    DT_NULL => break,
                    DT_STRTAB => strtab_vaddr = Some(d_val),
                    DT_STRSZ => strsz = Some(d_val),
                    DT_RPATH => rpath_off = Some(d_val),
                    DT_RUNPATH => runpath_off = Some(d_val),
                    _ => {}
                }
            }
            if let (Some(sv), Some(ss), Some(path_off)) =
                (strtab_vaddr, strsz, runpath_off.or(rpath_off))
                && ss > 0
                && ss <= 4 * 1024 * 1024
                && path_off < ss
                && let Some(strtab_file_off) = elf64_vaddr_to_offset(&loads, sv, ss)
                && let Some(strtab_end) = strtab_file_off.checked_add(ss)
                && strtab_end <= file_len
                && file.seek(SeekFrom::Start(strtab_file_off)).is_ok()
            {
                let mut strtab = vec![0u8; ss as usize];
                if file.read_exact(&mut strtab).is_ok() {
                    let tail = &strtab[path_off as usize..];
                    let nul = tail.iter().position(|&b| b == 0).unwrap_or(tail.len());
                    if let Ok(runpath_str) = std::str::from_utf8(&tail[..nul]) {
                        let canon_exec = fs::canonicalize(exec_path).ok();
                        let origin_dir = canon_exec
                            .as_deref()
                            .and_then(Path::parent)
                            .or_else(|| exec_path.parent());
                        for entry in runpath_str.split(':') {
                            insert_validated_runpath_dir(entry, origin_dir, &mut dirs);
                        }
                    }
                }
            }
        }
    }

    Some(Elf64PtInterp {
        has_pt_interp,
        dirs: dirs.into_iter().collect(),
    })
}

/// Resolve validated custom dynamic-loader runtime library directories for
/// both direct launches (`/proc/self/exe` is the capture binary) and explicit
/// dynamic-loader launches (`/proc/self/exe` is `ld-linux-*.so.*` without a
/// `PT_INTERP` segment while `self_addr` maps the capture binary itself).
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn resolve_runtime_pt_interp_dirs(
    maps_bytes: &[u8],
    self_addr: usize,
    self_exe: &Path,
) -> Vec<PathBuf> {
    resolve_runtime_pt_interp_dirs_with(maps_bytes, self_addr, self_exe, &LiveProcess::default())
}

/// [`resolve_runtime_pt_interp_dirs`] against an explicit [`ProcessView`].
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn resolve_runtime_pt_interp_dirs_with(
    maps_bytes: &[u8],
    self_addr: usize,
    self_exe: &Path,
    process: &dyn ProcessView,
) -> Vec<PathBuf> {
    use std::os::unix::ffi::OsStrExt;

    let mut dirs = BTreeSet::new();
    let Ok((self_dev_ino, self_vma_path)) =
        resolve_mapping_dev_ino(maps_bytes, self_addr, "capture executable")
    else {
        return Vec::new();
    };
    // Classify the launch by either identity under which `/proc/self/maps`
    // may report `/proc/self/exe` (see `regular_file_maps_ids`), so a direct
    // launch on Btrfs is not mistaken for an explicit dynamic-loader launch.
    // A superblock-only match may name a different file, but the direct-launch
    // branch then reads `PT_INTERP` only on an exact `fstat(2)` match, so a
    // misclassification can only drop directories, never add them.
    let self_exe_is_capture = regular_file_maps_ids(self_exe, process)
        .is_ok_and(|(stat_id, superblock_id)| {
            stat_id == self_dev_ino || superblock_id == Some(self_dev_ino)
        });
    if self_exe_is_capture {
        if let Some(info) = inspect_elf64_pt_interp(self_exe, Some(self_dev_ino)) {
            dirs.extend(info.dirs);
        }
    } else {
        // Explicit dynamic-loader launch (`ld-linux.so /path/to/binary`):
        // read `PT_INTERP` from the capture binary VMA (verified by open-FD
        // `(st_dev, st_ino)`), and when `/proc/self/exe` is an ELF dynamic
        // linker without `PT_INTERP`, also admit its validated parent library
        // directory so custom-sysroot loaders and sibling `libc.so.6` resolve.
        let vma_path = Path::new(OsStr::from_bytes(self_vma_path));
        if let Some(info) = inspect_elf64_pt_interp(vma_path, Some(self_dev_ino)) {
            dirs.extend(info.dirs);
        }
        if let Some(loader_info) = inspect_elf64_pt_interp(self_exe, None)
            && !loader_info.has_pt_interp
        {
            if let Ok(canon_loader) = fs::canonicalize(self_exe)
                && let Some(parent) = canon_loader.parent()
                && is_allowed_pt_interp_dir(parent)
            {
                dirs.insert(parent.to_path_buf());
            }
            if self_exe != Path::new("/proc/self/exe")
                && let Some(parent) = self_exe.parent()
                && is_allowed_pt_interp_dir(parent)
            {
                dirs.insert(parent.to_path_buf());
            }
        }
    }
    dirs.into_iter().collect()
}
