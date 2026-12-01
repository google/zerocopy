// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The authenticated runtime DSO closure and executable-mapping residency.

use super::*;

/// Return `true` if `dir` lies under a standard system runtime root (`/lib`,
/// `/lib64`, `/usr/lib`, `/usr/lib64`) that needs no custom symlink scanning.
#[cfg(all(any(target_os = "linux", test), unix))]
fn is_standard_runtime_dir(dir: &Path) -> bool {
    use std::os::unix::ffi::OsStrExt;
    let bytes = dir.as_os_str().as_bytes();
    matches!(bytes, b"/lib" | b"/lib64" | b"/usr/lib" | b"/usr/lib64")
        || ALLOWED_SYSTEM_RUNTIME_PREFIXES
            .iter()
            .any(|prefix| bytes.starts_with(prefix))
}

/// Return `true` if a canonical symlink target inside an authenticated runtime
/// directory is non-toolchain and resolves under either a standard OS runtime
/// root or a validated runtime directory.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn is_allowed_runtime_symlink_target(canon: &Path) -> bool {
    use std::os::unix::ffi::OsStrExt;
    if !canon.is_absolute() {
        return false;
    }
    if canon
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(is_toolchain_dso_filename)
    {
        return false;
    }
    let bytes = canon.as_os_str().as_bytes();
    if ALLOWED_SYSTEM_RUNTIME_PREFIXES
        .iter()
        .any(|prefix| bytes.starts_with(prefix))
    {
        return true;
    }
    canon.parent().is_some_and(is_allowed_pt_interp_dir)
}

/// Record `(st_dev, st_ino)` -> canonical path for non-toolchain symlinked
/// runtime libraries directly inside `dir` whose canonical target passes
/// [`is_allowed_runtime_symlink_target`].
///
/// Nix packages split outputs such as `gcc-lib` and `gcc-libgcc` place a
/// `libgcc_s.so.1` symlink inside `gcc-lib/lib` (the binary's `DT_RUNPATH`
/// directory) targeting `gcc-libgcc/lib/libgcc_s.so.1`; Linux records the
/// canonical target in `/proc/self/maps`, so authenticating symlink targets
/// reachable directly from validated `PT_INTERP`/`DT_RUNPATH` directories by
/// `(st_dev, st_ino)` admits split-package runtime DSOs without reopening
/// blanket `/nix/store/` access.
#[cfg(all(any(target_os = "linux", test), unix))]
fn collect_dir_runtime_symlinks(
    dir: &Path,
    symlink_targets: &mut BTreeMap<DevIno, PathBuf>,
) {
    const MAX_SYMLINK_TARGETS: usize = 1024;

    if is_standard_runtime_dir(dir) || symlink_targets.len() >= MAX_SYMLINK_TARGETS {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        if symlink_targets.len() >= MAX_SYMLINK_TARGETS {
            break;
        }
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if !ft.is_symlink() {
            continue;
        }
        let entry_path = entry.path();
        let Some(entry_name) = entry_path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if is_toolchain_dso_filename(entry_name) {
            continue;
        }
        let Ok(canon) = fs::canonicalize(&entry_path) else {
            continue;
        };
        if !is_allowed_runtime_symlink_target(&canon) {
            continue;
        }
        let Ok(dev_ino) = regular_file_dev_ino(&canon) else {
            continue;
        };
        symlink_targets.entry(dev_ino).or_insert(canon);
    }
}

/// Authenticated non-toolchain runtime directory closure and per-file symlink
/// `(st_dev, st_ino)` allowlist derived from `PT_INTERP` and transitive
/// `DT_RUNPATH`/`DT_RPATH` dependencies.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) struct RuntimeClosure {
    pub(super) dirs: Vec<PathBuf>,
    pub(super) symlink_dev_inos: BTreeSet<DevIno>,
}

#[cfg(all(any(target_os = "linux", test), unix))]
impl RuntimeClosure {
    /// Resolve the transitive runtime closure across `pt_interp_dirs`,
    /// symlinks inside those directories, and `DT_RUNPATH`/`DT_RPATH` headers
    /// of already-authenticated mapped ELF binaries.
    pub(super) fn resolve(
        pt_interp_dirs: &[PathBuf],
        exec_mappings: &ExecMappings,
        sysroot_libs: &SysrootLibMap,
        self_dev_ino: DevIno,
        driver_dev_ino: DevIno,
    ) -> Self {
        use std::os::unix::ffi::OsStrExt;

        const MAX_DIRS: usize = 256;
        const MAX_INSPECTED_ELFS: usize = 256;

        let mut dirs: BTreeSet<PathBuf> = pt_interp_dirs.iter().cloned().collect();
        let mut symlink_targets: BTreeMap<DevIno, PathBuf> = BTreeMap::new();
        let mut scanned_dirs: BTreeSet<PathBuf> = BTreeSet::new();
        let mut inspected_dev_inos: BTreeSet<DevIno> = BTreeSet::new();

        let has_unmatched_mapping =
            |dirs_vec: &[PathBuf], symlink_targets: &BTreeMap<DevIno, PathBuf>| {
                exec_mappings.iter().any(|(dev_ino, pathname)| {
                    let dev_ino = *dev_ino;
                    if dev_ino == self_dev_ino
                        || dev_ino == driver_dev_ino
                        || sysroot_libs.contains_key(&dev_ino)
                    {
                        return false;
                    }
                    if is_allowed_system_runtime_path(pathname, dirs_vec) {
                        return false;
                    }
                    let is_toolchain = maps_pathname_basename(pathname)
                        .is_some_and(is_toolchain_dso_filename);
                    is_toolchain || !symlink_targets.contains_key(&dev_ino)
                })
            };

        let initial_dirs: Vec<PathBuf> = dirs.iter().cloned().collect();
        if !has_unmatched_mapping(&initial_dirs, &symlink_targets) {
            return Self {
                dirs: initial_dirs,
                symlink_dev_inos: BTreeSet::new(),
            };
        }

        loop {
            let mut progressed = false;
            let pending_dirs: Vec<PathBuf> = dirs
                .iter()
                .filter(|dir| !scanned_dirs.contains(*dir))
                .cloned()
                .collect();
            for dir in pending_dirs {
                scanned_dirs.insert(dir.clone());
                let before = symlink_targets.len();
                collect_dir_runtime_symlinks(&dir, &mut symlink_targets);
                if symlink_targets.len() > before {
                    progressed = true;
                }
            }

            if inspected_dev_inos.len() < MAX_INSPECTED_ELFS && dirs.len() < MAX_DIRS {
                for (dev_ino, pathname) in exec_mappings {
                    let dev_ino = *dev_ino;
                    if inspected_dev_inos.len() >= MAX_INSPECTED_ELFS || dirs.len() >= MAX_DIRS {
                        break;
                    }
                    if inspected_dev_inos.contains(&dev_ino) {
                        continue;
                    }
                    let elf_path: Option<&Path> =
                        if let Some(candidate) =
                            sysroot_libs.get(&dev_ino).and_then(|candidates| candidates.first())
                        {
                            Some(candidate.path.as_path())
                        } else if let Some(sym_path) = symlink_targets.get(&dev_ino) {
                            Some(sym_path.as_path())
                        } else if !pathname.ends_with(b" (deleted)")
                            && !maps_pathname_basename(pathname)
                                .is_some_and(is_toolchain_dso_filename)
                        {
                            let raw_path = Path::new(OsStr::from_bytes(pathname));
                            if dirs.iter().any(|dir| raw_path.starts_with(dir)) {
                                Some(raw_path)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                    let Some(path) = elf_path else {
                        continue;
                    };
                    inspected_dev_inos.insert(dev_ino);
                    if let Some(info) = inspect_elf64_pt_interp(path, Some(dev_ino)) {
                        for dir in info.dirs {
                            if dirs.len() >= MAX_DIRS {
                                break;
                            }
                            if dirs.insert(dir) {
                                progressed = true;
                            }
                        }
                    }
                }
            }

            let dirs_vec: Vec<PathBuf> = dirs.iter().cloned().collect();
            if !progressed || !has_unmatched_mapping(&dirs_vec, &symlink_targets) {
                return Self {
                    dirs: dirs_vec,
                    symlink_dev_inos: symlink_targets.into_keys().collect(),
                };
            }
        }
    }

    fn is_allowed(&self, dev_ino: DevIno, pathname: &[u8]) -> bool {
        if is_allowed_system_runtime_path(pathname, &self.dirs) {
            return true;
        }
        !pathname.ends_with(b" (deleted)")
            && pathname.starts_with(b"/")
            && !maps_pathname_basename(pathname).is_some_and(is_toolchain_dso_filename)
            && self.symlink_dev_inos.contains(&dev_ino)
    }
}

/// Authenticate non-self, non-driver executable mappings in `/proc/self/maps`
/// against `sysroot_libs` and `runtime_closure`, hashing via
/// [`open_and_hash_if_dev_ino_matches`] every mapped sysroot library whose
/// identity is not already in `verified_ids`.
#[cfg(all(any(target_os = "linux", test), unix))]
#[allow(clippy::too_many_arguments)]
pub(super) fn verify_exec_mappings_residency(
    maps: MapsView<'_>,
    exec_mappings: &ExecMappings,
    sysroot_libs: &SysrootLibMap,
    runtime_closure: &RuntimeClosure,
    self_dev_ino: DevIno,
    driver_dev_ino: DevIno,
    sysroot: &Path,
    verified_ids: &mut BTreeSet<DevIno>,
    dso_digests: &mut BTreeMap<String, String>,
) -> Result<(), Failure> {
    for (dev_ino, pathname) in exec_mappings {
        let dev_ino = *dev_ino;
        if dev_ino == self_dev_ino || dev_ino == driver_dev_ino {
            continue;
        }
        // Skip by identity, not by name: a same-named library digested under
        // another identity does not vouch for this mapping, which may have
        // matched only by superblock and inode number.
        if verified_ids.contains(&dev_ino) {
            continue;
        }
        let candidates = sysroot_libs.get(&dev_ino).map_or(&[][..], Vec::as_slice);
        if let Some((name, digest)) = hash_matching_sysroot_candidate(candidates, dev_ino, maps)? {
            verified_ids.insert(dev_ino);
            record_dso_digest(dso_digests, name, digest)?;
            continue;
        }
        // An exact identity names that sysroot file alone, so failing to
        // confirm it means the file changed during verification. A sysroot
        // file sharing only a superblock identity may be an unrelated file in
        // another Btrfs subvolume or OverlayFS layer, so a mapping that no such
        // candidate backs is judged like any other non-sysroot mapping.
        if candidates.iter().any(|candidate| candidate.exact) {
            return Err(Failure::tool(format!(
                "sysroot library mapping {} changed during residency verification",
                String::from_utf8_lossy(pathname)
            )));
        }
        if !runtime_closure.is_allowed(dev_ino, pathname) {
            return Err(Failure::tool(format!(
                "loaded executable mapping {} does not belong to verified sysroot {} or standard system libraries",
                String::from_utf8_lossy(pathname),
                sysroot.display()
            )));
        }
    }
    Ok(())
}

/// Return the name and digest of the first of `candidates` that backs the
/// mappings of `dev_ino` per [`open_and_hash_if_dev_ino_matches`], or `None`
/// if none does.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn hash_matching_sysroot_candidate<'a>(
    candidates: &'a [SysrootCandidate],
    dev_ino: DevIno,
    maps: MapsView<'_>,
) -> Result<Option<(&'a str, String)>, Failure> {
    for candidate in candidates {
        if let Some(digest) =
            open_and_hash_if_dev_ino_matches(&candidate.path, dev_ino, maps).map_err(Failure::io)?
        {
            return Ok(Some((&candidate.name, digest)));
        }
    }
    Ok(None)
}

/// Hash the capture executable mapped as `self_dev_ino`, opening it through
/// `self_exe_path` and, failing that, through the mapping's own pathname.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn hash_capture_executable(
    self_exe_path: &Path,
    self_vma_path: &[u8],
    self_dev_ino: DevIno,
    maps: MapsView<'_>,
) -> Result<String, Failure> {
    use std::os::unix::ffi::OsStrExt;

    if let Ok(Some(digest)) = open_and_hash_if_dev_ino_matches(self_exe_path, self_dev_ino, maps) {
        return Ok(digest);
    }
    let vma_path = Path::new(OsStr::from_bytes(self_vma_path));
    open_and_hash_if_dev_ino_matches(vma_path, self_dev_ino, maps)
        .map_err(Failure::io)?
        .ok_or_else(|| {
            Failure::tool("capture executable failed open-FD (st_dev, st_ino) verification")
        })
}

/// Record `digest` for the sysroot library `name`, failing if a different
/// library with the same name was already recorded with another digest, since
/// the manifest could then describe only one of them.
#[cfg(all(any(target_os = "linux", test), unix))]
pub(super) fn record_dso_digest(
    dso_digests: &mut BTreeMap<String, String>,
    name: &str,
    digest: String,
) -> Result<(), Failure> {
    match dso_digests.get(name) {
        Some(previous) if *previous != digest => Err(Failure::tool(format!(
            "loaded sysroot libraries named {name} have different contents"
        ))),
        Some(_) => Ok(()),
        None => {
            dso_digests.insert(name.to_owned(), digest);
            Ok(())
        }
    }
}
