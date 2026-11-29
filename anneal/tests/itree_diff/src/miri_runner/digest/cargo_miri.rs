// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Locating `cargo-miri` and the directories that `cargo miri setup`
//! searches.

use super::*;

/// Ordered search directories used both to locate and hash `cargo-miri` in
/// [`MiriSysrootIdentity`] and to construct the child `PATH` for offline Miri
/// sysroot preparation (`cargo_bin` sibling dir first, then `miri_bin` sibling
/// dir, `<rust_sysroot>/bin`, and ambient `PATH`).
pub fn miri_setup_search_dirs(
    rust_sysroot: &Path,
    miri_bin: &Path,
    cargo_bin: Option<&Path>,
    path_var: Option<&std::ffi::OsStr>,
) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Some(dir) = cargo_bin.and_then(Path::parent).filter(|p| !p.as_os_str().is_empty()) {
        dirs.push(dir.to_path_buf());
    }
    if let Some(dir) = miri_bin.parent().filter(|p| !p.as_os_str().is_empty())
        && !dirs.iter().any(|d| d == dir)
    {
        dirs.push(dir.to_path_buf());
    }
    let sr_bin = rust_sysroot.join("bin");
    if !dirs.iter().any(|d| d == &sr_bin) {
        dirs.push(sr_bin);
    }
    if cargo_bin.is_some()
        && let Some(pv) = path_var
    {
        for dir in env::split_paths(pv) {
            if !dir.as_os_str().is_empty() && !dirs.iter().any(|d| d == &dir) {
                dirs.push(dir);
            }
        }
    }
    dirs
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

/// Resolve the exact `cargo-miri` executable that offline Miri sysroot setup
/// invokes and [`MiriSysrootIdentity`] hashes.
pub fn resolve_cargo_miri_binary_with_suffix(
    rust_sysroot: &Path,
    miri_bin: &Path,
    cargo_bin: Option<&Path>,
    exe_suffix: &str,
) -> Option<PathBuf> {
    resolve_cargo_miri_binary_with_path_and_suffix(
        rust_sysroot,
        miri_bin,
        cargo_bin,
        env::var_os("PATH").as_deref(),
        exe_suffix,
    )
}

/// Environment-parameterized variant of
/// [`resolve_cargo_miri_binary_with_suffix`].
pub fn resolve_cargo_miri_binary_with_path_and_suffix(
    rust_sysroot: &Path,
    miri_bin: &Path,
    cargo_bin: Option<&Path>,
    path_var: Option<&std::ffi::OsStr>,
    exe_suffix: &str,
) -> Option<PathBuf> {
    let cm_exe = exe_name_for_suffix("cargo-miri", exe_suffix);
    for dir in miri_setup_search_dirs(rust_sysroot, miri_bin, cargo_bin, path_var) {
        let cand = dir.join(&cm_exe);
        if is_executable_file(&cand) {
            return canonicalize_preserving_rustup_proxy_with_suffix(
                &cand,
                Some(rust_sysroot),
                "cargo-miri",
                exe_suffix,
            )
            .ok()
            .or(Some(cand));
        }
    }
    None
}
