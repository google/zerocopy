// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Executable names and explicit or `PATH`-based executable resolution.

use super::*;

/// Format an executable stem with an explicit platform suffix (such as `""`
/// on Unix or `".exe"` on Windows).
pub fn exe_name_for_suffix(stem: &str, exe_suffix: &str) -> String {
    format!("{stem}{exe_suffix}")
}

/// Format an executable stem with [`std::env::consts::EXE_SUFFIX`].
pub fn exe_name(stem: &str) -> String {
    exe_name_for_suffix(stem, env::consts::EXE_SUFFIX)
}

/// Resolve an explicit executable path `path`, falling back to `<path><suffix>`
/// when `suffix` is non-empty and `path` has no extension (for example when a
/// Windows caller specifies `C:\toolchain\bin\rustc` without `.exe`).
pub fn resolve_candidate_exe_with_suffix(path: &Path, exe_suffix: &str) -> Option<PathBuf> {
    if path.is_file() {
        return Some(path.to_path_buf());
    }
    if !exe_suffix.is_empty() && path.extension().is_none() {
        let mut raw = path.as_os_str().to_os_string();
        raw.push(exe_suffix);
        let with_suffix = PathBuf::from(raw);
        if with_suffix.is_file() {
            return Some(with_suffix);
        }
    }
    None
}

/// Resolve an explicit executable path using [`std::env::consts::EXE_SUFFIX`].
pub fn resolve_candidate_exe(path: &Path) -> Option<PathBuf> {
    resolve_candidate_exe_with_suffix(path, env::consts::EXE_SUFFIX)
}

/// Resolve an explicit executable override `raw`, searching `path_var` when
/// `raw` is a bare command name without any path separator (such as
/// `RUSTC=rustc` or `ANNEAL_ITREE_RUSTC=rustc`) and checking filesystem paths
/// directly otherwise.
pub fn resolve_explicit_or_path_exe_with_suffix(
    raw: &std::ffi::OsStr,
    path_var: Option<&std::ffi::OsStr>,
    exe_suffix: &str,
) -> Option<PathBuf> {
    let raw_path = Path::new(raw);
    let raw_lossy = raw.to_string_lossy();
    let is_bare_name = !raw_lossy.contains('/')
        && !raw_lossy.contains('\\')
        && matches!(
            raw_path.components().collect::<Vec<_>>().as_slice(),
            [std::path::Component::Normal(_)]
        );
    if is_bare_name {
        if let Some(pv) = path_var {
            for dir in env::split_paths(pv) {
                if dir.as_os_str().is_empty() {
                    continue;
                }
                if let Some(found) =
                    resolve_candidate_exe_with_suffix(&dir.join(raw_path), exe_suffix)
                {
                    return Some(found);
                }
            }
        }
        None
    } else {
        resolve_candidate_exe_with_suffix(raw_path, exe_suffix)
    }
}

pub(in crate::rustc_runner) fn resolve_rustc_override_with_path_and_suffix(
    raw: &std::ffi::OsStr,
    path_var: Option<&std::ffi::OsStr>,
    exe_suffix: &str,
) -> Result<PathBuf, String> {
    let found = resolve_explicit_or_path_exe_with_suffix(raw, path_var, exe_suffix)
        .ok_or_else(|| format!("not an executable file: {}", Path::new(raw).display()))?;
    canonicalize_preserving_rustup_proxy_with_suffix(&found, None, "rustc", exe_suffix)
}

pub(in crate::rustc_runner) fn resolve_rustc_executable_path_with_suffix(
    path: &Path,
    exe_suffix: &str,
) -> Result<PathBuf, String> {
    let found = resolve_candidate_exe_with_suffix(path, exe_suffix)
        .ok_or_else(|| format!("not an executable file: {}", path.display()))?;
    canonicalize_preserving_rustup_proxy_with_suffix(&found, None, "rustc", exe_suffix)
}
