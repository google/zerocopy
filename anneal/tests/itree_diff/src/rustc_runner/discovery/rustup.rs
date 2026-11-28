// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `rustup` proxy detection, `RUSTUP_HOME`/`RUSTUP_TOOLCHAIN` selection, and
//! pinning proxies to concrete sysroot binaries.

use super::*;

/// Return `true` when `name` is the `rustup` multicall proxy filename on Unix
/// (`rustup`) or Windows (`rustup.exe`).
pub fn is_rustup_executable_name(name: &std::ffi::OsStr) -> bool {
    name == "rustup" || name.to_str().is_some_and(|s| s.eq_ignore_ascii_case("rustup.exe"))
}

/// Return `true` when `path` canonicalizes to a `rustup` multicall proxy.
pub fn is_rustup_proxy_executable(path: &Path) -> bool {
    fs::canonicalize(path)
        .ok()
        .and_then(|canon| canon.file_name().map(is_rustup_executable_name))
        .unwrap_or(false)
}

fn infer_rustup_home_and_toolchain(sysroot: &Path) -> Option<(PathBuf, OsString)> {
    let mut candidates = Vec::new();
    if let Ok(canon) = fs::canonicalize(sysroot) {
        candidates.push(canon);
    }
    if let Ok(Some(backing)) =
        resolve_verified_backing_sysroot_with_suffix(sysroot, env::consts::EXE_SUFFIX)
        && !candidates.iter().any(|c| c == &backing)
    {
        candidates.push(backing);
    }
    if !candidates.iter().any(|c| c == sysroot) {
        candidates.push(sysroot.to_path_buf());
    }
    for cand in candidates {
        if let Some(toolchains_dir) = cand.parent()
            && toolchains_dir.file_name() == Some(std::ffi::OsStr::new("toolchains"))
            && let (Some(home), Some(tc)) = (toolchains_dir.parent(), cand.file_name())
            && !home.as_os_str().is_empty()
            && !tc.is_empty()
        {
            return Some((home.to_path_buf(), tc.to_os_string()));
        }
    }
    None
}

/// Resolve `(RUSTUP_HOME, RUSTUP_TOOLCHAIN)` selection state pinning `rustup`
/// proxy invocations to `rust_sysroot` (preferring `<rustup_home>/toolchains`
/// `<tc>` inferred from `rust_sysroot` before falling back to ambient
/// environment overrides).
pub fn resolve_rustup_env_for_sysroot_with_env(
    rust_sysroot: &Path,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> (Option<OsString>, Option<OsString>) {
    if let Some((home, tc)) = infer_rustup_home_and_toolchain(rust_sysroot) {
        return (Some(home.into_os_string()), Some(tc));
    }
    let rustup_home = get_env("RUSTUP_HOME").filter(|v| !v.is_empty()).or_else(|| {
        get_env("HOME")
            .filter(|v| !v.is_empty())
            .map(|h| PathBuf::from(h).join(".rustup"))
            .filter(|p| p.is_dir())
            .map(PathBuf::into_os_string)
    });
    let rustup_toolchain = get_env("RUSTUP_TOOLCHAIN").filter(|v| !v.is_empty());
    (rustup_home, rustup_toolchain)
}

/// Canonicalize `found`, pinning to `<sysroot>/bin/<stem><exe_suffix>` when
/// `found` is a `rustup` multicall proxy (`~/.cargo/bin/<stem> -> rustup`) and
/// `sysroot` bundles a concrete non-proxy binary, or otherwise preserving
/// `<canonical_parent>/<found_leaf>` so `argv[0]` dispatches as `<stem>` rather
/// than `rustup`.
pub fn canonicalize_preserving_rustup_proxy_with_suffix(
    found: &Path,
    sysroot: Option<&Path>,
    stem: &str,
    exe_suffix: &str,
) -> Result<PathBuf, String> {
    let canon =
        fs::canonicalize(found).map_err(|e| format!("canonicalize {}: {e}", found.display()))?;
    if canon.file_name().is_some_and(is_rustup_executable_name) {
        if let Some(sr) = sysroot {
            let direct = sr.join("bin").join(exe_name_for_suffix(stem, exe_suffix));
            if direct.is_file() {
                let direct_canon = fs::canonicalize(&direct)
                    .map_err(|e| format!("canonicalize {}: {e}", direct.display()))?;
                if !direct_canon.file_name().is_some_and(is_rustup_executable_name) {
                    return Ok(direct_canon);
                }
            }
        }
        if let (Some(parent), Some(leaf)) = (found.parent(), found.file_name())
            && !is_rustup_executable_name(leaf)
        {
            let canon_parent = fs::canonicalize(if parent.as_os_str().is_empty() {
                Path::new(".")
            } else {
                parent
            })
            .map_err(|e| format!("canonicalize parent of {}: {e}", found.display()))?;
            return Ok(canon_parent.join(leaf));
        }
    }
    Ok(canon)
}

/// Platform-default wrapper around
/// [`canonicalize_preserving_rustup_proxy_with_suffix`].
pub fn canonicalize_preserving_rustup_proxy(
    found: &Path,
    sysroot: Option<&Path>,
    stem: &str,
) -> Result<PathBuf, String> {
    canonicalize_preserving_rustup_proxy_with_suffix(found, sysroot, stem, env::consts::EXE_SUFFIX)
}

/// When `rustc_bin` is a `rustup` multicall proxy
/// (`~/.cargo/bin/rustc -> rustup`), replace it with the concrete
/// `<sysroot>/bin/rustc` binary so supervised subprocess invocations (which
/// scrub `RUSTUP_TOOLCHAIN`) always execute the exact toolchain matching
/// `sysroot`.
pub(in crate::rustc_runner) fn pin_toolchain_rustc_if_rustup_proxy_with_suffix(
    rustc_bin: PathBuf,
    sysroot: &Path,
    exe_suffix: &str,
) -> Result<PathBuf, String> {
    canonicalize_preserving_rustup_proxy_with_suffix(&rustc_bin, Some(sysroot), "rustc", exe_suffix)
}
