// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Explicit Miri override normalization, proxy pinning, and `cargo` lookup.

use super::*;

pub(super) fn resolve_miri_override_with_path_and_suffix(
    raw: &std::ffi::OsStr,
    path_var: Option<&std::ffi::OsStr>,
    exe_suffix: &str,
) -> Result<PathBuf, String> {
    let found = resolve_explicit_or_path_exe_with_suffix(raw, path_var, exe_suffix)
        .ok_or_else(|| format!("not an executable file: {}", Path::new(raw).display()))?;
    canonicalize_preserving_rustup_proxy_with_suffix(&found, None, "miri", exe_suffix)
}

pub(super) fn pin_toolchain_miri_if_rustup_proxy_with_suffix(
    miri_bin: PathBuf,
    sysroot: &Path,
    exe_suffix: &str,
) -> Result<PathBuf, String> {
    canonicalize_preserving_rustup_proxy_with_suffix(&miri_bin, Some(sysroot), "miri", exe_suffix)
}

pub(super) fn resolve_cargo_for_sysroot_with_env_and_suffix(
    sysroot: &Path,
    get_env: &impl Fn(&str) -> Option<OsString>,
    exe_suffix: &str,
) -> Result<Option<PathBuf>, String> {
    if let Some(explicit) = get_env("ANNEAL_ITREE_MIRI_CARGO").filter(|v| !v.is_empty()) {
        let path_var = get_env("PATH");
        let found =
            resolve_explicit_or_path_exe_with_suffix(&explicit, path_var.as_deref(), exe_suffix)
                .unwrap_or_else(|| PathBuf::from(&explicit));
        let raw_canon = fs::canonicalize(&found)
            .map_err(|e| format!("canonicalize ANNEAL_ITREE_MIRI_CARGO: {e}"))?;
        if !raw_canon.is_file() {
            return Err(format!("ANNEAL_ITREE_MIRI_CARGO is not a file: {}", raw_canon.display()));
        }
        let is_proxy = raw_canon.file_name().is_some_and(is_rustup_executable_name);
        if !is_proxy
            && let Some(cargo_sr) =
                raw_canon.parent().and_then(Path::parent).filter(|p| p.join("lib/rustlib").is_dir())
        {
            let canon_cargo_sr = fs::canonicalize(cargo_sr)
                .map_err(|e| format!("canonicalize ANNEAL_ITREE_MIRI_CARGO sysroot: {e}"))?;
            if !sysroots_equivalent_with_suffix(sysroot, &canon_cargo_sr, exe_suffix)? {
                return Err(format!(
                    "Miri toolchain version skew: explicit ANNEAL_ITREE_MIRI_CARGO ({}) belongs to sysroot {}, which differs from Miri sysroot {}",
                    raw_canon.display(),
                    canon_cargo_sr.display(),
                    sysroot.display()
                ));
            }
        }
        let resolved = canonicalize_preserving_rustup_proxy_with_suffix(
            &found,
            Some(sysroot),
            "cargo",
            exe_suffix,
        )
        .map_err(|e| format!("resolve ANNEAL_ITREE_MIRI_CARGO: {e}"))?;
        return Ok(Some(resolved));
    }
    let cargo_exe = exe_name_for_suffix("cargo", exe_suffix);
    let bundled = sysroot.join("bin").join(&cargo_exe);
    if bundled.is_file() {
        return Ok(canonicalize_preserving_rustup_proxy_with_suffix(
            &bundled,
            Some(sysroot),
            "cargo",
            exe_suffix,
        )
        .ok());
    }
    if let Some(env_cargo) = get_env("CARGO").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(&env_cargo);
        if let Some(found) = resolve_candidate_exe_with_suffix(&p, exe_suffix) {
            return Ok(canonicalize_preserving_rustup_proxy_with_suffix(
                &found,
                Some(sysroot),
                "cargo",
                exe_suffix,
            )
            .ok());
        }
        if p.components().count() == 1
            && let Some(path_var) = get_env("PATH")
        {
            let name_with_ext = if !exe_suffix.is_empty() && p.extension().is_none() {
                let mut raw = env_cargo;
                raw.push(exe_suffix);
                PathBuf::from(raw)
            } else {
                p
            };
            for dir in env::split_paths(&path_var) {
                let cand = dir.join(&name_with_ext);
                if cand.is_file() {
                    return Ok(canonicalize_preserving_rustup_proxy_with_suffix(
                        &cand,
                        Some(sysroot),
                        "cargo",
                        exe_suffix,
                    )
                    .ok());
                }
            }
        }
    }
    if let Some(path_var) = get_env("PATH") {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(&cargo_exe);
            if cand.is_file() {
                return Ok(canonicalize_preserving_rustup_proxy_with_suffix(
                    &cand,
                    Some(sysroot),
                    "cargo",
                    exe_suffix,
                )
                .ok());
            }
        }
    }
    Ok(None)
}
