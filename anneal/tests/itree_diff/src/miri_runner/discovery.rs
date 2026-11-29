// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri, `cargo`, and sysroot coordinate discovery from explicit overrides,
//! the active toolchain, and `rustup`, rejecting toolchain skew.

mod cargo_lookup;
mod explicit_overrides;
mod sysroot_probes;

use self::cargo_lookup::resolve_cargo_for_sysroot_with_env_and_suffix;
pub(super) use self::sysroot_probes::run_version_cmd;
pub use self::sysroot_probes::{query_miri_sysroot, query_miri_sysroot_with_timeout};
use super::*;

/// Resolve `(label, rust_sysroot, miri_bin, cargo_bin)` from process
/// environment variables, rejecting explicit Miri toolchain skew against
/// `active_sysroot`.
pub fn resolve_miri_coordinates(
    active_sysroot: Option<&Path>,
) -> Result<(String, PathBuf, PathBuf, Option<PathBuf>), MiriProbeError> {
    resolve_miri_coordinates_with_env(active_sysroot, |k| env::var_os(k))
}

/// Deterministic environment-injected variant of [`resolve_miri_coordinates`]
/// for unit-testing all Miri discovery and toolchain-skew branches without
/// mutating process environment variables.
pub fn resolve_miri_coordinates_with_env(
    active_sysroot: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Result<(String, PathBuf, PathBuf, Option<PathBuf>), MiriProbeError> {
    resolve_miri_coordinates_with_env_and_suffix(active_sysroot, get_env, env::consts::EXE_SUFFIX)
}

/// Suffix-parameterized variant of [`resolve_miri_coordinates_with_env`] so
/// unit tests can verify Windows `.exe` executable discovery on Unix hosts.
pub fn resolve_miri_coordinates_with_env_and_suffix(
    active_sysroot: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
    exe_suffix: &str,
) -> Result<(String, PathBuf, PathBuf, Option<PathBuf>), MiriProbeError> {
    let miri_exe = exe_name_for_suffix("miri", exe_suffix);
    let canon_active = active_sysroot
        .map(|p| {
            fs::canonicalize(p).map_err(|e| {
                MiriProbeError::InvalidConfig(format!(
                    "canonicalize active sysroot {}: {e}",
                    p.display()
                ))
            })
        })
        .transpose()?;

    let raw_bin = get_env("ANNEAL_ITREE_MIRI_BIN").filter(|v| !v.is_empty());
    let raw_tc = match get_env("ANNEAL_ITREE_MIRI_TOOLCHAIN") {
        Some(v) => {
            let s = v.into_string().map_err(|_| {
                MiriProbeError::InvalidConfig(
                    "ANNEAL_ITREE_MIRI_TOOLCHAIN contains invalid UTF-8".to_string(),
                )
            })?;
            let trimmed = s.trim().to_string();
            if trimmed.is_empty() { None } else { Some(trimmed) }
        }
        None => None,
    };
    if raw_bin.is_some() && raw_tc.is_some() {
        return Err(MiriProbeError::InvalidConfig(
            "conflicting Miri configuration: both ANNEAL_ITREE_MIRI_BIN and ANNEAL_ITREE_MIRI_TOOLCHAIN are set".to_string(),
        ));
    }

    if let Some(coords) = explicit_overrides::resolve_explicit_miri_override(
        raw_bin,
        raw_tc,
        canon_active.as_deref(),
        &miri_exe,
        &get_env,
        exe_suffix,
    )? {
        return Ok(coords);
    }

    // 4. Active sysroot (`ANNEAL_SYSROOT` / `ANNEAL_TEST_INSTALL_ROOT/rust` /
    //    `ToolchainEnv.sysroot`) without explicit `ANNEAL_ITREE_MIRI_*`
    //    overrides — guarantees zero compiler skew with `rustc` and
    //    `anneal-rustc-capture` while allowing trimmed omnibus archives
    //    lacking `bin/miri` to run cleanly in `DegradedNoMiri` mode.
    if let Some(canon_sr) = &canon_active {
        let miri_cand = canon_sr.join("bin").join(&miri_exe);
        if miri_cand.is_file() {
            let miri_bin = fs::canonicalize(&miri_cand)
                .map_err(|e| MiriProbeError::InvalidConfig(format!("canonicalize miri: {e}")))?;
            let miri_sr = query_miri_sysroot(&miri_bin).map_err(MiriProbeError::InvalidConfig)?;
            if !sysroots_equivalent_with_suffix(canon_sr, &miri_sr, exe_suffix)
                .map_err(MiriProbeError::InvalidConfig)?
            {
                return Err(MiriProbeError::InvalidConfig(format!(
                    "Miri toolchain version skew: active sysroot `bin/{miri_exe}` ({}) resolves compiler sysroot {}, which differs from active sysroot {}",
                    miri_bin.display(),
                    miri_sr.display(),
                    canon_sr.display()
                )));
            }
            let cargo_bin =
                resolve_cargo_for_sysroot_with_env_and_suffix(canon_sr, &get_env, exe_suffix)
                    .map_err(MiriProbeError::InvalidConfig)?;
            return Ok(("active-sysroot".to_string(), canon_sr.clone(), miri_bin, cargo_bin));
        }
    }

    Err(MiriProbeError::Unavailable(match active_sysroot {
        Some(sr) => format!(
            "active sysroot {} does not bundle `bin/{miri_exe}` (set ANNEAL_ITREE_MIRI_BIN or ANNEAL_ITREE_MIRI_TOOLCHAIN to opt into a matching Miri toolchain)",
            sr.display()
        ),
        None => "no Miri binary found in active sysroot or environment overrides".to_string(),
    }))
}
