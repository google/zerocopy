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
mod sysroot_probes;

pub(super) use self::sysroot_probes::run_version_cmd;
pub use self::sysroot_probes::{query_miri_sysroot, query_miri_sysroot_with_timeout};
use self::{
    cargo_lookup::{
        pin_toolchain_miri_if_rustup_proxy_with_suffix,
        resolve_cargo_for_sysroot_with_env_and_suffix, resolve_miri_override_with_path_and_suffix,
    },
    sysroot_probes::query_rustup_sysroot,
};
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

    // 1. Explicit `ANNEAL_ITREE_MIRI_BIN` override.
    let path_var = get_env("PATH");
    if let Some(raw_bin) = raw_bin {
        let miri_exec =
            resolve_miri_override_with_path_and_suffix(&raw_bin, path_var.as_deref(), exe_suffix)
                .map_err(|e| {
                MiriProbeError::InvalidConfig(format!("canonicalize ANNEAL_ITREE_MIRI_BIN: {e}"))
            })?;
        let miri_sr = query_miri_sysroot(&miri_exec).map_err(MiriProbeError::InvalidConfig)?;
        if let Some(exp_sr) = &canon_active
            && !sysroots_equivalent_with_suffix(exp_sr, &miri_sr, exe_suffix)
                .map_err(MiriProbeError::InvalidConfig)?
        {
            return Err(MiriProbeError::InvalidConfig(format!(
                "Miri toolchain version skew: explicit ANNEAL_ITREE_MIRI_BIN ({}) resolves compiler sysroot {}, which differs from active sysroot {}",
                miri_exec.display(),
                miri_sr.display(),
                exp_sr.display()
            )));
        }
        let miri_bin =
            pin_toolchain_miri_if_rustup_proxy_with_suffix(miri_exec, &miri_sr, exe_suffix)
                .map_err(MiriProbeError::InvalidConfig)?;
        let cargo_bin =
            resolve_cargo_for_sysroot_with_env_and_suffix(&miri_sr, &get_env, exe_suffix)
                .map_err(MiriProbeError::InvalidConfig)?;
        return Ok(("explicit-miri-bin".to_string(), miri_sr, miri_bin, cargo_bin));
    }

    // 2. Explicit `ANNEAL_ITREE_MIRI_TOOLCHAIN` override via `rustup`.
    if let Some(tc) = raw_tc {
        let raw_sr = query_rustup_sysroot(&tc).map_err(MiriProbeError::InvalidConfig)?;
        let tc_sr = fs::canonicalize(&raw_sr).map_err(|e| {
            MiriProbeError::InvalidConfig(format!(
                "canonicalize `{tc}` sysroot {}: {e}",
                raw_sr.display()
            ))
        })?;
        let miri_cand = tc_sr.join("bin").join(&miri_exe);
        if !miri_cand.is_file() {
            return Err(MiriProbeError::InvalidConfig(format!(
                "ANNEAL_ITREE_MIRI_TOOLCHAIN `{tc}` lacks `bin/{miri_exe}` at {}",
                miri_cand.display()
            )));
        }
        let miri_bin = fs::canonicalize(&miri_cand)
            .map_err(|e| MiriProbeError::InvalidConfig(format!("canonicalize miri: {e}")))?;
        let miri_sr = query_miri_sysroot(&miri_bin).map_err(MiriProbeError::InvalidConfig)?;
        if !sysroots_equivalent_with_suffix(&tc_sr, &miri_sr, exe_suffix)
            .map_err(MiriProbeError::InvalidConfig)?
        {
            return Err(MiriProbeError::InvalidConfig(format!(
                "Miri toolchain version skew: ANNEAL_ITREE_MIRI_TOOLCHAIN `{tc}` miri ({}) resolves compiler sysroot {}, which differs from toolchain sysroot {}",
                miri_bin.display(),
                miri_sr.display(),
                tc_sr.display()
            )));
        }
        if let Some(exp_sr) = &canon_active
            && !sysroots_equivalent_with_suffix(exp_sr, &tc_sr, exe_suffix)
                .map_err(MiriProbeError::InvalidConfig)?
        {
            return Err(MiriProbeError::InvalidConfig(format!(
                "Miri toolchain version skew: explicit ANNEAL_ITREE_MIRI_TOOLCHAIN `{tc}` resolves compiler sysroot {}, which differs from active sysroot {}",
                tc_sr.display(),
                exp_sr.display()
            )));
        }
        let cargo_bin = resolve_cargo_for_sysroot_with_env_and_suffix(&tc_sr, &get_env, exe_suffix)
            .map_err(MiriProbeError::InvalidConfig)?;
        return Ok((tc, tc_sr, miri_bin, cargo_bin));
    }

    // 3. Explicit `ANNEAL_ITREE_MIRI_CARGO` override when provided (checked
    //    before falling back to `active_sysroot` so a skewed explicit
    //    `ANNEAL_ITREE_MIRI_CARGO` is not masked by `active_sysroot/bin/miri`).
    if let Some(raw_cargo) = get_env("ANNEAL_ITREE_MIRI_CARGO").filter(|v| !v.is_empty()) {
        let found_cargo =
            resolve_explicit_or_path_exe_with_suffix(&raw_cargo, path_var.as_deref(), exe_suffix)
                .unwrap_or_else(|| PathBuf::from(&raw_cargo));
        let cargo_bin = canonicalize_preserving_rustup_proxy_with_suffix(
            &found_cargo,
            canon_active.as_deref(),
            "cargo",
            exe_suffix,
        )
        .map_err(|e| {
            MiriProbeError::InvalidConfig(format!("canonicalize ANNEAL_ITREE_MIRI_CARGO: {e}"))
        })?;
        let is_proxy = fs::canonicalize(&cargo_bin)
            .ok()
            .and_then(|c| c.file_name().map(is_rustup_executable_name))
            .unwrap_or(false);
        let sr = if is_proxy && let Some(exp_sr) = &canon_active {
            exp_sr.clone()
        } else {
            let Some(raw_sr) = cargo_bin.parent().and_then(Path::parent) else {
                return Err(MiriProbeError::InvalidConfig(format!(
                    "cannot derive sysroot parent for ANNEAL_ITREE_MIRI_CARGO at {}",
                    cargo_bin.display()
                )));
            };
            fs::canonicalize(raw_sr).map_err(|e| {
                MiriProbeError::InvalidConfig(format!(
                    "canonicalize ANNEAL_ITREE_MIRI_CARGO sysroot {}: {e}",
                    raw_sr.display()
                ))
            })?
        };
        let miri_cand = sr.join("bin").join(&miri_exe);
        if !miri_cand.is_file() {
            return Err(MiriProbeError::InvalidConfig(format!(
                "ANNEAL_ITREE_MIRI_CARGO at {} has no sibling `bin/{miri_exe}`",
                cargo_bin.display()
            )));
        }
        let miri_bin = fs::canonicalize(&miri_cand)
            .map_err(|e| MiriProbeError::InvalidConfig(format!("canonicalize miri: {e}")))?;
        let miri_sr = query_miri_sysroot(&miri_bin).map_err(MiriProbeError::InvalidConfig)?;
        if !sysroots_equivalent_with_suffix(&sr, &miri_sr, exe_suffix)
            .map_err(MiriProbeError::InvalidConfig)?
        {
            return Err(MiriProbeError::InvalidConfig(format!(
                "Miri toolchain version skew: ANNEAL_ITREE_MIRI_CARGO sibling miri ({}) resolves compiler sysroot {}, which differs from cargo sysroot {}",
                miri_bin.display(),
                miri_sr.display(),
                sr.display()
            )));
        }
        if let Some(exp_sr) = &canon_active
            && !sysroots_equivalent_with_suffix(exp_sr, &miri_sr, exe_suffix)
                .map_err(MiriProbeError::InvalidConfig)?
        {
            return Err(MiriProbeError::InvalidConfig(format!(
                "Miri toolchain version skew: explicit ANNEAL_ITREE_MIRI_CARGO ({}) resolves compiler sysroot {}, which differs from active sysroot {}",
                cargo_bin.display(),
                miri_sr.display(),
                exp_sr.display()
            )));
        }
        return Ok(("explicit-miri-cargo".to_string(), sr, miri_bin, Some(cargo_bin)));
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
