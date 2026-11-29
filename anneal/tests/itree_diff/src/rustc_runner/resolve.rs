// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Toolchain discovery and sysroot validation for `RustcRunner`.

use super::*;

impl RustcRunner {
    /// Locate `rustc` consistently with Anneal's toolchain environment:
    /// 1. `ANNEAL_ITREE_RUSTC` or `RUSTC` environment override (verifying its
    ///    queried `--print sysroot` matches `expected_sysroot` whenever Lean /
    ///    capture pinned a sysroot),
    /// 2. `<expected_sysroot>/bin/rustc` from `ToolchainEnv::resolve` (failing
    ///    closed rather than falling back to ambient `PATH` when requested), or
    /// 3. `rustc` on `PATH` when `expected_sysroot` is `None` (`--no-lean`).
    pub fn discover(expected_sysroot: Option<&Path>) -> Result<Self, String> {
        Self::discover_with_env(expected_sysroot, |k| env::var_os(k))
    }

    /// Deterministic environment-injected variant of [`Self::discover`] for
    /// unit-testing toolchain skew rejection without mutating process env vars.
    pub fn discover_with_env(
        expected_sysroot: Option<&Path>,
        get_env: impl Fn(&str) -> Option<OsString>,
    ) -> Result<Self, String> {
        Self::discover_with_env_and_suffix(expected_sysroot, get_env, env::consts::EXE_SUFFIX)
    }

    /// Suffix-parameterized variant of [`Self::discover_with_env`] so unit
    /// tests can exercise Windows `.exe` toolchain and `PATH` resolution on
    /// Unix hosts as well.
    pub fn discover_with_env_and_suffix(
        expected_sysroot: Option<&Path>,
        get_env: impl Fn(&str) -> Option<OsString>,
        exe_suffix: &str,
    ) -> Result<Self, String> {
        let canon_expected = match expected_sysroot {
            Some(sr) => Some(
                fs::canonicalize(sr)
                    .map_err(|e| format!("canonicalize expected sysroot {}: {e}", sr.display()))?,
            ),
            None => None,
        };

        let expected_os = expected_native_os_for_suffix(exe_suffix);
        let path_var = get_env("PATH");
        for key in ["ANNEAL_ITREE_RUSTC", "RUSTC"] {
            if let Some(explicit) = get_env(key).filter(|v| !v.is_empty()) {
                let p = resolve_rustc_override_with_path_and_suffix(
                    &explicit,
                    path_var.as_deref(),
                    exe_suffix,
                )
                .map_err(|e| format!("resolve {key}: {e}"))?;
                let actual_sr = query_rustc_sysroot(&p)?;
                if let Some(exp_sr) = &canon_expected
                    && !sysroots_equivalent_with_suffix(exp_sr, &actual_sr, exe_suffix)?
                {
                    return Err(format!(
                        "toolchain version skew: explicit {key} ({}) resolves sysroot {}, which differs from Lean/capture sysroot {}",
                        p.display(),
                        actual_sr.display(),
                        exp_sr.display(),
                    ));
                }
                let rustc_bin =
                    pin_toolchain_rustc_if_rustup_proxy_with_suffix(p, &actual_sr, exe_suffix)?;
                if let Some(exp_sr) = &canon_expected
                    && !compiler_matches_pinned_sysroot_with_suffix(&rustc_bin, exp_sr, exe_suffix)?
                {
                    return Err(format!(
                        "toolchain compiler mismatch: explicit {key} ({}) is not the pinned sysroot compiler for {}",
                        rustc_bin.display(),
                        exp_sr.display(),
                    ));
                }
                let host_target = query_rustc_host_target_for_platform(
                    &rustc_bin,
                    Some(&actual_sr),
                    env::consts::ARCH,
                    expected_os,
                )?;
                return Ok(Self { rustc_bin, sysroot: Some(actual_sr), host_target });
            }
        }

        let rustc_exe = exe_name_for_suffix("rustc", exe_suffix);
        if let Some(exp_sr) = canon_expected {
            let candidate = exp_sr.join("bin").join(&rustc_exe);
            if !candidate.is_file() {
                return Err(format!(
                    "expected sysroot {} is missing `bin/{rustc_exe}` (refusing to fall back to ambient PATH `rustc`)",
                    exp_sr.display()
                ));
            }
            let p = resolve_rustc_executable_path_with_suffix(&candidate, exe_suffix)
                .map_err(|e| format!("resolve sysroot rustc {}: {e}", candidate.display()))?;
            let actual_sr = query_rustc_sysroot(&p)?;
            if !sysroots_equivalent_with_suffix(&exp_sr, &actual_sr, exe_suffix)? {
                return Err(format!(
                    "toolchain version skew: sysroot `rustc` ({}) resolves sysroot {}, which differs from expected sysroot {}",
                    p.display(),
                    actual_sr.display(),
                    exp_sr.display(),
                ));
            }
            let rustc_bin =
                pin_toolchain_rustc_if_rustup_proxy_with_suffix(p, &actual_sr, exe_suffix)?;
            let host_target = query_rustc_host_target_for_platform(
                &rustc_bin,
                Some(&actual_sr),
                env::consts::ARCH,
                expected_os,
            )?;
            return Ok(Self { rustc_bin, sysroot: Some(actual_sr), host_target });
        }

        if let Some(path_var) = get_env("PATH") {
            for dir in env::split_paths(&path_var) {
                let candidate = dir.join(&rustc_exe);
                if candidate.is_file() {
                    let p = resolve_rustc_executable_path_with_suffix(&candidate, exe_suffix)
                        .map_err(|e| format!("resolve PATH rustc: {e}"))?;
                    let actual_sr = query_rustc_sysroot(&p)?;
                    let rustc_bin =
                        pin_toolchain_rustc_if_rustup_proxy_with_suffix(p, &actual_sr, exe_suffix)?;
                    let host_target = query_rustc_host_target_for_platform(
                        &rustc_bin,
                        Some(&actual_sr),
                        env::consts::ARCH,
                        expected_os,
                    )?;
                    return Ok(Self { rustc_bin, sysroot: Some(actual_sr), host_target });
                }
            }
        }
        Err("cannot locate `rustc` binary (set RUSTC or ANNEAL_SYSROOT)".to_string())
    }
}
