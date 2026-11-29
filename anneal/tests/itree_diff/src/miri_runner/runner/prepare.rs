// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri availability probing and offline target sysroot preparation.

use super::*;

impl MiriRunner {
    /// Probe for Miri without silent compiler version skew:
    /// 1. Disabled immediately when `ANNEAL_ITREE_DISABLE_MIRI=1`.
    /// 2. Explicit `ANNEAL_ITREE_MIRI_BIN`, `ANNEAL_ITREE_MIRI_TOOLCHAIN`,
    ///    `ANNEAL_ITREE_MIRI_CARGO`, or `ANNEAL_ITREE_MIRI_SYSROOT` override
    ///    when set by the caller (always failing closed as `InvalidConfig` on
    ///    invalid paths or compiler sysroot skew against `active_sysroot`).
    /// 3. `<active_sysroot>/bin/miri` from the resolved Anneal Rust sysroot
    ///    (returning `Unavailable` only when Miri is absent, and failing closed
    ///    as `InvalidConfig` whenever a discovered Miri cannot be prepared).
    pub fn probe(cache_root: &Path, active_sysroot: Option<&Path>) -> MiriAvailability {
        Self::probe_with_env(cache_root, active_sysroot, |k| env::var_os(k))
    }

    /// Deterministic environment-injected variant of [`Self::probe`].
    pub fn probe_with_env(
        cache_root: &Path,
        active_sysroot: Option<&Path>,
        get_env: impl Fn(&str) -> Option<OsString>,
    ) -> MiriAvailability {
        match Self::prepare_with_env(cache_root, active_sysroot, get_env) {
            Ok(runner) => MiriAvailability::Available(runner),
            Err(MiriProbeError::Unavailable(reason)) => MiriAvailability::Unavailable { reason },
            Err(MiriProbeError::InvalidConfig(reason)) => {
                MiriAvailability::InvalidConfig { reason }
            }
        }
    }

    /// Resolve Miri and prepare or reuse its target sysroot.
    pub fn prepare(cache_root: &Path, active_sysroot: Option<&Path>) -> Result<Self, String> {
        Self::prepare_with_env(cache_root, active_sysroot, |k| env::var_os(k))
            .map_err(MiriProbeError::into_reason)
    }

    fn prepare_with_env(
        cache_root: &Path,
        active_sysroot: Option<&Path>,
        get_env: impl Fn(&str) -> Option<OsString>,
    ) -> Result<Self, MiriProbeError> {
        if get_env("ANNEAL_ITREE_DISABLE_MIRI").and_then(|v| v.into_string().ok()).as_deref()
            == Some("1")
        {
            return Err(MiriProbeError::Unavailable(
                "disabled via ANNEAL_ITREE_DISABLE_MIRI=1".to_string(),
            ));
        }

        let explicit_miri_sysroot =
            match get_env("ANNEAL_ITREE_MIRI_SYSROOT").filter(|v| !v.is_empty()) {
                Some(raw_override) => Some(
                    validate_explicit_miri_sysroot(Path::new(&raw_override))
                        .map_err(MiriProbeError::InvalidConfig)?,
                ),
                None => None,
            };

        let (label, rust_sysroot, miri_bin, cargo_bin) = match resolve_miri_coordinates_with_env(
            active_sysroot,
            &get_env,
        ) {
            Ok(coords) => coords,
            Err(MiriProbeError::Unavailable(reason)) if explicit_miri_sysroot.is_some() => {
                return Err(MiriProbeError::InvalidConfig(format!(
                    "ANNEAL_ITREE_MIRI_SYSROOT was set, but no Miri binary could be resolved: {reason}"
                )));
            }
            Err(err) => return Err(err),
        };

        // Once Miri coordinates have been resolved (whether via explicit
        // overrides or `<active_sysroot>/bin/miri`), any failure to compute
        // sysroot identity or build/validate the Miri sysroot fails closed as
        // `InvalidConfig` rather than silently degrading to `Unavailable`.
        let identity = MiriSysrootIdentity::compute(&rust_sysroot, &miri_bin, cargo_bin.as_deref())
            .map_err(MiriProbeError::InvalidConfig)?;

        if let Some(miri_sysroot) = explicit_miri_sysroot {
            let ready_stamp = miri_sysroot.join(".anneal-itree-miri-ready");
            if !identity.validate_ready_stamp(&ready_stamp)
                || !identity.validate_built_artifacts_manifest(&miri_sysroot)
            {
                return Err(MiriProbeError::InvalidConfig(format!(
                    "explicit ANNEAL_ITREE_MIRI_SYSROOT ({}) failed MiriSysrootIdentity or built-artifacts validation against active compiler, Miri binary, and rust-src inputs (missing or stale `.anneal-itree-miri-ready` / `{}`)",
                    miri_sysroot.display(),
                    MIRI_BUILT_ARTIFACTS_FILE,
                )));
            }
            return Ok(Self {
                label,
                target: identity.target,
                miri_bin,
                cargo_bin,
                rust_sysroot,
                miri_sysroot,
            });
        }
        let cache_tag = identity.cache_dir_tag();
        fs::create_dir_all(cache_root)
            .map_err(|e| format!("create Miri cache dir {}: {e}", cache_root.display()))
            .map_err(MiriProbeError::InvalidConfig)?;
        let target_dir = cache_root.join(format!("miri-sysroot-{cache_tag}"));
        let lock_path = cache_root.join(format!("miri-sysroot-{cache_tag}.lock"));
        let lock_file = File::options()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&lock_path)
            .map_err(|e| format!("open Miri setup lock {}: {e}", lock_path.display()))
            .map_err(MiriProbeError::InvalidConfig)?;
        lock_file
            .lock()
            .map_err(|e| format!("acquire Miri setup lock {}: {e}", lock_path.display()))
            .map_err(MiriProbeError::InvalidConfig)?;

        let ready_stamp = target_dir.join(".anneal-itree-miri-ready");
        let cache_valid = target_dir.join("lib/rustlib").is_dir()
            && identity.validate_ready_stamp(&ready_stamp)
            && identity.validate_built_artifacts_manifest(&target_dir);
        if !cache_valid {
            let cargo = cargo_bin
                .clone()
                .ok_or_else(|| {
                    format!(
                        "cannot run `cargo miri setup`: missing `cargo` alongside {}",
                        rust_sysroot.display()
                    )
                })
                .map_err(MiriProbeError::InvalidConfig)?;
            build_offline_miri_sysroot(
                &rust_sysroot,
                &cargo,
                &miri_bin,
                &identity.target,
                &target_dir,
            )
            .map_err(MiriProbeError::InvalidConfig)?;
            identity
                .write_built_artifacts_manifest(&target_dir)
                .map_err(MiriProbeError::InvalidConfig)?;
            identity.write_ready_stamp(&ready_stamp).map_err(MiriProbeError::InvalidConfig)?;
        }
        drop(lock_file);

        let miri_sysroot = fs::canonicalize(&target_dir)
            .map_err(|e| format!("canonicalize Miri sysroot {}: {e}", target_dir.display()))
            .map_err(MiriProbeError::InvalidConfig)?;
        Ok(Self { label, target: identity.target, miri_bin, cargo_bin, rust_sysroot, miri_sysroot })
    }
}
