// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri availability probing, the prepared `MiriRunner` authority, and
//! explicit Miri sysroot validation.

use super::*;

/// Result of probing the active environment for a runnable Miri authority.
#[derive(Clone, Debug)]
pub enum MiriAvailability {
    Available(MiriRunner),
    Unavailable { reason: String },
    InvalidConfig { reason: String },
}

/// Structured error returned by Miri coordinate resolution and preparation,
/// separating normal Miri absence in trimmed archives (`Unavailable`) from
/// explicit override misconfiguration or toolchain skew (`InvalidConfig`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MiriProbeError {
    Unavailable(String),
    InvalidConfig(String),
}

impl MiriProbeError {
    pub fn reason(&self) -> &str {
        match self {
            Self::Unavailable(r) | Self::InvalidConfig(r) => r,
        }
    }

    pub fn into_reason(self) -> String {
        match self {
            Self::Unavailable(r) | Self::InvalidConfig(r) => r,
        }
    }

    pub fn is_invalid_config(&self) -> bool {
        matches!(self, Self::InvalidConfig(_))
    }
}

impl fmt::Display for MiriProbeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.reason())
    }
}

impl std::error::Error for MiriProbeError {}

/// Prepared Miri binary and target sysroot coordinates.
#[derive(Clone, Debug)]
pub struct MiriRunner {
    pub label: String,
    pub target: String,
    pub miri_bin: PathBuf,
    pub cargo_bin: Option<PathBuf>,
    pub rust_sysroot: PathBuf,
    pub miri_sysroot: PathBuf,
}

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

    /// Execute one [`TraceTestCase`] under Miri with Tree Borrows enabled and
    /// `-C overflow-checks=no` matching Anneal's MIR capture profile.
    pub fn run_case(&self, case: &TraceTestCase) -> AuthorityRunResult {
        let auth_name = format!("miri({})", self.label);
        let start = Instant::now();
        let tmp = match tempfile::Builder::new().prefix("anneal-itree-miri-").tempdir() {
            Ok(d) => d,
            Err(e) => {
                return AuthorityRunResult::tool_error(
                    &auth_name,
                    format!("create Miri tempdir: {e}"),
                );
            }
        };

        let canon_tmp = match fs::canonicalize(tmp.path()) {
            Ok(p) => p,
            Err(e) => {
                return AuthorityRunResult::tool_error(
                    &auth_name,
                    format!("canonicalize Miri tempdir {}: {e}", tmp.path().display()),
                );
            }
        };
        let auth_token = generate_miri_auth_token(&canon_tmp);
        let remap_arg = format!("{}={auth_token}", canon_tmp.display());

        let harness_src = render_standalone_rust_harness(case);
        let harness_path = canon_tmp.join("harness.rs");
        if let Err(e) = fs::write(&harness_path, &harness_src) {
            return AuthorityRunResult::tool_error(
                &auth_name,
                format!("write Miri harness {}: {e}", harness_path.display()),
            );
        }

        let path_env = match build_child_path(&self.rust_sysroot.join("bin")) {
            Ok(p) => p,
            Err(detail) => return AuthorityRunResult::tool_error(&auth_name, detail),
        };
        let scratch_tmp = canon_tmp.join("tmp");
        if let Err(e) = fs::create_dir_all(&scratch_tmp) {
            return AuthorityRunResult::tool_error(
                &auth_name,
                format!("create Miri scratch temp {}: {e}", scratch_tmp.display()),
            );
        }
        let inv = build_miri_run_invocation_with_env(
            &self.miri_bin,
            &self.target,
            &remap_arg,
            &self.miri_sysroot,
            &harness_path,
            &join_dylib_path(&self.rust_sysroot.join("lib")),
            &path_env,
            Some(&scratch_tmp),
            |k| env::var_os(k),
        );

        let out = match run_supervised(&inv, &canon_tmp, MIRI_RUN_TIMEOUT_SECS) {
            Ok(o) => o,
            Err(detail) => return AuthorityRunResult::tool_error(&auth_name, detail),
        };
        let elapsed_ms = start.elapsed().as_millis() as u64;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);

        match out.termination {
            Termination::Exited(status) => {
                #[cfg(unix)]
                let signal = {
                    use std::os::unix::process::ExitStatusExt;
                    status.signal()
                };
                #[cfg(not(unix))]
                let signal: Option<i32> = None;

                parse_miri_run_output_authenticated(
                    &auth_name,
                    status.code(),
                    signal,
                    &stdout,
                    &stderr,
                    elapsed_ms,
                    Some(case.rust_arg_exprs.len()),
                    Some(&auth_token),
                )
            }
            Termination::TimedOut(status) => AuthorityRunResult::tool_error(
                &auth_name,
                format!("Miri timed out after {MIRI_RUN_TIMEOUT_SECS}s ({status})"),
            ),
            Termination::LaunchFailed(err) => {
                AuthorityRunResult::tool_error(&auth_name, format!("spawn Miri: {err}"))
            }
        }
    }
}

/// Validate an explicit `ANNEAL_ITREE_MIRI_SYSROOT` directory, rejecting
/// symlinked root paths and missing `lib/rustlib` trees while ignoring ambient
/// `MIRI_SYSROOT`.
pub fn validate_explicit_miri_sysroot(path: &Path) -> Result<PathBuf, String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("inspect ANNEAL_ITREE_MIRI_SYSROOT {}: {e}", path.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!("ANNEAL_ITREE_MIRI_SYSROOT must not be a symlink: {}", path.display()));
    }
    if !meta.is_dir() {
        return Err(format!("ANNEAL_ITREE_MIRI_SYSROOT is not a directory: {}", path.display()));
    }
    let canon = fs::canonicalize(path)
        .map_err(|e| format!("canonicalize ANNEAL_ITREE_MIRI_SYSROOT {}: {e}", path.display()))?;
    if !canon.join("lib/rustlib").is_dir() {
        return Err(format!(
            "ANNEAL_ITREE_MIRI_SYSROOT missing `lib/rustlib`: {}",
            canon.display()
        ));
    }
    Ok(canon)
}
