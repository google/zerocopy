// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Probing for the `anneal-mir-eval` executable and running it.

mod eval;

use std::{
    env,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
};

use anneal_testkit::Invocation;

use crate::rustc_runner::{
    DYLIB_PATH_ENV_VAR, exe_name_for_suffix, forward_env_keys_with_env,
    forward_platform_temp_and_profile_env_with_env, resolve_explicit_or_path_exe_with_suffix,
};

const MIR_EVAL_TIMEOUT_SECS: u64 = 120;

/// Probe result for an optional `anneal-mir-eval` executable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MirEvalAvailability {
    Available(MirEvalAdapter),
    Unavailable { reason: String },
    InvalidConfig { reason: String },
}

/// Pluggable CLI/JSON adapter for `anneal-mir-eval`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirEvalAdapter {
    pub binary: PathBuf,
}

fn check_executable_file(path: &Path) -> Result<(), String> {
    let meta = fs::metadata(path).map_err(|e| format!("stat {}: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("{} is not a regular file", path.display()));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = meta.permissions().mode();
        if (mode & 0o111) == 0 {
            return Err(format!("{} is not executable (mode {:o})", path.display(), mode));
        }
    }
    Ok(())
}

/// Build the clean-environment `anneal-mir-eval` [`Invocation`], preserving
/// `PATH`, platform dynamic-library search paths, and host temporary/profile
/// variables while falling back to `fallback_temp` if no temp variable is set.
pub fn build_mir_eval_invocation_with_env(
    binary: &Path,
    cli_args: &[OsString],
    fallback_temp: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Invocation {
    let mut inv = Invocation::new(binary, &[]);
    for a in cli_args {
        inv = inv.arg(a);
    }
    inv = forward_env_keys_with_env(inv, &[DYLIB_PATH_ENV_VAR, "PATH"], &get_env);
    forward_platform_temp_and_profile_env_with_env(inv, fallback_temp, get_env)
}

impl MirEvalAdapter {
    /// Probe `ANNEAL_MIR_EVAL_BIN` and `PATH` for an `anneal-mir-eval` binary.
    pub fn probe() -> MirEvalAvailability {
        Self::probe_with_env(|k| env::var_os(k))
    }

    /// Deterministic probe variant accepting a custom environment lookup
    /// closure for unit tests.
    pub fn probe_with_env(get_env: impl Fn(&str) -> Option<OsString>) -> MirEvalAvailability {
        Self::probe_with_env_and_suffix(get_env, env::consts::EXE_SUFFIX)
    }

    /// Suffix-parameterized variant of [`Self::probe_with_env`] so unit tests
    /// can verify Windows `.exe` discovery on Unix hosts.
    pub fn probe_with_env_and_suffix(
        get_env: impl Fn(&str) -> Option<OsString>,
        exe_suffix: &str,
    ) -> MirEvalAvailability {
        if let Some(raw) = get_env("ANNEAL_MIR_EVAL_BIN") {
            if raw.is_empty() {
                return MirEvalAvailability::InvalidConfig {
                    reason: "ANNEAL_MIR_EVAL_BIN is set to an empty path".to_string(),
                };
            }
            let path_var = get_env("PATH");
            let raw_path = PathBuf::from(&raw);
            let Some(p) =
                resolve_explicit_or_path_exe_with_suffix(&raw, path_var.as_deref(), exe_suffix)
            else {
                return MirEvalAvailability::InvalidConfig {
                    reason: format!(
                        "ANNEAL_MIR_EVAL_BIN={} does not point to an existing regular file",
                        raw_path.display()
                    ),
                };
            };
            let canon = match fs::canonicalize(&p) {
                Ok(c) => c,
                Err(e) => {
                    return MirEvalAvailability::InvalidConfig {
                        reason: format!(
                            "cannot canonicalize ANNEAL_MIR_EVAL_BIN ({}): {e}",
                            p.display()
                        ),
                    };
                }
            };
            if let Err(reason) = check_executable_file(&canon) {
                return MirEvalAvailability::InvalidConfig {
                    reason: format!("ANNEAL_MIR_EVAL_BIN invalid: {reason}"),
                };
            }
            return MirEvalAvailability::Available(Self { binary: canon });
        }

        let eval_exe = exe_name_for_suffix("anneal-mir-eval", exe_suffix);
        if let Some(path_var) = get_env("PATH") {
            for dir in env::split_paths(&path_var) {
                let candidate = dir.join(&eval_exe);
                if candidate.is_file()
                    && let Ok(canon) = fs::canonicalize(&candidate)
                    && check_executable_file(&canon).is_ok()
                {
                    return MirEvalAvailability::Available(Self { binary: canon });
                }
            }
        }

        MirEvalAvailability::Unavailable {
            reason: "anneal-mir-eval binary not found in ANNEAL_MIR_EVAL_BIN or PATH".to_string(),
        }
    }
}
