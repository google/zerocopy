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

#[cfg(test)]
mod tests {
    use std::ffi::OsStr;

    use super::*;

    fn touch(path: &Path, _exec: bool) {
        fs::write(path, b"").expect("write probe fixture");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = if _exec { 0o755 } else { 0o644 };
            fs::set_permissions(path, fs::Permissions::from_mode(mode)).expect("chmod");
        }
    }

    fn probe_bin(raw: Option<&OsStr>, path: Option<&OsStr>, suffix: &str) -> MirEvalAvailability {
        MirEvalAdapter::probe_with_env_and_suffix(
            |k| match k {
                "ANNEAL_MIR_EVAL_BIN" => raw.map(OsStr::to_os_string),
                "PATH" => path.map(OsStr::to_os_string),
                _ => None,
            },
            suffix,
        )
    }

    #[test]
    fn probe_explicit_bin_and_path_discovery() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let (d1, d2) = (tmp.path().join("d1"), tmp.path().join("d2"));
        fs::create_dir_all(&d1).and_then(|()| fs::create_dir_all(&d2)).expect("dirs");
        let (exec_bin, non_exec, suffixed) =
            (d2.join("anneal-mir-eval"), d1.join("anneal-mir-eval"), d1.join("custom-eval.exe"));
        touch(&exec_bin, true);
        touch(&non_exec, false);
        touch(&suffixed, true);

        let avail = |p: &Path| {
            MirEvalAvailability::Available(MirEvalAdapter {
                binary: fs::canonicalize(p).expect("canon"),
            })
        };
        assert!(matches!(
            probe_bin(Some(OsStr::new("")), None, ""),
            MirEvalAvailability::InvalidConfig { reason } if reason.contains("empty path")
        ));
        for bad in [tmp.path().join("missing"), d1.clone()] {
            let r = probe_bin(Some(bad.as_os_str()), None, "");
            assert!(matches!(r, MirEvalAvailability::InvalidConfig { .. }));
        }
        if cfg!(unix) {
            let r = probe_bin(Some(non_exec.as_os_str()), None, "");
            assert!(matches!(r, MirEvalAvailability::InvalidConfig { .. }));
        }
        let path_val = env::join_paths([&d1, &d2]).expect("join PATH");
        assert_eq!(probe_bin(Some(exec_bin.as_os_str()), None, ""), avail(&exec_bin));
        assert_eq!(
            probe_bin(Some(OsStr::new("custom-eval")), Some(&path_val), ".exe"),
            avail(&suffixed)
        );
        let path_avail = probe_bin(None, Some(&path_val), "");
        if cfg!(unix) {
            assert_eq!(path_avail, avail(&exec_bin));
        } else {
            assert!(matches!(path_avail, MirEvalAvailability::Available(_)));
        }
        assert!(matches!(probe_bin(None, None, ""), MirEvalAvailability::Unavailable { .. }));
    }

    #[test]
    fn build_invocation_forwards_args_dylib_path_and_temp_fallback() {
        let fb = Path::new("/tmp/anneal-fallback");
        let inv = build_mir_eval_invocation_with_env(
            Path::new("/bin/anneal-mir-eval"),
            &[OsString::from("--json"), OsString::from("in.json")],
            Some(fb),
            |k| match k {
                v if v == DYLIB_PATH_ENV_VAR => Some("/lib/rust".into()),
                "PATH" => Some("/usr/bin".into()),
                _ => None,
            },
        );
        assert_eq!(inv.arguments, vec![OsString::from("--json"), OsString::from("in.json")]);
        assert_eq!(inv.environment.get(OsStr::new(DYLIB_PATH_ENV_VAR)), Some(&"/lib/rust".into()));
        assert_eq!(inv.environment.get(OsStr::new("PATH")), Some(&"/usr/bin".into()));
        for k in ["TMPDIR", "TEMP", "TMP"] {
            assert_eq!(inv.environment.get(OsStr::new(k)), Some(&fb.as_os_str().to_os_string()));
        }
    }
}
