// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Supervised execution of short-lived toolchain discovery probes.

use super::*;

/// Bounded timeout (seconds) for toolchain discovery subprocesses
/// (`--print sysroot`, `-vV`, `--version --verbose`, `rustup run`).
pub const DISCOVERY_PROBE_TIMEOUT_SECS: u64 = 30;

/// Status and captured output streams returned by [`run_probe_supervised`].
#[derive(Clone, Debug)]
pub struct SupervisedProbeOutput {
    pub status: ExitStatus,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

fn is_bare_executable_name(path: &Path) -> bool {
    let raw_lossy = path.as_os_str().to_string_lossy();
    !raw_lossy.contains('/')
        && !raw_lossy.contains('\\')
        && matches!(
            path.components().collect::<Vec<_>>().as_slice(),
            [std::path::Component::Normal(_)]
        )
}

/// Supervise a short-lived toolchain discovery command under
/// [`ProcessSupervisor`] with bounded wall-clock timeout and `ETXTBSY` launch
/// retries, forwarding standard toolchain and platform environment variables.
pub fn run_probe_supervised(
    executable: &Path,
    args: &[&str],
    dylib_search_path: Option<&OsStr>,
    forward_rustup_toolchain: bool,
) -> Result<SupervisedProbeOutput, String> {
    run_probe_supervised_with_timeout(
        executable,
        args,
        dylib_search_path,
        forward_rustup_toolchain,
        DISCOVERY_PROBE_TIMEOUT_SECS,
    )
}

/// Timeout-parameterized variant of [`run_probe_supervised`].
pub fn run_probe_supervised_with_timeout(
    executable: &Path,
    args: &[&str],
    dylib_search_path: Option<&OsStr>,
    forward_rustup_toolchain: bool,
    timeout_secs: u64,
) -> Result<SupervisedProbeOutput, String> {
    run_probe_supervised_with_env_and_timeout(
        executable,
        args,
        dylib_search_path,
        forward_rustup_toolchain,
        timeout_secs,
        |k| env::var_os(k),
    )
}

/// Environment- and timeout-parameterized variant of [`run_probe_supervised`].
pub fn run_probe_supervised_with_env_and_timeout(
    executable: &Path,
    args: &[&str],
    dylib_search_path: Option<&OsStr>,
    forward_rustup_toolchain: bool,
    timeout_secs: u64,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Result<SupervisedProbeOutput, String> {
    let resolved = if is_bare_executable_name(executable) {
        resolve_explicit_or_path_exe_with_suffix(
            executable.as_os_str(),
            get_env("PATH").as_deref(),
            env::consts::EXE_SUFFIX,
        )
        .ok_or_else(|| format!("executable `{}` not found on PATH", executable.display()))?
    } else {
        executable.to_path_buf()
    };
    let abs_candidate = if resolved.is_absolute() {
        resolved
    } else {
        env::current_dir()
            .map_err(|e| format!("resolve current dir for `{}`: {e}", resolved.display()))?
            .join(&resolved)
    };
    let abs_exe = match (abs_candidate.parent(), abs_candidate.file_name()) {
        (Some(parent), Some(leaf)) => fs::canonicalize(parent)
            .map(|canon_parent| canon_parent.join(leaf))
            .unwrap_or(abs_candidate),
        _ => abs_candidate,
    };
    let mut inv = Invocation::new(&abs_exe, args);
    if let Some(dylib) = dylib_search_path {
        inv = inv.env(DYLIB_PATH_ENV_VAR, dylib);
    } else {
        inv = forward_env_keys_with_env(inv, &[DYLIB_PATH_ENV_VAR], &get_env);
    }
    inv = forward_standard_tool_env_with_env(inv, None, &get_env);
    if forward_rustup_toolchain {
        inv = forward_env_keys_with_env(inv, &["RUSTUP_TOOLCHAIN"], &get_env);
    }
    let out = run_supervised_with_prefix("anneal-itree-probe-", &inv, None, timeout_secs)?;
    match out.termination {
        Termination::Exited(status) => {
            Ok(SupervisedProbeOutput { status, stdout: out.stdout, stderr: out.stderr })
        }
        Termination::TimedOut(status) => Err(format!("timed out after {timeout_secs}s ({status})")),
        Termination::LaunchFailed(err) => Err(err),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn probe_bare_name_path_lookup_and_env_isolation_guards() {
        assert!(is_bare_executable_name(Path::new("rustc")));
        for non_bare in ["./rustc", "/bin/sh", r"sub\rustc", ".", ""] {
            assert!(!is_bare_executable_name(Path::new(non_bare)), "{non_bare}");
        }

        let get_env = |k: &str| match k {
            "RUSTUP_TOOLCHAIN" => Some(OsString::from("nightly-test")),
            k if k == DYLIB_PATH_ENV_VAR => Some(OsString::from("/amb/lib")),
            "PATH" => Some(OsString::from("")),
            _ => None,
        };
        let miss = run_probe_supervised_with_env_and_timeout(
            Path::new("definitely-missing-probe-bin"),
            &[],
            None,
            false,
            5,
            get_env,
        )
        .unwrap_err();
        assert!(miss.contains("not found on PATH"), "{miss}");

        let script = r#"printf "%s|%s" "${RUSTUP_TOOLCHAIN:-}" "${LD_LIBRARY_PATH:-}${DYLD_LIBRARY_PATH:-}""#;
        let scrubbed = run_probe_supervised_with_env_and_timeout(
            Path::new("/bin/sh"),
            &["-c", script],
            Some(OsStr::new("/custom/lib")),
            false,
            5,
            get_env,
        )
        .unwrap();
        assert!(scrubbed.status.success());
        assert_eq!(String::from_utf8_lossy(&scrubbed.stdout), "|/custom/lib");

        let forwarded = run_probe_supervised_with_env_and_timeout(
            Path::new("/bin/sh"),
            &["-c", script],
            None,
            true,
            5,
            get_env,
        )
        .unwrap();
        assert!(forwarded.status.success());
        assert_eq!(String::from_utf8_lossy(&forwarded.stdout), "nightly-test|/amb/lib");
    }
}
