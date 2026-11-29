// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Environment variable forwarding, temporary directory defaults, and `rustc`
//! invocation builders.

use super::*;

/// Platform temporary-directory environment variables checked across Unix and
/// Windows toolchains (`TMPDIR` on Unix; `TEMP`/`TMP` on Windows).
pub const PLATFORM_TEMP_ENV_KEYS: &[&str] = &["TMPDIR", "TEMP", "TMP"];

/// User profile and core OS directory variables required by native Windows and
/// Unix compilers, runtimes, Cargo, and Lean subprocesses under `env_clear()`.
pub const PLATFORM_PROFILE_ENV_KEYS: &[&str] =
    &["HOME", "USERPROFILE", "LOCALAPPDATA", "APPDATA", "SystemRoot", "WINDIR"];

/// Toolchain locator variables (`PATH`, `RUSTUP_HOME`, `CARGO_HOME`).
pub const STANDARD_TOOL_ENV_KEYS: &[&str] = &["PATH", "RUSTUP_HOME", "CARGO_HOME"];

/// Copy each non-empty environment variable in `keys` from `get_env` into
/// `inv` unless `inv.environment` already defines that key explicitly.
pub fn forward_env_keys_with_env(
    mut inv: Invocation,
    keys: &[&str],
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Invocation {
    for &key in keys {
        if !inv.environment.contains_key(OsStr::new(key))
            && let Some(val) = get_env(key).filter(|v| !v.is_empty())
        {
            inv = inv.env(key, val);
        }
    }
    inv
}

pub(super) fn first_non_empty_temp_env(inv: &Invocation) -> Option<OsString> {
    PLATFORM_TEMP_ENV_KEYS
        .iter()
        .find_map(|key| inv.environment.get(OsStr::new(*key)).filter(|v| !v.is_empty()).cloned())
}

/// Ensure every variable in [`PLATFORM_TEMP_ENV_KEYS`] is populated cleanly on
/// `inv`, mirroring any already-set platform temp variable or assigning
/// `scratch_tmp` when all three (`TMPDIR`, `TEMP`, `TMP`) are absent.
pub fn ensure_invocation_temp_env(mut inv: Invocation, scratch_tmp: Option<&Path>) -> Invocation {
    let resolved = first_non_empty_temp_env(&inv)
        .or_else(|| scratch_tmp.map(|p| p.as_os_str().to_os_string()));
    if let Some(dir) = resolved {
        for &key in PLATFORM_TEMP_ENV_KEYS {
            if !inv.environment.get(OsStr::new(key)).is_some_and(|v| !v.is_empty()) {
                inv = inv.env(key, &dir);
            }
        }
    }
    inv
}

/// Preserve host temporary (`TMPDIR`, `TEMP`, `TMP`), user-profile, and core
/// Windows directory variables across `env_clear()`, assigning `fallback_temp`
/// when no temporary-directory variable is present.
pub fn forward_platform_temp_and_profile_env_with_env(
    inv: Invocation,
    fallback_temp: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Invocation {
    let inv = forward_env_keys_with_env(inv, PLATFORM_TEMP_ENV_KEYS, &get_env);
    let inv = forward_env_keys_with_env(inv, PLATFORM_PROFILE_ENV_KEYS, &get_env);
    ensure_invocation_temp_env(inv, fallback_temp)
}

/// Forward platform temporary/profile variables alongside standard toolchain
/// variables (`PATH`, `RUSTUP_HOME`, `CARGO_HOME`), skipping keys already set
/// explicitly on `inv`.
pub fn forward_standard_tool_env_with_env(
    inv: Invocation,
    fallback_temp: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Invocation {
    let inv = forward_platform_temp_and_profile_env_with_env(inv, fallback_temp, &get_env);
    forward_env_keys_with_env(inv, STANDARD_TOOL_ENV_KEYS, get_env)
}

/// Build the clean-environment `rustc` compilation [`Invocation`], preserving
/// platform temporary/profile/Windows OS variables and falling back to
/// `fallback_temp`.
#[allow(clippy::too_many_arguments)]
pub fn build_rustc_compile_invocation_with_env(
    rustc_bin: &Path,
    host_target: &str,
    opt_level: u8,
    src_path: &Path,
    bin_path: &Path,
    sysroot: Option<&Path>,
    child_path: Option<&OsStr>,
    fallback_temp: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Invocation {
    let mut compile_inv = Invocation::new(rustc_bin, &["--edition=2024"])
        .arg("--target")
        .arg(host_target)
        .arg("-C")
        .arg(format!("opt-level={opt_level}"))
        .arg("-C")
        .arg("overflow-checks=no")
        .arg("-C")
        .arg("debug-assertions=no")
        .arg("-o")
        .arg(bin_path)
        .arg(src_path);
    if let Some(sr) = sysroot {
        compile_inv = compile_inv.env(DYLIB_PATH_ENV_VAR, join_dylib_path(&sr.join("lib")));
    }
    if let Some(path) = child_path {
        compile_inv = compile_inv.env("PATH", path);
    }
    forward_platform_temp_and_profile_env_with_env(compile_inv, fallback_temp, get_env)
}

/// Build the clean-environment compiled-binary execution [`Invocation`],
/// preserving platform temporary/profile/Windows OS variables and falling back
/// to `fallback_temp`.
pub fn build_rustc_run_invocation_with_env(
    bin_path: &Path,
    sysroot: Option<&Path>,
    child_path: Option<&OsStr>,
    fallback_temp: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Invocation {
    let mut run_inv = Invocation::new(bin_path, &[]);
    if let Some(sr) = sysroot {
        run_inv = run_inv.env(DYLIB_PATH_ENV_VAR, join_dylib_path(&sr.join("lib")));
    }
    if let Some(path) = child_path {
        run_inv = run_inv.env("PATH", path);
    }
    forward_platform_temp_and_profile_env_with_env(run_inv, fallback_temp, get_env)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn val<'a>(inv: &'a Invocation, k: &str) -> Option<&'a OsStr> {
        inv.environment.get(OsStr::new(k)).map(OsString::as_os_str)
    }

    #[test]
    fn explicit_env_preserved_and_empty_values_filtered() {
        let (fb, bare) = (Some(Path::new("/fb/tmp")), Invocation::new("/b", &[]));
        let base = [("PATH", "/e/p"), ("TMPDIR", "/e/t"), ("HOME", "/e/h"), ("CARGO_HOME", "/e/c")]
            .into_iter()
            .fold(bare.clone(), |i, (k, v)| i.env(k, v));
        let get = |k: &str| {
            let v = match k {
                "PATH" => "/h/p",
                "TMPDIR" => "/h/t",
                "TEMP" | "TMP" | "RUSTUP_HOME" => "",
                "HOME" => "/h/h",
                "CARGO_HOME" => "/h/c",
                "USERPROFILE" => "/h/u",
                _ => return None,
            };
            Some(v.into())
        };
        let fwd = forward_env_keys_with_env(base.clone(), &["PATH", "RUSTUP_HOME"], get);
        assert_eq!(val(&fwd, "PATH"), Some(OsStr::new("/e/p")));
        assert_eq!(val(&fwd, "RUSTUP_HOME"), None);

        let s = forward_standard_tool_env_with_env(base, fb, get);
        for (k, v) in
            [("PATH", "/e/p"), ("HOME", "/e/h"), ("CARGO_HOME", "/e/c"), ("USERPROFILE", "/h/u")]
        {
            assert_eq!(val(&s, k), Some(OsStr::new(v)), "{k}");
        }
        for k in PLATFORM_TEMP_ENV_KEYS {
            assert_eq!(val(&s, k), Some(OsStr::new("/e/t")), "{k}");
        }
        assert_eq!(val(&s, "RUSTUP_HOME"), None);

        let empty = |k: &str| matches!(k, "TMPDIR" | "TEMP" | "HOME").then(|| "".into());
        let emp = forward_platform_temp_and_profile_env_with_env(bare, fb, empty);
        for k in PLATFORM_TEMP_ENV_KEYS {
            assert_eq!(val(&emp, k), fb.map(Path::as_os_str), "{k}");
        }
        assert_eq!(val(&emp, "HOME"), None);
    }

    #[test]
    fn rustc_compile_and_run_invocations_pin_flags_and_env() {
        let get = |k: &str| match k {
            "PATH" => Some("/amb/path".into()),
            "TMPDIR" => Some("".into()),
            "HOME" => Some("/amb/home".into()),
            _ => None,
        };
        let (sr, fb, bin) = (Path::new("/opt/sys"), Path::new("/scratch/tmp"), Path::new("/w/m"));
        let cp = Some(OsStr::new("/c/bin"));
        let cmp = build_rustc_compile_invocation_with_env(
            Path::new("/opt/rustc"),
            "x86_64-unknown-linux-gnu",
            2,
            Path::new("/w/m.rs"),
            bin,
            Some(sr),
            cp,
            Some(fb),
            get,
        );
        assert_eq!(cmp.executable, Path::new("/opt/rustc"));
        let expected = "--edition=2024 --target x86_64-unknown-linux-gnu -C opt-level=2 \
             -C overflow-checks=no -C debug-assertions=no -o /w/m /w/m.rs";
        assert_eq!(cmp.arguments, expected.split(' ').map(OsString::from).collect::<Vec<_>>());

        let run = build_rustc_run_invocation_with_env(bin, Some(sr), cp, Some(fb), get);
        assert_eq!(run.executable, Path::new("/w/m"));
        assert!(run.arguments.is_empty());
        for (lbl, inv) in [("compile", &cmp), ("run", &run)] {
            let dylib = val(inv, DYLIB_PATH_ENV_VAR).unwrap().to_string_lossy();
            assert!(dylib.starts_with(&*sr.join("lib").to_string_lossy()), "{lbl}: {dylib}");
            assert_eq!(val(inv, "PATH"), Some(OsStr::new("/c/bin")), "{lbl}");
            assert_eq!(val(inv, "TMPDIR"), Some(fb.as_os_str()), "{lbl}");
            assert_eq!(val(inv, "HOME"), Some(OsStr::new("/amb/home")), "{lbl}");
        }
    }
}
