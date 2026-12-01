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

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    fn write_exec(path: &Path, body: &str) {
        use std::os::unix::fs::PermissionsExt;

        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, body).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    #[cfg(unix)]
    fn fake_sysroot(root: &Path, miri_prints: Option<&Path>, rustc_ver: &str) -> PathBuf {
        fs::create_dir_all(root.join("lib/rustlib")).unwrap();
        let target_sr = miri_prints.unwrap_or(root);
        let miri = root.join("bin/miri");
        write_exec(&miri, &format!("#!/bin/sh\nprintf '%s\\n' '{}'\n", target_sr.display()));
        write_exec(&root.join("bin/rustc"), &format!("#!/bin/sh\nprintf '%s\\n' '{rustc_ver}'\n"));
        write_exec(&root.join("bin/cargo"), "#!/bin/sh\necho cargo 1.0.0\n");
        fs::canonicalize(root).unwrap()
    }

    #[test]
    fn env_validation_suffix_and_missing_sysroot_fail_closed() {
        let missing = Path::new("/nonexistent/itree-miri-discovery-sysroot");
        let err = resolve_miri_coordinates_with_env(Some(missing), |_| None).unwrap_err();
        assert!(
            matches!(err, MiriProbeError::InvalidConfig(ref m) if m.contains("canonicalize active sysroot")),
            "unexpected error: {err:?}"
        );

        let err = resolve_miri_coordinates_with_env(None, |_| None).unwrap_err();
        assert!(
            matches!(err, MiriProbeError::Unavailable(ref m) if m.contains("no Miri binary found")),
            "unexpected error: {err:?}"
        );

        let conflict = resolve_miri_coordinates_with_env(None, |k| match k {
            "ANNEAL_ITREE_MIRI_BIN" => Some(OsString::from("/bin/true")),
            "ANNEAL_ITREE_MIRI_TOOLCHAIN" => Some(OsString::from("nightly")),
            _ => None,
        })
        .unwrap_err();
        assert!(
            matches!(conflict, MiriProbeError::InvalidConfig(ref m) if m.contains("conflicting Miri configuration")),
            "unexpected error: {conflict:?}"
        );

        let dir = tempfile::tempdir().unwrap();
        fs::create_dir_all(dir.path().join("bin")).unwrap();
        fs::write(dir.path().join("bin/miri"), b"").unwrap();
        let err = resolve_miri_coordinates_with_env_and_suffix(
            Some(dir.path()),
            |k| match k {
                "ANNEAL_ITREE_MIRI_BIN" => Some(OsString::new()),
                "ANNEAL_ITREE_MIRI_TOOLCHAIN" => Some(OsString::from("  \t ")),
                _ => None,
            },
            ".exe",
        )
        .unwrap_err();
        assert!(
            matches!(err, MiriProbeError::Unavailable(ref m) if m.contains("bin/miri.exe")),
            "unexpected error: {err:?}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn invalid_utf8_toolchain_active_sysroot_skew_and_explicit_precedence() {
        use std::os::unix::ffi::OsStringExt;

        let bad_utf8 = resolve_miri_coordinates_with_env(None, |k| {
            (k == "ANNEAL_ITREE_MIRI_TOOLCHAIN").then(|| OsString::from_vec(vec![0xff]))
        })
        .unwrap_err();
        assert!(
            matches!(bad_utf8, MiriProbeError::InvalidConfig(ref m) if m.contains("invalid UTF-8")),
            "unexpected error: {bad_utf8:?}"
        );

        let dir = tempfile::tempdir().unwrap();
        let active_sr =
            fake_sysroot(&dir.path().join("active"), None, "rustc 1.98.0-nightly (aaa)");
        let (label, sr, miri, cargo) =
            resolve_miri_coordinates_with_env(Some(&active_sr), |_| None).unwrap();
        assert_eq!(label, "active-sysroot");
        assert_eq!(sr, active_sr);
        assert_eq!(miri, fs::canonicalize(active_sr.join("bin/miri")).unwrap());
        assert_eq!(cargo, Some(fs::canonicalize(active_sr.join("bin/cargo")).unwrap()));

        let exp_miri = dir.path().join("explicit-miri");
        write_exec(&exp_miri, &format!("#!/bin/sh\nprintf '%s\\n' '{}'\n", active_sr.display()));
        let (exp_label, exp_sr_out, exp_miri_out, _) =
            resolve_miri_coordinates_with_env(Some(&active_sr), |k| {
                (k == "ANNEAL_ITREE_MIRI_BIN").then(|| exp_miri.as_os_str().to_owned())
            })
            .unwrap();
        assert_eq!(exp_label, "explicit-miri-bin");
        assert_eq!(exp_sr_out, active_sr);
        assert_eq!(exp_miri_out, fs::canonicalize(&exp_miri).unwrap());

        let skew_other =
            fake_sysroot(&dir.path().join("other"), None, "rustc 1.97.0-nightly (bbb)");
        let skewed_sr = fake_sysroot(
            &dir.path().join("skewed"),
            Some(&skew_other),
            "rustc 1.98.0-nightly (aaa)",
        );
        let skew_err = resolve_miri_coordinates_with_env(Some(&skewed_sr), |_| None).unwrap_err();
        assert!(
            matches!(skew_err, MiriProbeError::InvalidConfig(ref m) if m.contains("Miri toolchain version skew")),
            "unexpected error: {skew_err:?}"
        );
    }
}
