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

#[cfg(test)]
mod tests {
    use super::*;

    fn run(
        sr: Option<&Path>,
        ov: Option<&OsStr>,
        rc: Option<&OsStr>,
        pa: Option<&OsStr>,
    ) -> Result<RustcRunner, String> {
        RustcRunner::discover_with_env_and_suffix(
            sr,
            |k| match k {
                "ANNEAL_ITREE_RUSTC" => ov.map(OsStr::to_os_string),
                "RUSTC" => rc.map(OsStr::to_os_string),
                "PATH" => pa.map(OsStr::to_os_string),
                _ => None,
            },
            "",
        )
    }

    #[cfg(unix)]
    fn write_mock_rustc(bin: &Path, sr: &Path) {
        use std::os::unix::fs::PermissionsExt;

        let os = match env::consts::OS {
            "macos" => "darwin",
            other => other,
        };
        let tr = format!("{}-unknown-{os}-gnu", env::consts::ARCH);
        let sh = format!(
            "#!/bin/sh\nif [ \"$1\" = \"--print\" ]; then\n\
             printf '%s\\n' '{}'\nelse\nprintf 'host: {tr}\\n'\nfi\n",
            sr.display()
        );
        fs::create_dir_all(bin.parent().unwrap()).unwrap();
        fs::write(bin, sh).unwrap();
        fs::set_permissions(bin, fs::Permissions::from_mode(0o755)).unwrap();
    }

    #[test]
    fn locate_error_when_path_has_no_rustc() {
        let tmp = tempfile::tempdir().unwrap();
        let pa = tmp.path().as_os_str();
        let err = run(None, None, None, Some(pa)).unwrap_err();
        let exp = "cannot locate `rustc` binary (set RUSTC or ANNEAL_SYSROOT)";
        assert_eq!(err, exp);
    }

    #[cfg(unix)]
    #[test]
    fn overrides_sysroot_pinning_skew_and_path_discovery() {
        let tmp = tempfile::tempdir().unwrap();
        let (sr_a, sr_b) = (tmp.path().join("sr-a"), tmp.path().join("sr-b"));
        let (sm, sk) = (tmp.path().join("sr-m"), tmp.path().join("sr-k"));
        let empty = tmp.path().join("empty");
        fs::create_dir_all(&sm).unwrap();
        fs::create_dir_all(&empty).unwrap();

        let (ra, rb) = (sr_a.join("bin/rustc"), sr_b.join("bin/rustc"));
        let rskew = sk.join("bin/rustc");
        write_mock_rustc(&ra, &sr_a);
        write_mock_rustc(&rb, &sr_b);
        write_mock_rustc(&rskew, &sr_b);
        let ca = fs::canonicalize(&sr_a).unwrap();
        let cb = fs::canonicalize(&sr_b).unwrap();
        let pv = env::join_paths([&empty, &sr_a.join("bin")]).unwrap();
        let (ra_s, rb_s) = (ra.as_os_str(), rb.as_os_str());

        let p = run(None, Some(ra_s), Some(rb_s), None).unwrap();
        assert_eq!(p.sysroot, Some(ca.clone()));

        let f = run(None, Some(OsStr::new("")), Some(rb_s), None).unwrap();
        assert_eq!(f.sysroot, Some(cb));

        let ov_err = run(Some(&sr_a), Some(rb_s), None, None).unwrap_err();
        assert!(ov_err.contains("version skew: explicit"), "{ov_err}");

        let miss = run(Some(&sm), None, None, Some(&pv)).unwrap_err();
        assert!(miss.contains("refusing to fall back to ambient PATH"));

        let sk_err = run(Some(&sk), None, None, None).unwrap_err();
        assert!(sk_err.contains("version skew: sysroot `rustc`"), "{sk_err}");

        let ok_sr = run(Some(&sr_a), None, None, None).unwrap();
        assert_eq!(ok_sr.sysroot, Some(ca.clone()));
        let ok_pa = run(None, None, None, Some(&pv)).unwrap();
        assert_eq!(ok_pa.sysroot, Some(ca));
        assert_eq!(ok_pa.rustc_bin, fs::canonicalize(&ra).unwrap());
    }
}
