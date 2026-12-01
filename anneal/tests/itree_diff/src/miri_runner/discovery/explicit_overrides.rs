// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Explicit `ANNEAL_ITREE_MIRI_*` environment override coordinate resolution.

use super::{
    super::*,
    cargo_lookup::{
        pin_toolchain_miri_if_rustup_proxy_with_suffix,
        resolve_cargo_for_sysroot_with_env_and_suffix, resolve_miri_override_with_path_and_suffix,
    },
    query_miri_sysroot,
    sysroot_probes::query_rustup_sysroot,
};

pub(super) type ExplicitMiriCoordinates = (String, PathBuf, PathBuf, Option<PathBuf>);

pub(super) fn resolve_explicit_miri_override<F>(
    raw_bin: Option<OsString>,
    raw_tc: Option<String>,
    canon_active: Option<&Path>,
    miri_exe: &str,
    get_env: &F,
    exe_suffix: &str,
) -> Result<Option<ExplicitMiriCoordinates>, MiriProbeError>
where
    F: Fn(&str) -> Option<OsString>,
{
    // 1. Explicit `ANNEAL_ITREE_MIRI_BIN` override.
    let path_var = get_env("PATH");
    if let Some(raw_bin) = raw_bin {
        let miri_exec =
            resolve_miri_override_with_path_and_suffix(&raw_bin, path_var.as_deref(), exe_suffix)
                .map_err(|e| {
                MiriProbeError::InvalidConfig(format!("canonicalize ANNEAL_ITREE_MIRI_BIN: {e}"))
            })?;
        let miri_sr = query_miri_sysroot(&miri_exec).map_err(MiriProbeError::InvalidConfig)?;
        if let Some(exp_sr) = canon_active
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
        return Ok(Some(("explicit-miri-bin".to_string(), miri_sr, miri_bin, cargo_bin)));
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
        let miri_cand = tc_sr.join("bin").join(miri_exe);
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
        if let Some(exp_sr) = canon_active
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
        return Ok(Some((tc, tc_sr, miri_bin, cargo_bin)));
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
            canon_active,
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
        let sr = if is_proxy && let Some(exp_sr) = canon_active {
            exp_sr.to_path_buf()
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
        let miri_cand = sr.join("bin").join(miri_exe);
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
        if let Some(exp_sr) = canon_active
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
        return Ok(Some(("explicit-miri-cargo".to_string(), sr, miri_bin, Some(cargo_bin))));
    }

    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn invalid_msg<T: fmt::Debug>(res: Result<T, MiriProbeError>) -> String {
        match res {
            Err(MiriProbeError::InvalidConfig(msg)) => msg,
            other => panic!("expected InvalidConfig, got {other:?}"),
        }
    }

    #[test]
    fn no_overrides_and_empty_cargo_return_none() {
        let env = |k: &str| (k == "ANNEAL_ITREE_MIRI_CARGO").then(|| OsString::from(""));
        let res = resolve_explicit_miri_override(None, None, None, "miri", &env, "");
        assert!(matches!(res, Ok(None)), "{res:?}");
    }

    #[test]
    fn missing_overrides_and_missing_sibling_miri_fail_closed() {
        let dir = tempfile::tempdir().expect("tempdir");
        let empty = |_: &str| None;
        let miss = Some(dir.path().join("missing-miri").into());
        assert!(
            invalid_msg(resolve_explicit_miri_override(miss, None, None, "miri", &empty, ""))
                .contains("canonicalize ANNEAL_ITREE_MIRI_BIN")
        );

        let no_cargo = |k: &str| {
            (k == "ANNEAL_ITREE_MIRI_CARGO").then(|| dir.path().join("missing-cargo").into())
        };
        let r = resolve_explicit_miri_override(None, None, None, "miri", &no_cargo, "");
        assert!(invalid_msg(r).contains("canonicalize ANNEAL_ITREE_MIRI_CARGO"));

        let bin_dir = dir.path().join("bin");
        fs::create_dir_all(&bin_dir).expect("mkdir bin");
        fs::write(bin_dir.join("cargo"), b"").expect("write cargo");
        let path_cargo = |k: &str| match k {
            "ANNEAL_ITREE_MIRI_CARGO" => Some(OsString::from("cargo")),
            "PATH" => Some(bin_dir.as_os_str().to_os_string()),
            _ => None,
        };
        let r = resolve_explicit_miri_override(None, None, None, "miri", &path_cargo, "");
        assert!(invalid_msg(r).contains("has no sibling `bin/miri`"));

        let tc = Some("no-such-anneal-toolchain-probe".to_string());
        let r = resolve_explicit_miri_override(None, tc, None, "miri", &empty, "");
        assert!(!invalid_msg(r).is_empty());
    }

    #[cfg(unix)]
    #[test]
    fn override_bin_and_cargo_resolve_coordinates_and_reject_skew() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().expect("tempdir");
        let (sr_a, sr_b) = (dir.path().join("sr_a"), dir.path().join("sr_b"));
        fs::create_dir_all(sr_a.join("bin")).expect("mkdir sr_a/bin");
        fs::create_dir_all(&sr_b).expect("mkdir sr_b");
        let (canon_a, canon_b) =
            (fs::canonicalize(&sr_a).unwrap(), fs::canonicalize(&sr_b).unwrap());
        let (miri_a, cargo_a) = (canon_a.join("bin/miri"), canon_a.join("bin/cargo"));
        fs::write(&miri_a, format!("#!/bin/sh\nprintf '%s\\n' '{}'\n", canon_a.display()))
            .expect("write miri");
        fs::write(&cargo_a, "#!/bin/sh\nexit 0\n").expect("write cargo");
        fs::set_permissions(&miri_a, fs::Permissions::from_mode(0o755)).unwrap();
        fs::set_permissions(&cargo_a, fs::Permissions::from_mode(0o755)).unwrap();

        let empty = |_: &str| None;
        let ok_bin = resolve_explicit_miri_override(
            Some(miri_a.as_os_str().into()),
            Some("ignored-tc".into()),
            Some(&canon_a),
            "miri",
            &empty,
            "",
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            ok_bin,
            ("explicit-miri-bin".into(), canon_a.clone(), miri_a.clone(), Some(cargo_a.clone()))
        );
        let r = |b, sr: &Path, e: &dyn Fn(&str) -> Option<OsString>| {
            resolve_explicit_miri_override(b, None, Some(sr), "miri", &e, "")
        };
        let skew_bin = r(Some(miri_a.as_os_str().into()), &canon_b, &empty);
        assert!(invalid_msg(skew_bin).contains("explicit ANNEAL_ITREE_MIRI_BIN"));

        let cenv = |k: &str| (k == "ANNEAL_ITREE_MIRI_CARGO").then(|| cargo_a.as_os_str().into());
        let ok_cargo = r(None, &canon_a, &cenv).unwrap().unwrap();
        assert!(invalid_msg(r(None, &canon_b, &cenv)).contains("explicit ANNEAL_ITREE_MIRI_CARGO"));
        assert_eq!(ok_cargo, ("explicit-miri-cargo".into(), canon_a, miri_a, Some(cargo_a)));
    }
}
