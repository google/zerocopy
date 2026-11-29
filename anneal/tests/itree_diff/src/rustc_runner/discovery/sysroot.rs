// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `rustc --print sysroot` queries and sysroot equivalence, including
//! verified `symlinkJoin` wrapper sysroots.

use super::*;

/// Query `<rustc_bin> --print sysroot` with a bounded timeout and return its
/// canonicalized directory path so wrapper scripts, `rustup` shims, and
/// standalone sysroot compilers report their true backing sysroot.
pub fn query_rustc_sysroot(rustc_bin: &Path) -> Result<PathBuf, String> {
    query_rustc_sysroot_with_timeout(rustc_bin, DISCOVERY_PROBE_TIMEOUT_SECS)
}

/// Timeout-parameterized variant of [`query_rustc_sysroot`].
pub fn query_rustc_sysroot_with_timeout(
    rustc_bin: &Path,
    timeout_secs: u64,
) -> Result<PathBuf, String> {
    if !rustc_bin.is_file() {
        return Err(format!("missing `rustc` executable at {}", rustc_bin.display()));
    }
    let dylib = infer_sysroot_from_rustc(rustc_bin).map(|sr| join_dylib_path(&sr.join("lib")));
    let out = run_probe_supervised_with_timeout(
        rustc_bin,
        &["--print", "sysroot"],
        dylib.as_deref(),
        true,
        timeout_secs,
    )
    .map_err(|e| format!("invoke `{} --print sysroot`: {e}", rustc_bin.display()))?;
    if !out.status.success() {
        return Err(format!(
            "`{} --print sysroot` failed ({}): {}",
            rustc_bin.display(),
            out.status,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let stdout = String::from_utf8(out.stdout).map_err(|e| {
        format!("invalid UTF-8 from `{} --print sysroot`: {e}", rustc_bin.display())
    })?;
    let trimmed = stdout.trim();
    if trimmed.is_empty() {
        return Err(format!("`{} --print sysroot` returned empty stdout", rustc_bin.display()));
    }
    fs::canonicalize(trimmed).map_err(|e| {
        format!("canonicalize sysroot `{trimmed}` reported by `{}`: {e}", rustc_bin.display())
    })
}

/// If `sysroot` is a `pkgs.symlinkJoin`-style wrapper directory whose
/// `bin/rustc<exe_suffix>` wrapper script delegates `--print sysroot` to a
/// distinct backing compiler store path AND whose `lib` tree links into that
/// backing sysroot without escaping outside either root, return `Ok(Some(b))`.
/// Returns `Ok(None)` when `sysroot` is already a direct sysroot or does not
/// structurally delegate to its queried compiler sysroot.
pub fn resolve_verified_backing_sysroot_with_suffix(
    sysroot: &Path,
    exe_suffix: &str,
) -> Result<Option<PathBuf>, String> {
    let canon = fs::canonicalize(sysroot)
        .map_err(|e| format!("canonicalize sysroot {}: {e}", sysroot.display()))?;
    let rustc_cand = canon.join("bin").join(exe_name_for_suffix("rustc", exe_suffix));
    if !rustc_cand.is_file() {
        return Ok(None);
    }
    let canon_rustc = fs::canonicalize(&rustc_cand)
        .map_err(|e| format!("canonicalize {}: {e}", rustc_cand.display()))?;
    if canon_rustc.file_name().is_some_and(is_rustup_executable_name) {
        return Ok(None);
    }
    let wrapper_lib = canon.join("lib");
    if !wrapper_lib.is_dir() {
        return Ok(None);
    }

    let mut external_targets = Vec::new();
    let mut dirs_to_scan = vec![wrapper_lib.clone()];
    let wrapper_rustlib = wrapper_lib.join("rustlib");
    if let Ok(meta) = fs::symlink_metadata(&wrapper_rustlib)
        && meta.file_type().is_dir()
    {
        dirs_to_scan.push(wrapper_rustlib);
    }
    for dir in dirs_to_scan {
        let entries = fs::read_dir(&dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("iterate {}: {e}", dir.display()))?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| format!("inspect {}: {e}", path.display()))?;
            if meta.file_type().is_symlink() {
                let target = fs::canonicalize(&path)
                    .map_err(|e| format!("resolve symlink {}: {e}", path.display()))?;
                if !target.starts_with(&canon) {
                    external_targets.push(target);
                }
            }
        }
    }
    if external_targets.is_empty() {
        for probe in [
            "lib/rustlib/src/rust/Cargo.lock",
            "lib/rustlib/src/rust/library/Cargo.lock",
            "lib/rustlib/src/rust/library/core/Cargo.toml",
        ] {
            let p = canon.join(probe);
            if let Ok(meta) = fs::symlink_metadata(&p)
                && meta.file_type().is_symlink()
                && let Ok(target) = fs::canonicalize(&p)
                && !target.starts_with(&canon)
            {
                external_targets.push(target);
                break;
            }
        }
    }
    if external_targets.is_empty() {
        return Ok(None);
    }

    let queried = query_rustc_sysroot(&rustc_cand)?;
    if queried == canon || !queried.join("lib").is_dir() {
        return Ok(None);
    }
    if external_targets.iter().all(|t| t.starts_with(&queried)) {
        Ok(Some(queried))
    } else {
        Ok(None)
    }
}

/// Return `true` when `expected_sr` and `actual_sr` canonicalize to the same
/// directory OR when one is a verified `pkgs.symlinkJoin` wrapper sysroot (such
/// as `anneal/flake.nix`'s `testSysroot`) delegating to the other.
pub fn sysroots_equivalent_with_suffix(
    expected_sr: &Path,
    actual_sr: &Path,
    exe_suffix: &str,
) -> Result<bool, String> {
    let canon_exp = fs::canonicalize(expected_sr)
        .map_err(|e| format!("canonicalize sysroot {}: {e}", expected_sr.display()))?;
    let canon_act = fs::canonicalize(actual_sr)
        .map_err(|e| format!("canonicalize sysroot {}: {e}", actual_sr.display()))?;
    if canon_exp == canon_act {
        return Ok(true);
    }
    if resolve_verified_backing_sysroot_with_suffix(&canon_exp, exe_suffix)?.as_deref()
        == Some(canon_act.as_path())
    {
        return Ok(true);
    }
    if resolve_verified_backing_sysroot_with_suffix(&canon_act, exe_suffix)?.as_deref()
        == Some(canon_exp.as_path())
    {
        return Ok(true);
    }
    Ok(false)
}

/// Verify that `rustc_bin` is canonically the pinned `rustc` executable in
/// `exp_sr` (or its verified `symlinkJoin` backing sysroot) so custom
/// wrappers injecting flags cannot diverge from `rustc_driver` capture.
pub fn compiler_matches_pinned_sysroot_with_suffix(
    rustc_bin: &Path,
    exp_sr: &Path,
    exe_suffix: &str,
) -> Result<bool, String> {
    let rustc_exe = exe_name_for_suffix("rustc", exe_suffix);
    let canon_bin = fs::canonicalize(rustc_bin)
        .map_err(|e| format!("canonicalize compiler {}: {e}", rustc_bin.display()))?;
    let expected_rustc = exp_sr.join("bin").join(&rustc_exe);
    if expected_rustc.is_file() && fs::canonicalize(&expected_rustc).is_ok_and(|c| c == canon_bin) {
        return Ok(true);
    }
    if let Some(backing_sr) = resolve_verified_backing_sysroot_with_suffix(exp_sr, exe_suffix)? {
        let backing_rustc = backing_sr.join("bin").join(&rustc_exe);
        if backing_rustc.is_file() && fs::canonicalize(&backing_rustc).is_ok_and(|c| c == canon_bin)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Platform-default wrapper around [`sysroots_equivalent_with_suffix`].
pub fn sysroots_equivalent(expected_sr: &Path, actual_sr: &Path) -> Result<bool, String> {
    sysroots_equivalent_with_suffix(expected_sr, actual_sr, env::consts::EXE_SUFFIX)
}

pub(super) fn infer_sysroot_from_rustc(rustc_bin: &Path) -> Option<PathBuf> {
    let bin_dir = rustc_bin.parent()?;
    if bin_dir.file_name().and_then(|s| s.to_str()) != Some("bin") {
        return None;
    }
    let sr = bin_dir.parent()?;
    if sr.join("lib").is_dir() { Some(sr.to_path_buf()) } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn infer_sysroot_and_missing_query_validation() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let sr = tmp.path().join("sr");
        let not_bin = sr.join("other/rustc");
        fs::create_dir_all(not_bin.parent().unwrap()).expect("mkdir");
        assert_eq!(infer_sysroot_from_rustc(&not_bin), None);

        let in_bin = sr.join("bin/rustc");
        fs::create_dir_all(in_bin.parent().unwrap()).expect("mkdir");
        assert_eq!(infer_sysroot_from_rustc(&in_bin), None);
        fs::create_dir_all(sr.join("lib")).expect("mkdir lib");
        assert_eq!(infer_sysroot_from_rustc(&in_bin), Some(sr.clone()));
        assert_eq!(infer_sysroot_from_rustc(&not_bin), None);

        assert!(query_rustc_sysroot_with_timeout(&in_bin, 5).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn unix_query_equivalence_and_backing_sysroot_resolution() {
        use std::os::unix::fs::{PermissionsExt, symlink};
        let write_sh = |p: &Path, body: &str| {
            fs::write(p, body).expect("write");
            fs::set_permissions(p, fs::Permissions::from_mode(0o755)).expect("chmod");
        };

        let tmp = tempfile::tempdir().expect("tempdir");
        let (b, w, out) = (tmp.path().join("b"), tmp.path().join("w"), tmp.path().join("out"));
        for d in [b.join("bin"), b.join("lib"), w.join("bin"), w.join("lib"), out.clone()] {
            fs::create_dir_all(&d).expect("mkdir");
        }
        fs::write(b.join("lib/libstd.rlib"), b"").expect("rlib");
        let (b_rustc, w_rustc, fail_sh, blank_sh) = (
            b.join("bin/rustc"),
            w.join("bin/rustc"),
            tmp.path().join("fail.sh"),
            tmp.path().join("blank.sh"),
        );
        let canon_b = fs::canonicalize(&b).expect("canon_b");
        write_sh(&b_rustc, &format!("#!/bin/sh\necho '{}'\n", b.display()));
        write_sh(&w_rustc, &format!("#!/bin/sh\necho '{}'\n", b.display()));
        write_sh(&fail_sh, "#!/bin/sh\nexit 1\n");
        write_sh(&blank_sh, "#!/bin/sh\necho '   '\n");

        assert!(query_rustc_sysroot_with_timeout(&fail_sh, 5).is_err());
        assert!(query_rustc_sysroot_with_timeout(&blank_sh, 5).is_err());
        assert_eq!(query_rustc_sysroot_with_timeout(&b_rustc, 5).unwrap(), canon_b);
        assert_eq!(resolve_verified_backing_sysroot_with_suffix(&b, "").unwrap(), None);
        assert!(sysroots_equivalent_with_suffix(&b, &b, "").unwrap());
        assert!(compiler_matches_pinned_sysroot_with_suffix(&b_rustc, &b, "").unwrap());

        symlink(b.join("lib/libstd.rlib"), w.join("lib/libstd.rlib")).expect("symlink lib");
        assert_eq!(resolve_verified_backing_sysroot_with_suffix(&w, "").unwrap(), Some(canon_b));
        assert!(sysroots_equivalent_with_suffix(&w, &b, "").unwrap());
        assert!(sysroots_equivalent_with_suffix(&b, &w, "").unwrap());
        assert!(compiler_matches_pinned_sysroot_with_suffix(&b_rustc, &w, "").unwrap());
        assert!(!compiler_matches_pinned_sysroot_with_suffix(&fail_sh, &w, "").unwrap());

        symlink(&out, w.join("lib/escape")).expect("symlink escape");
        assert_eq!(resolve_verified_backing_sysroot_with_suffix(&w, "").unwrap(), None);
        assert!(!sysroots_equivalent_with_suffix(&w, &b, "").unwrap());
        assert!(!sysroots_equivalent_with_suffix(&b, &w, "").unwrap());
    }
}
