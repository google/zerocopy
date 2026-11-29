// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Locating `cargo-miri` and the directories that `cargo miri setup`
//! searches.

use super::*;

/// Ordered search directories used both to locate and hash `cargo-miri` in
/// [`MiriSysrootIdentity`] and to construct the child `PATH` for offline Miri
/// sysroot preparation (`cargo_bin` sibling dir first, then `miri_bin` sibling
/// dir, `<rust_sysroot>/bin`, and ambient `PATH`).
pub fn miri_setup_search_dirs(
    rust_sysroot: &Path,
    miri_bin: &Path,
    cargo_bin: Option<&Path>,
    path_var: Option<&std::ffi::OsStr>,
) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Some(dir) = cargo_bin.and_then(Path::parent).filter(|p| !p.as_os_str().is_empty()) {
        dirs.push(dir.to_path_buf());
    }
    if let Some(dir) = miri_bin.parent().filter(|p| !p.as_os_str().is_empty())
        && !dirs.iter().any(|d| d == dir)
    {
        dirs.push(dir.to_path_buf());
    }
    let sr_bin = rust_sysroot.join("bin");
    if !dirs.iter().any(|d| d == &sr_bin) {
        dirs.push(sr_bin);
    }
    if cargo_bin.is_some()
        && let Some(pv) = path_var
    {
        for dir in env::split_paths(pv) {
            if !dir.as_os_str().is_empty() && !dirs.iter().any(|d| d == &dir) {
                dirs.push(dir);
            }
        }
    }
    dirs
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

/// Resolve the exact `cargo-miri` executable that offline Miri sysroot setup
/// invokes and [`MiriSysrootIdentity`] hashes.
pub fn resolve_cargo_miri_binary_with_suffix(
    rust_sysroot: &Path,
    miri_bin: &Path,
    cargo_bin: Option<&Path>,
    exe_suffix: &str,
) -> Option<PathBuf> {
    resolve_cargo_miri_binary_with_path_and_suffix(
        rust_sysroot,
        miri_bin,
        cargo_bin,
        env::var_os("PATH").as_deref(),
        exe_suffix,
    )
}

/// Environment-parameterized variant of
/// [`resolve_cargo_miri_binary_with_suffix`].
pub fn resolve_cargo_miri_binary_with_path_and_suffix(
    rust_sysroot: &Path,
    miri_bin: &Path,
    cargo_bin: Option<&Path>,
    path_var: Option<&std::ffi::OsStr>,
    exe_suffix: &str,
) -> Option<PathBuf> {
    let cm_exe = exe_name_for_suffix("cargo-miri", exe_suffix);
    for dir in miri_setup_search_dirs(rust_sysroot, miri_bin, cargo_bin, path_var) {
        let cand = dir.join(&cm_exe);
        if is_executable_file(&cand) {
            return canonicalize_preserving_rustup_proxy_with_suffix(
                &cand,
                Some(rust_sysroot),
                "cargo-miri",
                exe_suffix,
            )
            .ok()
            .or(Some(cand));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn miri_setup_search_dirs_dedups_and_gates_ambient_path() {
        let tmp = tempfile::tempdir().unwrap();
        let sysroot = tmp.path().join("sysroot");
        let sr = sysroot.join("bin");
        let cg = tmp.path().join("cargo-dir");
        let ea = tmp.path().join("extra-a");
        let eb = tmp.path().join("extra-b");
        let cargo_bin = cg.join("cargo");
        let miri_bin = cg.join("miri");
        let paths = [&cg, &ea, &sr, &ea, &eb];
        let path_val = env::join_paths(paths).unwrap();
        let pv = Some(path_val.as_os_str());
        let cb = Some(cargo_bin.as_path());

        // When `cargo_bin` is `None`, ambient `PATH` must not be appended.
        let no_cargo = miri_setup_search_dirs(&sysroot, &miri_bin, None, pv);
        assert_eq!(no_cargo, vec![cg.clone(), sr.clone()]);

        // Deduplicates `miri_bin` / `sr` / `PATH` repeats in order.
        let (sr_m, sr_c) = (sr.join("miri"), sr.join("cargo"));
        let same_dir = miri_setup_search_dirs(&sysroot, &sr_m, Some(&sr_c), pv);
        let exp = [sr.clone(), cg.clone(), ea.clone(), eb.clone()];
        assert_eq!(same_dir, exp);

        let distinct = miri_setup_search_dirs(&sysroot, &miri_bin, cb, pv);
        assert_eq!(distinct, vec![cg, sr, ea, eb]);
    }

    #[cfg(unix)]
    #[test]
    fn resolve_cargo_miri_binary_skips_dirs_and_non_executables() {
        use std::os::unix::fs::PermissionsExt;

        let mode = fs::Permissions::from_mode;
        let tmp = tempfile::tempdir().unwrap();
        let sysroot = tmp.path().join("sysroot");
        let sr_bin = sysroot.join("bin");
        let cargo_dir = tmp.path().join("cargo-dir");
        let extra_dir = tmp.path().join("extra-dir");
        fs::create_dir_all(cargo_dir.join("cargo-miri")).unwrap();
        fs::create_dir_all(&sr_bin).unwrap();
        fs::create_dir_all(&extra_dir).unwrap();

        let non_exec = sr_bin.join("cargo-miri");
        fs::write(&non_exec, b"not-executable").unwrap();
        fs::set_permissions(&non_exec, mode(0o644)).unwrap();

        let real_bin = extra_dir.join("cargo-miri");
        fs::write(&real_bin, b"#!/bin/sh\n").unwrap();
        fs::set_permissions(&real_bin, mode(0o755)).unwrap();

        let path_val = env::join_paths([extra_dir.as_path()]).unwrap();
        let cargo_bin = cargo_dir.join("cargo");
        let miri_bin = cargo_dir.join("miri");
        let lookup = resolve_cargo_miri_binary_with_path_and_suffix;
        let resolve = |cb, pv| lookup(&sysroot, &miri_bin, cb, pv, "");
        assert!(resolve(None, Some(&path_val)).is_none());
        let resolved = resolve(Some(&cargo_bin), Some(&path_val))
            .expect("should resolve executable cargo-miri in extra_dir");
        assert_eq!(resolved, fs::canonicalize(&real_bin).unwrap());
    }
}
