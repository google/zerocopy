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

    fn write_bin(dir: &Path, name: &str, mode: u32) -> PathBuf {
        fs::create_dir_all(dir).unwrap();
        let path = dir.join(name);
        fs::write(&path, b"#!/bin/sh\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&path, fs::Permissions::from_mode(mode)).unwrap();
        }
        let _ = mode;
        path
    }

    #[test]
    fn search_dirs_orders_dedups_and_gates_path() {
        let tmp = tempfile::tempdir().unwrap();
        let sr = tmp.path().join("sr");
        let sr_bin = sr.join("bin");
        let cargo_dir = tmp.path().join("cargo_dir");
        let miri_dir = tmp.path().join("miri_dir");
        let path_a = tmp.path().join("path_a");
        let path_b = tmp.path().join("path_b");
        let cargo_bin = cargo_dir.join("cargo");
        let miri_bin = miri_dir.join("miri");
        let pv = env::join_paths([
            PathBuf::new(),
            cargo_dir.clone(),
            sr_bin.clone(),
            path_a.clone(),
            miri_dir.clone(),
            path_b.clone(),
            path_a.clone(),
        ])
        .unwrap();

        let ordered = miri_setup_search_dirs(&sr, &miri_bin, Some(&cargo_bin), Some(&pv));
        assert_eq!(
            ordered,
            vec![cargo_dir.clone(), miri_dir, sr_bin.clone(), path_a.clone(), path_b]
        );

        let pv_a = env::join_paths([&path_a]).unwrap();
        let dedup_empty =
            miri_setup_search_dirs(&sr, Path::new("miri"), Some(Path::new("cargo")), Some(&pv_a));
        assert_eq!(dedup_empty, vec![sr_bin.clone(), path_a]);

        let same_dirs =
            miri_setup_search_dirs(&sr, &sr_bin.join("miri"), Some(&sr_bin.join("cargo")), None);
        assert_eq!(same_dirs, vec![sr_bin.clone()]);

        let no_cargo = miri_setup_search_dirs(&sr, &cargo_dir.join("miri"), None, Some(&pv));
        assert_eq!(no_cargo, vec![cargo_dir, sr_bin]);
    }

    #[test]
    fn is_executable_file_rejects_missing_dir_and_non_exec() {
        let tmp = tempfile::tempdir().unwrap();
        assert!(!is_executable_file(&tmp.path().join("missing")));
        let as_dir = tmp.path().join("cargo-miri");
        fs::create_dir(&as_dir).unwrap();
        assert!(!is_executable_file(&as_dir));

        let exec_bin = write_bin(tmp.path(), "exec_cm", 0o755);
        assert!(is_executable_file(&exec_bin));
        #[cfg(unix)]
        {
            let non_exec = write_bin(tmp.path(), "plain_cm", 0o644);
            assert!(!is_executable_file(&non_exec));
        }
    }

    #[test]
    fn resolve_respects_precedence_suffix_and_exec_filter() {
        let tmp = tempfile::tempdir().unwrap();
        let (sr, cargo_dir, miri_dir) =
            (tmp.path().join("sr"), tmp.path().join("cargo"), tmp.path().join("miri"));
        let (sr_bin, path_dir) = (sr.join("bin"), tmp.path().join("path"));
        let (cargo_bin, miri_bin) = (cargo_dir.join("cargo"), miri_dir.join("miri"));

        fs::create_dir_all(cargo_dir.join("cargo-miri.exe")).unwrap();
        #[cfg(unix)]
        write_bin(&miri_dir, "cargo-miri.exe", 0o644);
        let sr_cm = write_bin(&sr_bin, "cargo-miri.exe", 0o755);
        let path_cm = write_bin(&path_dir, "cargo-miri.exe", 0o755);
        let pv = env::join_paths([&path_dir]).unwrap();

        let found = resolve_cargo_miri_binary_with_path_and_suffix(
            &sr,
            &miri_bin,
            Some(&cargo_bin),
            Some(&pv),
            ".exe",
        );
        assert_eq!(found, Some(fs::canonicalize(&sr_cm).unwrap()));

        let cargo_dir2 = tmp.path().join("cargo2");
        let c2_cm = write_bin(&cargo_dir2, "cargo-miri.exe", 0o755);
        let found2 = resolve_cargo_miri_binary_with_suffix(
            &sr,
            &miri_bin,
            Some(&cargo_dir2.join("cargo")),
            ".exe",
        );
        assert_eq!(found2, Some(fs::canonicalize(&c2_cm).unwrap()));

        let no_cargo = resolve_cargo_miri_binary_with_path_and_suffix(
            &tmp.path().join("empty_sr"),
            &tmp.path().join("empty_miri/miri"),
            None,
            Some(&env::join_paths([path_cm.parent().unwrap()]).unwrap()),
            ".exe",
        );
        assert_eq!(no_cargo, None);
    }

    #[test]
    #[cfg(unix)]
    fn resolve_canonicalizes_symlink_and_preserves_rustup_proxy() {
        use std::os::unix::fs::symlink;

        let tmp = tempfile::tempdir().unwrap();
        let (sr, cargo_dir, proxy_dir) =
            (tmp.path().join("sr"), tmp.path().join("cargo_dir"), tmp.path().join("proxy_dir"));
        let miri_bin = tmp.path().join("empty_miri/miri");
        let real_cm = write_bin(&tmp.path().join("real"), "custom-cm", 0o755);
        fs::create_dir_all(&cargo_dir).unwrap();
        symlink(&real_cm, cargo_dir.join("cargo-miri")).unwrap();
        let res = |c: &Path| {
            resolve_cargo_miri_binary_with_path_and_suffix(&sr, &miri_bin, Some(c), None, "")
        };
        assert_eq!(res(&cargo_dir.join("cargo")), Some(fs::canonicalize(&real_cm).unwrap()));

        let rustup = write_bin(&proxy_dir, "rustup", 0o755);
        let p_dir = tmp.path().join("proxy_cargo_dir");
        fs::create_dir_all(&p_dir).unwrap();
        symlink(&rustup, p_dir.join("cargo-miri")).unwrap();
        let p_cargo = p_dir.join("cargo");
        assert_eq!(res(&p_cargo), Some(fs::canonicalize(&p_dir).unwrap().join("cargo-miri")));

        let sr_cm = write_bin(&sr.join("bin"), "cargo-miri", 0o755);
        assert_eq!(res(&p_cargo), Some(fs::canonicalize(&sr_cm).unwrap()));
    }
}
