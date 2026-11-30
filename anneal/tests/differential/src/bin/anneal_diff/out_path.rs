// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Validation and symlink-safe directory preparation for `anneal-diff --out`.

use std::{
    env, fs,
    io::ErrorKind,
    path::{Component, Path, PathBuf},
};

pub(super) fn resolve_and_validate_out_path(raw: &Path) -> Result<PathBuf, String> {
    resolve_and_validate_out_path_from(
        raw,
        &env::current_dir().map_err(|e| format!("resolve current directory for --out: {e}"))?,
    )
}

pub(super) fn resolve_and_validate_out_path_from(
    raw: &Path,
    base_dir: &Path,
) -> Result<PathBuf, String> {
    if raw.as_os_str().is_empty() {
        return Err("--out path must not be empty".to_owned());
    }
    let raw_lossy = raw.to_string_lossy();
    if raw_lossy.ends_with('/') || raw_lossy.ends_with(std::path::MAIN_SEPARATOR) {
        return Err(format!("--out must name a regular file, not a directory: {}", raw.display()));
    }

    let mut clean = if raw.is_absolute() { PathBuf::new() } else { base_dir.to_path_buf() };
    let mut last_was_normal = false;
    for comp in raw.components() {
        match comp {
            Component::Prefix(p) => {
                clean.push(p.as_os_str());
                last_was_normal = false;
            }
            Component::RootDir => {
                clean.push(comp.as_os_str());
                last_was_normal = false;
            }
            Component::CurDir => {
                last_was_normal = false;
            }
            Component::Normal(part) => {
                clean.push(part);
                last_was_normal = true;
            }
            Component::ParentDir => {
                return Err(format!(
                    "--out must not contain parent-directory traversal ('..'): {}",
                    raw.display()
                ));
            }
        }
    }
    if !last_was_normal {
        return Err(format!("--out must name a regular file path: {}", raw.display()));
    }

    validate_out_ancestors_no_symlinks(&clean)?;
    Ok(clean)
}

pub(super) fn validate_out_ancestors_no_symlinks(abs_out: &Path) -> Result<(), String> {
    let ancestors: Vec<&Path> = abs_out.ancestors().collect();
    for &anc in ancestors.iter().rev() {
        if anc == abs_out {
            match fs::symlink_metadata(anc) {
                Ok(meta) if meta.file_type().is_symlink() => {
                    return Err(format!("--out must not be a symlink: {}", anc.display()));
                }
                Ok(meta) if !meta.is_file() => {
                    return Err(format!(
                        "--out destination exists and is not a regular file: {}",
                        anc.display()
                    ));
                }
                Ok(meta) => {
                    #[cfg(unix)]
                    {
                        use std::os::unix::fs::MetadataExt as _;

                        if meta.nlink() > 1 {
                            return Err(format!(
                                "--out destination must not be a hardlink (nlink={}): {}",
                                meta.nlink(),
                                anc.display()
                            ));
                        }
                    }
                    #[cfg(not(unix))]
                    let _ = meta;
                }
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Err(e) => return Err(format!("stat --out {}: {e}", anc.display())),
            }
        } else {
            match fs::symlink_metadata(anc) {
                Ok(meta) if meta.file_type().is_symlink() => {
                    return Err(format!("--out ancestor must not be a symlink: {}", anc.display()));
                }
                Ok(meta) if !meta.is_dir() => {
                    return Err(format!("--out ancestor is not a directory: {}", anc.display()));
                }
                Ok(_) => {}
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Err(e) => return Err(format!("stat --out ancestor {}: {e}", anc.display())),
            }
        }
    }
    Ok(())
}

#[cfg(any(not(unix), test))]
pub(super) fn ensure_dir_chain_no_symlinks(dir: &Path) -> Result<(), String> {
    let mut cur = PathBuf::new();
    for comp in dir.components() {
        cur.push(comp.as_os_str());
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(format!("--out ancestor must not be a symlink: {}", cur.display()));
                }
                if !meta.is_dir() {
                    return Err(format!("--out ancestor is not a directory: {}", cur.display()));
                }
            }
            Err(e) if e.kind() == ErrorKind::NotFound => {
                match fs::create_dir(&cur) {
                    Ok(()) => {}
                    Err(ce) if ce.kind() == ErrorKind::AlreadyExists => {}
                    Err(ce) => {
                        return Err(format!("create parent directory {}: {ce}", cur.display()));
                    }
                }
                let meta = fs::symlink_metadata(&cur)
                    .map_err(|me| format!("verify parent directory {}: {me}", cur.display()))?;
                if meta.file_type().is_symlink() || !meta.is_dir() {
                    return Err(format!(
                        "--out ancestor is not a real directory: {}",
                        cur.display()
                    ));
                }
            }
            Err(e) => return Err(format!("stat --out ancestor {}: {e}", cur.display())),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolve_out_path_rejects_empty_dir_dot_and_parent_traversal() {
        let tmp = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(tmp.path()).unwrap();

        assert_eq!(
            resolve_and_validate_out_path(Path::new("")).unwrap_err(),
            "--out path must not be empty"
        );
        assert!(
            resolve_and_validate_out_path_from(Path::new(""), &base).unwrap_err().contains("empty")
        );
        assert!(
            resolve_and_validate_out_path_from(Path::new("dir/"), &base)
                .unwrap_err()
                .contains("not a directory")
        );
        assert!(
            resolve_and_validate_out_path_from(Path::new("/"), &base)
                .unwrap_err()
                .contains("not a directory")
        );
        assert!(
            resolve_and_validate_out_path_from(Path::new("."), &base)
                .unwrap_err()
                .contains("regular file path")
        );
        assert!(
            resolve_and_validate_out_path_from(Path::new("./."), &base)
                .unwrap_err()
                .contains("regular file path")
        );
        assert!(
            resolve_and_validate_out_path_from(Path::new("a/./"), &base)
                .unwrap_err()
                .contains("not a directory")
        );
        assert!(
            resolve_and_validate_out_path_from(Path::new("a/../b.json"), &base)
                .unwrap_err()
                .contains("traversal")
        );
        assert_eq!(
            resolve_and_validate_out_path_from(Path::new("a/./b.json"), &base).unwrap(),
            base.join("a/b.json")
        );
    }

    #[cfg(unix)]
    #[test]
    fn resolve_and_dir_chain_reject_symlinks_and_non_regular_files() {
        use std::os::unix::fs::symlink;

        let tmp = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(tmp.path()).unwrap();
        let existing_dir = base.join("existing_dir");
        fs::create_dir(&existing_dir).unwrap();
        assert!(
            resolve_and_validate_out_path_from(&existing_dir, &base)
                .unwrap_err()
                .contains("not a regular file")
        );

        let reg_file = base.join("reg.json");
        fs::write(&reg_file, "{}").unwrap();
        assert!(
            resolve_and_validate_out_path_from(&reg_file.join("child.json"), &base)
                .unwrap_err()
                .contains("ancestor is not a directory")
        );

        let sym_anc = base.join("sym_anc");
        symlink(&existing_dir, &sym_anc).unwrap();
        assert!(
            ensure_dir_chain_no_symlinks(&sym_anc.join("sub"))
                .unwrap_err()
                .contains("ancestor must not be a symlink")
        );
        assert!(
            ensure_dir_chain_no_symlinks(&reg_file.join("sub"))
                .unwrap_err()
                .contains("ancestor is not a directory")
        );

        let nested = base.join("deep/a/b");
        ensure_dir_chain_no_symlinks(&nested).unwrap();
        ensure_dir_chain_no_symlinks(&nested).unwrap();
        assert!(nested.is_dir());
    }
}
