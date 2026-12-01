// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri sysroot `.anneal-miri-ready` stamp and `lib/rustlib` digest checks.

use super::{super::*, *};

pub(super) fn collect_store_rel_file_sha256s(
    root_dir: &Path,
    store_prefix: &Path,
    canon_store: &Path,
    label: &str,
) -> Result<BTreeMap<String, String>, String> {
    validate_store_contained_dir_tree(root_dir, store_prefix, canon_store, label)?;
    let mut files = BTreeMap::new();
    let mut visited = BTreeSet::new();
    let mut stack = vec![(root_dir.to_path_buf(), PathBuf::new())];
    visited.insert(root_dir.to_path_buf());
    while let Some((cur_dir, rel_prefix)) = stack.pop() {
        let mut entries: Vec<_> = fs::read_dir(&cur_dir)
            .map_err(|e| format!("read {label} dir {}: {e}", cur_dir.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("iterate {label} dir {}: {e}", cur_dir.display()))?;
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            let path = entry.path();
            let next_rel = rel_prefix.join(entry.file_name());
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| format!("stat {label} {}: {e}", path.display()))?;
            let target = if meta.file_type().is_symlink() {
                let canon_target = fs::canonicalize(&path)
                    .map_err(|e| format!("canonicalize {label} {}: {e}", path.display()))?;
                let cmeta = fs::symlink_metadata(&canon_target)
                    .map_err(|e| format!("stat {label} {}: {e}", canon_target.display()))?;
                validate_store_contained_entry(
                    &path,
                    store_prefix,
                    canon_store,
                    cmeta.is_dir(),
                    label,
                )?
            } else {
                path
            };
            let tmeta = fs::symlink_metadata(&target)
                .map_err(|e| format!("stat {label} {}: {e}", target.display()))?;
            if tmeta.is_dir() {
                if visited.insert(target.clone()) {
                    stack.push((target, next_rel));
                }
            } else if tmeta.is_file() {
                let mut segs = Vec::new();
                for comp in next_rel.components() {
                    let Component::Normal(os) = comp else {
                        return Err(format!("invalid relative component in {label}"));
                    };
                    segs.push(os.to_str().ok_or_else(|| {
                        format!("non-UTF-8 path in {label}: {}", next_rel.display())
                    })?);
                }
                files.insert(segs.join("/"), sha256_file_hex(&target)?);
            }
        }
    }
    Ok(files)
}

pub(in crate::miri_runner) fn verify_miri_sysroot_stamp_with_store(
    miri_sysroot: &Path,
    staging: Option<&ImmutableStagingDir>,
    store_prefix: &Path,
    ver_tag: &str,
    setup_sha: &str,
) -> Result<(), String> {
    let mut stamp_file = if let Some(stage) = staging {
        stage
            .open_verified_rel_file(
                Path::new(".anneal-miri-ready"),
                "ANNEAL_MIRI_SYSROOT .anneal-miri-ready",
            )
            .map_err(|e| {
                format!(
                    "ANNEAL_MIRI_SYSROOT={} lacks verifiable `.anneal-miri-ready` setup stamp ({e})",
                    miri_sysroot.display()
                )
            })?
    } else {
        let ready_stamp = miri_sysroot.join(".anneal-miri-ready");
        let canon_stamp = if let Some(res) = try_validate_store_contained_path(
            &ready_stamp,
            store_prefix,
            miri_sysroot,
            false,
            "ANNEAL_MIRI_SYSROOT .anneal-miri-ready",
        ) {
            res
        } else {
            crate::mir_eval_runner::validate_executable_no_links(
                &ready_stamp,
                miri_sysroot,
                "ANNEAL_MIRI_SYSROOT .anneal-miri-ready",
            )
        }
        .map_err(|e| {
            format!(
                "ANNEAL_MIRI_SYSROOT={} lacks verifiable `.anneal-miri-ready` setup stamp ({e})",
                miri_sysroot.display()
            )
        })?;
        let f = File::open(&canon_stamp).map_err(|e| {
            format!("open ANNEAL_MIRI_SYSROOT stamp {}: {e}", canon_stamp.display())
        })?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;

            let opened = f.metadata().map_err(|e| {
                format!("fstat ANNEAL_MIRI_SYSROOT stamp {}: {e}", canon_stamp.display())
            })?;
            if !opened.is_file() || opened.nlink() > 1 {
                return Err(format!(
                    "ANNEAL_MIRI_SYSROOT={} `.anneal-miri-ready` must not be a hardlink (nlink={})",
                    miri_sysroot.display(),
                    opened.nlink()
                ));
            }
        }
        f
    };

    let mut raw = String::new();
    std::io::Read::read_to_string(&mut stamp_file, &mut raw).map_err(|e| {
        format!("read ANNEAL_MIRI_SYSROOT stamp in {}: {e}", miri_sysroot.display())
    })?;
    let stamp: MiriSysrootStamp = serde_json::from_str(&raw).map_err(|_| {
        format!(
            "ANNEAL_MIRI_SYSROOT={} setup stamp does not match current Miri/rust-src inputs",
            miri_sysroot.display()
        )
    })?;
    if stamp.version != MIRI_SYSROOT_STAMP_VERSION
        || stamp.ver_tag != ver_tag
        || stamp.setup_sha != setup_sha
    {
        return Err(format!(
            "ANNEAL_MIRI_SYSROOT={} setup stamp does not match current Miri/rust-src inputs",
            miri_sysroot.display()
        ));
    }

    let disk_files = if let Some(stage) = staging {
        stage.collect_rel_file_sha256s(
            Some(Path::new("lib/rustlib")),
            None,
            "staged Miri lib/rustlib",
        )?
    } else {
        let rustlib = miri_sysroot.join("lib/rustlib");
        if miri_sysroot.starts_with(store_prefix) && fs::symlink_metadata(store_prefix).is_ok() {
            let canon_store =
                crate::mir_eval_runner::validate_dir_path_no_symlinks(store_prefix, miri_sysroot)?;
            collect_store_rel_file_sha256s(
                &rustlib,
                store_prefix,
                &canon_store,
                "store Miri lib/rustlib",
            )?
        } else {
            collect_rel_file_sha256s_nofollow(&rustlib, None, "Miri lib/rustlib")?
        }
    };

    if disk_files.len() != stamp.files.len() {
        return Err(format!(
            "ANNEAL_MIRI_SYSROOT={} lib/rustlib file set does not match `.anneal-miri-ready` manifest",
            miri_sysroot.display()
        ));
    }
    for (rel, expected_sha) in &stamp.files {
        let Some(actual_sha) = disk_files.get(rel) else {
            return Err(format!(
                "ANNEAL_MIRI_SYSROOT={} missing lib/rustlib artifact listed in `.anneal-miri-ready`: {rel}",
                miri_sysroot.display()
            ));
        };
        if !actual_sha.eq_ignore_ascii_case(expected_sha) {
            return Err(format!(
                "ANNEAL_MIRI_SYSROOT={} lib/rustlib artifact `{rel}` failed SHA-256 verification against `.anneal-miri-ready`",
                miri_sysroot.display()
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
pub(in crate::miri_runner) fn verify_explicit_miri_sysroot_stamp(
    miri_sysroot: &Path,
    ver_tag: &str,
    setup_sha: &str,
) -> Result<(), String> {
    verify_miri_sysroot_stamp_with_store(
        miri_sysroot,
        None,
        Path::new(STORE_PREFIX),
        ver_tag,
        setup_sha,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_stamp_rejects_version_ver_tag_setup_sha_extra_and_modified_files() {
        let tmp = tempfile::tempdir().unwrap();
        let sys = tmp.path().join("sysroot");
        let rlib = sys.join("lib/rustlib/x86_64/lib");
        fs::create_dir_all(&rlib).unwrap();
        let art = rlib.join("libcore.rlib");
        fs::write(&art, b"core-v1").unwrap();
        let stamp_path = sys.join(".anneal-miri-ready");

        let valid = expected_miri_ready_stamp_for_dir(&sys, "tag-1", "sha-1");
        fs::write(&stamp_path, &valid).unwrap();
        verify_explicit_miri_sysroot_stamp(&sys, "tag-1", "sha-1").unwrap();

        let mut bad_ver_stamp: MiriSysrootStamp = serde_json::from_str(&valid).unwrap();
        bad_ver_stamp.version = MIRI_SYSROOT_STAMP_VERSION + 1;
        let bad_ver = serde_json::to_string(&bad_ver_stamp).unwrap();
        fs::write(&stamp_path, bad_ver).unwrap();
        let ver_err = verify_explicit_miri_sysroot_stamp(&sys, "tag-1", "sha-1").unwrap_err();
        assert!(ver_err.contains("setup stamp does not match"), "{ver_err}");

        fs::write(&stamp_path, &valid).unwrap();
        assert!(verify_explicit_miri_sysroot_stamp(&sys, "tag-2", "sha-1").is_err());
        assert!(verify_explicit_miri_sysroot_stamp(&sys, "tag-1", "sha-2").is_err());

        fs::write(&art, b"core-v2").unwrap();
        let mod_err = verify_explicit_miri_sysroot_stamp(&sys, "tag-1", "sha-1").unwrap_err();
        assert!(mod_err.contains("failed SHA-256 verification"), "{mod_err}");

        fs::write(&art, b"core-v1").unwrap();
        fs::write(rlib.join("extra.rlib"), b"extra").unwrap();
        let extra_err = verify_explicit_miri_sysroot_stamp(&sys, "tag-1", "sha-1").unwrap_err();
        assert!(extra_err.contains("file set does not match"), "{extra_err}");
    }
}
