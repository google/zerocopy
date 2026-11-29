// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The digest of the host shared libraries next to `rustc`.

use super::*;

fn has_host_lib_extension(file_name: &str) -> bool {
    let ext = Path::new(file_name).extension().and_then(|s| s.to_str());
    matches!(ext, Some("so" | "dylib" | "dll" | "a")) || file_name.contains(".so.")
}

pub(in crate::miri_runner) fn compute_rustc_host_libs_digest(
    rust_sysroot: &Path,
    backing_sysroot: Option<&Path>,
) -> Result<String, String> {
    let canon_sysroot = fs::canonicalize(rust_sysroot)
        .map_err(|e| format!("canonicalize rust sysroot {}: {e}", rust_sysroot.display()))?;
    let lib_dir = canon_sysroot.join("lib");
    if !lib_dir.is_dir() {
        return Err(format!("missing sysroot `lib` directory at {}", lib_dir.display()));
    }

    let mut sorted: BTreeMap<String, PathBuf> = BTreeMap::new();
    for entry in
        fs::read_dir(&lib_dir).map_err(|e| format!("read_dir {}: {e}", lib_dir.display()))?
    {
        let entry = entry.map_err(|e| format!("iterate {}: {e}", lib_dir.display()))?;
        let raw_name = entry.file_name();
        let name = raw_name
            .to_str()
            .ok_or_else(|| {
                format!("non-UTF-8 library name in {}: {raw_name:?}", lib_dir.display())
            })?
            .to_string();
        if !has_host_lib_extension(&name) {
            continue;
        }
        let path = entry.path();
        let sym_meta = fs::symlink_metadata(&path)
            .map_err(|e| format!("inspect host lib {}: {e}", path.display()))?;
        let resolved = if sym_meta.file_type().is_symlink() {
            let target = fs::canonicalize(&path)
                .map_err(|e| format!("resolve host lib symlink {}: {e}", path.display()))?;
            let in_backing = backing_sysroot.is_some_and(|b| target.starts_with(b));
            if !target.starts_with(&canon_sysroot) && !in_backing {
                return Err(format!(
                    "host lib symlink {} escapes sysroot {} -> {}",
                    path.display(),
                    canon_sysroot.display(),
                    target.display()
                ));
            }
            target
        } else {
            path
        };
        let meta = fs::metadata(&resolved)
            .map_err(|e| format!("stat host lib {}: {e}", resolved.display()))?;
        if meta.is_file() {
            sorted.insert(name, resolved);
        }
    }

    let entries: Vec<(String, PathBuf)> = sorted.into_iter().collect();
    let hashed = stream_hash_sorted_entries(&entries)?;
    let mut hasher = Sha256::new();
    hasher.update(b"anneal-itree-miri-host-libs-v1\0");
    hasher.update((hashed.len() as u64).to_le_bytes());
    for (name, len, sha) in &hashed {
        update_len_prefixed(&mut hasher, name.as_bytes());
        hasher.update(len.to_le_bytes());
        hasher.update(sha);
    }
    Ok(sha256_hex(&hasher.finalize()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn has_host_lib_extension_matches_expected_suffixes() {
        for name in ["liba.so", "liba.dylib", "a.dll", "liba.a", "librustc_driver.so.21.1"] {
            assert!(has_host_lib_extension(name), "expected {name} to match");
        }
        for name in ["liba.rlib", "liba.rmeta", "notes.txt"] {
            assert!(!has_host_lib_extension(name), "expected {name} to be ignored");
        }
    }

    #[test]
    fn compute_rustc_host_libs_digest_tracks_libs_and_symlink_boundaries() {
        let tmp = tempfile::tempdir().unwrap();
        let sysroot = tmp.path().join("sysroot");
        let lib_dir = sysroot.join("lib");
        fs::create_dir_all(&lib_dir).unwrap();
        fs::write(lib_dir.join("librustc_driver.so"), b"driver-v1").unwrap();

        let backing = tmp.path().join("backing");
        let backing_lib = backing.join("libbacking.so.1");
        fs::create_dir_all(&backing).unwrap();
        fs::write(&backing_lib, b"backing-v1").unwrap();
        let canon_backing = fs::canonicalize(&backing).unwrap();

        #[cfg(unix)]
        std::os::unix::fs::symlink(&backing_lib, lib_dir.join("libbacking.so.1")).unwrap();

        let d0 = compute_rustc_host_libs_digest(&sysroot, Some(&canon_backing)).unwrap();

        // Non-library files and `.so` subdirectories do not change the digest.
        fs::write(lib_dir.join("extra.rlib"), b"rlib-bytes").unwrap();
        fs::write(lib_dir.join("notes.txt"), b"notes").unwrap();
        fs::create_dir_all(lib_dir.join("subdir.so")).unwrap();
        assert_eq!(compute_rustc_host_libs_digest(&sysroot, Some(&canon_backing)).unwrap(), d0);

        // Library content edits and added shared libraries change the digest.
        fs::write(lib_dir.join("librustc_driver.so"), b"driver-v2").unwrap();
        let d1 = compute_rustc_host_libs_digest(&sysroot, Some(&canon_backing)).unwrap();
        assert_ne!(d1, d0);
        fs::write(lib_dir.join("libextra.dylib"), b"extra").unwrap();
        let d2 = compute_rustc_host_libs_digest(&sysroot, Some(&canon_backing)).unwrap();
        assert_ne!(d2, d1);

        #[cfg(unix)]
        {
            let err_no_backing = compute_rustc_host_libs_digest(&sysroot, None).unwrap_err();
            assert!(err_no_backing.contains("escapes sysroot"), "{err_no_backing}");

            let outside = tmp.path().join("outside");
            let outside_lib = outside.join("evil.so");
            fs::create_dir_all(&outside).unwrap();
            fs::write(&outside_lib, b"outside").unwrap();
            std::os::unix::fs::symlink(&outside_lib, lib_dir.join("escape.so")).unwrap();
            let err_escape =
                compute_rustc_host_libs_digest(&sysroot, Some(&canon_backing)).unwrap_err();
            assert!(err_escape.contains("escapes sysroot"), "{err_escape}");
        }
    }
}
