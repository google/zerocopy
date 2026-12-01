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

    fn mk_sysroot(root: &Path, name: &str) -> PathBuf {
        let sr = root.join(name);
        fs::create_dir_all(sr.join("lib")).unwrap();
        sr
    }

    #[test]
    fn host_lib_extension_filter_and_non_file_skip() {
        for ok in ["libfoo.so", "libfoo.dylib", "foo.dll", "libfoo.a", "libfoo.so.1.2"] {
            assert!(has_host_lib_extension(ok), "expected match for {ok}");
        }
        for bad in ["libfoo.rlib", "libfoo.rmeta", "notes.txt", "libfoo", "libfoo.so_bak"] {
            assert!(!has_host_lib_extension(bad), "unexpected match for {bad}");
        }

        let tmp = tempfile::tempdir().unwrap();
        let sr = mk_sysroot(tmp.path(), "sysroot");
        let empty = compute_rustc_host_libs_digest(&sr, None).unwrap();
        fs::create_dir_all(sr.join("lib/subdir.so")).unwrap();
        fs::write(sr.join("lib/ignored.rlib"), b"rlib").unwrap();
        assert_eq!(compute_rustc_host_libs_digest(&sr, None).unwrap(), empty);
    }

    #[test]
    fn sysroot_validation_symlink_containment_and_non_utf8() {
        let tmp = tempfile::tempdir().unwrap();
        let sr = mk_sysroot(tmp.path(), "sysroot");
        fs::create_dir_all(sr.join("extra")).unwrap();
        fs::write(sr.join("extra/in_sysroot.so"), b"internal").unwrap();

        let missing_err = compute_rustc_host_libs_digest(&tmp.path().join("no-lib"), None);
        assert!(missing_err.is_err());
        let no_lib = tmp.path().join("no_lib_dir");
        fs::create_dir_all(&no_lib).unwrap();
        let no_lib_err = compute_rustc_host_libs_digest(&no_lib, None).unwrap_err();
        assert!(no_lib_err.contains("missing sysroot `lib` directory"), "{no_lib_err}");

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;

            let backing_raw = tmp.path().join("back");
            let backing_trap = tmp.path().join("back2");
            let outside = tmp.path().join("outside");
            for d in [&backing_raw, &backing_trap, &outside] {
                fs::create_dir_all(d).unwrap();
            }
            // Mirror the production caller contract (`query_rustc_sysroot`),
            // which supplies a canonical `backing_sysroot` path even when
            // `TMPDIR` or `/var` traverses a symlink.
            let backing = fs::canonicalize(&backing_raw).unwrap();
            fs::write(backing.join("in_backing.so"), b"back").unwrap();
            fs::write(backing_trap.join("trap.so"), b"trap").unwrap();
            fs::write(outside.join("escape.so"), b"esc").unwrap();

            symlink(sr.join("extra/in_sysroot.so"), sr.join("lib/a.so")).unwrap();
            symlink(backing.join("in_backing.so"), sr.join("lib/b.so")).unwrap();
            let ok_digest = compute_rustc_host_libs_digest(&sr, Some(&backing)).unwrap();
            assert_eq!(ok_digest.len(), 64);

            symlink(outside.join("escape.so"), sr.join("lib/esc.so")).unwrap();
            let esc_err = compute_rustc_host_libs_digest(&sr, Some(&backing)).unwrap_err();
            assert!(esc_err.contains("escapes sysroot"), "{esc_err}");
            fs::remove_file(sr.join("lib/esc.so")).unwrap();

            symlink(backing_trap.join("trap.so"), sr.join("lib/trap.so")).unwrap();
            let trap_err = compute_rustc_host_libs_digest(&sr, Some(&backing)).unwrap_err();
            assert!(trap_err.contains("escapes sysroot"), "{trap_err}");
            fs::remove_file(sr.join("lib/trap.so")).unwrap();

            // Linux filesystems accept arbitrary non-NUL bytes in filenames,
            // whereas macOS APFS/HFS+ rejects invalid UTF-8 with `EILSEQ`.
            #[cfg(target_os = "linux")]
            {
                use std::{ffi::OsString, os::unix::ffi::OsStringExt};

                let non_utf8 = OsString::from_vec(vec![b'b', b'a', b'd', 0xff, b'.', b's', b'o']);
                fs::write(sr.join("lib").join(non_utf8), b"x").unwrap();
                let utf8_err = compute_rustc_host_libs_digest(&sr, Some(&backing)).unwrap_err();
                assert!(utf8_err.contains("non-UTF-8 library name"), "{utf8_err}");
            }
        }
    }

    #[test]
    fn digest_determinism_collision_resistance_and_exact_sha256() {
        // `compute_rustc_host_libs_digest` passes the finalized 32-byte digest
        // into `sha256_hex`, which hashes its input slice before hex-encoding.
        // Build the expected preimage and hex digest directly without reusing
        // production `update_len_prefixed` or `sha256_hex`.
        let expected_digest = |preimage: &[u8]| -> String {
            Sha256::digest(Sha256::digest(preimage)).iter().map(|b| format!("{b:02x}")).collect()
        };

        let tmp = tempfile::tempdir().unwrap();
        let sr1 = mk_sysroot(tmp.path(), "sr1");
        let empty = compute_rustc_host_libs_digest(&sr1, None).unwrap();
        let mut expected_empty_bytes = Vec::new();
        expected_empty_bytes.extend_from_slice(b"anneal-itree-miri-host-libs-v1\0");
        expected_empty_bytes.extend_from_slice(&0u64.to_le_bytes());
        assert_eq!(empty, expected_digest(&expected_empty_bytes));

        fs::write(sr1.join("lib/lib_b.so.1.2"), b"bbb").unwrap();
        fs::write(sr1.join("lib/lib_a.so"), b"aa").unwrap();
        let sr2 = mk_sysroot(tmp.path(), "sr2");
        fs::write(sr2.join("lib/lib_a.so"), b"aa").unwrap();
        fs::write(sr2.join("lib/lib_b.so.1.2"), b"bbb").unwrap();
        let d1 = compute_rustc_host_libs_digest(&sr1, None).unwrap();
        let d2 = compute_rustc_host_libs_digest(&sr2, None).unwrap();
        assert_eq!(d1, d2);
        assert!(d1.len() == 64 && d1.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));

        let mut expected_bytes = Vec::new();
        expected_bytes.extend_from_slice(b"anneal-itree-miri-host-libs-v1\0");
        expected_bytes.extend_from_slice(&2u64.to_le_bytes());
        for (name, bytes) in [("lib_a.so", b"aa".as_slice()), ("lib_b.so.1.2", b"bbb".as_slice())] {
            expected_bytes.extend_from_slice(&(name.len() as u64).to_le_bytes());
            expected_bytes.extend_from_slice(name.as_bytes());
            expected_bytes.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            expected_bytes.extend_from_slice(&Sha256::digest(bytes));
        }
        assert_eq!(d1, expected_digest(&expected_bytes));
        assert_ne!(d1, empty);

        // Same-entry-count sensitivity fixtures: shifting the boundary between
        // two library names (with identical entry count, file lengths, and file
        // bytes) or swapping file contents across the same filenames must
        // change the digest.
        let sr_same_a = mk_sysroot(tmp.path(), "same_a");
        fs::write(sr_same_a.join("lib/lib_a.so"), b"x").unwrap();
        fs::write(sr_same_a.join("lib/lib_bc.so"), b"y").unwrap();
        let sr_same_b = mk_sysroot(tmp.path(), "same_b");
        fs::write(sr_same_b.join("lib/lib_ab.so"), b"x").unwrap();
        fs::write(sr_same_b.join("lib/lib_c.so"), b"y").unwrap();
        let sr_same_swap = mk_sysroot(tmp.path(), "same_swap");
        fs::write(sr_same_swap.join("lib/lib_a.so"), b"y").unwrap();
        fs::write(sr_same_swap.join("lib/lib_bc.so"), b"x").unwrap();
        let d_same_a = compute_rustc_host_libs_digest(&sr_same_a, None).unwrap();
        let d_same_b = compute_rustc_host_libs_digest(&sr_same_b, None).unwrap();
        let d_same_swap = compute_rustc_host_libs_digest(&sr_same_swap, None).unwrap();
        assert_ne!(d_same_a, d_same_b);
        assert_ne!(d_same_a, d_same_swap);
        assert_ne!(d_same_b, d_same_swap);
    }
}
