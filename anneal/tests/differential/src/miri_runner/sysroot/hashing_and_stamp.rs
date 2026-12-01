// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri setup input hashing, rustc version probing, and readiness stamp writes.

use super::{super::*, *};

/// Compute a full SHA-256 digest over all inputs participating in
/// `cargo miri setup` (`rustc`, `cargo`, `miri`, `cargo-miri`,
/// `PINNED_MIRI_TARGET`, and the entire `lib/rustlib/src/rust/library` tree
/// including `vendor/`) so cached Miri sysroots are invalidated whenever any
/// setup input changes.
#[cfg(test)]
pub(in crate::miri_runner) fn compute_miri_setup_input_sha256(
    rust_sysroot: &Path,
    ver_tag: &str,
) -> Result<String, String> {
    compute_miri_setup_input_sha256_inner(rust_sysroot, ver_tag, None)
}

pub(in crate::miri_runner) fn compute_miri_setup_input_sha256_inner(
    rust_sysroot: &Path,
    ver_tag: &str,
    staging: Option<&ImmutableStagingDir>,
) -> Result<String, String> {
    let mut bin_shas = Vec::with_capacity(4);
    for rel_bin in ["bin/rustc", "bin/cargo", "bin/miri", "bin/cargo-miri"] {
        let sha = if let Some(stage) = staging {
            let mut f = stage.open_verified_rel_file(Path::new(rel_bin), rel_bin)?;
            sha256_opened_file_hex(&mut f, rel_bin)?
        } else {
            let prepared =
                prepare_sysroot_binary(rust_sysroot, rel_bin, Path::new(STORE_PREFIX), rel_bin)?;
            sha256_file_hex(&prepared.binary)?
        };
        bin_shas.push((rel_bin, sha));
    }

    let library_sha = if let Some(stage) = staging {
        let vendor_rel = Path::new("lib/rustlib/src/rust/library/vendor");
        if !stage.has_rel_dir(vendor_rel, "rust-src vendor") {
            return Err(format!(
                "pinned rust_sysroot lacks vendored `rust-src` crates at {}",
                rust_sysroot.join(vendor_rel).display()
            ));
        }
        let lib_rel = Path::new("lib/rustlib/src/rust/library");
        let entries = stage.collect_rel_file_sha256s(Some(lib_rel), None, "rust-src library")?;
        format_rel_file_manifest_sha256(&entries)
    } else {
        let library_dir = rust_sysroot.join("lib/rustlib/src/rust/library");
        let vendor_dir = library_dir.join("vendor");
        if !vendor_dir.is_dir() {
            return Err(format!(
                "pinned rust_sysroot lacks vendored `rust-src` crates at {}",
                vendor_dir.display()
            ));
        }
        let canon_library = fs::canonicalize(&library_dir)
            .map_err(|e| format!("canonicalize rust-src library {}: {e}", library_dir.display()))?;
        hash_directory_tree_contents(&canon_library)?
    };

    let mut h = Sha256::new();
    h.update(b"anneal-miri-setup-inputs-v2\0");
    h.update(PINNED_MIRI_TARGET.as_bytes());
    h.update(b"\0");
    h.update(ver_tag.as_bytes());
    h.update(b"\0");
    for (name, sha) in &bin_shas {
        h.update(name.as_bytes());
        h.update(b":");
        h.update(sha.as_bytes());
        h.update(b"\n");
    }
    h.update(b"rust-src-library:");
    h.update(library_sha.as_bytes());
    h.update(b"\n");
    let digest = h.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(hex, "{b:02x}");
    }
    Ok(hex)
}

fn format_rel_file_manifest_sha256(entries: &BTreeMap<String, String>) -> String {
    let mut manifest = String::new();
    for (rel, sha) in entries {
        manifest.push_str(rel);
        manifest.push(':');
        manifest.push_str(sha);
        manifest.push('\n');
    }
    sha256_bytes_hex(manifest.as_bytes())
}

fn hash_directory_tree_contents(root_dir: &Path) -> Result<String, String> {
    let store_prefix = Path::new(STORE_PREFIX);
    let entries =
        if root_dir.starts_with(store_prefix) && fs::symlink_metadata(store_prefix).is_ok() {
            let canon_store =
                crate::mir_eval_runner::validate_dir_path_no_symlinks(store_prefix, root_dir)?;
            collect_store_rel_file_sha256s(
                root_dir,
                store_prefix,
                &canon_store,
                "store rust-src library",
            )?
        } else {
            collect_rel_file_sha256s_nofollow(root_dir, None, "rust-src library")?
        };
    Ok(format_rel_file_manifest_sha256(&entries))
}

pub(in crate::miri_runner) fn rustc_version_tag(
    rust_sysroot: &Path,
    ld_library_path: &str,
    ambient_path: Option<&OsStr>,
    validated_tmpdir: Option<&Path>,
    work_dir: &Path,
) -> Result<String, String> {
    let rustc = rust_sysroot.join("bin/rustc");
    let path_env = build_child_path(&rust_sysroot.join("bin"), ambient_path)?;
    let mut inv = Invocation::new(&rustc, &["-vV"])
        .env("LD_LIBRARY_PATH", ld_library_path)
        .env("PATH", path_env);
    if let Some(td) = validated_tmpdir {
        inv = inv.env("TMPDIR", td);
    }
    let probe_timeout = effective_timeout_secs(RUSTC_PROBE_TIMEOUT_SECS)?;
    let out = run_supervised_in_tmp(
        &inv,
        work_dir,
        Duration::from_secs(probe_timeout),
        validated_tmpdir,
        "rustc -vV",
    )?;
    match out.termination {
        Termination::Exited(status) if status.success() => {}
        other => {
            return Err(format!(
                "`{} -vV` failed ({}): {}",
                rustc.display(),
                other.describe(),
                String::from_utf8_lossy(&out.stderr)
            ));
        }
    }
    let text = String::from_utf8_lossy(&out.stdout);
    parse_rustc_version_tag(&rustc, &text)
}

pub(in crate::miri_runner) fn write_new_miri_ready_stamp(
    staging_dir: &Path,
    expected_stamp: &str,
) -> Result<(), String> {
    use std::io::Write as _;

    let stamp_path = staging_dir.join(".anneal-miri-ready");
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        opts.custom_flags(libc::O_NOFOLLOW);
    }
    let mut file = opts
        .open(&stamp_path)
        .map_err(|e| format!("create staged Miri ready stamp {}: {e}", stamp_path.display()))?;
    file.write_all(expected_stamp.as_bytes())
        .map_err(|e| format!("write staged Miri ready stamp {}: {e}", stamp_path.display()))?;
    file.flush()
        .map_err(|e| format!("flush staged Miri ready stamp {}: {e}", stamp_path.display()))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn manifest_hash_stamp_write_and_missing_input_rejections() {
        let m1 = BTreeMap::from([("a".into(), "11".into()), ("b".into(), "22".into())]);
        assert_eq!(format_rel_file_manifest_sha256(&m1), sha256_bytes_hex(b"a:11\nb:22\n"));
        assert_ne!(
            format_rel_file_manifest_sha256(&BTreeMap::from([("ab".into(), "1".into())])),
            format_rel_file_manifest_sha256(&BTreeMap::from([("a".into(), "b1".into())]))
        );

        let dir = tempfile::tempdir().unwrap();
        let stage_ok = dir.path().join("stage-ok");
        fs::create_dir_all(&stage_ok).unwrap();
        write_new_miri_ready_stamp(&stage_ok, "{\"ready\":1}\n").unwrap();
        assert_eq!(
            fs::read_to_string(stage_ok.join(".anneal-miri-ready")).unwrap(),
            "{\"ready\":1}\n"
        );
        let dup_err = write_new_miri_ready_stamp(&stage_ok, "{\"ready\":2}\n").unwrap_err();
        assert!(dup_err.contains("create staged Miri ready stamp"), "{dup_err}");
        assert_eq!(
            fs::read_to_string(stage_ok.join(".anneal-miri-ready")).unwrap(),
            "{\"ready\":1}\n"
        );

        #[cfg(unix)]
        {
            let stage_sym = dir.path().join("stage-sym");
            fs::create_dir_all(&stage_sym).unwrap();
            let missing_target = dir.path().join("dangling-target");
            std::os::unix::fs::symlink(&missing_target, stage_sym.join(".anneal-miri-ready"))
                .unwrap();
            let sym_err = write_new_miri_ready_stamp(&stage_sym, "x").unwrap_err();
            assert!(sym_err.contains("create staged Miri ready stamp"), "{sym_err}");
            assert!(!missing_target.exists());
        }

        let sys = dir.path().join("sysroot");
        let bin = sys.join("bin");
        let vendor = sys.join("lib/rustlib/src/rust/library/vendor");
        fs::create_dir_all(&bin).unwrap();
        fs::create_dir_all(&vendor).unwrap();
        for name in ["rustc", "cargo", "miri", "cargo-miri"] {
            fs::write(bin.join(name), name.as_bytes()).unwrap();
        }
        let fp_a = compute_miri_setup_input_sha256(&sys, "tag-a").unwrap();
        let fp_b = compute_miri_setup_input_sha256(&sys, "tag-b").unwrap();
        assert_ne!(fp_a, fp_b);

        for missing in ["rustc", "cargo", "miri", "cargo-miri"] {
            let p = bin.join(missing);
            let saved = fs::read(&p).unwrap();
            fs::remove_file(&p).unwrap();
            assert!(compute_miri_setup_input_sha256(&sys, "tag-a").is_err(), "{missing}");
            fs::write(&p, saved).unwrap();
        }
        fs::remove_dir_all(&vendor).unwrap();
        let vend_err = compute_miri_setup_input_sha256(&sys, "tag-a").unwrap_err();
        assert!(vend_err.contains("lacks vendored `rust-src`"), "{vend_err}");
    }
}
