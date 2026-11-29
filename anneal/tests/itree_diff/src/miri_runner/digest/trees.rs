// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Digests of the `rust-src` tree and of a built Miri sysroot.

use super::*;

fn walk_rust_src_tree(
    current_dir: &Path,
    rel_prefix: &str,
    canon_root: &Path,
    backing_src_root: Option<&Path>,
    active_dirs: &mut BTreeSet<PathBuf>,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), String> {
    let mut dir_entries = Vec::new();
    for entry in
        fs::read_dir(current_dir).map_err(|e| format!("read_dir {}: {e}", current_dir.display()))?
    {
        let entry = entry.map_err(|e| format!("iterate {}: {e}", current_dir.display()))?;
        dir_entries.push(entry);
    }
    dir_entries.sort_by_key(|e| e.file_name());

    for entry in dir_entries {
        let raw_name = entry.file_name();
        let name = raw_name.to_str().ok_or_else(|| {
            format!("non-UTF-8 path entry in {}: {raw_name:?}", current_dir.display())
        })?;
        let path = entry.path();
        let sym_meta =
            fs::symlink_metadata(&path).map_err(|e| format!("inspect {}: {e}", path.display()))?;
        let ft = sym_meta.file_type();
        if name == ".git" && ft.is_dir() {
            continue;
        }
        let rel_path =
            if rel_prefix.is_empty() { name.to_string() } else { format!("{rel_prefix}/{name}") };

        if ft.is_symlink() {
            let target_canon = fs::canonicalize(&path)
                .map_err(|e| format!("resolve symlink {}: {e}", path.display()))?;
            let in_backing = backing_src_root.is_some_and(|b| target_canon.starts_with(b));
            if !target_canon.starts_with(canon_root) && !in_backing {
                return Err(format!(
                    "`rust-src` symlink {} escapes canonical `rust-src` root {} -> {}",
                    path.display(),
                    canon_root.display(),
                    target_canon.display()
                ));
            }
            let target_meta = fs::metadata(&target_canon)
                .map_err(|e| format!("stat symlink target {}: {e}", target_canon.display()))?;
            if target_meta.is_file() {
                out.push((rel_path, target_canon));
            } else if target_meta.is_dir() {
                if name == ".git" {
                    continue;
                }
                if !active_dirs.insert(target_canon.clone()) {
                    return Err(format!(
                        "`rust-src` symlink directory cycle at {}",
                        path.display()
                    ));
                }
                walk_rust_src_tree(
                    &target_canon,
                    &rel_path,
                    canon_root,
                    backing_src_root,
                    active_dirs,
                    out,
                )?;
                active_dirs.remove(&target_canon);
            } else {
                return Err(format!(
                    "unsupported special file symlink target {} in `rust-src` at {}",
                    target_canon.display(),
                    path.display()
                ));
            }
        } else if ft.is_dir() {
            let dir_canon = fs::canonicalize(&path)
                .map_err(|e| format!("canonicalize directory {}: {e}", path.display()))?;
            if !active_dirs.insert(dir_canon.clone()) {
                return Err(format!("`rust-src` directory cycle at {}", path.display()));
            }
            walk_rust_src_tree(&path, &rel_path, canon_root, backing_src_root, active_dirs, out)?;
            active_dirs.remove(&dir_canon);
        } else if ft.is_file() {
            out.push((rel_path, path));
        } else {
            return Err(format!("unsupported special file in `rust-src`: {}", path.display()));
        }
    }
    Ok(())
}

pub(in crate::miri_runner) fn compute_rust_src_digest(
    rust_sysroot: &Path,
    backing_sysroot: Option<&Path>,
) -> Result<String, String> {
    let rust_src = rust_sysroot.join("lib/rustlib/src/rust");
    if !rust_src.is_dir() {
        return Err(format!("missing `rust-src` directory at {}", rust_src.display()));
    }
    let core_toml = rust_src.join("library/core/Cargo.toml");
    let alloc_toml = rust_src.join("library/alloc/Cargo.toml");
    if !core_toml.is_file() || !alloc_toml.is_file() {
        return Err(format!(
            "`rust-src` at {} missing required `library/core/Cargo.toml` or `library/alloc/Cargo.toml`",
            rust_src.display()
        ));
    }
    let root_lock = rust_src.join("Cargo.lock");
    let lib_lock = rust_src.join("library/Cargo.lock");
    if !root_lock.is_file() && !lib_lock.is_file() {
        return Err(format!(
            "`rust-src` at {} missing `Cargo.lock` (checked `Cargo.lock` and `library/Cargo.lock`)",
            rust_src.display()
        ));
    }

    let canon_root = fs::canonicalize(&rust_src)
        .map_err(|e| format!("canonicalize `rust-src` {}: {e}", rust_src.display()))?;
    let backing_src_root = match backing_sysroot {
        Some(b) => fs::canonicalize(b.join("lib/rustlib/src/rust")).ok(),
        None => None,
    };
    let mut active_dirs = BTreeSet::from([canon_root.clone()]);
    let mut files = Vec::new();
    walk_rust_src_tree(
        &canon_root,
        "",
        &canon_root,
        backing_src_root.as_deref(),
        &mut active_dirs,
        &mut files,
    )?;
    files.sort_by(|a, b| a.0.cmp(&b.0));

    let hashed = stream_hash_sorted_entries(&files)?;
    let mut hasher = Sha256::new();
    hasher.update(b"anneal-itree-rust-src-v2\0");
    hasher.update((hashed.len() as u64).to_le_bytes());
    for (rel, byte_len, file_sha) in &hashed {
        update_len_prefixed(&mut hasher, rel.as_bytes());
        hasher.update(byte_len.to_le_bytes());
        hasher.update(file_sha);
    }
    Ok(sha256_hex(&hasher.finalize()))
}

fn walk_regular_built_sysroot_tree(
    dir: &Path,
    prefix: &str,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), String> {
    let mut entries = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| format!("iterate {}: {e}", dir.display()))?;
        let raw = entry.file_name();
        let name = raw
            .to_str()
            .ok_or_else(|| format!("non-UTF-8 entry in {}: {raw:?}", dir.display()))?
            .to_string();
        entries.push((name, entry.path()));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    for (name, path) in entries {
        let sym = fs::symlink_metadata(&path)
            .map_err(|e| format!("inspect built sysroot entry {}: {e}", path.display()))?;
        let ft = sym.file_type();
        let rel = if prefix.is_empty() { name } else { format!("{prefix}/{name}") };
        if ft.is_symlink() {
            return Err(format!("unexpected symlink in built Miri sysroot: {}", path.display()));
        } else if ft.is_dir() {
            walk_regular_built_sysroot_tree(&path, &rel, out)?;
        } else if ft.is_file() {
            out.push((rel, path));
        } else {
            return Err(format!(
                "unsupported special file in built Miri sysroot: {}",
                path.display()
            ));
        }
    }
    Ok(())
}

pub(in crate::miri_runner) fn compute_built_miri_sysroot_digest(
    sysroot_dir: &Path,
    target: &str,
) -> Result<(usize, String), String> {
    let rustlib_dir = sysroot_dir.join("lib/rustlib");
    let rustlib_sym = fs::symlink_metadata(&rustlib_dir)
        .map_err(|e| format!("inspect Miri rustlib {}: {e}", rustlib_dir.display()))?;
    if !rustlib_sym.file_type().is_dir() {
        return Err(format!("Miri rustlib {} is not a real directory", rustlib_dir.display()));
    }
    let target_lib_prefix = format!("{target}/lib/");
    let mut files = Vec::new();
    walk_regular_built_sysroot_tree(&rustlib_dir, "", &mut files)?;
    files.sort_by(|a, b| a.0.cmp(&b.0));

    let hashed = stream_hash_sorted_entries(&files)?;
    let mut saw_target_crate = false;
    let mut hasher = Sha256::new();
    hasher.update(b"anneal-itree-miri-built-v1\0");
    hasher.update((hashed.len() as u64).to_le_bytes());
    for (rel, byte_len, file_sha) in &hashed {
        let is_compiled_lib =
            matches!(Path::new(rel).extension().and_then(|s| s.to_str()), Some("rlib" | "rmeta"));
        if is_compiled_lib && *byte_len == 0 {
            return Err(format!("empty compiled Miri sysroot artifact `{rel}`"));
        }
        if is_compiled_lib && rel.starts_with(&target_lib_prefix) {
            saw_target_crate = true;
        }
        update_len_prefixed(&mut hasher, rel.as_bytes());
        hasher.update(byte_len.to_le_bytes());
        hasher.update(file_sha);
    }
    if !saw_target_crate {
        return Err(format!(
            "built Miri sysroot at {} missing non-empty `{target_lib_prefix}*.rlib`/`.rmeta`",
            sysroot_dir.display()
        ));
    }
    Ok((hashed.len(), sha256_hex(&hasher.finalize())))
}

#[cfg(all(unix, test))]
mod tests {
    use std::os::unix::fs::symlink;

    use super::*;

    fn mk_rust_src(sr: &Path) -> PathBuf {
        let r = sr.join("lib/rustlib/src/rust");
        fs::create_dir_all(r.join("library/core")).unwrap();
        fs::create_dir_all(r.join("library/alloc")).unwrap();
        fs::write(r.join("Cargo.lock"), b"lock").unwrap();
        fs::write(r.join("library/core/Cargo.toml"), b"core").unwrap();
        fs::write(r.join("library/alloc/Cargo.toml"), b"alloc").unwrap();
        r
    }

    #[test]
    fn rust_src_digest_ignores_git_tracks_edits_and_guards_symlinks() {
        let tmp = tempfile::tempdir().unwrap();
        let (sr, bk) = (tmp.path().join("sr"), tmp.path().join("bk"));
        let (r, br) = (mk_rust_src(&sr), mk_rust_src(&bk));
        fs::write(br.join("bk.txt"), b"b").unwrap();

        let d0 = compute_rust_src_digest(&sr, None).unwrap();
        fs::create_dir_all(r.join(".git")).unwrap();
        fs::write(r.join(".git/HEAD"), b"ref").unwrap();
        assert_eq!(compute_rust_src_digest(&sr, None).unwrap(), d0);

        let f = r.join("library/core/a.rs");
        fs::write(&f, b"v1").unwrap();
        let d1 = compute_rust_src_digest(&sr, None).unwrap();
        fs::write(&f, b"v2").unwrap();
        let d2 = compute_rust_src_digest(&sr, None).unwrap();
        fs::rename(&f, r.join("library/core/b.rs")).unwrap();
        let d3 = compute_rust_src_digest(&sr, None).unwrap();
        assert!(d0 != d1 && d1 != d2 && d2 != d3);

        symlink(r.join("Cargo.lock"), r.join("in_root")).unwrap();
        symlink(br.join("bk.txt"), r.join("in_bk")).unwrap();
        assert!(compute_rust_src_digest(&sr, Some(&bk)).is_ok());
        fs::remove_file(r.join("in_bk")).unwrap();

        let out = tmp.path().join("outside");
        fs::write(&out, b"x").unwrap();
        symlink(&out, r.join("esc")).unwrap();
        let e = compute_rust_src_digest(&sr, Some(&bk)).unwrap_err();
        assert!(e.contains("escapes canonical `rust-src` root"), "{e}");
        fs::remove_file(r.join("esc")).unwrap();

        symlink(&r, r.join("loop")).unwrap();
        let c = compute_rust_src_digest(&sr, None).unwrap_err();
        assert!(c.contains("`rust-src` symlink directory cycle"), "{c}");
    }

    #[test]
    fn built_miri_sysroot_digest_rejects_symlinks_empty_and_missing_target() {
        let tmp = tempfile::tempdir().unwrap();
        let sr = tmp.path().join("miri");
        let tgt = "x86_64-unknown-linux-gnu";
        let lib = sr.join("lib/rustlib").join(tgt).join("lib");
        let other = sr.join("lib/rustlib/other/lib");
        fs::create_dir_all(&lib).unwrap();
        fs::create_dir_all(&other).unwrap();
        fs::write(other.join("libcore.rlib"), b"x").unwrap();
        let note = lib.join("note.txt");
        fs::write(&note, b"ok").unwrap();
        let m = compute_built_miri_sysroot_digest(&sr, tgt).unwrap_err();
        assert!(m.contains("missing non-empty"), "{m}");
        fs::remove_dir_all(sr.join("lib/rustlib/other")).unwrap();

        let rlib = lib.join("libcore.rlib");
        fs::write(&rlib, b"").unwrap();
        let emp = compute_built_miri_sysroot_digest(&sr, tgt).unwrap_err();
        assert!(emp.contains("empty compiled Miri sysroot artifact"), "{emp}");

        fs::write(&rlib, b"nonempty").unwrap();
        let (cnt, d) = compute_built_miri_sysroot_digest(&sr, tgt).unwrap();
        assert_eq!((cnt, d.len()), (2, 64));

        symlink(&note, lib.join("sym")).unwrap();
        let s = compute_built_miri_sysroot_digest(&sr, tgt).unwrap_err();
        assert!(s.contains("unexpected symlink in built Miri sysroot"), "{s}");
    }
}
