// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Workspace root, corpus manifest, and differential cache root resolution.

use std::{
    env, fs,
    path::{Path, PathBuf},
};

use anneal_testkit::ToolchainEnv;

use super::DEFAULT_CORPUS_MANIFEST_REL;

/// Locate the `anneal/` workspace root from either the manifest path or crate
/// location.
pub fn find_anneal_root(manifest_path: &Path) -> Result<PathBuf, String> {
    if let Ok(canon) = std::fs::canonicalize(manifest_path) {
        let mut cur = canon.parent();
        while let Some(dir) = cur {
            if dir.join("Cargo.toml").is_file() && dir.join("trusted/lean/lean-toolchain").is_file()
            {
                return Ok(dir.to_path_buf());
            }
            cur = dir.parent();
        }
    }
    ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))
}

/// Resolve the default Stage-1 Profile v1 corpus manifest path.
pub fn default_manifest_path() -> Result<PathBuf, String> {
    let root = ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))?;
    Ok(root.join(DEFAULT_CORPUS_MANIFEST_REL))
}

/// Resolve the differential cache root, honoring explicit `--cache-root`,
/// `ANNEAL_DIFF_CACHE_DIR`, `CARGO_TARGET_DIR`, or a writable in-checkout
/// `target/anneal-diff-cache`, and falling back to a private temporary
/// directory when the checkout is read-only.
pub fn resolve_cache_root(
    anneal_root: &Path,
    explicit: Option<&Path>,
) -> Result<(PathBuf, Option<tempfile::TempDir>), String> {
    let caller_cwd =
        env::current_dir().map_err(|e| format!("resolve current working directory: {e}"))?;
    let validated_tmpdir = crate::mir_eval_runner::validate_optional_existing_dir_env(
        env::var_os("TMPDIR").as_deref(),
        &caller_cwd,
        "TMPDIR",
    )?;
    let in_repo_target = anneal_root.join("target");
    let in_repo_target_clean_dir = fs::symlink_metadata(&in_repo_target)
        .is_ok_and(|m| !m.file_type().is_symlink() && m.is_dir());
    let (raw_cache, label) = if let Some(p) = explicit {
        (p.to_path_buf(), "--cache-root")
    } else if let Some(cd) = env::var_os("ANNEAL_DIFF_CACHE_DIR").filter(|v| !v.is_empty()) {
        (PathBuf::from(cd), "ANNEAL_DIFF_CACHE_DIR")
    } else if let Some(td) = env::var_os("CARGO_TARGET_DIR").filter(|v| !v.is_empty()) {
        (PathBuf::from(td).join("anneal-diff-cache"), "CARGO_TARGET_DIR")
    } else if in_repo_target_clean_dir && tempfile::tempfile_in(&in_repo_target).is_ok() {
        (in_repo_target.join("anneal-diff-cache"), "anneal target cache")
    } else {
        let private_tmp = crate::mir_eval_runner::build_temp_dir(
            "anneal-diff-cache-",
            validated_tmpdir.as_deref(),
        )?;
        let path =
            crate::mir_eval_runner::validate_dir_path_no_symlinks(private_tmp.path(), &caller_cwd)?;
        return Ok((path, Some(private_tmp)));
    };
    let abs_cache = crate::mir_eval_runner::validate_dir_or_uncreated_path_no_symlinks(
        &raw_cache,
        &caller_cwd,
        label,
    )?;
    Ok((abs_cache, None))
}

pub(super) fn format_report_manifest_path(anneal_root: &Path, manifest_path: &Path) -> String {
    if let Ok(rel) = manifest_path.strip_prefix(anneal_root) {
        return rel.to_string_lossy().into_owned();
    }
    manifest_path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "manifest.toml".to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn find_anneal_root_walks_up_for_regular_files_and_falls_back() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("synth_anneal");
        let mid_only_toml = root.join("mid_toml");
        let mid_dir_toml = root.join("mid_dir_toml");
        let leaf = mid_dir_toml.join("nested/corpus.toml");

        fs::create_dir_all(root.join("trusted/lean")).unwrap();
        fs::write(root.join("Cargo.toml"), "[workspace]\n").unwrap();
        fs::write(root.join("trusted/lean/lean-toolchain"), "leanprover/lean4:v4.34.1\n").unwrap();

        // Skip ancestors missing `trusted/lean/lean-toolchain`.
        fs::create_dir_all(&mid_only_toml).unwrap();
        fs::write(mid_only_toml.join("Cargo.toml"), "[package]\n").unwrap();
        assert_eq!(find_anneal_root(&mid_only_toml).unwrap(), fs::canonicalize(&root).unwrap());

        // Intermediate directory where `Cargo.toml` is a directory (not a file)
        // must not stop the walk even when `lean-toolchain` is present.
        fs::create_dir_all(mid_dir_toml.join("Cargo.toml")).unwrap();
        fs::create_dir_all(mid_dir_toml.join("trusted/lean")).unwrap();
        fs::write(mid_dir_toml.join("trusted/lean/lean-toolchain"), "leanprover/lean4:v4.34.1\n")
            .unwrap();
        fs::create_dir_all(leaf.parent().unwrap()).unwrap();
        fs::write(&leaf, "title = \"x\"\n").unwrap();
        assert_eq!(find_anneal_root(&leaf).unwrap(), fs::canonicalize(&root).unwrap());

        // Fall back when canonicalization fails.
        let missing = tmp.path().join("does_not_exist/corpus.toml");
        let expected_fallback =
            ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR"))).unwrap();
        assert_eq!(find_anneal_root(&missing).unwrap(), expected_fallback);
    }

    #[test]
    fn default_manifest_path_and_report_formatting_cover_all_branches() {
        let manifest = default_manifest_path().unwrap();
        assert!(
            manifest.ends_with(DEFAULT_CORPUS_MANIFEST_REL),
            "expected suffix {DEFAULT_CORPUS_MANIFEST_REL}, got {}",
            manifest.display()
        );
        assert!(manifest.is_file(), "missing default manifest at {}", manifest.display());

        let root = Path::new("/repo/anneal");
        assert_eq!(
            format_report_manifest_path(root, Path::new("/repo/anneal/tests/corpus/a.toml")),
            "tests/corpus/a.toml"
        );
        assert_eq!(
            format_report_manifest_path(root, Path::new("/outside/dir/custom.toml")),
            "custom.toml"
        );
        assert_eq!(format_report_manifest_path(root, Path::new("/")), "manifest.toml");
    }

    #[test]
    fn resolve_cache_root_honors_explicit_dir_and_rejects_symlinks() {
        let tmp = tempfile::tempdir().unwrap();
        let anneal_root = tmp.path().join("anneal");
        fs::create_dir_all(&anneal_root).unwrap();

        let explicit_dir = tmp.path().join("explicit-cache");
        fs::create_dir_all(&explicit_dir).unwrap();
        let (resolved, guard) = resolve_cache_root(&anneal_root, Some(&explicit_dir)).unwrap();
        assert!(guard.is_none());
        assert_eq!(resolved, fs::canonicalize(&explicit_dir).unwrap());

        let uncreated_dir = tmp.path().join("fresh-cache");
        let (resolved_new, guard_new) =
            resolve_cache_root(&anneal_root, Some(&uncreated_dir)).unwrap();
        assert!(guard_new.is_none());
        assert!(resolved_new.ends_with("fresh-cache"));

        #[cfg(unix)]
        {
            let link_path = tmp.path().join("cache-symlink");
            std::os::unix::fs::symlink(&explicit_dir, &link_path).unwrap();
            let err = resolve_cache_root(&anneal_root, Some(&link_path)).unwrap_err();
            assert!(err.contains("symlink"), "expected symlink error, got: {err}");
        }
    }
}
