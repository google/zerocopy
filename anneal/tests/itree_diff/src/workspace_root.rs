// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Anneal workspace root resolution helpers.

use std::{
    env,
    ffi::OsStr,
    path::{Path, PathBuf},
};

fn validate_anneal_root_candidate(candidate: &Path) -> Option<PathBuf> {
    for probe in [candidate.to_path_buf(), candidate.join("anneal")] {
        if probe.join("Cargo.toml").is_file()
            && probe.join("trusted/lean/lean-toolchain").is_file()
            && let Ok(canon) = probe.canonicalize()
        {
            return Some(canon);
        }
    }
    None
}

/// Resolve the `anneal/` workspace root from an explicit `--anneal-root` path,
/// `ANNEAL_ROOT` environment override, current working directory ancestors (for
/// relocated binaries running inside another checkout), or compile-time
/// `CARGO_MANIFEST_DIR` fallback.
pub fn resolve_anneal_root_with_env(
    explicit: Option<&Path>,
    env_root: Option<&OsStr>,
    cwd: Option<&Path>,
) -> Result<PathBuf, String> {
    if let Some(path) = explicit {
        return validate_anneal_root_candidate(path).ok_or_else(|| {
            format!(
                "--anneal-root {} does not contain anneal Cargo.toml and trusted/lean/lean-toolchain",
                path.display()
            )
        });
    }
    if let Some(raw) = env_root.filter(|v| !v.is_empty()) {
        let path = Path::new(raw);
        return validate_anneal_root_candidate(path).ok_or_else(|| {
            format!(
                "ANNEAL_ROOT={} does not contain anneal Cargo.toml and trusted/lean/lean-toolchain",
                path.display()
            )
        });
    }
    if let Some(dir) = cwd {
        for ancestor in dir.ancestors() {
            if let Some(found) = validate_anneal_root_candidate(ancestor) {
                return Ok(found);
            }
        }
    }
    if let Ok(manifest_root) =
        anneal_testkit::ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))
    {
        return Ok(manifest_root);
    }
    Err(format!(
        "neither current working directory nor manifest root ({}) resolves an Anneal workspace root; pass --anneal-root or set ANNEAL_ROOT",
        env!("CARGO_MANIFEST_DIR")
    ))
}

/// Resolve the `anneal/` workspace root using process environment and CWD.
pub fn resolve_anneal_root(explicit: Option<&Path>) -> Result<PathBuf, String> {
    let env_root = env::var_os("ANNEAL_ROOT");
    let cwd = env::current_dir().ok();
    resolve_anneal_root_with_env(explicit, env_root.as_deref(), cwd.as_deref())
}

/// Resolve the `anneal/` workspace root from this crate's compile-time
/// `CARGO_MANIFEST_DIR` so test suites always evaluate the checkout under test
/// (use [`resolve_anneal_root`] for CLI `--anneal-root` / `ANNEAL_ROOT` / CWD
/// precedence).
pub fn workspace_anneal_root() -> Result<PathBuf, String> {
    anneal_testkit::ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;

    fn make_anneal_root(root: &Path) -> PathBuf {
        fs::create_dir_all(root.join("trusted/lean")).unwrap();
        fs::write(root.join("Cargo.toml"), "[workspace]\n").unwrap();
        fs::write(root.join("trusted/lean/lean-toolchain"), "leanprover/lean4:v4.35.0\n").unwrap();
        root.canonicalize().unwrap()
    }

    #[test]
    fn validate_candidate_accepts_direct_and_subdir_and_rejects_dirs() {
        let tmp = tempfile::tempdir().unwrap();
        let direct = tmp.path().join("direct");
        let direct_canon = make_anneal_root(&direct);
        assert_eq!(validate_anneal_root_candidate(&direct), Some(direct_canon.clone()));

        let repo = tmp.path().join("repo");
        let repo_anneal = make_anneal_root(&repo.join("anneal"));
        assert_eq!(validate_anneal_root_candidate(&repo), Some(repo_anneal));

        #[cfg(unix)]
        {
            let link = tmp.path().join("direct_link");
            std::os::unix::fs::symlink(&direct, &link).unwrap();
            assert_eq!(validate_anneal_root_candidate(&link), Some(direct_canon));
        }

        let dir_cargo = tmp.path().join("dir_cargo");
        fs::create_dir_all(dir_cargo.join("Cargo.toml")).unwrap();
        fs::create_dir_all(dir_cargo.join("trusted/lean")).unwrap();
        fs::write(dir_cargo.join("trusted/lean/lean-toolchain"), "x\n").unwrap();
        assert_eq!(validate_anneal_root_candidate(&dir_cargo), None);

        let dir_tc = tmp.path().join("dir_tc");
        fs::create_dir_all(dir_tc.join("trusted/lean/lean-toolchain")).unwrap();
        fs::write(dir_tc.join("Cargo.toml"), "[workspace]\n").unwrap();
        assert_eq!(validate_anneal_root_candidate(&dir_tc), None);

        let missing_tc = tmp.path().join("missing_tc");
        fs::create_dir_all(&missing_tc).unwrap();
        fs::write(missing_tc.join("Cargo.toml"), "[workspace]\n").unwrap();
        assert_eq!(validate_anneal_root_candidate(&missing_tc), None);
    }

    #[test]
    fn resolve_enforces_precedence_and_fail_closed_errors() {
        let tmp = tempfile::tempdir().unwrap();
        let exp = tmp.path().join("exp");
        let env_dir = tmp.path().join("env_dir");
        let cwd_dir = tmp.path().join("cwd_dir");
        let bad = tmp.path().join("bad");
        fs::create_dir_all(&bad).unwrap();
        let exp_canon = make_anneal_root(&exp);
        let env_canon = make_anneal_root(&env_dir.join("anneal"));
        let cwd_canon = make_anneal_root(&cwd_dir.join("anneal"));

        let got =
            resolve_anneal_root_with_env(Some(&exp), Some(env_dir.as_os_str()), Some(&cwd_dir))
                .unwrap();
        assert_eq!(got, exp_canon);

        let err =
            resolve_anneal_root_with_env(Some(&bad), Some(env_dir.as_os_str()), Some(&cwd_dir))
                .unwrap_err();
        assert!(err.starts_with("--anneal-root "), "{err}");
        assert!(err.contains("does not contain anneal Cargo.toml"), "{err}");

        let got =
            resolve_anneal_root_with_env(None, Some(env_dir.as_os_str()), Some(&cwd_dir)).unwrap();
        assert_eq!(got, env_canon);

        let err =
            resolve_anneal_root_with_env(None, Some(bad.as_os_str()), Some(&cwd_dir)).unwrap_err();
        assert!(err.starts_with("ANNEAL_ROOT="), "{err}");
        assert!(err.contains("does not contain anneal Cargo.toml"), "{err}");

        let got = resolve_anneal_root_with_env(None, Some(OsStr::new("")), Some(&cwd_dir)).unwrap();
        assert_eq!(got, cwd_canon);

        assert_eq!(resolve_anneal_root(Some(&exp)).unwrap(), exp_canon);
        let err = resolve_anneal_root(Some(&bad)).unwrap_err();
        assert!(err.starts_with("--anneal-root "), "{err}");
    }

    #[test]
    fn resolve_walks_cwd_ancestors_and_falls_back_to_manifest_dir() {
        let tmp = tempfile::tempdir().unwrap();
        let outer = tmp.path().join("outer");
        let _outer_anneal = make_anneal_root(&outer.join("anneal"));
        let inner = outer.join("sub/inner");
        let inner_anneal = make_anneal_root(&inner.join("anneal"));
        let deep = inner.join("crate/src");
        fs::create_dir_all(&deep).unwrap();

        let found_nested = resolve_anneal_root_with_env(None, None, Some(&deep)).unwrap();
        assert_eq!(found_nested, inner_anneal);

        let ws = workspace_anneal_root().unwrap();
        assert!(ws.join("Cargo.toml").is_file(), "{}", ws.display());
        assert!(ws.join("trusted/lean/lean-toolchain").is_file(), "{}", ws.display());

        let outside = tmp.path().join("outside");
        fs::create_dir_all(&outside).unwrap();
        assert_eq!(resolve_anneal_root_with_env(None, None, None).unwrap(), ws);
        assert_eq!(
            resolve_anneal_root_with_env(None, Some(OsStr::new("")), Some(&outside)).unwrap(),
            ws
        );
    }
}
