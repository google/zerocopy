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

    fn mk_valid_root(root: &Path) {
        fs::create_dir_all(root.join("trusted/lean")).unwrap();
        fs::write(root.join("Cargo.toml"), "[package]\n").unwrap();
        fs::write(root.join("trusted/lean/lean-toolchain"), "lean\n").unwrap();
    }

    #[test]
    fn validate_candidate_checks_direct_nested_and_file_kinds() {
        let dir = tempfile::tempdir().unwrap();
        let direct = dir.path().join("direct");
        mk_valid_root(&direct);
        assert_eq!(validate_anneal_root_candidate(&direct), Some(direct.canonicalize().unwrap()));

        let parent = dir.path().join("checkout");
        let nested = parent.join("anneal");
        mk_valid_root(&nested);
        assert_eq!(validate_anneal_root_candidate(&parent), Some(nested.canonicalize().unwrap()));

        let no_cargo = dir.path().join("no_cargo");
        fs::create_dir_all(no_cargo.join("trusted/lean")).unwrap();
        fs::write(no_cargo.join("trusted/lean/lean-toolchain"), "lean\n").unwrap();
        assert_eq!(validate_anneal_root_candidate(&no_cargo), None);

        let no_tc = dir.path().join("no_tc");
        fs::create_dir_all(&no_tc).unwrap();
        fs::write(no_tc.join("Cargo.toml"), "").unwrap();
        assert_eq!(validate_anneal_root_candidate(&no_tc), None);

        let dir_cargo = dir.path().join("dir_cargo");
        fs::create_dir_all(dir_cargo.join("Cargo.toml")).unwrap();
        fs::create_dir_all(dir_cargo.join("trusted/lean")).unwrap();
        fs::write(dir_cargo.join("trusted/lean/lean-toolchain"), "lean\n").unwrap();
        assert_eq!(validate_anneal_root_candidate(&dir_cargo), None);

        let dir_tc = dir.path().join("dir_tc");
        fs::create_dir_all(dir_tc.join("trusted/lean/lean-toolchain")).unwrap();
        fs::write(dir_tc.join("Cargo.toml"), "").unwrap();
        assert_eq!(validate_anneal_root_candidate(&dir_tc), None);
    }

    #[test]
    fn resolve_precedence_empty_env_ancestors_and_manifest_fallback() {
        let dir = tempfile::tempdir().unwrap();
        let (exp, env_d, cwd_d, bad) = (
            dir.path().join("exp"),
            dir.path().join("env"),
            dir.path().join("cwd"),
            dir.path().join("bad"),
        );
        mk_valid_root(&exp);
        mk_valid_root(&env_d);
        mk_valid_root(&cwd_d);
        fs::create_dir_all(&bad).unwrap();

        // Explicit wins over valid env and cwd; invalid fails closed.
        assert_eq!(
            resolve_anneal_root_with_env(Some(&exp), Some(env_d.as_os_str()), Some(&cwd_d),)
                .unwrap(),
            exp.canonicalize().unwrap()
        );
        let err_exp =
            resolve_anneal_root_with_env(Some(&bad), Some(env_d.as_os_str()), Some(&cwd_d))
                .unwrap_err();
        assert!(
            err_exp.contains("--anneal-root")
                && err_exp
                    .contains("does not contain anneal Cargo.toml and trusted/lean/lean-toolchain"),
            "{err_exp}"
        );

        // Non-empty ANNEAL_ROOT wins over cwd and fails closed when invalid.
        assert_eq!(
            resolve_anneal_root_with_env(None, Some(env_d.as_os_str()), Some(&cwd_d)).unwrap(),
            env_d.canonicalize().unwrap()
        );
        let err_env =
            resolve_anneal_root_with_env(None, Some(bad.as_os_str()), Some(&cwd_d)).unwrap_err();
        assert!(
            err_env.contains("ANNEAL_ROOT=")
                && err_env
                    .contains("does not contain anneal Cargo.toml and trusted/lean/lean-toolchain"),
            "{err_env}"
        );

        // Empty ANNEAL_ROOT falls through to cwd ancestor walk.
        let deep = cwd_d.join("a/b");
        fs::create_dir_all(&deep).unwrap();
        assert_eq!(
            resolve_anneal_root_with_env(None, Some(OsStr::new("")), Some(&deep)).unwrap(),
            cwd_d.canonicalize().unwrap()
        );

        // Missing/invalid cwd falls back to CARGO_MANIFEST_DIR workspace root.
        let ws_root = workspace_anneal_root().unwrap();
        assert_eq!(ws_root, ws_root.canonicalize().unwrap());
        assert!(ws_root.join("Cargo.toml").is_file());
        assert_eq!(resolve_anneal_root_with_env(None, None, Some(&bad)).unwrap(), ws_root);
        assert_eq!(resolve_anneal_root(Some(&exp)).unwrap(), exp.canonicalize().unwrap());
    }
}
