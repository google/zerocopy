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
