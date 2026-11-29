// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri availability probing, the prepared `MiriRunner` authority, and
//! explicit Miri sysroot validation.

use super::*;

/// Result of probing the active environment for a runnable Miri authority.
#[derive(Clone, Debug)]
pub enum MiriAvailability {
    Available(MiriRunner),
    Unavailable { reason: String },
    InvalidConfig { reason: String },
}

/// Structured error returned by Miri coordinate resolution and preparation,
/// separating normal Miri absence in trimmed archives (`Unavailable`) from
/// explicit override misconfiguration or toolchain skew (`InvalidConfig`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MiriProbeError {
    Unavailable(String),
    InvalidConfig(String),
}

impl MiriProbeError {
    pub fn reason(&self) -> &str {
        match self {
            Self::Unavailable(r) | Self::InvalidConfig(r) => r,
        }
    }

    pub fn into_reason(self) -> String {
        match self {
            Self::Unavailable(r) | Self::InvalidConfig(r) => r,
        }
    }

    pub fn is_invalid_config(&self) -> bool {
        matches!(self, Self::InvalidConfig(_))
    }
}

impl fmt::Display for MiriProbeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.reason())
    }
}

impl std::error::Error for MiriProbeError {}

/// Prepared Miri binary and target sysroot coordinates.
#[derive(Clone, Debug)]
pub struct MiriRunner {
    pub label: String,
    pub target: String,
    pub miri_bin: PathBuf,
    pub cargo_bin: Option<PathBuf>,
    pub rust_sysroot: PathBuf,
    pub miri_sysroot: PathBuf,
}

#[path = "runner/exec.rs"]
mod exec;
#[path = "runner/prepare.rs"]
mod prepare;

/// Validate an explicit `ANNEAL_ITREE_MIRI_SYSROOT` directory, rejecting
/// symlinked root paths and missing `lib/rustlib` trees while ignoring ambient
/// `MIRI_SYSROOT`.
pub fn validate_explicit_miri_sysroot(path: &Path) -> Result<PathBuf, String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("inspect ANNEAL_ITREE_MIRI_SYSROOT {}: {e}", path.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!("ANNEAL_ITREE_MIRI_SYSROOT must not be a symlink: {}", path.display()));
    }
    if !meta.is_dir() {
        return Err(format!("ANNEAL_ITREE_MIRI_SYSROOT is not a directory: {}", path.display()));
    }
    let canon = fs::canonicalize(path)
        .map_err(|e| format!("canonicalize ANNEAL_ITREE_MIRI_SYSROOT {}: {e}", path.display()))?;
    if !canon.join("lib/rustlib").is_dir() {
        return Err(format!(
            "ANNEAL_ITREE_MIRI_SYSROOT missing `lib/rustlib`: {}",
            canon.display()
        ));
    }
    Ok(canon)
}
