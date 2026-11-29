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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn miri_probe_error_methods_and_display_cover_both_variants() {
        let unavail = MiriProbeError::Unavailable("missing miri".into());
        assert_eq!(unavail.reason(), "missing miri");
        assert!(!unavail.is_invalid_config());
        assert_eq!(unavail.to_string(), "missing miri");
        assert_eq!(unavail.into_reason(), "missing miri");

        let invalid = MiriProbeError::InvalidConfig("bad sysroot".into());
        assert_eq!(invalid.reason(), "bad sysroot");
        assert!(invalid.is_invalid_config());
        assert_eq!(invalid.to_string(), "bad sysroot");
        assert_eq!(invalid.into_reason(), "bad sysroot");
    }

    #[test]
    fn validate_explicit_miri_sysroot_checks_existence_type_symlinks_and_rustlib() {
        let dir = tempfile::tempdir().unwrap();

        let missing_err = validate_explicit_miri_sysroot(&dir.path().join("missing")).unwrap_err();
        assert!(missing_err.contains("inspect ANNEAL_ITREE_MIRI_SYSROOT"), "{missing_err}");

        let reg_file = dir.path().join("reg_file");
        fs::write(&reg_file, b"x").unwrap();
        let file_err = validate_explicit_miri_sysroot(&reg_file).unwrap_err();
        assert!(file_err.contains("is not a directory"), "{file_err}");

        let empty_dir = dir.path().join("empty_sysroot");
        fs::create_dir(&empty_dir).unwrap();
        let empty_err = validate_explicit_miri_sysroot(&empty_dir).unwrap_err();
        assert!(empty_err.contains("missing `lib/rustlib`"), "{empty_err}");

        let file_rustlib = dir.path().join("file_rustlib");
        fs::create_dir_all(file_rustlib.join("lib")).unwrap();
        fs::write(file_rustlib.join("lib/rustlib"), b"x").unwrap();
        let rustlib_file_err = validate_explicit_miri_sysroot(&file_rustlib).unwrap_err();
        assert!(rustlib_file_err.contains("missing `lib/rustlib`"), "{rustlib_file_err}");

        let valid = dir.path().join("valid_sysroot");
        fs::create_dir_all(valid.join("lib/rustlib")).unwrap();
        #[cfg(unix)]
        {
            let link = dir.path().join("link_sysroot");
            std::os::unix::fs::symlink(&valid, &link).unwrap();
            let link_err = validate_explicit_miri_sysroot(&link).unwrap_err();
            assert!(link_err.contains("must not be a symlink"), "{link_err}");
        }

        let got =
            validate_explicit_miri_sysroot(&dir.path().join("empty_sysroot/../valid_sysroot"))
                .unwrap();
        assert_eq!(got, fs::canonicalize(&valid).unwrap());
    }
}
