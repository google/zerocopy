// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Path validation and the atomic file writes used for command logs.

use super::*;

pub(super) fn path_utf8<'a>(path: &'a Path, label: &str) -> TestResult<&'a str> {
    path.to_str()
        .ok_or_else(|| format!("{label} path is not valid UTF-8: {}", path.display()))
}

/// Reject any symlink component along `path` (including dangling final links).
pub fn reject_symlink_components(path: &Path) -> TestResult {
    for ancestor in path.ancestors().collect::<Vec<_>>().into_iter().rev() {
        match fs::symlink_metadata(ancestor) {
            Ok(metadata) if metadata.file_type().is_symlink() => {
                return Err(format!(
                    "symlink is not an owned fixture destination: {}",
                    ancestor.display()
                ));
            }
            Ok(_) => {}
            Err(error)
                if matches!(
                    error.kind(),
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                ) => {}
            Err(error) => {
                return Err(format!("inspect {}: {error}", ancestor.display()));
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_single_component(name: &str, label: &str) -> TestResult {
    let mut components = Path::new(name).components();
    if !matches!(
        (components.next(), components.next()),
        (Some(Component::Normal(part)), None) if part == name
    ) {
        return Err(format!("expected a single normal {label}: {name:?}"));
    }
    Ok(())
}

/// Symlink-safe atomic JSON write replacing any existing hard-linked inode.
pub fn write_json(path: &Path, value: &Value) -> TestResult {
    reject_symlink_components(path)?;
    let bytes = serde_json::to_vec_pretty(value)
        .map_err(|error| format!("serialize {}: {error}", path.display()))?;
    write_regular_file(path, &bytes)
}

/// Symlink-safe atomic regular-file write preserving existing Unix permissions
/// and replacing any hard-linked destination inode.
pub fn write_regular_file(path: &Path, bytes: &[u8]) -> TestResult {
    use std::io::Write;
    reject_symlink_components(path)?;
    let parent = path
        .parent()
        .ok_or_else(|| format!("destination has no parent directory: {path:?}"))?;
    let permissions = match fs::metadata(path) {
        Ok(metadata) => metadata.is_file().then(|| metadata.permissions()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => return Err(format!("inspect {}: {error}", path.display())),
    };
    let mut temporary = tempfile::NamedTempFile::new_in(parent)
        .map_err(|error| format!("stage {}: {error}", path.display()))?;
    temporary
        .write_all(bytes)
        .map_err(|error| format!("write {}: {error}", path.display()))?;
    if let Some(permissions) = permissions {
        temporary
            .as_file()
            .set_permissions(permissions)
            .map_err(|error| format!("set permissions {}: {error}", path.display()))?;
    }
    temporary
        .persist(path)
        .map_err(|error| format!("replace {}: {error}", path.display()))?;
    Ok(())
}
