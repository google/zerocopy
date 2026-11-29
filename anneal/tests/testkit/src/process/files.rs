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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn path_utf8_and_single_component_validation() {
        assert_eq!(path_utf8(Path::new("dir/file"), "slot").expect("utf8"), "dir/file");
        #[cfg(unix)]
        {
            use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
            let err =
                path_utf8(Path::new(OsStr::from_bytes(b"/tmp/bad-\xff")), "slot").unwrap_err();
            assert!(err.contains("slot path is not valid UTF-8:"), "{err}");
        }

        validate_single_component("case_a", "slot").expect("valid component");
        for bad in ["", ".", "..", "/a", "a/b", "a/"] {
            let err = validate_single_component(bad, "slot").unwrap_err();
            assert!(err.contains("expected a single normal slot"), "{bad:?}: {err}");
        }
    }

    #[test]
    fn reject_symlink_components_allows_missing_and_non_dir_rejects_links() {
        let tmp = tempfile::tempdir().expect("tempdir");
        reject_symlink_components(tmp.path()).expect("existing dir");
        reject_symlink_components(&tmp.path().join("missing/child")).expect("missing child");
        let reg = tmp.path().join("regular");
        fs::write(&reg, b"x").expect("write reg");
        reject_symlink_components(&reg.join("child")).expect("child under regular file");

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let sub = tmp.path().join("sub");
            fs::create_dir_all(&sub).expect("mkdir");
            let dangling = tmp.path().join("dangling");
            let dir_link = tmp.path().join("dir_link");
            symlink(tmp.path().join("nope"), &dangling).expect("dangling symlink");
            symlink(&sub, &dir_link).expect("dir symlink");
            for p in [dangling, dir_link.join("leaf")] {
                let err = reject_symlink_components(&p).unwrap_err();
                assert!(err.contains("symlink is not an owned fixture destination:"), "{err}");
            }
        }
    }

    #[test]
    fn write_regular_file_and_write_json_enforce_safety_and_atomicity() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let root_err = write_regular_file(Path::new("/"), b"x").unwrap_err();
        assert!(root_err.contains("destination has no parent directory"), "{root_err}");
        assert!(write_regular_file(Path::new(""), b"x").is_err());

        let fresh = tmp.path().join("fresh.txt");
        write_regular_file(&fresh, b"hello").expect("create fresh");
        assert_eq!(fs::read(&fresh).expect("read fresh"), b"hello");

        let target = tmp.path().join("target.txt");
        let hardlink = tmp.path().join("hardlink.txt");
        fs::write(&target, b"old").expect("write target");
        fs::hard_link(&target, &hardlink).expect("hard_link");
        write_regular_file(&target, b"new").expect("replace hardlink");
        assert_eq!(fs::read(&target).expect("read target"), b"new");
        assert_eq!(fs::read(&hardlink).expect("read hardlink"), b"old");

        #[cfg(unix)]
        {
            use std::os::unix::fs::{PermissionsExt, symlink};
            for mode in [0o755, 0o600] {
                fs::set_permissions(&target, fs::Permissions::from_mode(mode)).expect("chmod");
                write_regular_file(&target, b"perm").expect("preserve perms");
                assert_eq!(fs::metadata(&target).expect("meta").permissions().mode() & 0o777, mode);
            }
            let link = tmp.path().join("sym.json");
            symlink(&target, &link).expect("symlink");
            assert!(write_regular_file(&link, b"x").unwrap_err().contains("symlink"));
            assert!(
                write_json(&link, &serde_json::json!({"a": 1})).unwrap_err().contains("symlink")
            );
        }

        let jp = tmp.path().join("out.json");
        let val = serde_json::json!({"ok": 1});
        write_json(&jp, &val).expect("write_json");
        let text = fs::read_to_string(&jp).expect("read json");
        assert!(text.contains('\n'), "expected pretty JSON: {text}");
        assert_eq!(serde_json::from_str::<Value>(&text).expect("parse"), val);
    }
}
