// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Symlink-safe case path validation, staging copies, and evidence export.

use super::*;

pub(super) fn owned_path(root: &Path, relative: &Path) -> TestResult<PathBuf> {
    if relative.as_os_str().is_empty()
        || !relative.components().all(|part| matches!(part, Component::Normal(_)))
    {
        return Err(format!("expected a case-relative path: {}", relative.display()));
    }
    let path = root.join(relative);
    reject_symlink_components(&path)?;
    Ok(path)
}

pub(super) fn validate_case_name(name: &str) -> TestResult {
    let mut components = Path::new(name).components();
    if !matches!(
        (components.next(), components.next()),
        (Some(Component::Normal(part)), None) if part == name
    ) {
        return Err(format!("expected a case name consisting of one filename: {name:?}"));
    }
    Ok(())
}

pub(super) fn export_evidence(source: &Path, destination: &Path) -> TestResult {
    let source = fs::canonicalize(source)
        .map_err(|error| format!("resolve {}: {error}", source.display()))?;
    let destination = resolve_destination(destination)?;
    if destination.starts_with(&source) || source.starts_with(&destination) {
        return Err("evidence export must be disjoint from the retained run".into());
    }
    // Existing export roots are supported: copied entries below replace files
    // with fresh inodes so outside hard-link aliases stay unchanged. Tighten
    // only this resolved directory; file chmod could affect outside aliases,
    // and existing diagnostics-parent permissions belong to the caller.
    let mut builder = fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder
        .create(&destination)
        .map_err(|error| format!("create {}: {error}", destination.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&destination, fs::Permissions::from_mode(0o700))
            .map_err(|error| format!("restrict {}: {error}", destination.display()))?;
    }
    for entry in
        fs::read_dir(&source).map_err(|error| format!("list {}: {error}", source.display()))?
    {
        let entry = entry.map_err(|error| format!("read evidence entry: {error}"))?;
        // Toolchains can be several GiB; retain the owned installation in the
        // original run while exporting its identity and command logs.
        if entry.file_name() != "installation" {
            copy_regular_tree(&entry.path(), &destination.join(entry.file_name()))?;
        }
    }
    Ok(())
}

// Resolve existing ancestors before appending missing directories so aliases
// followed by `..` are caught before creating any destination directory.
fn resolve_destination(path: &Path) -> TestResult<PathBuf> {
    let absolute = std::path::absolute(path)
        .map_err(|error| format!("resolve {}: {error}", path.display()))?;
    let mut resolved = PathBuf::new();
    for component in absolute.components() {
        match component {
            Component::CurDir => continue,
            Component::ParentDir => {
                resolved.pop();
            }
            other => resolved.push(other),
        }
        match fs::canonicalize(&resolved) {
            Ok(path) => resolved = path,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => {
                return Err(format!("resolve {}: {error}", resolved.display()));
            }
        }
    }
    Ok(resolved)
}

pub(super) fn copy_regular_tree(source: &Path, destination: &Path) -> TestResult {
    let metadata = fs::symlink_metadata(source)
        .map_err(|error| format!("inspect {}: {error}", source.display()))?;
    if !metadata.is_file() && !metadata.is_dir() {
        return Err(format!("expected regular fixture file or directory: {}", source.display()));
    }
    reject_symlink_components(destination)?;
    let resolved_source = fs::canonicalize(source)
        .map_err(|error| format!("resolve {}: {error}", source.display()))?;
    let destination = resolve_destination(destination)?;
    if destination.starts_with(&resolved_source) || resolved_source.starts_with(&destination) {
        return Err("fixture copy source and destination must be disjoint".into());
    }
    copy_regular_tree_contents(source, &destination)
}

fn copy_regular_tree_contents(source: &Path, destination: &Path) -> TestResult {
    reject_symlink_components(destination)?;
    let metadata = fs::symlink_metadata(source)
        .map_err(|error| format!("inspect {}: {error}", source.display()))?;
    if metadata.is_file() {
        fs::create_dir_all(destination.parent().unwrap())
            .map_err(|error| format!("create copy parent: {error}"))?;
        // Replace existing regular entries with a fresh inode so outside hard
        // links are never mutated while preserving source file permissions.
        let temporary = tempfile::NamedTempFile::new_in(destination.parent().unwrap())
            .map_err(|error| format!("stage {}: {error}", destination.display()))?;
        fs::copy(source, temporary.path()).map_err(|error| {
            format!("copy {} to {}: {error}", source.display(), destination.display())
        })?;
        temporary
            .persist(destination)
            .map_err(|error| format!("replace {}: {error}", destination.display()))?;
    } else if metadata.is_dir() {
        fs::create_dir_all(destination)
            .map_err(|error| format!("create {}: {error}", destination.display()))?;
        let mut entries = fs::read_dir(source)
            .map_err(|error| format!("list {}: {error}", source.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|error| format!("read entry in {}: {error}", source.display()))?;
        entries.sort_by_key(|entry| entry.file_name());
        for entry in entries {
            copy_regular_tree_contents(&entry.path(), &destination.join(entry.file_name()))?;
        }
    } else {
        return Err(format!("expected regular fixture file or directory: {}", source.display()));
    }
    Ok(())
}

#[cfg(all(test, unix))]
mod tests {
    use std::os::unix::fs::{PermissionsExt, symlink};

    use super::*;

    #[test]
    fn owned_path_and_validate_case_name_reject_unsafe_inputs() {
        let dir = tempfile::tempdir().unwrap();
        assert_eq!(owned_path(dir.path(), Path::new("a/b")).unwrap(), dir.path().join("a/b"));
        for bad in ["", ".", "..", "a/../b", "/a"] {
            assert!(owned_path(dir.path(), Path::new(bad)).is_err(), "{bad:?}");
        }
        let link = dir.path().join("link");
        symlink(dir.path(), &link).unwrap();
        assert!(owned_path(dir.path(), Path::new("link/file")).is_err());

        assert!(validate_case_name("case_1").is_ok());
        for bad in ["", ".", "..", "/a", "a/b", "a/"] {
            assert!(validate_case_name(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn copy_regular_tree_checks_disjoint_symlinks_and_hardlinks() {
        let dir = tempfile::tempdir().unwrap();
        let src_dir = dir.path().join("src");
        let sub = src_dir.join("sub");
        fs::create_dir_all(&sub).unwrap();
        let src_file = sub.join("f.txt");
        fs::write(&src_file, "new").unwrap();

        // Overlapping source/destination directly and via symlink + `..`.
        assert!(copy_regular_tree(&src_dir, &sub).is_err());
        assert!(copy_regular_tree(&sub, &src_dir).is_err());
        let src_link = dir.path().join("src_link");
        symlink(&src_dir, &src_link).unwrap();
        let other = dir.path().join("other");
        fs::create_dir_all(&other).unwrap();
        let alias = other.join("alias");
        symlink(&src_dir, &alias).unwrap();
        let aliased_out = alias.join("../src/out");
        assert_eq!(
            resolve_destination(&aliased_out).unwrap(),
            src_dir.canonicalize().unwrap().join("out")
        );
        assert!(export_evidence(&src_dir, &aliased_out).unwrap_err().contains("disjoint"));

        // Reject symlink source (direct, broken, and nested) and symlink dest.
        let broken = dir.path().join("broken");
        symlink(dir.path().join("missing"), &broken).unwrap();
        assert!(
            copy_regular_tree(&broken, &dir.path().join("d0"))
                .unwrap_err()
                .contains("expected regular fixture")
        );
        assert!(copy_regular_tree(&src_link, &dir.path().join("d1")).is_err());
        let nested_src = dir.path().join("nested_src");
        fs::create_dir_all(&nested_src).unwrap();
        symlink(&src_file, nested_src.join("bad_link")).unwrap();
        assert!(copy_regular_tree(&nested_src, &dir.path().join("d2")).is_err());
        assert!(copy_regular_tree(&src_file, &src_link.join("x")).is_err());

        // Replacing hard-linked destination preserves outside alias inode.
        let outside = dir.path().join("outside.txt");
        let dst_file = dir.path().join("dst.txt");
        fs::write(&outside, "old").unwrap();
        fs::hard_link(&outside, &dst_file).unwrap();
        copy_regular_tree(&src_file, &dst_file).unwrap();
        assert_eq!(fs::read_to_string(&dst_file).unwrap(), "new");
        assert_eq!(fs::read_to_string(&outside).unwrap(), "old");

        // Recursive directory copy preserves subtrees.
        let dst_dir = dir.path().join("dst_dir");
        copy_regular_tree(&src_dir, &dst_dir).unwrap();
        assert_eq!(fs::read_to_string(dst_dir.join("sub/f.txt")).unwrap(), "new");
    }

    #[test]
    fn export_evidence_skips_installation_enforces_0700_and_disjoint() {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("run");
        fs::create_dir_all(src.join("installation/bin")).unwrap();
        fs::create_dir_all(src.join("logs")).unwrap();
        fs::write(src.join("installation/bin/tool"), "big").unwrap();
        fs::write(src.join("logs/out.log"), "ok").unwrap();
        fs::write(src.join("receipt.json"), "{}").unwrap();

        assert!(export_evidence(&src, &src.join("sub")).is_err());
        assert!(export_evidence(&src.join("logs"), &src).is_err());

        let dst = dir.path().join("export");
        fs::create_dir_all(&dst).unwrap();
        fs::set_permissions(&dst, fs::Permissions::from_mode(0o755)).unwrap();
        export_evidence(&src, &dst).unwrap();
        assert_eq!(fs::metadata(&dst).unwrap().permissions().mode() & 0o777, 0o700);
        assert!(!dst.join("installation").exists());
        assert_eq!(fs::read_to_string(dst.join("logs/out.log")).unwrap(), "ok");
        assert_eq!(fs::read_to_string(dst.join("receipt.json")).unwrap(), "{}");
    }
}
