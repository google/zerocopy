// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Transitive ELF64 `DT_NEEDED` resolution under `DT_RUNPATH` / `DT_RPATH`.

use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
};

use super::inspect_elf64;
use crate::TestResult;

/// Simulate glibc `elf/dl-load.c` `DT_RUNPATH` / `DT_RPATH` / `DT_NEEDED`
/// transitive dependency resolution for an ELF64 root executable inside a
/// split store (with zero ambient `/lib` fallback).
pub fn resolve_elf64_dependency_closure(root_exe: &Path) -> TestResult<Vec<PathBuf>> {
    let mut loaded_names: BTreeSet<String> = BTreeSet::new();
    let mut loaded_paths: Vec<PathBuf> = Vec::new();
    resolve_recursive(root_exe, &[], &mut loaded_names, &mut loaded_paths)?;
    Ok(loaded_paths)
}

fn expand_origin(raw: &str, obj_path: &Path) -> Vec<PathBuf> {
    let origin = obj_path.parent().unwrap_or_else(|| Path::new("/"));
    raw.split(':')
        .filter(|s| !s.is_empty())
        .map(|entry| {
            let expanded = entry
                .replace("${ORIGIN}", &origin.to_string_lossy())
                .replace("$ORIGIN", &origin.to_string_lossy());
            PathBuf::from(expanded)
        })
        .collect()
}

fn resolve_recursive(
    obj_path: &Path,
    ancestor_rpaths: &[PathBuf],
    loaded_names: &mut BTreeSet<String>,
    loaded_paths: &mut Vec<PathBuf>,
) -> TestResult {
    let info = inspect_elf64(obj_path)?;
    // Per glibc `elf/dl-load.c`: `DT_RPATH` of an object is searched only when
    // that object has `DT_RUNPATH == NULL`; otherwise `DT_RUNPATH` supersedes
    // both its own and ancestor `DT_RPATH` entries for its direct `DT_NEEDED`.
    let has_runpath = info.dt_runpath.is_some();
    let own_runpath = info
        .dt_runpath
        .as_deref()
        .map(|s| expand_origin(s, obj_path))
        .unwrap_or_default();
    let own_rpath = info
        .dt_rpath
        .as_deref()
        .map(|s| expand_origin(s, obj_path))
        .unwrap_or_default();

    let mut search_dirs: Vec<PathBuf> = Vec::new();
    let mut next_ancestor_rpaths: Vec<PathBuf> = Vec::new();
    if !has_runpath {
        search_dirs.extend(own_rpath.iter().cloned());
        search_dirs.extend(ancestor_rpaths.iter().cloned());
        next_ancestor_rpaths.extend(own_rpath);
        next_ancestor_rpaths.extend(ancestor_rpaths.iter().cloned());
    } else {
        search_dirs.extend(own_runpath);
    }

    let mut direct_children = Vec::new();
    for needed in &info.dt_needed {
        if loaded_names.contains(needed) {
            continue;
        }
        let found = search_dirs
            .iter()
            .map(|dir| dir.join(needed))
            .find(|cand| cand.is_file())
            .ok_or_else(|| {
                format!(
                    "ELF loader could not resolve {needed} for {} (search_dirs={search_dirs:?})",
                    obj_path.display()
                )
            })?;
        loaded_names.insert(needed.clone());
        loaded_paths.push(found.clone());
        direct_children.push(found);
    }

    for child in direct_children {
        resolve_recursive(&child, &next_ancestor_rpaths, loaded_names, loaded_paths)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::{
        super::{Elf64Spec, build_elf64_image},
        *,
    };

    fn write_elf(path: &Path, needed: &[&str], runpath: Option<&str>, rpath: Option<&str>) {
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        let spec = Elf64Spec {
            is_shared_object: path.extension().is_some_and(|e| e == "so"),
            pt_interp: None,
            dt_needed: needed.iter().map(|s| (*s).to_string()).collect(),
            dt_runpath: runpath.map(str::to_string),
            dt_rpath: rpath.map(str::to_string),
        };
        fs::write(path, build_elf64_image(&spec)).expect("write elf");
    }

    #[test]
    fn expand_origin_filters_empty_segments_and_expands_both_forms() {
        let obj = Path::new("/tmp/pkg/bin/app");
        assert_eq!(
            expand_origin(":${ORIGIN}/a::$ORIGIN/b:", obj),
            vec![PathBuf::from("/tmp/pkg/bin/a"), PathBuf::from("/tmp/pkg/bin/b")]
        );
    }

    #[test]
    fn resolve_closure_enforces_runpath_precedence_rpath_propagation_and_dedup() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let root_dir = tmp.path();
        let exe_runpath = root_dir.join("runpath/exe");
        write_elf(
            &exe_runpath,
            &["libonly_rpath.so"],
            Some("${ORIGIN}/empty"),
            Some("${ORIGIN}/rpath_only"),
        );
        fs::create_dir_all(root_dir.join("runpath/empty")).expect("mkdir empty");
        write_elf(&root_dir.join("runpath/rpath_only/libonly_rpath.so"), &[], None, None);
        let err = resolve_elf64_dependency_closure(&exe_runpath).unwrap_err();
        assert!(err.contains("ELF loader could not resolve libonly_rpath.so"), "{err}");

        let exe = root_dir.join("exe");
        write_elf(&exe, &["libmid.so", "libshared.so"], None, Some("${ORIGIN}/a"));
        write_elf(
            &root_dir.join("a/libmid.so"),
            &["libshared.so", "libleaf.so"],
            None,
            Some("${ORIGIN}/b"),
        );
        write_elf(&root_dir.join("a/libshared.so"), &[], None, None);
        write_elf(
            &root_dir.join("a/b/libleaf.so"),
            &["libanc_mid.so", "libanc_root.so"],
            None,
            None,
        );
        write_elf(&root_dir.join("a/b/libanc_mid.so"), &[], None, None);
        write_elf(&root_dir.join("a/libanc_root.so"), &[], None, None);

        let closure = resolve_elf64_dependency_closure(&exe).expect("resolve closure");
        assert_eq!(
            closure,
            vec![
                root_dir.join("a/libmid.so"),
                root_dir.join("a/libshared.so"),
                root_dir.join("a/b/libleaf.so"),
                root_dir.join("a/b/libanc_mid.so"),
                root_dir.join("a/libanc_root.so"),
            ]
        );
    }
}
