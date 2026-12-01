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
    resolve_elf64_dependency_closure_in(root_exe, Path::new(""))
}

fn resolve_elf64_dependency_closure_in(root_exe: &Path, cwd: &Path) -> TestResult<Vec<PathBuf>> {
    let mut loaded_names: BTreeSet<String> = BTreeSet::new();
    let mut loaded_paths: Vec<PathBuf> = Vec::new();
    resolve_recursive(root_exe, cwd, &[], &mut loaded_names, &mut loaded_paths)?;
    Ok(loaded_paths)
}

fn expand_origin(raw: &str, obj_path: &Path) -> Vec<PathBuf> {
    // Per glibc `elf/dl-load.c` (`decompose_rpath` / `fillin_rpath`): an empty
    // `DT_RUNPATH`/`DT_RPATH` string is ignored, whereas zero-length elements
    // delimited by `:` (e.g. `::`, leading `:`, or trailing `:`) denote the
    // current working directory.
    if raw.is_empty() {
        return Vec::new();
    }
    let origin = match obj_path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        Some(_) => Path::new("."),
        None => Path::new("/"),
    };
    raw.split(':')
        .map(|entry| {
            if entry.is_empty() {
                PathBuf::from(".")
            } else {
                let expanded = entry
                    .replace("${ORIGIN}", &origin.to_string_lossy())
                    .replace("$ORIGIN", &origin.to_string_lossy());
                PathBuf::from(expanded)
            }
        })
        .collect()
}

fn resolve_recursive(
    obj_path: &Path,
    cwd: &Path,
    ancestor_rpaths: &[PathBuf],
    loaded_names: &mut BTreeSet<String>,
    loaded_paths: &mut Vec<PathBuf>,
) -> TestResult {
    let info = inspect_elf64(obj_path)?;
    // Per glibc `elf/dl-load.c`: `DT_RPATH` of an object is searched only when
    // that object has `DT_RUNPATH == NULL`; otherwise `DT_RUNPATH` supersedes
    // both its own and ancestor `DT_RPATH` entries for its direct `DT_NEEDED`.
    let has_runpath = info.dt_runpath.is_some();
    let own_runpath =
        info.dt_runpath.as_deref().map(|s| expand_origin(s, obj_path)).unwrap_or_default();
    let own_rpath =
        info.dt_rpath.as_deref().map(|s| expand_origin(s, obj_path)).unwrap_or_default();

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
            .map(|dir| {
                let resolved_dir = if !cwd.as_os_str().is_empty() && dir.is_relative() {
                    if dir == Path::new(".") { cwd.to_path_buf() } else { cwd.join(dir) }
                } else {
                    dir.clone()
                };
                resolved_dir.join(needed)
            })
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
        resolve_recursive(&child, cwd, &next_ancestor_rpaths, loaded_names, loaded_paths)?;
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

    fn write_elf(path: &Path, spec: &Elf64Spec) {
        if let Some(p) = path.parent() {
            fs::create_dir_all(p).unwrap();
        }
        fs::write(path, build_elf64_image(spec)).unwrap();
    }

    fn dso(needed: &[&str], runpath: Option<&str>, rpath: Option<&str>) -> Elf64Spec {
        Elf64Spec {
            is_shared_object: true,
            pt_interp: None,
            dt_needed: needed.iter().map(|s| (*s).to_owned()).collect(),
            dt_runpath: runpath.map(str::to_owned),
            dt_rpath: rpath.map(str::to_owned),
        }
    }

    #[test]
    fn origin_expansion_colon_splitting_and_search_order() {
        assert_eq!(
            expand_origin("::/opt/a:$ORIGIN/lib:${ORIGIN}/lib2::", Path::new("/app/bin/exe")),
            vec![
                PathBuf::from("."),
                PathBuf::from("."),
                PathBuf::from("/opt/a"),
                PathBuf::from("/app/bin/lib"),
                PathBuf::from("/app/bin/lib2"),
                PathBuf::from("."),
                PathBuf::from("."),
            ]
        );
        assert_eq!(
            expand_origin("/opt/a::/opt/b", Path::new("/app/bin/exe")),
            vec![PathBuf::from("/opt/a"), PathBuf::from("."), PathBuf::from("/opt/b")]
        );
        assert_eq!(
            expand_origin("::", Path::new("/a/exe")),
            vec![PathBuf::from("."), PathBuf::from("."), PathBuf::from(".")]
        );
        assert!(expand_origin("", Path::new("/a/exe")).is_empty());

        let tmp = tempfile::tempdir().unwrap();
        let d1 = tmp.path().join("first");
        let d2 = tmp.path().join("second");
        let sim_cwd = tmp.path().join("cwd");
        write_elf(&d1.join("liba.so"), &dso(&[], None, None));
        write_elf(&d2.join("liba.so"), &dso(&[], None, None));
        write_elf(&sim_cwd.join("liba.so"), &dso(&[], None, None));
        write_elf(&sim_cwd.join("libcwd.so"), &dso(&[], None, None));

        // Earlier explicit entry wins when not found in CWD.
        let exe = tmp.path().join("exe");
        let mut spec = dso(&["liba.so"], Some("$ORIGIN/first:${ORIGIN}/second"), None);
        spec.is_shared_object = false;
        write_elf(&exe, &spec);
        assert_eq!(resolve_elf64_dependency_closure(&exe).unwrap(), vec![d1.join("liba.so")]);

        // Empty `::` elements search CWD per glibc `fillin_rpath`/`open_path`.
        let empty_seg_exe = tmp.path().join("empty_seg_exe");
        let mut e_spec = dso(&["libcwd.so"], Some("::"), None);
        e_spec.is_shared_object = false;
        write_elf(&empty_seg_exe, &e_spec);
        assert_eq!(
            resolve_elf64_dependency_closure_in(&empty_seg_exe, &sim_cwd).unwrap(),
            vec![sim_cwd.join("libcwd.so")]
        );

        // Leading colon searches CWD before `$ORIGIN/first`.
        let leading_exe = tmp.path().join("leading_colon_exe");
        let mut lead_spec = dso(&["liba.so"], Some(":$ORIGIN/first"), None);
        lead_spec.is_shared_object = false;
        write_elf(&leading_exe, &lead_spec);
        assert_eq!(
            resolve_elf64_dependency_closure_in(&leading_exe, &sim_cwd).unwrap(),
            vec![sim_cwd.join("liba.so")]
        );

        // Trailing colon searches `$ORIGIN/first` before CWD.
        let trailing_exe = tmp.path().join("trailing_colon_exe");
        let mut trail_spec = dso(&["liba.so", "libcwd.so"], Some("$ORIGIN/first:"), None);
        trail_spec.is_shared_object = false;
        write_elf(&trailing_exe, &trail_spec);
        assert_eq!(
            resolve_elf64_dependency_closure_in(&trailing_exe, &sim_cwd).unwrap(),
            vec![d1.join("liba.so"), sim_cwd.join("libcwd.so")]
        );

        // Public entrypoint reports preserved `.` entries when a SONAME is
        // missing.
        let missing_cwd_exe = tmp.path().join("missing_cwd_exe");
        let mut mc_spec = dso(&["libnever_exists_in_cwd.so"], Some("::"), None);
        mc_spec.is_shared_object = false;
        write_elf(&missing_cwd_exe, &mc_spec);
        let err = resolve_elf64_dependency_closure(&missing_cwd_exe).unwrap_err();
        assert!(err.contains(r#"search_dirs=[".", ".", "."]"#), "{err}");

        // An entirely empty `DT_RUNPATH` string (`""`) is ignored per glibc
        // `decompose_rpath`.
        let empty_str_exe = tmp.path().join("empty_str_exe");
        let mut es_spec = dso(&["libcwd.so"], Some(""), None);
        es_spec.is_shared_object = false;
        write_elf(&empty_str_exe, &es_spec);
        let err = resolve_elf64_dependency_closure_in(&empty_str_exe, &sim_cwd).unwrap_err();
        assert!(err.contains("search_dirs=[]"), "{err}");
    }

    #[test]
    fn runpath_vs_rpath_precedence_and_ancestor_propagation() {
        let tmp = tempfile::tempdir().unwrap();
        let (rpath_d, runpath_d, mid_d, child_rp) = (
            tmp.path().join("root_rpath"),
            tmp.path().join("root_runpath"),
            tmp.path().join("mid_rpath"),
            tmp.path().join("child_runpath"),
        );

        // `DT_RUNPATH` supersedes `own_rpath` and blocks `ancestor_rpaths`
        // propagation.
        write_elf(&rpath_d.join("liba.so"), &dso(&[], None, None));
        write_elf(&rpath_d.join("libb.so"), &dso(&[], None, None));
        write_elf(&runpath_d.join("liba.so"), &dso(&["libb.so"], None, None));
        let root_rp_and_run = tmp.path().join("root_both");
        write_elf(
            &root_rp_and_run,
            &dso(&["liba.so"], Some(runpath_d.to_str().unwrap()), Some(rpath_d.to_str().unwrap())),
        );
        let err = resolve_elf64_dependency_closure(&root_rp_and_run).unwrap_err();
        assert!(err.contains("could not resolve libb.so"), "{err}");

        // Without `DT_RUNPATH`: `own_rpath` beats `ancestor_rpaths`, and
        // ancestors propagate two hops (`root` -> `mid` -> `leaf` -> `grand`).
        write_elf(&mid_d.join("liborder.so"), &dso(&[], None, None));
        write_elf(&rpath_d.join("liborder.so"), &dso(&[], None, None));
        write_elf(&rpath_d.join("libgrand.so"), &dso(&[], None, None));
        write_elf(&rpath_d.join("libleaf.so"), &dso(&["libgrand.so"], None, None));
        write_elf(
            &rpath_d.join("libmid.so"),
            &dso(&["liborder.so", "libleaf.so"], None, Some(mid_d.to_str().unwrap())),
        );
        let root_rpath_only = tmp.path().join("root_rpath_only");
        write_elf(&root_rpath_only, &dso(&["libmid.so"], None, Some(rpath_d.to_str().unwrap())));
        assert_eq!(
            resolve_elf64_dependency_closure(&root_rpath_only).unwrap(),
            vec![
                rpath_d.join("libmid.so"),
                mid_d.join("liborder.so"),
                rpath_d.join("libleaf.so"),
                rpath_d.join("libgrand.so"),
            ]
        );

        // Child with `DT_RUNPATH` ignores `ancestor_rpaths` from `DT_RPATH`
        // root.
        fs::create_dir_all(&child_rp).unwrap();
        write_elf(
            &rpath_d.join("libchild.so"),
            &dso(&["liborder.so"], Some(child_rp.to_str().unwrap()), None),
        );
        let root_child_rp = tmp.path().join("root_child_runpath");
        write_elf(&root_child_rp, &dso(&["libchild.so"], None, Some(rpath_d.to_str().unwrap())));
        let child_err = resolve_elf64_dependency_closure(&root_child_rp).unwrap_err();
        assert!(child_err.contains("could not resolve liborder.so"), "{child_err}");
    }

    #[test]
    fn diamond_dedup_directory_skip_and_missing_soname_diagnostic() {
        let tmp = tempfile::tempdir().unwrap();
        let (d1, d2, empty) = (tmp.path().join("d1"), tmp.path().join("d2"), tmp.path().join("e"));
        fs::create_dir_all(d1.join("libd.so")).unwrap();
        fs::create_dir_all(&empty).unwrap();
        write_elf(&d2.join("libd.so"), &dso(&[], None, None));
        write_elf(&d2.join("libc.so"), &dso(&[], None, None));
        write_elf(&d1.join("liba.so"), &dso(&["libc.so"], Some(d2.to_str().unwrap()), None));
        write_elf(&d1.join("libb.so"), &dso(&["libc.so"], Some(empty.to_str().unwrap()), None));

        let search = format!("{}:{}", d1.display(), d2.display());
        let diamond = tmp.path().join("diamond");
        write_elf(&diamond, &dso(&["liba.so", "libb.so", "libd.so"], Some(&search), None));
        assert_eq!(
            resolve_elf64_dependency_closure(&diamond).unwrap(),
            vec![d1.join("liba.so"), d1.join("libb.so"), d2.join("libd.so"), d2.join("libc.so")]
        );

        let missing_exe = tmp.path().join("missing_exe");
        write_elf(&missing_exe, &dso(&["libmissing.so"], Some(empty.to_str().unwrap()), None));
        let err = resolve_elf64_dependency_closure(&missing_exe).unwrap_err();
        let expected = format!(
            "ELF loader could not resolve libmissing.so for {} (search_dirs=[{empty:?}])",
            missing_exe.display()
        );
        assert_eq!(err, expected);
    }
}
