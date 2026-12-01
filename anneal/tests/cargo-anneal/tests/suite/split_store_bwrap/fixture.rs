// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Helpers for building simulated Nix `symlinkJoin` Lean stores and CLI args.

use std::{ffi::OsStr, fs, os::unix::fs::symlink, path::Path};

pub(super) fn populate_symlink_join_lean(host_lean_root: &Path, pkg: &Path) -> Result<(), String> {
    let bin_dir = pkg.join("bin");
    let lib_dir = pkg.join("lib");
    let lean_lib_dir = lib_dir.join("lean");
    fs::create_dir_all(&bin_dir).map_err(|e| e.to_string())?;
    fs::create_dir_all(&lean_lib_dir).map_err(|e| e.to_string())?;

    for entry in fs::read_dir(host_lean_root.join("bin")).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name();
        let target = Path::new("../../0001-lean-unwrapped/bin").join(&name);
        symlink(&target, bin_dir.join(&name)).map_err(|e| e.to_string())?;
    }

    for entry in fs::read_dir(host_lean_root.join("lib")).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name();
        if name == OsStr::new("lean") {
            continue;
        }
        let target = Path::new("../../0001-lean-unwrapped/lib").join(&name);
        symlink(&target, lib_dir.join(&name)).map_err(|e| e.to_string())?;
    }

    for entry in fs::read_dir(host_lean_root).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name();
        if name == OsStr::new("bin") || name == OsStr::new("lib") {
            continue;
        }
        let target = Path::new("../0001-lean-unwrapped").join(&name);
        symlink(&target, pkg.join(&name)).map_err(|e| e.to_string())?;
    }

    for entry in fs::read_dir(host_lean_root.join("lib/lean")).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name();
        let target = Path::new("../../../0001-lean-unwrapped/lib/lean").join(&name);
        symlink(&target, lean_lib_dir.join(&name)).map_err(|e| e.to_string())?;
    }
    Ok(())
}

pub(super) fn make_verify_args<'a>(
    allow_unpinned: bool,
    lean_bin: &'a OsStr,
    artifacts: &'a OsStr,
    capture: &'a OsStr,
    sysroot: &'a OsStr,
) -> Vec<&'a OsStr> {
    let mut args = vec![OsStr::new("verify"), OsStr::new("--format"), OsStr::new("json")];
    if allow_unpinned {
        args.push(OsStr::new("--allow-unpinned-lean"));
    }
    args.extend([
        OsStr::new("--request"),
        OsStr::new("/work/request.json"),
        OsStr::new("--artifacts"),
        artifacts,
        OsStr::new("--capture"),
        capture,
        OsStr::new("--lean"),
        lean_bin,
        OsStr::new("--sysroot"),
        sysroot,
    ]);
    args
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn populate_symlink_join_lean_creates_relative_store_links_and_rejects_missing_dirs() {
        let tmp = tempfile::tempdir().unwrap();
        let host = tmp.path().join("host-lean");
        fs::create_dir_all(host.join("bin")).unwrap();
        fs::create_dir_all(host.join("lib/lean")).unwrap();
        fs::write(host.join("bin/lean"), b"").unwrap();
        fs::write(host.join("bin/lake"), b"").unwrap();
        fs::write(host.join("lib/libInit.so"), b"").unwrap();
        fs::write(host.join("lib/lean/Init.olean"), b"").unwrap();
        fs::write(host.join("lean-toolchain"), b"leanprover/lean4:v4.34.1\n").unwrap();

        let pkg = tmp.path().join("pkg");
        populate_symlink_join_lean(&host, &pkg).unwrap();

        assert_eq!(
            fs::read_link(pkg.join("bin/lean")).unwrap(),
            Path::new("../../0001-lean-unwrapped/bin/lean")
        );
        assert_eq!(
            fs::read_link(pkg.join("bin/lake")).unwrap(),
            Path::new("../../0001-lean-unwrapped/bin/lake")
        );
        assert_eq!(
            fs::read_link(pkg.join("lib/libInit.so")).unwrap(),
            Path::new("../../0001-lean-unwrapped/lib/libInit.so")
        );
        assert_eq!(
            fs::read_link(pkg.join("lib/lean/Init.olean")).unwrap(),
            Path::new("../../../0001-lean-unwrapped/lib/lean/Init.olean")
        );
        assert_eq!(
            fs::read_link(pkg.join("lean-toolchain")).unwrap(),
            Path::new("../0001-lean-unwrapped/lean-toolchain")
        );
        // `bin`, `lib`, and `lib/lean` must be real directories, not symlinks.
        assert!(!fs::symlink_metadata(pkg.join("bin")).unwrap().file_type().is_symlink());
        assert!(!fs::symlink_metadata(pkg.join("lib")).unwrap().file_type().is_symlink());
        assert!(!fs::symlink_metadata(pkg.join("lib/lean")).unwrap().file_type().is_symlink());

        let missing_lean_lib = tmp.path().join("no-lean-lib");
        fs::create_dir_all(missing_lean_lib.join("bin")).unwrap();
        fs::create_dir_all(missing_lean_lib.join("lib")).unwrap();
        assert!(populate_symlink_join_lean(&missing_lean_lib, &tmp.path().join("p1")).is_err());

        assert!(
            populate_symlink_join_lean(&tmp.path().join("nonexistent"), &tmp.path().join("p2"))
                .is_err()
        );
    }

    #[test]
    fn make_verify_args_preserves_flag_order_and_allow_unpinned_toggle() {
        let lean = OsStr::new("/nix/store/lean/bin/lean");
        let arts = OsStr::new("/work/artifacts");
        let cap = OsStr::new("/work/capture.json");
        let sys = OsStr::new("/nix/store/rust");

        let pinned = make_verify_args(false, lean, arts, cap, sys);
        assert_eq!(
            pinned,
            vec![
                OsStr::new("verify"),
                OsStr::new("--format"),
                OsStr::new("json"),
                OsStr::new("--request"),
                OsStr::new("/work/request.json"),
                OsStr::new("--artifacts"),
                arts,
                OsStr::new("--capture"),
                cap,
                OsStr::new("--lean"),
                lean,
                OsStr::new("--sysroot"),
                sys,
            ]
        );

        let unpinned = make_verify_args(true, lean, arts, cap, sys);
        assert_eq!(unpinned.len(), pinned.len() + 1);
        assert_eq!(unpinned[3], OsStr::new("--allow-unpinned-lean"));
        assert_eq!(&unpinned[..3], &pinned[..3]);
        assert_eq!(&unpinned[4..], &pinned[3..]);
    }
}
