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
