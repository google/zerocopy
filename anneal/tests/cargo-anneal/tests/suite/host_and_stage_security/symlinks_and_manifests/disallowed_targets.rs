// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Disallowed Cargo shortcut targets and manifest shapes.

use std::{ffi::OsStr, fs, path::Path};

use anneal_testkit::StagedWorkspace;

use crate::helpers::{
    SCALAR_SOURCE, expect_failed, run_verify_inv, verify_invocation, with_host_cargo_env,
};

pub(super) fn rejects_disallowed_cargo_shortcut_targets(
    staged: &StagedWorkspace,
    work: &Path,
    lean_dir: &Path,
) {
    // 5. Remaining disallowed Cargo shortcut targets/manifests.
    for (case, toml, extra_files, detail) in [
        (
            "virtual-workspace",
            "[workspace]\nmembers = []\n",
            &[][..],
            "choose a package Cargo.toml, not a virtual workspace",
        ),
        (
            "build-script",
            "[package]\nname = \"b\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
             build = \"build.rs\"\n[lib]\npath = \"lib.rs\"\n",
            &[("build.rs", "fn main() {}\n")][..],
            "build scripts and procedural macros need an explicit configured compilation",
        ),
        (
            "proc-macro",
            "[package]\nname = \"p\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
             [lib]\npath = \"lib.rs\"\nproc-macro = true\n",
            &[][..],
            "build scripts and procedural macros need an explicit configured compilation",
        ),
        (
            "example-only",
            "[package]\nname = \"e\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
             [[example]]\nname = \"ex\"\npath = \"lib.rs\"\n",
            &[][..],
            "Cargo shortcut requires a single library or binary target",
        ),
        (
            "lib-and-bin",
            "[package]\nname = \"m\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
             [lib]\npath = \"lib.rs\"\n[[bin]]\nname = \"b\"\npath = \"lib.rs\"\n",
            &[][..],
            "Cargo shortcut requires a single library or binary target",
        ),
        (
            "multi-bin",
            "[package]\nname = \"mb\"\nversion = \"0.0.0\"\nedition = \"2024\"\n",
            &[("src/main.rs", "fn main() {}\n"), ("src/bin/extra.rs", "fn main() {}\n")][..],
            "Cargo shortcut requires a single library or binary target",
        ),
    ] {
        let pkg = work.join(format!("pkg-{case}"));
        fs::create_dir_all(&pkg).unwrap();
        fs::write(pkg.join("Cargo.toml"), toml).unwrap();
        if extra_files.is_empty() {
            fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
        } else {
            for (rel, body) in extra_files {
                let p = pkg.join(rel);
                if let Some(parent) = p.parent() {
                    fs::create_dir_all(parent).unwrap();
                }
                fs::write(p, body).unwrap();
            }
            if case == "build-script" {
                fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
            }
        }
        let manifest = pkg.join("Cargo.toml");
        let inv = with_host_cargo_env(
            staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        );
        let res = run_verify_inv(staged, &inv);
        expect_failed(&res, 1, "unsupported", Some("cargo"), detail);
    }
}
