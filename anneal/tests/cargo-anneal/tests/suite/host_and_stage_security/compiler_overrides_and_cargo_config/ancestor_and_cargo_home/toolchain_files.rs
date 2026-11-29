// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ancestor and ambient `$TMPDIR` `rust-toolchain` / `rust-toolchain.toml`
//! checks for `ancestor_and_cargo_home`.

use anneal_testkit::StagedWorkspace;

use super::*;

/// Verifies that ancestor `rust-toolchain` files above `workspace_root` are
/// ignored while ambient `$TMPDIR` toolchain files (including symlinks) fail
/// closed.
pub(super) fn check_ancestor_and_tmpdir_toolchain_files(
    staged: &StagedWorkspace,
    work: &Path,
    base_manifest: &str,
    lean_dir: &Path,
    benign_manifest: &Path,
) {
    // (d) Ancestor `rust-toolchain` and `rust-toolchain.toml` files strictly
    //     above `workspace_root` are ignored because `cargo metadata` runs from
    //     a fresh temporary working directory with `RUSTUP_TOOLCHAIN` cleared
    //     and capture uses Anneal's pinned toolchain. Uses nonexistent custom
    //     toolchain targets so the test fails if `rustup` ever honors them.
    for (case, file, contents) in [
        (
            "rust-toolchain-toml",
            "rust-toolchain.toml",
            "[toolchain]\npath = \"/nonexistent/anneal-toolchain\"\n",
        ),
        ("rust-toolchain", "rust-toolchain", "anneal-nonexistent-toolchain\n"),
    ] {
        let tc_ancestor = work.join(format!("ancestor-ok-{case}"));
        let tc_pkg = tc_ancestor.join("pkg");
        fs::create_dir_all(&tc_pkg).unwrap();
        fs::write(tc_ancestor.join(file), contents).unwrap();
        fs::write(tc_pkg.join("Cargo.toml"), base_manifest).unwrap();
        fs::write(tc_pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
        let tc_manifest = tc_pkg.join("Cargo.toml");
        let tc_inv = with_host_cargo_env(
            staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                tc_manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        );
        let tc_res = run_verify_inv(staged, &tc_inv);
        expect_verified(&tc_res, "crate_verified", true);
    }

    // (e) Ambient `rust-toolchain` and `rust-toolchain.toml` files in an
    //     ancestor of `probe_cwd` (via `$TMPDIR`) fail closed before spawning
    //     `cargo metadata`.
    for (case, file) in [("toml", "rust-toolchain.toml"), ("plain", "rust-toolchain")] {
        let tmp_tc_dir = work.join(format!("tmpdir-tc-{case}"));
        fs::create_dir_all(&tmp_tc_dir).unwrap();
        fs::write(tmp_tc_dir.join(file), "[toolchain]\npath = \"/nonexistent/anneal-toolchain\"\n")
            .unwrap();
        let tmp_inv = with_host_cargo_env(
            staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                benign_manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        )
        .env("TMPDIR", &tmp_tc_dir);
        let tmp_res = run_verify_inv(staged, &tmp_inv);
        expect_failed(&tmp_res, 1, "unsupported", Some("cargo"), "compiler overrides");
    }

    #[cfg(unix)]
    {
        let sym_target = work.join("tmpdir-sym-target");
        let sym_sub = sym_target.join("sub");
        fs::create_dir_all(&sym_sub).unwrap();
        fs::write(
            sym_target.join("rust-toolchain.toml"),
            "[toolchain]\npath = \"/nonexistent/anneal-toolchain\"\n",
        )
        .unwrap();
        let sym_link = work.join("tmpdir-symlink");
        symlink(&sym_sub, &sym_link).unwrap();
        let sym_inv = with_host_cargo_env(
            staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                benign_manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        )
        .env("TMPDIR", &sym_link);
        let sym_res = run_verify_inv(staged, &sym_inv);
        expect_failed(&sym_res, 1, "unsupported", Some("cargo"), "cargo metadata probe directory");
    }
}
