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

#[test]
fn cargo_shortcut_strips_rustup_toolchain_and_isolates_workspace_overrides() {
    let staged = new_workspace("anneal-tc-ws-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    let pkg_toml = "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
                    workspace = \"../ws\"\n[lib]\npath = \"lib.rs\"\n";
    let run_pkg = |manifest: &Path| {
        with_host_cargo_env(
            &staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        )
    };

    // 1. Sibling-workspace layout under an outer directory holding benign
    //    `AmbientHost` `[net]` config: workspace + member `rust-toolchain*`
    //    files and hostile `RUSTUP_TOOLCHAIN` / `RUSTFLAGS` env are ignored.
    let outer = work.join("outer-ambient");
    let top = outer.join("top");
    let (ws_dir, member_dir) = (top.join("ws"), top.join("member"));
    for d in [&ws_dir, &member_dir] {
        fs::create_dir_all(d).unwrap();
    }
    write_cargo_config(&outer, "[net]\noffline = true\n");
    fs::write(
        ws_dir.join("Cargo.toml"),
        "[workspace]\nmembers = [\"../member\"]\nresolver = \"2\"\n",
    )
    .unwrap();
    fs::write(ws_dir.join("rust-toolchain.toml"), "[toolchain]\npath = \"/nonexistent/tc\"\n")
        .unwrap();
    fs::write(member_dir.join("rust-toolchain"), "nonexistent-member-toolchain\n").unwrap();
    fs::write(member_dir.join("Cargo.toml"), pkg_toml).unwrap();
    fs::write(member_dir.join("lib.rs"), SCALAR_SOURCE).unwrap();
    let member_manifest = member_dir.join("Cargo.toml");
    let ok_inv = run_pkg(&member_manifest)
        .env("RUSTUP_TOOLCHAIN", "anneal-nonexistent-hostile-toolchain")
        .env("RUSTFLAGS", "--invalid-ambient-rustflag");
    expect_verified(&run_verify_inv(&staged, &ok_inv), "crate_verified", true);

    // 2. `[net]` at workspace root or LCA `top` fails (`InWorkspace`).
    write_cargo_config(&ws_dir, "[net]\noffline = true\n");
    expect_failed(
        &run_verify_inv(&staged, &run_pkg(&member_manifest)),
        1,
        "unsupported",
        Some("cargo"),
        "table [net]",
    );
    fs::remove_dir_all(ws_dir.join(".cargo")).unwrap();
    fs::create_dir_all(top.join(".cargo")).unwrap();
    fs::write(top.join(".cargo/config"), "[net]\noffline = true\n").unwrap();
    expect_failed(
        &run_verify_inv(&staged, &run_pkg(&member_manifest)),
        1,
        "unsupported",
        Some("cargo"),
        "table [net]",
    );
}

#[test]
fn probe_cwd_toolchain_overrides_and_cargo_home_variants_fail_closed() {
    let staged = new_workspace("anneal-probe-cwd-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    let pkg = work.join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(
        pkg.join("Cargo.toml"),
        "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         [lib]\npath = \"lib.rs\"\n",
    )
    .unwrap();
    fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
    let manifest = pkg.join("Cargo.toml");
    let base_inv = || {
        with_host_cargo_env(
            &staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        )
    };

    // 1. Dangling symlinks in `$TMPDIR` and multi-level symlinked intermediate
    //    ancestors above `$TMPDIR` fail closed in probe checks.
    #[cfg(unix)]
    {
        for rel in ["rust-toolchain", "rust-toolchain.toml"] {
            let td = work.join(format!("dangling-{rel}"));
            fs::create_dir_all(&td).unwrap();
            symlink("/nonexistent/anneal-dangling-tc", td.join(rel)).unwrap();
            let res = run_verify_inv(&staged, &base_inv().env("TMPDIR", &td));
            expect_failed(
                &res,
                1,
                "unsupported",
                Some("cargo"),
                &format!("{rel}: present in cargo metadata probe directory ancestor"),
            );
        }
        let anc = work.join("sym-anc-top");
        let leaf = anc.join("sub/leaf");
        fs::create_dir_all(&leaf).unwrap();
        fs::write(anc.join("rust-toolchain"), "nonexistent-anc-toolchain\n").unwrap();
        let sym_tmp = work.join("sym-anc-link");
        symlink(&leaf, &sym_tmp).unwrap();
        let res = run_verify_inv(&staged, &base_inv().env("TMPDIR", &sym_tmp));
        expect_failed(
            &res,
            1,
            "unsupported",
            Some("cargo"),
            "rust-toolchain: present in cargo metadata probe directory ancestor",
        );

        // 2. Trailing-slash symlinked `CARGO_HOME` fails closed (`lstat` fix).
        let real_home = work.join("real-cargo-home");
        fs::create_dir_all(&real_home).unwrap();
        let sym_home = work.join("sym-cargo-home");
        symlink(&real_home, &sym_home).unwrap();
        let trailing = format!("{}/", sym_home.display());
        let sym_res = run_verify_inv(&staged, &base_inv().env("CARGO_HOME", trailing));
        expect_failed(&sym_res, 1, "unsupported", Some("cargo"), "not a regular directory");
    }

    // 3. Regular-file, empty, and relative `CARGO_HOME` checks.
    let file_home = work.join("file-cargo-home");
    fs::write(&file_home, "not a dir").unwrap();
    let f_res = run_verify_inv(&staged, &base_inv().env("CARGO_HOME", &file_home));
    expect_failed(&f_res, 1, "unsupported", Some("cargo"), "not a regular directory");

    let home_dir = work.join("home-fallback");
    write_cargo_config(&home_dir, "[env]\nRUSTFLAGS = \"x\"\n");
    let empty_res =
        run_verify_inv(&staged, &base_inv().env("CARGO_HOME", "").env("HOME", &home_dir));
    expect_failed(&empty_res, 1, "unsupported", Some("cargo"), "table [env]");

    let rel_dir = work.join("rel-cargo");
    fs::create_dir_all(&rel_dir).unwrap();
    fs::write(rel_dir.join("config"), "[http]\ncheck-revoke = false\n").unwrap();
    let rel_res = run_verify_inv(&staged, &base_inv().env("CARGO_HOME", "rel-cargo"));
    expect_failed(&rel_res, 1, "unsupported", Some("cargo"), "table [http]");
}
