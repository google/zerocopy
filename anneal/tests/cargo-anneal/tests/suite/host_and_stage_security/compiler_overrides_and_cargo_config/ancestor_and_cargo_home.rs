// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compiler-override policy for ancestor directories and `CARGO_HOME`.

use super::*;

#[test]
fn enforces_ancestor_and_cargo_home_compiler_override_policy() {
    let staged = new_workspace("anneal-ce3-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    let base_manifest = "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
                         [lib]\npath = \"lib.rs\"\n";

    // (a) Ancestor above `workspace_root` with `[build]`, `[env]`, or symlinked
    //     `.cargo` is rejected.
    for (case, setup, expected_reason) in [
        (
            "build-table",
            Box::new(|anc: &Path| {
                write_cargo_config(
                    anc,
                    "[build]\nrustflags = [\"--cfg\", \"ancestor_override\"]\n",
                );
            }) as Box<dyn Fn(&Path)>,
            "table [build]",
        ),
        (
            "env-table",
            Box::new(|anc: &Path| {
                write_cargo_config(anc, "[env]\nRUSTFLAGS = \"--cfg=evil\"\n");
            }),
            "table [env]",
        ),
        (
            "symlink-dot-cargo",
            Box::new(|anc: &Path| {
                let target = anc.join("real-cargo-dir");
                fs::create_dir_all(&target).unwrap();
                symlink(&target, anc.join(".cargo")).unwrap();
            }),
            "not a regular directory",
        ),
    ] {
        let ancestor_root = work.join(format!("ancestor-bad-{case}"));
        let ws = ancestor_root.join("ws");
        fs::create_dir_all(&ws).unwrap();
        setup(&ancestor_root);
        fs::write(ws.join("Cargo.toml"), base_manifest).unwrap();
        fs::write(ws.join("lib.rs"), SCALAR_SOURCE).unwrap();
        let ws_manifest = ws.join("Cargo.toml");
        let inv = with_host_cargo_env(
            &staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                ws_manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        );
        let res = run_verify_inv(&staged, &inv);
        expect_failed(&res, 1, "unsupported", Some("cargo"), expected_reason);
    }

    // (b) `$CARGO_HOME/config.toml` with `[build]` or a symlink is rejected.
    let clean_pkg = work.join("clean-pkg");
    fs::create_dir_all(&clean_pkg).unwrap();
    fs::write(clean_pkg.join("Cargo.toml"), base_manifest).unwrap();
    fs::write(clean_pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
    let clean_manifest = clean_pkg.join("Cargo.toml");

    let bad_cargo_home = work.join("cargo-home-bad");
    fs::create_dir_all(&bad_cargo_home).unwrap();
    fs::write(bad_cargo_home.join("config.toml"), "[build]\nrustc-wrapper = \"/bin/false\"\n")
        .unwrap();
    let bad_home_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            clean_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    )
    .env("CARGO_HOME", &bad_cargo_home);
    let bad_home_res = run_verify_inv(&staged, &bad_home_inv);
    expect_failed(&bad_home_res, 1, "unsupported", Some("cargo"), "table [build]");

    let sym_cargo_home = work.join("cargo-home-symlink");
    fs::create_dir_all(&sym_cargo_home).unwrap();
    fs::write(sym_cargo_home.join("real.toml"), "[net]\noffline = true\n").unwrap();
    symlink(sym_cargo_home.join("real.toml"), sym_cargo_home.join("config.toml")).unwrap();
    let sym_home_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            clean_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    )
    .env("CARGO_HOME", &sym_cargo_home);
    let sym_home_res = run_verify_inv(&staged, &sym_home_inv);
    expect_failed(&sym_home_res, 1, "unsupported", Some("cargo"), "symlink");

    // (c) `CargoConfigPolicy::InWorkspace` vs `CargoConfigPolicy::AmbientHost`:
    //     `[net]`/`[registries]`/`[source]` inside `workspace_root` on a
    //     workspace member crate is REJECTED (`InWorkspace`), while the exact
    //     same config in an ancestor strictly above `workspace_root` and in
    //     `$CARGO_HOME/config.toml` is ALLOWED (`AmbientHost`).
    let benign_toml = "[net]\ngit-fetch-with-cli = true\nretry = 3\n\n\
                       [registries.example]\nindex = \"sparse+https://example.invalid/index/\"\n\n\
                       [source.crates-io]\nreplace-with = \"vendored-sources\"\n\n\
                       [source.vendored-sources]\ndirectory = \"/nonexistent/vendor\"\n";

    let ws_in_workspace = work.join("ws-net-rejected");
    fs::create_dir_all(ws_in_workspace.join("member")).unwrap();
    fs::write(
        ws_in_workspace.join("Cargo.toml"),
        "[workspace]\nmembers = [\"member\"]\nresolver = \"2\"\n",
    )
    .unwrap();
    write_cargo_config(&ws_in_workspace, benign_toml);
    fs::write(ws_in_workspace.join("member/Cargo.toml"), base_manifest).unwrap();
    fs::write(ws_in_workspace.join("member/lib.rs"), SCALAR_SOURCE).unwrap();
    let ws_member_manifest = ws_in_workspace.join("member/Cargo.toml");
    let in_ws_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            ws_member_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    );
    let in_ws_res = run_verify_inv(&staged, &in_ws_inv);
    expect_failed(&in_ws_res, 1, "unsupported", Some("cargo"), "table [net]");

    let benign_cargo_home = work.join("cargo-home-benign");
    fs::create_dir_all(&benign_cargo_home).unwrap();
    fs::write(benign_cargo_home.join("config.toml"), benign_toml).unwrap();

    let benign_ancestor = work.join("ancestor-benign");
    let benign_pkg = benign_ancestor.join("pkg");
    fs::create_dir_all(benign_ancestor.join(".cargo")).unwrap();
    fs::create_dir_all(&benign_pkg).unwrap();
    fs::write(benign_ancestor.join(".cargo/config.toml"), benign_toml).unwrap();
    fs::write(benign_pkg.join("Cargo.toml"), base_manifest).unwrap();
    fs::write(benign_pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
    let benign_manifest = benign_pkg.join("Cargo.toml");

    let benign_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            benign_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    )
    .env("CARGO_HOME", &benign_cargo_home);
    let benign_res = run_verify_inv(&staged, &benign_inv);
    expect_verified(&benign_res, "crate_verified", true);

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
            &staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                tc_manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        );
        let tc_res = run_verify_inv(&staged, &tc_inv);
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
            &staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                benign_manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        )
        .env("TMPDIR", &tmp_tc_dir);
        let tmp_res = run_verify_inv(&staged, &tmp_inv);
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
            &staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                benign_manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        )
        .env("TMPDIR", &sym_link);
        let sym_res = run_verify_inv(&staged, &sym_inv);
        expect_failed(&sym_res, 1, "unsupported", Some("cargo"), "cargo metadata probe directory");
    }
}
