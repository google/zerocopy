// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! How the Cargo-mode shortcut resolves `CARGO_HOME` and pins it for
//! `cargo metadata`.

use super::*;

#[cfg(unix)]
#[test]
fn cargo_shortcut_pins_resolved_cargo_home_for_metadata() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    let package = project.path().join("package");
    fs::create_dir_all(package.join("src")).unwrap();
    fs::create_dir(package.join("proof")).unwrap();
    fs::write(
        package.join("Cargo.toml"),
        "[package]\nname = \"homepin\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(package.join("src/lib.rs"), b"pub fn zero() -> u64 { 0 }\n").unwrap();
    fs::write(package.join("proof/Spec.lean"), b"-- not compiled by this check\n").unwrap();

    let base_path = || {
        let mut paths = vec![Path::new(env!("CARGO")).parent().unwrap().to_path_buf()];
        if let Some(path) = env::var_os("PATH") {
            paths.extend(env::split_paths(&path));
        }
        paths
    };

    // (a) Empty `CARGO_HOME` with a `HOME` whose `.cargo/config.toml` has
    //     `[build]` fails closed before spawning `cargo metadata`.
    let bad_home = project.path().join("bad-home");
    fs::create_dir_all(bad_home.join(".cargo")).unwrap();
    fs::write(bad_home.join(".cargo/config.toml"), "[build]\nrustflags = []\n").unwrap();
    let mut home_cmd = command(Route::Direct, project.path());
    home_cmd
        .env("PATH", env::join_paths(base_path()).unwrap())
        .env("CARGO_HOME", "")
        .env("HOME", &bad_home)
        .args(["verify", "--format", "json", "--manifest-path"])
        .arg(package.join("Cargo.toml"))
        .arg("--proof-dir")
        .arg(package.join("proof"))
        .arg("--capture")
        .arg(project.path().join("missing-capture"))
        .arg("--sysroot")
        .arg(project.path());
    #[cfg(not(feature = "setup"))]
    home_cmd.arg("--lean").arg(project.path().join("missing-lean"));
    let home_out = home_cmd.output().unwrap();
    assert_result(&home_out, 1, "", "");
    let home_rec: serde_json::Value = serde_json::from_slice(&home_out.stdout).unwrap();
    assert_eq!(home_rec["status"], "unsupported", "{home_rec}");
    assert_eq!(home_rec["phase"], "cargo", "{home_rec}");
    assert!(home_rec["detail"].as_str().unwrap_or("").contains("table [build]"), "{home_rec}");

    // (b) Relative `CARGO_HOME` containing `[build]` is refused regardless of
    //     `cargo metadata`'s isolated probe cwd.
    let rel_bad = project.path().join("rel-bad-cargo");
    fs::create_dir_all(&rel_bad).unwrap();
    fs::write(rel_bad.join("config.toml"), "[build]\nrustc-wrapper = \"/bin/false\"\n").unwrap();
    let mut rel_bad_cmd = command(Route::Direct, project.path());
    rel_bad_cmd
        .env("PATH", env::join_paths(base_path()).unwrap())
        .env("CARGO_HOME", "rel-bad-cargo")
        .args(["verify", "--format", "json", "--manifest-path"])
        .arg(package.join("Cargo.toml"))
        .arg("--proof-dir")
        .arg(package.join("proof"))
        .arg("--capture")
        .arg(project.path().join("missing-capture"))
        .arg("--sysroot")
        .arg(project.path());
    #[cfg(not(feature = "setup"))]
    rel_bad_cmd.arg("--lean").arg(project.path().join("missing-lean"));
    let rel_bad_out = rel_bad_cmd.output().unwrap();
    assert_result(&rel_bad_out, 1, "", "");
    let rel_bad_rec: serde_json::Value = serde_json::from_slice(&rel_bad_out.stdout).unwrap();
    assert_eq!(rel_bad_rec["status"], "unsupported", "{rel_bad_rec}");
    assert_eq!(rel_bad_rec["phase"], "cargo", "{rel_bad_rec}");
    assert!(
        rel_bad_rec["detail"].as_str().unwrap_or("").contains("table [build]"),
        "{rel_bad_rec}"
    );

    // (c) `cargo metadata` receives the exact absolutized `CARGO_HOME` that
    //     was inspected (for both relative `CARGO_HOME` and `HOME` fallback).
    let bin_dir = project.path().join("wrap-bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let seen_file = project.path().join("cargo_home_seen.txt");
    let cargo_wrap = bin_dir.join("cargo");
    let wrap_script = format!(
        "#!/bin/sh\nprintf '%s' \"$CARGO_HOME\" > \"{}\"\nexec \"{}\" \"$@\"\n",
        seen_file.display(),
        env!("CARGO")
    );
    fs::write(&cargo_wrap, wrap_script).unwrap();
    fs::set_permissions(&cargo_wrap, fs::Permissions::from_mode(0o755)).unwrap();

    let mut wrap_paths = vec![bin_dir];
    wrap_paths.extend(base_path());
    let wrap_path_env = env::join_paths(wrap_paths).unwrap();

    let rel_ok = project.path().join("rel-ok-cargo");
    fs::create_dir_all(&rel_ok).unwrap();
    fs::write(rel_ok.join("config.toml"), "[net]\nretry = 1\n").unwrap();
    let mut rel_ok_cmd = command(Route::Direct, project.path());
    rel_ok_cmd
        .env("PATH", &wrap_path_env)
        .env("CARGO_HOME", "rel-ok-cargo")
        .args(["verify", "--format", "json", "--manifest-path"])
        .arg(package.join("Cargo.toml"))
        .arg("--proof-dir")
        .arg(package.join("proof"))
        .arg("--capture")
        .arg(project.path().join("missing-capture"))
        .arg("--sysroot")
        .arg(project.path());
    #[cfg(not(feature = "setup"))]
    rel_ok_cmd.arg("--lean").arg(project.path().join("missing-lean"));
    let rel_ok_out = rel_ok_cmd.output().unwrap();
    assert_result(&rel_ok_out, 2, "", "");
    let rel_ok_rec: serde_json::Value = serde_json::from_slice(&rel_ok_out.stdout).unwrap();
    assert_eq!(rel_ok_rec["phase"], "capture-tool", "{rel_ok_rec}");
    let expected_rel = fs::canonicalize(&rel_ok).unwrap();
    let observed_rel = fs::canonicalize(fs::read_to_string(&seen_file).unwrap()).unwrap();
    assert_eq!(observed_rel, expected_rel);

    let ok_home = project.path().join("ok-home");
    fs::create_dir_all(ok_home.join(".cargo")).unwrap();
    fs::write(ok_home.join(".cargo/config.toml"), "[net]\nretry = 2\n").unwrap();
    let mut ok_home_cmd = command(Route::Direct, project.path());
    ok_home_cmd
        .env("PATH", &wrap_path_env)
        .env("CARGO_HOME", "")
        .env("HOME", &ok_home)
        .args(["verify", "--format", "json", "--manifest-path"])
        .arg(package.join("Cargo.toml"))
        .arg("--proof-dir")
        .arg(package.join("proof"))
        .arg("--capture")
        .arg(project.path().join("missing-capture"))
        .arg("--sysroot")
        .arg(project.path());
    #[cfg(not(feature = "setup"))]
    ok_home_cmd.arg("--lean").arg(project.path().join("missing-lean"));
    let ok_home_out = ok_home_cmd.output().unwrap();
    assert_result(&ok_home_out, 2, "", "");
    let ok_home_rec: serde_json::Value = serde_json::from_slice(&ok_home_out.stdout).unwrap();
    assert_eq!(ok_home_rec["phase"], "capture-tool", "{ok_home_rec}");
    let expected_home = fs::canonicalize(ok_home.join(".cargo")).unwrap();
    let observed_home = fs::canonicalize(fs::read_to_string(&seen_file).unwrap()).unwrap();
    assert_eq!(observed_home, expected_home);

    // (d) A symlinked `CARGO_HOME` directory fails closed like `.cargo`.
    let sym_cargo_home = project.path().join("sym-cargo-home");
    std::os::unix::fs::symlink(&rel_ok, &sym_cargo_home).unwrap();
    let mut sym_cmd = command(Route::Direct, project.path());
    sym_cmd
        .env("PATH", &wrap_path_env)
        .env("CARGO_HOME", &sym_cargo_home)
        .args(["verify", "--format", "json", "--manifest-path"])
        .arg(package.join("Cargo.toml"))
        .arg("--proof-dir")
        .arg(package.join("proof"))
        .arg("--capture")
        .arg(project.path().join("missing-capture"))
        .arg("--sysroot")
        .arg(project.path());
    #[cfg(not(feature = "setup"))]
    sym_cmd.arg("--lean").arg(project.path().join("missing-lean"));
    let sym_out = sym_cmd.output().unwrap();
    assert_result(&sym_out, 1, "", "");
    let sym_rec: serde_json::Value = serde_json::from_slice(&sym_out.stdout).unwrap();
    assert_eq!(sym_rec["status"], "unsupported", "{sym_rec}");
    assert_eq!(sym_rec["phase"], "cargo", "{sym_rec}");
    assert!(
        sym_rec["detail"].as_str().unwrap_or("").contains("not a regular directory"),
        "{sym_rec}"
    );
}
