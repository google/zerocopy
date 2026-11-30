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
#[cfg(unix)]
#[test]
fn cargo_shortcut_enforces_policies_and_disallowed_cargo_home_configs() {
    use std::{fs, os::unix::fs::PermissionsExt as _};
    let d = tempfile::tempdir().unwrap();
    let (wd, ch, called) = (d.path(), d.path().join("ch"), d.path().join("c"));
    for s in ["anc/.cargo", "anc/pkg/src", "anc/pkg/proof", "anc/pkg/.cargo", "ch", "wb", "tc"] {
        fs::create_dir_all(wd.join(s)).unwrap();
    }
    for (p, b) in [
        ("anc/pkg/Cargo.toml", "[package]\nname=\"hp2\"\nversion=\"0.1.0\"\nedition=\"2024\"\n"),
        ("anc/pkg/src/lib.rs", "pub fn zero() -> u64 { 0 }\n"),
        ("anc/pkg/proof/Spec.lean", "-- stub\n"),
        ("anc/.cargo/config", "[source.crates-io]\nreplace-with=\"v\"\n"),
        ("anc/pkg/.cargo/config.toml", "[alias]\nb=\"build\"\n"),
        ("ch/config", "[net]\nretry=1\n[registries.r]\nindex=\"u\"\n[registry]\ndefault=\"r\"\n"),
        ("tc/rust-toolchain", ""),
        ("ch-f", "f"),
    ] {
        fs::write(wd.join(p), b).unwrap();
    }
    let w = format!("#!/bin/sh\n: > \"{}\"\nexec \"{}\" \"$@\"\n", called.display(), env!("CARGO"));
    fs::write(wd.join("wb/cargo"), w).unwrap();
    fs::set_permissions(wd.join("wb/cargo"), fs::Permissions::from_mode(0o755)).unwrap();
    let cb = Path::new(env!("CARGO")).parent().unwrap().into();
    let mut p = vec![wd.join("wb"), wd.join("cargo-home/bin"), cb];
    if let Some(op) = env::var_os("PATH") {
        p.extend(env::split_paths(&op));
    }
    let pe = env::join_paths(p).unwrap();
    let run = |rt: Route, home: &Path, tmp: Option<&Path>, pat: Option<&str>| {
        let mut c = command(rt, wd);
        c.env("PATH", &pe).env("CARGO_HOME", home).env("TMPDIR", tmp.unwrap_or(wd));
        c.args(["verify", "--format=json", "--manifest-path=anc/pkg/Cargo.toml"]);
        c.args(["--proof-dir=anc/pkg/proof", "--capture=mc", "--sysroot=."]);
        #[cfg(not(feature = "setup"))]
        c.args(["--lean", "ml"]);
        let o = c.output().unwrap();
        assert_result(&o, if pat.is_some() { 1 } else { 2 }, "", "");
        let v: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
        if let Some(s) = pat {
            assert!(v["status"] == "unsupported" && v["phase"] == "cargo", "{v}");
            assert!(v["detail"].as_str().unwrap_or("").contains(s) && !called.exists(), "{s}: {v}");
        } else {
            assert!(v["phase"] == "capture-tool" && called.exists(), "{v}");
            fs::remove_file(&called).unwrap();
        }
    };
    run(Route::Cargo, &ch, None, None);
    fs::write(wd.join("anc/pkg/.cargo/config"), "[net]\nretry=1\n").unwrap();
    run(Route::Direct, &ch, None, Some(".cargo/config: table [net]"));
    run(Route::Cargo, &ch, None, Some(".cargo/config: table [net]"));
    fs::remove_dir_all(wd.join("anc/pkg/.cargo")).unwrap();
    run(Route::Direct, &ch, Some(&wd.join("tc")), Some("rust-toolchain"));
    for (rel, body, pat) in [
        ("anc/.cargo/config.toml", b"[env]\nX=\"1\"\n" as &[u8], "table [env]"),
        ("ch/config", b"[target.'cfg(all())']\nrustflags=[]\n", "table [target]"),
        ("ch/config", b"[patch.crates-io]\na=\"b\"\n", "table [patch]"),
        ("ch/config", b"build.rustflags=[]\n", "top-level key build.rustflags"),
        ("ch/config.toml", b"[net\n", "malformed header"),
        ("ch/config.toml", b"\x00", "control character"),
        ("ch/config.toml", b"\xff", "not UTF-8"),
        ("anc/pkg/.cargo", b"f", "not a regular directory"),
    ] {
        let f = wd.join(rel);
        fs::write(&f, body).unwrap();
        run(Route::Direct, &ch, None, Some(pat));
        fs::remove_file(&f).unwrap();
    }
    std::os::unix::fs::symlink("missing", ch.join("config.toml")).unwrap();
    run(Route::Direct, &ch, None, Some("symlink"));
    run(Route::Direct, &wd.join("ch-f"), None, Some("not a regular directory"));
}
