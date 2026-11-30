// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--overwrite-artifacts` in the Cargo-mode shortcut: skipping its own
//! artifact directory and refusing destinations that hold a target root.

use super::*;

/// A Cargo-shortcut rerun with `--overwrite-artifacts` leaves an artifact
/// directory inside the package or proof directory out of source discovery,
/// instead of refusing to replace its own staged copies, yet still refuses
/// a Cargo target root inside that directory.
#[test]
fn cargo_shortcut_overwrite_skips_its_own_artifacts() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let package = project.path().join("package");
    fs::create_dir_all(package.join("src")).unwrap();
    fs::create_dir(package.join("proof")).unwrap();
    let manifest = "[package]\nname = \"rerun\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    fs::write(package.join("Cargo.toml"), manifest).unwrap();
    fs::write(package.join("src/lib.rs"), b"pub fn zero() -> u64 { 0 }\n").unwrap();
    fs::write(package.join("proof/Spec.lean"), b"-- not compiled by this check\n").unwrap();
    for evidence in [package.join("proof/out"), package.join("out")] {
        for run in 0..2 {
            let (output, receipt) = run_cargo_shortcut_probe(
                project.path(),
                &package,
                &evidence,
                &["--overwrite-artifacts"],
            );
            assert_result(&output, 2, "", "");
            assert_eq!(receipt["phase"], "capture-tool", "run {run}: {receipt}");
            let request: serde_json::Value =
                serde_json::from_slice(&fs::read(evidence.join("request.json")).unwrap()).unwrap();
            assert_eq!(request["compilation"]["source_files"], serde_json::json!(["src/lib.rs"]));
            let modules: Vec<_> = request["proof"]["sources"]
                .as_array()
                .unwrap()
                .iter()
                .map(|source| source["module"].as_str().unwrap().to_owned())
                .collect();
            assert_eq!(modules, ["Spec"], "{request}");
            assert!(evidence.join("rust/src/lib.rs").is_file());
            // A Lean file left in an earlier run's evidence is no proof input.
            fs::create_dir_all(evidence.join("authored")).unwrap();
            fs::write(evidence.join("authored/Stale.lean"), b"-- earlier copy\n").unwrap();
        }
        // Any other directory in the package is ordinary source discovery.
        if evidence.starts_with(package.join("proof")) {
            fs::remove_dir_all(&evidence).unwrap();
        }
    }

    // A target root inside the destination is a verification input.
    let out = package.join("out");
    fs::write(
        package.join("Cargo.toml"),
        format!("{manifest}\n[lib]\npath = \"out/rust/src/lib.rs\"\n"),
    )
    .unwrap();
    let (output, receipt) =
        run_cargo_shortcut_probe(project.path(), &package, &out, &["--overwrite-artifacts"]);
    assert_result(&output, 2, "", "");
    assert_eq!(receipt["phase"], "retention", "{receipt}");
    assert!(receipt["detail"].as_str().unwrap().contains("verification input"), "{receipt}");
    assert_eq!(fs::read(out.join("rust/src/lib.rs")).unwrap(), b"pub fn zero() -> u64 { 0 }\n");
}

/// Before it modifies an existing `--overwrite-artifacts` destination, a
/// Cargo-mode run refuses one that holds the root of any package target,
/// and one whose package targets it cannot list, even when the run would
/// fail early anyway (here: a missing `--proof-dir`).
#[test]
fn cargo_overwrite_refuses_destinations_holding_any_target_root() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let package = project.path().join("package");
    let out = package.join("out");
    let header = "[package]\nname = \"targets\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    let lib = b"pub fn zero() -> u64 { 0 }\n";
    for (manifest, config, expected) in [
        ("[lib]\npath = \"out/rust/src/lib.rs\"\n", None, "verification input"),
        ("[lib]\npath = \"out/lean-lib/lib.rs\"\n", None, "verification input"),
        (
            "[[bin]]\nname = \"extra\"\npath = \"out/rust/src/main.rs\"\n",
            None,
            "verification input",
        ),
        ("", Some("[build]\nrustflags = []\n"), "cannot list the Cargo targets"),
    ] {
        let _ = fs::remove_dir_all(&package);
        fs::create_dir_all(package.join("src")).unwrap();
        fs::create_dir_all(out.join("rust/src")).unwrap();
        fs::create_dir_all(out.join("lean-lib")).unwrap();
        fs::write(package.join("Cargo.toml"), format!("{header}\n{manifest}")).unwrap();
        fs::write(package.join("src/lib.rs"), lib).unwrap();
        fs::write(out.join(".cargo-anneal-artifacts"), "cargo-anneal verification artifacts\n")
            .unwrap();
        fs::write(out.join("result.json"), b"{\"status\":\"crate_verified\"}").unwrap();
        for file in ["rust/src/lib.rs", "rust/src/main.rs", "lean-lib/lib.rs"] {
            fs::write(out.join(file), lib).unwrap();
        }
        if let Some(config) = config {
            fs::create_dir(package.join(".cargo")).unwrap();
            fs::write(package.join(".cargo/config.toml"), config).unwrap();
        }
        let (output, receipt) =
            run_cargo_shortcut_probe(project.path(), &package, &out, &["--overwrite-artifacts"]);
        assert_result(&output, 2, "", "");
        assert_eq!(receipt["phase"], "retention", "{receipt}");
        assert!(receipt["detail"].as_str().unwrap().contains(expected), "{receipt}");
        assert_eq!(fs::read(out.join("result.json")).unwrap(), b"{\"status\":\"crate_verified\"}");
        for file in ["rust/src/lib.rs", "rust/src/main.rs", "lean-lib/lib.rs"] {
            assert_eq!(fs::read(out.join(file)).unwrap(), lib, "{file}");
        }
    }
}

fn seed_pkg(root: &Path, extra: &str) -> (std::path::PathBuf, std::path::PathBuf) {
    use std::fs;
    let (pkg, out) = (root.join("pkg"), root.join("pkg/out"));
    let _ = fs::remove_dir_all(&pkg);
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::create_dir(pkg.join("proof")).unwrap();
    fs::create_dir_all(out.join("rust/src")).unwrap();
    let toml = format!("[package]\nname=\"t\"\nversion=\"0.1.0\"\nedition=\"2024\"\n{extra}");
    fs::write(pkg.join("Cargo.toml"), toml).unwrap();
    fs::write(pkg.join("src/lib.rs"), b"pub fn z() -> u64 { 0 }\n").unwrap();
    fs::write(pkg.join("proof/Spec.lean"), b"-- s\n").unwrap();
    fs::write(out.join(".cargo-anneal-artifacts"), "cargo-anneal verification artifacts\n")
        .unwrap();
    fs::write(out.join("result.json"), b"{\"status\":\"crate_verified\"}").unwrap();
    fs::write(out.join("rust/src/t.rs"), b"keep").unwrap();
    (pkg, out)
}

fn chk_ret(root: &Path, pkg: &Path, dest: &Path, ex: &[&str], pat: &str) -> serde_json::Value {
    let (o, r) = run_cargo_shortcut_probe(root, pkg, dest, ex);
    assert_result(&o, 2, "", "");
    assert!(r["status"] == "tool_failed" && r["phase"] == "retention");
    assert!(r.get("artifacts").is_none() && r["detail"].as_str().unwrap().contains(pat), "{r}");
    r
}

#[test]
fn cargo_shortcut_hardening_protects_targets_and_package_dirs() {
    use std::fs;
    let p = tempfile::tempdir().unwrap();
    for sec in ["[[example]]", "[[test]]", "[[bench]]"] {
        let (pkg, out) =
            seed_pkg(p.path(), &format!("{sec}\nname=\"x\"\npath=\"out/rust/src/t.rs\"\n"));
        chk_ret(p.path(), &pkg, &out, &["--overwrite-artifacts"], "verification input");
        assert_eq!(fs::read(out.join("rust/src/t.rs")).unwrap(), b"keep");
        assert_eq!(fs::read(out.join("result.json")).unwrap(), b"{\"status\":\"crate_verified\"}");
    }
    let (pkg, _) = seed_pkg(p.path(), "");
    for (dest, pat) in [
        (pkg.clone(), "verification input"),
        (pkg.join("src"), "verification input"),
        (pkg.join("proof"), "verification input"),
        (p.path().to_path_buf(), "working directory"),
    ] {
        chk_ret(p.path(), &pkg, &dest, &["--overwrite-artifacts"], pat);
    }
    assert!(
        pkg.join("Cargo.toml").is_file()
            && pkg.join("src/lib.rs").is_file()
            && pkg.join("proof/Spec.lean").is_file()
    );
}

#[test]
fn cargo_shortcut_hardening_rejects_foreign_marker_and_symlinks() {
    use std::fs;
    let p = tempfile::tempdir().unwrap();
    let (pkg, out) = seed_pkg(p.path(), "");
    let m = out.join(".cargo-anneal-artifacts");
    let chk = |dest: &Path, pat: &str| {
        chk_ret(p.path(), &pkg, dest, &["--overwrite-artifacts"], pat);
    };
    fs::remove_file(&m).unwrap();
    chk(&out, "lacks the .cargo-anneal-artifacts marker");
    fs::write(&m, b"wrong\n").unwrap();
    chk(&out, "lacks the .cargo-anneal-artifacts marker");
    fs::write(&m, "cargo-anneal verification artifacts\n").unwrap();
    fs::write(out.join("caller.txt"), b"keep").unwrap();
    chk(&out, "contains caller.txt, which cargo-anneal does not produce");
    assert_eq!(fs::read(out.join("caller.txt")).unwrap(), b"keep");
    fs::remove_file(out.join("caller.txt")).unwrap();
    fs::remove_file(out.join("result.json")).unwrap();
    fs::create_dir(out.join("result.json")).unwrap();
    chk(&out, "different file type");
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym = p.path().join("sym-out");
        symlink(&out, &sym).unwrap();
        chk(&sym, "it is a symlink");
        fs::remove_dir(out.join("result.json")).unwrap();
        symlink(pkg.join("src/lib.rs"), out.join("result.json")).unwrap();
        chk(&out, "as a symlink");
        assert_eq!(fs::read(pkg.join("src/lib.rs")).unwrap(), b"pub fn z() -> u64 { 0 }\n");
    }
}

#[test]
fn cargo_shortcut_hardening_requires_artifacts_and_rerun_guard() {
    use std::fs;
    let p = tempfile::tempdir().unwrap();
    let (pkg, out) = seed_pkg(p.path(), "");
    fs::remove_dir_all(&out).unwrap();
    for route in [Route::Direct, Route::Cargo] {
        let mut c = command(route, p.path());
        let a = "verify --manifest-path pkg/Cargo.toml --proof-dir pkg/proof --overwrite-artifacts";
        c.args(a.split(' '));
        #[cfg(not(feature = "setup"))]
        c.args(["--capture", "c", "--sysroot", "s", "--lean", "l"]);
        let o = c.output().unwrap();
        assert_eq!((o.status.code(), o.stdout.is_empty()), (Some(2), true), "{o:?}");
        assert!(
            String::from_utf8_lossy(&o.stderr)
                .contains("--overwrite-artifacts` requires `--artifacts")
        );
    }
    let (o1, r1) = run_cargo_shortcut_probe(p.path(), &pkg, &out, &[]);
    assert_result(&o1, 2, "", "");
    assert_eq!(r1["phase"], "capture-tool", "{r1}");
    let req_bytes = fs::read(out.join("request.json")).unwrap();
    let r2 = chk_ret(p.path(), &pkg, &out, &[], "already exists");
    assert!(r2["hint"].as_str().unwrap().contains("--overwrite-artifacts"), "{r2}");
    assert_eq!(fs::read(out.join("request.json")).unwrap(), req_bytes);
    let mut c3 = command(Route::Cargo, p.path());
    let b = "verify --format json --manifest-path pkg/Cargo.toml --proof-dir pkg/proof --overwrite-artifacts --artifacts pkg/out --capture missing-cap --sysroot .";
    c3.args(b.split(' '));
    #[cfg(not(feature = "setup"))]
    c3.args(["--lean", "missing-lean"]);
    let o3 = c3.output().unwrap();
    assert_result(&o3, 2, "", "");
    let r3: serde_json::Value = serde_json::from_slice(&o3.stdout).unwrap();
    assert_eq!(r3["phase"], "capture-tool", "{r3}");
}
