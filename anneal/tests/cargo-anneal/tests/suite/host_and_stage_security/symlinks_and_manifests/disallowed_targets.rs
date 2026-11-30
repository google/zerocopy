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
use crate::helpers::{
    SCALAR_PROOF, SCALAR_SPEC, expect_verified, new_workspace, write_scalar_baseline,
};

fn cargo_inv<'a>(
    s: &StagedWorkspace,
    m: &'a Path,
    pd: Option<&'a Path>,
    extra: &[&'a str],
) -> anneal_testkit::Invocation {
    let mut args = vec![OsStr::new("--manifest-path"), m.as_os_str()];
    if let Some(p) = pd {
        args.extend([OsStr::new("--proof-dir"), p.as_os_str()]);
    }
    args.extend(extra.iter().map(OsStr::new));
    with_host_cargo_env(s, verify_invocation(&args))
}

fn mk_dep(work: &Path, name: &str) -> String {
    let d = work.join(name);
    fs::create_dir_all(d.join("src")).unwrap();
    fs::write(
        d.join("Cargo.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
    )
    .unwrap();
    fs::write(d.join("src/lib.rs"), "").unwrap();
    d.display().to_string()
}

fn ok(s: &StagedWorkspace, pd: &Path, pkg: &Path, ex: &[&str], w: (&str, &str, &str, &str, &str)) {
    let r = run_verify_inv(s, &cargo_inv(s, &pkg.join("Cargo.toml"), Some(pd), ex));
    let rec = expect_verified(&r, "crate_verified", true);
    let srcs: Vec<_> = rec
        .sources
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v["relative_path"].as_str())
        .collect();
    assert_eq!(srcs, vec![w.0], "{srcs:?}");
    let c = &rec.configuration;
    assert_eq!(
        (c["crate_name"].as_str(), c["crate_type"].as_str(), c["edition"].as_str()),
        (Some(w.1), Some(w.2), Some(w.3))
    );
    assert!(c["cfg"].as_array().unwrap().iter().any(|v| v.as_str() == Some(w.4)), "{c:?}");
}

#[test]
fn rejects_disallowed_cargo_features_target_types_and_workspace_overrides() {
    let staged = new_workspace("anneal-disallowed-cargo-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    let dp = mk_dep(work, "dep_crate");
    let hdr = "[package]\nname = \"c\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    let lib = "[lib]\npath = \"lib.rs\"\n";
    let opt = format!("[dependencies]\nopt_dep = {{ path = {dp:?}, optional = true }}\n");
    fs::write(work.join("outside.rs"), SCALAR_SOURCE).unwrap();
    let abs_out = fs::canonicalize(work.join("outside.rs")).unwrap().display().to_string();
    let single = "Cargo shortcut requires a single library or binary target";

    for (i, (toml, ex, msg)) in [
        (format!("{hdr}{lib}[build-dependencies]\nbd = {{ path = {dp:?} }}\n"), &[][..], "Cargo shortcut requires a dependency-free crate"),
        (format!("{hdr}[lib]\npath = \"lib.rs\"\ncrate-type = [\"cdylib\"]\n"), &[][..], single),
        (format!("{hdr}[lib]\npath = \"lib.rs\"\ncrate-type = [\"staticlib\"]\n"), &[][..], single),
        (format!("{hdr}[lib]\npath = \"lib.rs\"\ncrate-type = [\"dylib\"]\n"), &[][..], single),
        (format!("{hdr}[[bench]]\nname = \"bn\"\npath = \"lib.rs\"\n"), &[][..], single),
        (format!("{hdr}[[test]]\nname = \"tn\"\npath = \"lib.rs\"\n"), &[][..], single),
        (format!("{hdr}{lib}{opt}[features]\ndefault = [\"bad\"]\nbad = [\"opt_dep/s\"]\n"), &[][..], "activates dependency `opt_dep`"),
        (format!("{hdr}{lib}{opt}"), &["--features", "dep:opt_dep"][..], "cannot activate dependency feature `dep:opt_dep`"),
        (format!("{hdr}{lib}{opt}"), &["--features", "opt_dep/s"][..], "cannot activate dependency feature `opt_dep/s`"),
        (format!("{hdr}{lib}"), &["--features", "missing_f"][..], "does not have feature `missing_f`"),
        (format!("{hdr}[lib]\npath = \"lib.rs\"\n[features]\nf1 = []\n"), &["--features", "f1, missing_f"][..], "does not have feature `missing_f`"),
        (format!("{hdr}{lib}{opt}[features]\nw = [\"dep:opt_dep\"]\n"), &["--all-features"][..], "activates dependency `opt_dep`"),
        (format!("{hdr}[[bin]]\nname = \"b\"\npath = \"lib.rs\"\nrequired-features = [\"need\"]\n[features]\nneed = []\n"), &[][..], "target `b` requires Cargo feature `need`, which is not enabled"),
        (format!("{hdr}[lib]\npath = {abs_out:?}\n"), &[][..], "target root escapes package"),
    ].into_iter().enumerate() {
        let pkg = work.join(format!("neg-{i}"));
        fs::create_dir_all(&pkg).unwrap();
        fs::write(pkg.join("Cargo.toml"), toml).unwrap();
        fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
        let res = run_verify_inv(&staged, &cargo_inv(&staged, &pkg.join("Cargo.toml"), Some(&lean_dir), ex));
        expect_failed(&res, 1, "unsupported", Some("cargo"), msg);
    }

    let no_pd =
        staged.exec(&cargo_inv(&staged, &work.join("neg-0/Cargo.toml"), None, &[])).unwrap();
    no_pd.process.expect_code(2).unwrap();
    assert!(String::from_utf8_lossy(&no_pd.process.stderr).contains("--proof-dir"));

    let ws = work.join("ws-top");
    fs::create_dir_all(ws.join("ws/.cargo")).unwrap();
    fs::create_dir_all(ws.join("member/src")).unwrap();
    fs::write(ws.join("ws/Cargo.toml"), "[workspace]\nmembers = [\"../member\"]\n").unwrap();
    fs::write(ws.join("ws/.cargo/config.toml"), "[build]\nrustc = \"/bin/false\"\n").unwrap();
    fs::write(ws.join("member/Cargo.toml"), format!("{hdr}workspace = \"../ws\"\n")).unwrap();
    fs::write(ws.join("member/src/lib.rs"), SCALAR_SOURCE).unwrap();
    let ws_res = run_verify_inv(
        &staged,
        &cargo_inv(&staged, &ws.join("member/Cargo.toml"), Some(&lean_dir), &[]),
    );
    expect_failed(&ws_res, 1, "unsupported", Some("cargo"), "compiler overrides");
}

#[test]
fn accepts_rlib_no_default_features_weak_dep_and_bin_required_features() {
    let staged = new_workspace("anneal-cargo-positive-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    fs::create_dir_all(lean_dir.join(".hidden")).unwrap();
    fs::write(lean_dir.join(".hidden/Bad.lean"), "invalid lean syntax !!!\n").unwrap();
    fs::write(lean_dir.join("Spec.lean"), SCALAR_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), SCALAR_PROOF).unwrap();
    let opt = mk_dep(work, "opt");

    let rlib = work.join("rlib-pkg");
    for d in ["examples", "tests", ".hidden", "target"] {
        fs::create_dir_all(rlib.join(d)).unwrap();
    }
    fs::write(
        rlib.join("Cargo.toml"),
        format!(
            "[package]\nname = \"my-rlib\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\
             [lib]\ncrate-type = [\"rlib\"]\npath = \"examples/custom_lib.rs\"\n\
             [[example]]\nname = \"bad_ex\"\npath = \"examples/bad.rs\"\n\
             [dependencies]\nopt = {{ path = {opt:?}, optional = true }}\n\
             [features]\ndefault = [\"bad\"]\nbad = [\"dep:opt\"]\nweak = [\"opt?/s\"]\n",
        ),
    )
    .unwrap();
    fs::write(
        rlib.join("examples/custom_lib.rs"),
        format!("#[cfg(not(feature = \"weak\"))] compile_error!(\"no weak\");\n#[cfg(feature = \"bad\")] compile_error!(\"bad leaked\");\n{SCALAR_SOURCE}"),
    ).unwrap();
    for bad in ["examples/bad.rs", "tests/bad.rs", ".hidden/bad.rs", "target/bad.rs"] {
        fs::write(rlib.join(bad), "compile_error!(\"must not stage\");\n").unwrap();
    }
    let chk = |p: &Path, ex: &[&str], w| ok(&staged, &lean_dir, p, ex, w);
    chk(
        &rlib,
        &["--no-default-features", "--features", "weak"],
        ("examples/custom_lib.rs", "my_rlib", "lib", "2021", "feature=\"weak\""),
    );

    let bin = work.join("bin-pkg");
    fs::create_dir_all(bin.join("src")).unwrap();
    fs::write(
        bin.join("Cargo.toml"),
        "[package]\nname = \"my_bin\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         [[bin]]\nname = \"my_bin\"\npath = \"src/main.rs\"\nrequired-features = [\"need\"]\n\
         [[example]]\nname = \"ex\"\npath = \"src/non_primary.rs\"\n[features]\nneed = []\n",
    )
    .unwrap();
    fs::write(
        bin.join("src/main.rs"),
        format!("#![no_main]\n#[cfg(not(feature = \"need\"))] compile_error!(\"no need\");\n{SCALAR_SOURCE}"),
    ).unwrap();
    fs::write(bin.join("src/non_primary.rs"), "compile_error!(\"non-primary staged\");\n").unwrap();
    chk(
        &bin,
        &["--features", "need"],
        ("src/main.rs", "my_bin", "bin", "2024", "feature=\"need\""),
    );
}
