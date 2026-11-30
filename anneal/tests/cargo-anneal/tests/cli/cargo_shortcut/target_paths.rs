// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cargo-mode target paths: an `rlib` library with a shared `[[test]]`
//! path, a primary library under `tests/`, and a binary gated on
//! `required-features`.

use super::*;

#[test]
fn cargo_shortcut_handles_rlib_shared_target_paths_and_bin_required_features() {
    use std::fs;
    // 1. `[lib] crate-type = ["rlib"]` with a non-primary target outside
    // top-level `tests/`/`benches/`/`examples/` and a shared `[[test]]` path.
    let project = tempfile::tempdir().unwrap();
    let pkg_rlib = project.path().join("rlib-pkg");
    fs::create_dir_all(pkg_rlib.join("src")).unwrap();
    fs::create_dir(pkg_rlib.join("proof")).unwrap();
    fs::write(
        pkg_rlib.join("Cargo.toml"),
        "[package]\nname = \"rlib_pkg\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
         [lib]\ncrate-type = [\"rlib\"]\npath = \"src/lib.rs\"\n\n\
         [[bench]]\nname = \"custom_bench\"\npath = \"src/custom_bench.rs\"\n\n\
         [[test]]\nname = \"shared_path\"\npath = \"src/lib.rs\"\n",
    )
    .unwrap();
    fs::write(pkg_rlib.join("src/lib.rs"), b"pub fn id(x: u64) -> u64 { x }\n").unwrap();
    fs::write(pkg_rlib.join("src/custom_bench.rs"), b"fn main() {}\n").unwrap();
    fs::write(pkg_rlib.join("proof/Spec.lean"), b"-- placeholder\n").unwrap();
    let ev_rlib = project.path().join("ev-rlib");
    let (out_rlib, rec_rlib) = run_cargo_shortcut_probe(project.path(), &pkg_rlib, &ev_rlib, &[]);
    assert_result(&out_rlib, 2, "", "");
    assert_eq!(rec_rlib["phase"], "capture-tool", "{rec_rlib}");
    let req_rlib: serde_json::Value =
        serde_json::from_slice(&fs::read(ev_rlib.join("request.json")).unwrap()).unwrap();
    assert_eq!(req_rlib["compilation"]["crate_type"], "lib");
    assert_eq!(req_rlib["compilation"]["source_files"], serde_json::json!(["src/lib.rs"]));

    // 2. Primary `[lib]` placed inside `tests/lib.rs` with Cargo autotests
    // enabled keeps `tests/lib.rs` while still filtering `tests/other.rs`.
    let pkg_tests_lib = project.path().join("tests-lib-pkg");
    fs::create_dir_all(pkg_tests_lib.join("tests")).unwrap();
    fs::create_dir(pkg_tests_lib.join("proof")).unwrap();
    fs::write(
        pkg_tests_lib.join("Cargo.toml"),
        "[package]\nname = \"tests_lib_pkg\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
         [lib]\npath = \"tests/lib.rs\"\n",
    )
    .unwrap();
    fs::write(pkg_tests_lib.join("tests/lib.rs"), b"pub fn one() -> u64 { 1 }\n").unwrap();
    fs::write(pkg_tests_lib.join("tests/other.rs"), b"#[test] fn t() {}\n").unwrap();
    fs::write(pkg_tests_lib.join("proof/Spec.lean"), b"-- placeholder\n").unwrap();
    let ev_tests_lib = project.path().join("ev-tests-lib");
    let (out_tl, rec_tl) =
        run_cargo_shortcut_probe(project.path(), &pkg_tests_lib, &ev_tests_lib, &[]);
    assert_result(&out_tl, 2, "", "");
    assert_eq!(rec_tl["phase"], "capture-tool", "{rec_tl}");
    let req_tl: serde_json::Value =
        serde_json::from_slice(&fs::read(ev_tests_lib.join("request.json")).unwrap()).unwrap();
    assert_eq!(req_tl["compilation"]["crate_root"], "tests/lib.rs");
    assert_eq!(req_tl["compilation"]["source_files"], serde_json::json!(["tests/lib.rs"]));

    // 3. `[[bin]]` with `required-features` fails closed unless enabled.
    let pkg_bin = project.path().join("bin-req-feat");
    fs::create_dir_all(pkg_bin.join("src")).unwrap();
    fs::create_dir(pkg_bin.join("proof")).unwrap();
    fs::write(
        pkg_bin.join("Cargo.toml"),
        "[package]\nname = \"bin_req\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
         [[bin]]\nname = \"bin_req\"\npath = \"src/main.rs\"\nrequired-features = [\"cli\"]\n\n\
         [features]\ncli = []\n",
    )
    .unwrap();
    fs::write(pkg_bin.join("src/main.rs"), b"fn main() {}\n").unwrap();
    fs::write(pkg_bin.join("proof/Spec.lean"), b"-- placeholder\n").unwrap();
    let ev_bin_fail = project.path().join("ev-bin-fail");
    let (out_bf, rec_bf) = run_cargo_shortcut_probe(project.path(), &pkg_bin, &ev_bin_fail, &[]);
    assert_result(&out_bf, 1, "", "");
    assert_eq!(rec_bf["status"], "unsupported", "{rec_bf}");
    assert_eq!(rec_bf["phase"], "cargo", "{rec_bf}");
    assert!(
        rec_bf["detail"].as_str().unwrap_or_default().contains("requires Cargo feature `cli`"),
        "{rec_bf}"
    );
    let ev_bin_ok = project.path().join("ev-bin-ok");
    let (out_bo, rec_bo) =
        run_cargo_shortcut_probe(project.path(), &pkg_bin, &ev_bin_ok, &["--features", "cli"]);
    assert_result(&out_bo, 2, "", "");
    assert_eq!(rec_bo["phase"], "capture-tool", "{rec_bo}");
}

fn mk(root: &Path, dir: &str, tail: &str, files: &[(&str, &str)]) -> std::path::PathBuf {
    let pkg = root.join(dir);
    for (rel, body) in files {
        let p = pkg.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, body).unwrap();
    }
    let name = dir.rsplit('/').next().unwrap();
    let toml = if tail.starts_with("[workspace]") {
        tail.to_owned()
    } else {
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{tail}")
    };
    std::fs::create_dir_all(pkg.join("proof")).unwrap();
    std::fs::write(pkg.join("Cargo.toml"), toml).unwrap();
    std::fs::write(pkg.join("proof/Spec.lean"), "-- placeholder\n").unwrap();
    pkg
}

fn req(proj: &Path, pkg: &Path, tag: &str, args: &[&str]) -> serde_json::Value {
    let ev = proj.join(tag);
    let (out, rec) = run_cargo_shortcut_probe(proj, pkg, &ev, args);
    assert_result(&out, 2, "", "");
    assert_eq!(rec["phase"], "capture-tool", "{rec}");
    serde_json::from_slice(&std::fs::read(ev.join("request.json")).unwrap()).unwrap()
}

fn bad(proj: &Path, pkg: &Path, tag: &str, args: &[&str], msg: &str) {
    let (out, rec) = run_cargo_shortcut_probe(proj, pkg, &proj.join(tag), args);
    assert_result(&out, 1, "", "");
    assert_eq!(
        (rec["status"].as_str(), rec["phase"].as_str()),
        (Some("unsupported"), Some("cargo")),
        "{rec}"
    );
    assert!(rec["detail"].as_str().unwrap_or_default().contains(msg), "{rec}");
}

#[test]
fn cargo_shortcut_rejects_unsupported_and_multi_target_layouts() {
    let proj = tempfile::tempdir().unwrap();
    let p = proj.path();
    let _m = mk(p, "ws/m", "", &[("src/lib.rs", "")]);
    let cases = [
        ("ws", "[workspace]\nmembers = [\"m\"]\n", &[][..], "virtual workspace"),
        ("pm", "[lib]\nproc-macro = true\n", &[("src/lib.rs", "")][..], "procedural macros"),
        ("bs", "", &[("src/lib.rs", ""), ("build.rs", "fn main() {}\n")][..], "build scripts"),
        ("cd", "[lib]\ncrate-type = [\"cdylib\"]\n", &[("src/lib.rs", "")][..], "single library"),
        ("two", "", &[("src/lib.rs", ""), ("src/main.rs", "fn main() {}\n")][..], "explicit"),
    ];
    for (i, (dir, tail, files, msg)) in cases.into_iter().enumerate() {
        let pkg = mk(p, dir, tail, files);
        bad(p, &pkg, &format!("ev-u{i}"), &[], msg);
    }
}

#[test]
fn cargo_shortcut_selects_bin_benches_lib_and_rejects_escape_and_ws_cfg() {
    let proj = tempfile::tempdir().unwrap();
    let p = proj.path();
    let bt = "[[bin]]\nname=\"hyphen-bin\"\npath=\"src/main.rs\"\n";
    let bin = mk(
        p,
        "hyphen-bin",
        bt,
        &[("src/main.rs", "fn main() {}\n"), ("benches/sub/h.rs", ""), ("examples/sub/h.rs", "")],
    );
    let rb = req(p, &bin, "ev-bin", &["--panic", "abort", "--overflow-checks"]);
    assert_eq!(rb["compilation"]["crate_type"], "bin");
    assert_eq!(rb["compilation"]["crate_name"], "hyphen_bin");
    assert_eq!(rb["compilation"]["panic"], "abort");
    assert_eq!(rb["compilation"]["overflow_checks"], true);
    assert_eq!(rb["compilation"]["source_files"], serde_json::json!(["src/main.rs"]));

    for (dir, root, other) in [
        ("bench_lib", "benches/lib.rs", "benches/o.rs"),
        ("ex_lib", "examples/lib.rs", "examples/o.rs"),
    ] {
        let pkg = mk(
            p,
            dir,
            &format!("[lib]\npath=\"{root}\"\n"),
            &[(root, ""), (other, "fn main() {}\n")],
        );
        let r = req(p, &pkg, &format!("ev-{dir}"), &[]);
        assert_eq!(r["compilation"]["crate_root"], root);
        assert_eq!(r["compilation"]["source_files"], serde_json::json!([root]));
    }

    std::fs::write(p.join("escape.rs"), "").unwrap();
    let esc = mk(p, "esc", "[lib]\npath=\"../escape.rs\"\n", &[]);
    let (oe, re) = run_cargo_shortcut_probe(p, &esc, &p.join("ev-esc"), &[]);
    assert_result(&oe, 1, "", "");
    assert_eq!(
        (re["status"].as_str(), re["phase"].as_str()),
        (Some("unsupported"), Some("request"))
    );
    assert!(re["detail"].as_str().unwrap_or_default().contains("empty compilation"), "{re}");

    let mem = mk(p, "sib/mem", "workspace = \"../ws\"\n", &[("src/lib.rs", "")]);
    std::fs::create_dir_all(p.join("sib/ws/.cargo")).unwrap();
    std::fs::write(p.join("sib/ws/Cargo.toml"), "[workspace]\nmembers = [\"../mem\"]\n").unwrap();
    std::fs::write(p.join("sib/ws/.cargo/config.toml"), "[build]\nrustflags = []\n").unwrap();
    bad(p, &mem, "ev-wcfg", &[], "table [build]");
}

#[test]
fn cargo_shortcut_resolves_all_no_default_transitive_and_required_features() {
    let proj = tempfile::tempdir().unwrap();
    let p = proj.path();
    let toml = "[[bin]]\nname=\"app\"\npath=\"src/main.rs\"\nrequired-features=[\"a\",\"c\"]\n\
         [features]\ndefault=[\"a\"]\na=[\"b\"]\nb=[]\nc=[]\n";
    let pkg = mk(p, "feat_pkg", toml, &[("src/main.rs", "fn main() {}\n")]);
    bad(p, &pkg, "ev-f0", &["--no-default-features"], "requires Cargo feature `a`");
    bad(p, &pkg, "ev-f1", &["--no-default-features", "--features", "a"], "Cargo feature `c`");
    for (tag, args, want) in [
        ("ev-f2", &["--no-default-features", "--features", "a, c"][..], &["a", "b", "c"][..]),
        ("ev-f3", &["--all-features"][..], &["a", "b", "c", "default"][..]),
    ] {
        let r = req(p, &pkg, tag, args);
        let exp: Vec<_> = want.iter().map(|f| format!("feature=\"{f}\"")).collect();
        assert_eq!(r["compilation"]["cfg"], serde_json::json!(exp));
    }
}

#[test]
fn cargo_shortcut_rejects_dependencies_and_invalid_feature_specs() {
    let proj = tempfile::tempdir().unwrap();
    let p = proj.path();
    let _dep = mk(p, "dep", "[features]\nstd = []\n", &[("src/lib.rs", "")]);
    let ot = "[dependencies]\ndep={path=\"../dep\",optional=true}\n\
         [features]\nuse_d=[\"dep:dep\"]\nsub=[\"dep/std\"]\nweak=[\"dep?/std\"]\n";
    let opt = mk(p, "opt", ot, &[("src/lib.rs", "")]);
    let rw = req(p, &opt, "ev-weak", &["--features", "weak"]);
    assert_eq!(rw["compilation"]["cfg"], serde_json::json!(["feature=\"weak\""]));
    for (i, (dir, tail, args, msg)) in [
        ("reg", "[dependencies]\ndep={path=\"../dep\"}\n", &[][..], "dependency-free"),
        ("bld", "[build-dependencies]\ndep={path=\"../dep\"}\n", &[][..], "dependency-free"),
        ("opt", "", &["--features", "use_d"][..], "activates dependency `dep`"),
        ("opt", "", &["--features", "sub"][..], "activates dependency `dep`"),
        ("opt", "", &["--features", "dep:dep"][..], "cannot activate dependency feature"),
        ("opt", "", &["--features", "nope"][..], "does not have feature `nope`"),
    ]
    .into_iter()
    .enumerate()
    {
        let pkg =
            if tail.is_empty() { opt.clone() } else { mk(p, dir, tail, &[("src/lib.rs", "")]) };
        bad(p, &pkg, &format!("ev-d{i}"), args, msg);
    }
}
