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
