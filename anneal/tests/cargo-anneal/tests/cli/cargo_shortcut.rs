// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The Cargo-mode shortcut: source namespace, overwrite handling, target
//! paths, and `CARGO_HOME`.

#[path = "cargo_shortcut/cargo_home.rs"]
mod cargo_home;
#[path = "cargo_shortcut/overwrite.rs"]
mod overwrite;
#[path = "cargo_shortcut/target_paths.rs"]
mod target_paths;

use super::*;

#[test]
fn cargo_shortcut_declares_only_its_documented_source_namespace() {
    use std::fs;
    let project = tempfile::tempdir().unwrap();
    let package = project.path().join("package");
    fs::create_dir_all(package.join("src")).unwrap();
    fs::create_dir(package.join("proof")).unwrap();
    fs::create_dir(package.join(".hidden")).unwrap();
    fs::create_dir(package.join("target")).unwrap();
    fs::create_dir(package.join("benches")).unwrap();
    fs::create_dir(package.join("tests")).unwrap();
    fs::create_dir(package.join("examples")).unwrap();
    fs::write(
        package.join("Cargo.toml"),
        "[package]\nname = \"source_namespace\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
         [features]\ndefault = [\"std\"]\nstd = []\ni128 = []\n\n\
         [dev-dependencies]\nquickcheck = { path = \"../unused-dev\" }\n",
    )
    .unwrap();
    fs::create_dir_all(project.path().join("unused-dev/src")).unwrap();
    fs::write(
        project.path().join("unused-dev/Cargo.toml"),
        "[package]\nname = \"quickcheck\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(project.path().join("unused-dev/src/lib.rs"), b"").unwrap();
    fs::write(package.join("src/lib.rs"), b"pub fn zero() -> u64 { include!(\"zero.inc\") }\n")
        .unwrap();
    fs::write(package.join("src/unused.rs"), b"unused declared input\n").unwrap();
    fs::write(package.join("src/zero.inc"), b"0u64\n").unwrap();
    fs::write(package.join(".hidden/ignored.rs"), b"not a shortcut input\n").unwrap();
    fs::write(package.join("target/ignored.rs"), b"not a shortcut input\n").unwrap();
    fs::write(package.join("benches/bench.rs"), b"not a shortcut input\n").unwrap();
    fs::write(package.join("tests/it.rs"), b"not a shortcut input\n").unwrap();
    fs::write(package.join("examples/demo.rs"), b"not a shortcut input\n").unwrap();
    fs::write(package.join("proof/Spec.lean"), b"not compiled by this check\n").unwrap();
    let evidence = project.path().join("evidence");
    // A missing capture tool stops after request construction and staging,
    // so this checks actual shortcut inventory without compiling the fixture.
    let mut child = command(Route::Direct, project.path());
    let mut paths = vec![Path::new(env!("CARGO")).parent().unwrap().to_path_buf()];
    if let Some(path) = env::var_os("PATH") {
        paths.extend(env::split_paths(&path));
    }
    child
        .env("PATH", env::join_paths(paths).unwrap())
        .args(["verify", "--format", "json"])
        .arg("--manifest-path")
        .arg(package.join("Cargo.toml"))
        .arg("--proof-dir")
        .arg(package.join("proof"))
        .arg("--capture")
        .arg(project.path().join("missing-capture"))
        .arg("--sysroot")
        .arg(project.path())
        .arg("--artifacts")
        .arg(&evidence);
    #[cfg(not(feature = "setup"))]
    child.arg("--lean").arg(project.path().join("missing-lean"));
    let output = child.output().unwrap();
    assert_result(&output, 2, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["schema_version"], 3);
    assert_eq!(receipt["taint_reasons"], serde_json::json!([]));
    assert_eq!(receipt["phase"], "capture-tool", "{receipt}");
    let request: serde_json::Value =
        serde_json::from_slice(&fs::read(evidence.join("request.json")).unwrap()).unwrap();
    assert_eq!(
        request["compilation"]["source_files"],
        serde_json::json!(["src/lib.rs", "src/unused.rs"])
    );
    assert_eq!(
        request["compilation"]["cfg"],
        serde_json::json!(["feature=\"default\"", "feature=\"std\""])
    );
    assert!(!evidence.join("rust/src/zero.inc").exists());
    assert!(!evidence.join("rust/.hidden").exists());
    assert!(!evidence.join("rust/target").exists());
    assert!(!evidence.join("rust/benches").exists());
    assert!(!evidence.join("rust/tests").exists());
    assert!(!evidence.join("rust/examples").exists());
    assert!(!evidence.join("rust/proof").exists());
}

fn run_cargo_shortcut_probe(
    project: &Path,
    package: &Path,
    evidence: &Path,
    extra_args: &[&str],
) -> (std::process::Output, serde_json::Value) {
    let mut child = command(Route::Direct, project);
    let mut paths = vec![Path::new(env!("CARGO")).parent().unwrap().to_path_buf()];
    if let Some(path) = env::var_os("PATH") {
        paths.extend(env::split_paths(&path));
    }
    child
        .env("PATH", env::join_paths(paths).unwrap())
        .args(["verify", "--format", "json"])
        .arg("--manifest-path")
        .arg(package.join("Cargo.toml"))
        .arg("--proof-dir")
        .arg(package.join("proof"))
        .args(extra_args)
        .arg("--capture")
        .arg(project.join("missing-capture"))
        .arg("--sysroot")
        .arg(project)
        .arg("--artifacts")
        .arg(evidence);
    #[cfg(not(feature = "setup"))]
    child.arg("--lean").arg(project.join("missing-lean"));
    let output = child.output().unwrap();
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    (output, receipt)
}

fn mk(d: &Path, n: &str, toml: &str, files: &[(&str, &[u8])]) -> std::path::PathBuf {
    let p = d.join(n);
    for (rel, body) in files {
        let f = p.join(rel);
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
        std::fs::write(f, body).unwrap();
    }
    std::fs::write(
        p.join("Cargo.toml"),
        format!("[package]\nname=\"my-pkg\"\nversion=\"0.1.0\"\nedition=\"2024\"\n{toml}"),
    )
    .unwrap();
    p
}

#[test]
fn cargo_shortcut_feature_flags_and_dependency_rejections() {
    let d = tempfile::tempdir().unwrap();
    let r = d.path();
    let b = &[("src/lib.rs", &b""[..]), ("proof/Spec.lean", b"-- ok\n")];
    let f = "[features]\ndefault=[\"std\"]\nstd=[]\ni128=[]\next=[\"i128\"]\n";
    let pkg = mk(r, "fp", f, b);
    for (i, (extra, want)) in [
        (&["--no-default-features"][..], &[][..]),
        (&["--no-default-features", "--features", "ext"], &["ext", "i128"]),
        (
            &["--no-default-features", "--features", "ext,std", "--features", "i128"],
            &["ext", "i128", "std"],
        ),
        (&["--no-default-features", "--all-features"], &["default", "ext", "i128", "std"]),
    ]
    .into_iter()
    .enumerate()
    {
        let ev = r.join(format!("ev-ok-{i}"));
        let (out, rec) = run_cargo_shortcut_probe(r, &pkg, &ev, extra);
        assert!(out.status.code() == Some(2) && rec["phase"] == "capture-tool", "{rec}");
        let req: serde_json::Value =
            serde_json::from_slice(&std::fs::read(ev.join("request.json")).unwrap()).unwrap();
        let exp: Vec<_> = want.iter().map(|s| format!("feature=\"{s}\"")).collect();
        assert_eq!(req["compilation"]["cfg"], serde_json::json!(exp), "{extra:?}");
    }
    let _dep = mk(r, "dep", "", &[("src/lib.rs", b"")]);
    let dt = "[dependencies]\nfoo={path=\"../dep\",optional=true}\n[features]\nbad=[\"dep:foo\"]\n";
    let df = mk(r, "df", dt, b);
    let ud = mk(r, "ud", "[dependencies]\ndep={path=\"../dep\"}\n", b);
    for (i, (p, ex, nd)) in [
        (&pkg, &["--features", "bogus"][..], "does not have feature `bogus`"),
        (&pkg, &["--features", "dep:opt"], "cannot activate dependency feature `dep:opt`"),
        (&pkg, &["--features", "opt/std"], "cannot activate dependency feature `opt/std`"),
        (&df, &["--features", "bad"], "activates dependency `foo`"),
        (&ud, &[], "dependency-free crate"),
    ]
    .into_iter()
    .enumerate()
    {
        let ev = r.join(format!("ev-b{i}"));
        let (out, rec) = run_cargo_shortcut_probe(r, p, &ev, ex);
        assert_result(&out, 1, "", "");
        assert!(rec["status"] == "unsupported" && rec["phase"] == "cargo", "{rec}");
        assert!(rec["detail"].as_str().unwrap_or("").contains(nd), "{rec}");
        assert!(!ev.join("request.json").exists());
    }
}

#[test]
fn cargo_shortcut_nested_sources_flags_and_fail_closed_packages() {
    let d = tempfile::tempdir().unwrap();
    let r = d.path();
    let ok = mk(
        r,
        "ok",
        "",
        &[
            ("src/lib.rs", b"mod sub;\n"),
            ("src/sub/mod.rs", b"pub fn z() -> u64 { 0 }\n"),
            ("src/sub/note.txt", b"no"),
            ("proof/Spec.lean", b"-- ok\n"),
            ("proof/Spec/Aux.lean", b"-- ok\n"),
            ("proof/Sub/Lemma.lean", b"-- ok\n"),
        ],
    );
    let ev = r.join("ev-ok");
    let (out, rec) =
        run_cargo_shortcut_probe(r, &ok, &ev, &["--panic", "abort", "--overflow-checks"]);
    assert!(out.status.code() == Some(2) && rec["phase"] == "capture-tool", "{rec}");
    let req: serde_json::Value =
        serde_json::from_slice(&std::fs::read(ev.join("request.json")).unwrap()).unwrap();
    let c = &req["compilation"];
    assert!(c["crate_name"] == "my_pkg" && c["panic"] == "abort" && c["overflow_checks"] == true);
    assert_eq!(c["source_files"], serde_json::json!(["src/lib.rs", "src/sub/mod.rs"]));
    assert_eq!(
        req["proof"]["sources"],
        serde_json::json!([
            {"role": "specification", "module": "Spec", "path": "Spec.lean"},
            {"role": "specification", "module": "Spec.Aux", "path": "Spec/Aux.lean"},
            {"role": "proof", "module": "Sub.Lemma", "path": "Sub/Lemma.lean"},
        ])
    );
    let _m = mk(r, "ws/m", "", &[("src/lib.rs", b"")]);
    let ws = r.join("ws");
    std::fs::write(ws.join("Cargo.toml"), "[workspace]\nmembers=[\"m\"]\n").unwrap();
    let np = mk(r, "np", "", &[("src/lib.rs", b"")]);
    let mt = mk(r, "mt", "", &[("src/lib.rs", b""), ("src/main.rs", b"fn main(){}\n")]);
    let nt = mk(r, "nt", "[[example]]\nname=\"e\"\n", &[("examples/e.rs", b"fn main(){}\n")]);
    let bl =
        mk(r, "bl", "build=\"build.rs\"\n", &[("src/lib.rs", b""), ("build.rs", b"fn main(){}\n")]);
    for (i, (p, rc, st, ph, nd)) in [
        (r.join("missing"), 2, "tool_failed", "cargo", "cannot inspect Cargo manifest"),
        (np, 2, "tool_failed", "proof", "cannot inspect proof directory"),
        (ws, 1, "unsupported", "cargo", "virtual workspace"),
        (mt, 1, "unsupported", "cargo", "single library or binary target"),
        (nt, 1, "unsupported", "cargo", "single library or binary target"),
        (bl, 1, "unsupported", "cargo", "build scripts"),
    ]
    .into_iter()
    .enumerate()
    {
        let ev_bad = r.join(format!("ev-f{i}"));
        let (out, rec) = run_cargo_shortcut_probe(r, &p, &ev_bad, &[]);
        assert_result(&out, rc, "", "");
        assert!(rec["status"] == st && rec["phase"] == ph, "{i}: {rec}");
        assert!(rec["detail"].as_str().unwrap_or("").contains(nd), "{i}: {rec}");
        assert!(!ev_bad.join("request.json").exists(), "{i}");
    }
}
