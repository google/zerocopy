// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Flag validation, `stdlib_crate` conflict, and early-failure taint
//! checks for `--allow-unstable-feature`.

use super::*;

pub(super) fn allow_unstable_feature_flag_validates_names_and_conflicts() {
    let project = tempfile::tempdir().unwrap();
    std::fs::write(project.path().join("lib.rs"), b"pub fn id(x: u8) -> u8 { x }\n").unwrap();
    for bad in [
        &["verify", "--request", "r.json", "--allow-unstable-feature", "*"][..],
        &["verify", "--request", "r.json", "--allow-unstable-feature", "Doc_cfg"][..],
        &["verify", "--request", "r.json", "--allow-unstable-feature", "doc_cfg,"][..],
        &["verify", "--request", "r.json", "--allow-unstable-feature=doc-cfg"][..],
        &[
            "verify",
            "--allow-unstable-feature",
            "doc_cfg",
            "rustc",
            "lib.rs",
            "--crate-name",
            "core",
            "--stdlib-crate",
            "core",
            "--select",
            "id",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ][..],
    ] {
        let output = command(Route::Direct, project.path()).args(bad).output().unwrap();
        assert_result(&output, 2, "", "error:");
        assert!(output.stdout.is_empty(), "{bad:?}: {output:?}");
    }
}

pub(super) fn allow_unstable_feature_flag_marks_early_failure_receipt_tainted() {
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    std::fs::write(&request, b"not JSON\n").unwrap();
    let mut cmd = command(Route::Direct, project.path());
    cmd.args([
        "verify",
        "--format",
        "json",
        "--allow-unstable-feature",
        "doc_cfg",
        "--allow-sorry-in-proof",
        "--request",
    ])
    .arg(&request);
    #[cfg(not(feature = "setup"))]
    cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let output = cmd.output().unwrap();
    assert_result(&output, 1, "", "--allow-unstable-feature");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        receipt["taint_reasons"],
        serde_json::json!(["sorry_in_proof", "unmodeled_unstable_features"]),
        "{receipt}"
    );
    assert_eq!(receipt["status"], "unsupported", "{receipt}");
}

pub(super) fn allow_unstable_feature_conflicts_with_stdlib_crate_request() {
    let project = tempfile::tempdir().unwrap();
    let request = project.path().join("request.json");
    std::fs::write(
        &request,
        br#"{
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "lib.rs",
                "crate_name": "core",
                "source_files": ["lib.rs"],
                "stdlib_crate": "core"
            },
            "scope": {"kind": "selected_unit", "roots": ["id"]},
            "proof": {"source_root": ".", "sources": []}
        }"#,
    )
    .unwrap();
    std::fs::write(project.path().join("lib.rs"), b"pub fn id(x: u8) -> u8 { x }\n").unwrap();
    let mut cmd = command(Route::Direct, project.path());
    cmd.args(["verify", "--format", "json", "--allow-unstable-feature", "doc_cfg", "--request"])
        .arg(&request);
    #[cfg(not(feature = "setup"))]
    cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let output = cmd.output().unwrap();
    assert_result(&output, 2, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["status"], "tool_failed", "{receipt}");
    assert_eq!(receipt["phase"], "request", "{receipt}");
    assert!(receipt["detail"].as_str().unwrap().contains("stdlib_crate"), "{receipt}");
}

#[test]
fn unstable_feature_name_boundaries_and_flag_conflicts_reject_exit_2() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    std::fs::write(d.join("lib.rs"), b"pub fn id() {}\n").unwrap();
    let chk = |args: &[&str]| {
        let out = command(Route::Direct, d).args(args).output().unwrap();
        assert_result(&out, 2, "", "error:");
        assert!(out.stdout.is_empty(), "{args:?}");
    };
    for args in [
        &["verify", "--crate-name", "", "--request", "r"][..],
        &["verify", "--format", "xml", "--request", "r"],
        &["verify", "--allow-unpinned-lean", "--request", "r"],
        &["verify", "--fast-check", "--format", "json", "--request", "r"],
        &["verify", "--fast-check", "--receipt-out", "o", "--request", "r"],
        &["verify", "--fast-check", "--artifacts", "a", "--request", "r"],
        &["verify", "--fast-check", "--paranoid-quorum", "--request", "r"],
    ] {
        chk(args);
    }
    let tail = ["--spec-file", "S=S.lean", "--proof-file", "P=P.lean"];
    chk(&[&["verify", "rustc", "lib.rs", "--crate-name", ""][..], &tail].concat());
    for (pre, mid) in [
        (&["verify", "--request", "r"][..], &[][..]),
        (&["verify"][..], &["--stdlib-crate", "alloc"][..]),
        (&["verify"][..], &["--edition", "2012"][..]),
        (&["verify"][..], &["--crate-type", "dylib"][..]),
        (&["verify"][..], &["--panic", "weird"][..]),
        (&["verify"][..], &["--spec-file", "S=S.lean"][..]),
        (&["verify"][..], &["--env", "K=1", "--env", "K=2"][..]),
        (&["verify", "--no-cache"][..], &["--no-rebuild-bundled"][..]),
        (&["verify", "--no-cache"][..], &["--olean-cache-dir", "c"][..]),
        (&["verify", "--no-cache"][..], &["--prebuilt-dir", "p"][..]),
    ] {
        let mut v = Vec::from(pre);
        v.extend_from_slice(&["rustc", "lib.rs", "--crate-name", "d"]);
        v.extend_from_slice(mid);
        v.extend_from_slice(&tail);
        chk(&v);
    }
    for f in ["", "1feat", "_feat", " doc_cfg", "doc_cfg ", "öc", "doc_Cfg", "a,1b"] {
        chk(&["verify", "--request", "r", "--allow-unstable-feature", f]);
    }
}

#[test]
fn valid_feature_boundaries_and_quiet_taint_propagate_via_cargo_route() {
    let dir = tempfile::tempdir().unwrap();
    let req = dir.path().join("req.json");
    std::fs::write(&req, b"not JSON\n").unwrap();
    let mut c1 = command(Route::Cargo, dir.path());
    let f1 =
        ["verify", "--format", "json", "--allow-unsandboxed-elaboration", "--allow-unpinned-lean"];
    let f2 = ["--lean", "fake-lean", "--allow-unstable-feature", "a,a1_b2"];
    c1.args(f1).args(f2).args(["--allow-unstable-feature", "a", "--request"]).arg(&req);
    #[cfg(not(feature = "setup"))]
    c1.args(["--capture", "cap", "--sysroot", "sys"]);
    let o1 = c1.output().unwrap();
    assert_result(&o1, 1, "", "TAINTED");
    let r1: serde_json::Value = serde_json::from_slice(&o1.stdout).unwrap();
    assert_eq!(
        (&r1["schema_version"], &r1["status"], &r1["phase"]),
        (&3.into(), &"unsupported".into(), &"request".into())
    );
    let got: Vec<_> =
        r1["taint_reasons"].as_array().unwrap().iter().filter_map(|v| v.as_str()).collect();
    assert_eq!(got, ["unmodeled_unstable_features", "unpinned_lean", "unsandboxed_elaboration"]);

    let mut c2 = command(Route::Direct, dir.path());
    let q_args = ["-q", "verify", "--format", "human", "--allow-unstable-feature", "a1_b2"];
    c2.args(q_args).arg("--request").arg(&req);
    #[cfg(not(feature = "setup"))]
    c2.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let o2 = c2.output().unwrap();
    assert_result(&o2, 1, "[TAINTED RUN: unmodeled_unstable_features]", "TAINTED");
    let out_s = String::from_utf8_lossy(&o2.stdout);
    assert!(out_s.contains("! TAINT    : unmodeled_unstable_features (--allow-unstable-feature)"));
    assert!(!out_s.contains("Detail"), "{out_s}");
}

#[cfg(unix)]
#[test]
fn stdlib_scope_and_captured_unstable_feature_invariants_fail_closed() {
    use std::{fs, os::unix::fs::PermissionsExt};
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    fs::write(d.join("lib.rs"), b"pub fn id() {}\n").unwrap();
    fs::write(d.join("Spec.lean"), b"-- s\n").unwrap();
    fs::write(d.join("Proof.lean"), b"-- p\n").unwrap();
    let req = d.join("req.json");
    fs::write(&req, r#"{"schema_version":1,"compilation":{"source_root":".","crate_root":"lib.rs","crate_name":"core","source_files":["lib.rs"],"stdlib_crate":"core"},"scope":{"kind":"crate"},"proof":{"source_root":".","sources":[]}}"#).unwrap();
    let mut c0 = command(Route::Direct, d);
    c0.args(["verify", "--format", "json", "--request"]).arg(&req);
    #[cfg(not(feature = "setup"))]
    c0.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let o0 = c0.output().unwrap();
    assert_result(&o0, 1, "", "");
    let r0: serde_json::Value = serde_json::from_slice(&o0.stdout).unwrap();
    assert_eq!((&r0["status"], &r0["phase"]), (&"unsupported".into(), &"request".into()));
    assert!(r0["detail"].as_str().unwrap().contains("selected scope"), "{r0}");

    let (sys, lean, cap, ef) = (d.join("sys"), d.join("lean"), d.join("cap"), d.join("extra.json"));
    fs::create_dir_all(&sys).unwrap();
    fs::write(&lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&lean, fs::Permissions::from_mode(0o755)).unwrap();
    let script = format!(
        "#!/bin/sh\nset -eu\nout=''\nwhile [ $# -gt 0 ]; do\n\
         if [ \"$1\" = '--out-dir' ]; then shift; out=\"$1\"; fi\n shift\ndone\nmkdir -p \"$out\"\n\
         EXTRA=$(cat {ef:?})\n\
         printf '%s\\n' \"{{\\\"schema_version\\\":5,\\\"compiler\\\":{{\\\"commit\\\":\\\"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\\\"}},\\\"configuration\\\":{{\\\"crate_root\\\":\\\"lib.rs\\\",\\\"crate_name\\\":\\\"demo\\\",\\\"crate_type\\\":\\\"lib\\\",\\\"panic\\\":\\\"unwind\\\",\\\"overflow_checks\\\":false,\\\"target\\\":\\\"x86_64-unknown-linux-gnu\\\",\\\"edition\\\":\\\"2024\\\",\\\"cfg\\\":[],\\\"env\\\":{{}}$EXTRA}},\\\"source_files\\\":[],\\\"census\\\":[],\\\"selected\\\":[],\\\"program\\\":{{\\\"scope\\\":{{\\\"kind\\\":\\\"selected_unit\\\",\\\"roots\\\":[\\\"id\\\"]}},\\\"bodies\\\":[]}}}}\" > \"$out/capture.json\"\n\
         printf '{{\"status\":\"captured\"}}\\n'\n"
    );
    fs::write(&cap, script).unwrap();
    fs::set_permissions(&cap, fs::Permissions::from_mode(0o755)).unwrap();
    let (cs, ss, ls) = (cap.to_str().unwrap(), sys.to_str().unwrap(), lean.to_str().unwrap());
    let b1 = ["verify", "--format", "json", "--capture", cs, "--sysroot", ss, "--lean", ls];
    let b2 = ["--allow-unstable-feature", "doc_cfg", "rustc", "lib.rs", "--crate-name", "demo"];
    let b3 =
        ["--select", "id", "--spec-file", "Spec=Spec.lean", "--proof-file", "Proof=Proof.lean"];
    for (extra, pat) in [
        (r#", "allowed_unstable_features": []"#, "non-empty"),
        (r#", "allowed_unstable_features": ["doc_cfg", "allocator_api"]"#, "strictly sorted"),
        (r#", "allowed_unstable_features": ["BadFeat"]"#, "feature names"),
        (
            r#", "allowed_unstable_features": ["doc_cfg"], "observed_unstable_features": ["doc_cfg"], "incomplete_observed_unstable_features": ["other"]"#,
            "did not observe",
        ),
        (
            r#", "allowed_unstable_features": ["doc_cfg"], "stabilized_features_present": ["doc_cfg", "doc_cfg"]"#,
            "strictly sorted",
        ),
    ] {
        fs::write(&ef, extra).unwrap();
        let out = command(Route::Direct, d).args(b1).args(b2).args(b3).output().unwrap();
        assert_result(&out, 2, "", "TAINTED");
        let rec: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!((&rec["status"], &rec["phase"]), (&"tool_failed".into(), &"capture".into()));
        assert!(rec["detail"].as_str().unwrap().contains(pat), "{extra}: {rec}");
    }
}
