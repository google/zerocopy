// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture ordering before specification or proof audit errors.

use super::*;

#[test]
fn verify_runs_real_capture_before_spec_or_proof_audit_error() {
    let staged = new_workspace("anneal-capture-order-").stage().unwrap();
    let work = staged.work_dir();

    let good_rs = fs::read(corpus_path("scalar_specs/annotated_id/lib.rs")).unwrap();
    let bad_spec = fs::read(corpus_path("scalar_specs/spec_unknown_ident_rejected/Spec.lean")).unwrap();
    let bad_mir_rs = b"pub fn unsupported_float(s: f64) -> usize { let _ = s; 0 }\n";
    let proof_lean = fs::read(corpus_path("scalar_specs/annotated_id/Proof.lean")).unwrap();

    // 1. Valid crate + bad `Spec.lean` runs capture first.
    let rust_good = work.join("rust-good");
    let lean_bad = work.join("lean-bad");
    fs::create_dir_all(&rust_good).unwrap();
    fs::create_dir_all(&lean_bad).unwrap();
    fs::write(rust_good.join("lib.rs"), &good_rs).unwrap();
    fs::write(lean_bad.join("Spec.lean"), &bad_spec).unwrap();
    fs::write(lean_bad.join("Proof.lean"), &proof_lean).unwrap();
    let r1_json = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_good,
            "crate_root": "lib.rs",
            "crate_name": "cap_first",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": { "kind": "crate" },
        "proof": {
            "source_root": lean_bad,
            "sources": [
                { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                { "module": "Proof", "path": "Proof.lean", "role": "proof" }
            ]
        }
    });
    let r1_path = write_json_file(&work.join("r1.json"), &r1_json);
    let art1 = work.join("art-bad-spec");
    let run1 = run_verify_strs(
        &staged,
        &["--request", r1_path.to_str().unwrap(), "--artifacts", art1.to_str().unwrap()],
    );
    expect_failed(&run1, 1, "proof_failed", Some("audit"), "Unknown identifier");
    let captured_lean = fs::read_to_string(art1.join("capture/Captured.lean"))
        .expect("capture must emit Captured.lean before Lean audit");
    assert!(
        captured_lean.contains("def program : Trusted.MirAst.Program")
            && captured_lean.contains("Trusted.MirAst.TerminatorKind.return_"),
        "expected real MIR body in Captured.lean:\n{captured_lean}"
    );

    // 2. Unsupported MIR + bad `Spec.lean` fails at `capture`, never `audit`.
    let rust_bad = work.join("rust-bad");
    fs::create_dir_all(&rust_bad).unwrap();
    fs::write(rust_bad.join("lib.rs"), bad_mir_rs).unwrap();
    let mut r2_json = r1_json;
    r2_json["compilation"]["source_root"] = json!(rust_bad);
    let r2_path = write_json_file(&work.join("r2.json"), &r2_json);
    let art2 = work.join("art-bad-mir-and-spec");
    let run2 = run_verify_strs(
        &staged,
        &["--request", r2_path.to_str().unwrap(), "--artifacts", art2.to_str().unwrap()],
    );
    expect_failed(&run2, 1, "unsupported", Some("capture"), "unsupported type: f64");
    assert!(!art2.join("capture/Captured.lean").exists());
}

fn run_verify_receipt(
    staged: &anneal_testkit::StagedWorkspace,
    name: &str,
    req_path: &std::path::Path,
    format: &str,
    extra: &[&str],
    with_artifacts: bool,
    expected_code: i32,
) -> (serde_json::Value, String, String, Option<std::path::PathBuf>) {
    let work = staged.work_dir();
    let tools = crate::helpers::workspace_tools();
    let ro = work.join(format!("{name}.ro.json"));
    fs::write(&ro, b"{\"status\":\"verified\"}\n").unwrap();
    let cap_bin = tools.capture.as_deref().expect("workspace capture binary");
    let cli_bin = tools.cli.as_deref().expect("workspace cli binary");
    let mut inv = anneal_testkit::Invocation::new(cli_bin, &["verify", "--format", format]);
    if format == "human" {
        inv = inv.arg("--verbose");
    }
    if let Ok(cache) = anneal_testkit::SharedOleanCache::shared() {
        inv = inv.arg("--olean-cache-dir").arg(cache.olean_cache_dir());
    }
    inv = inv.arg("--capture").arg(cap_bin).arg("--lean").arg(&tools.lean);
    inv = inv.arg("--sysroot").arg(&tools.sysroot).arg("--request").arg(req_path);
    inv = inv.arg("--receipt-out").arg(&ro);
    let art = with_artifacts.then(|| work.join(format!("{name}-art")));
    if let Some(dir) = &art {
        inv = inv.arg("--artifacts").arg(dir);
    }
    for a in extra {
        inv = inv.arg(a);
    }
    let raw = staged.exec(&inv).unwrap();
    anneal_testkit::assertions::assert_outcome_exit(&raw.process, expected_code).unwrap();
    let stdout = String::from_utf8_lossy(&raw.process.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&raw.process.stderr).into_owned();
    let ro_text = fs::read_to_string(&ro).unwrap();
    if format == "json" {
        assert!(!stderr.contains("[1/6]") && !stderr.contains("[2/6]"));
        assert_eq!(ro_text.trim(), stdout.trim());
    }
    let v: serde_json::Value = serde_json::from_str(&ro_text).unwrap();
    assert_eq!(v["schema_version"], 3);
    (v, stdout, stderr, art)
}

fn stage_case(
    prefix: &str,
    crate_name: &str,
    lib_rs: &[u8],
    spec_lean: &[u8],
    proof_lean: &[u8],
) -> (anneal_testkit::StagedWorkspace, serde_json::Value, std::path::PathBuf) {
    let staged = new_workspace(prefix).stage().unwrap();
    let work = staged.work_dir();
    let (rust_dir, lean_dir) = (work.join("rust"), work.join("lean"));
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), lib_rs).unwrap();
    fs::write(lean_dir.join("Spec.lean"), spec_lean).unwrap();
    fs::write(lean_dir.join("Proof.lean"), proof_lean).unwrap();
    let val = crate::helpers::subcrate_request_json(&rust_dir, "lib.rs", crate_name, &lean_dir);
    let req = write_json_file(&work.join("req.json"), &val);
    (staged, val, req)
}

#[test]
fn capture_before_missing_theorem_audit_retains_evidence_and_matches_receipt_out() {
    let missing_thm =
        crate::helpers::lean_module_source("public import Spec", "def unrelated_helper : Nat := 1");
    let (staged, _, req) = stage_case(
        "anneal-cap-audit-order-",
        "cap_audit",
        SCALAR_SOURCE.as_bytes(),
        SCALAR_SPEC.as_bytes(),
        missing_thm.as_bytes(),
    );
    let (v1, _, err1, art1) = run_verify_receipt(&staged, "r1", &req, "json", &[], true, 1);
    let art1 = art1.unwrap();
    assert!(err1.is_empty(), "json audit fail must suppress stderr: {err1}");
    assert_eq!(v1["status"], "proof_failed");
    assert_eq!(v1["phase"], "audit");
    assert_eq!(v1["taint_reasons"], json!([]));
    assert!(matches!(
        v1["elaboration_sandbox"].as_str(),
        Some("linux_bwrap" | "linux_landlock_seccomp")
    ));
    assert_eq!(v1["artifacts"], art1.to_str().unwrap());
    assert!(!art1.join("result.json").exists());
    assert_eq!(
        fs::read_to_string(art1.join(".cargo-anneal-artifacts")).unwrap(),
        "cargo-anneal verification artifacts\n"
    );
    let cap: serde_json::Value =
        serde_json::from_slice(&fs::read(art1.join("capture/capture.json")).unwrap()).unwrap();
    assert_eq!(cap["program"]["scope"]["kind"], "crate");
    assert_eq!(cap["configuration"]["crate_name"], "cap_audit");
    assert!(matches!(cap["program"]["mir_profile_version"].as_u64(), Some(1 | 2)));
    let audit_req: serde_json::Value =
        serde_json::from_slice(&fs::read(art1.join("audit-request.json")).unwrap()).unwrap();
    assert_eq!(audit_req["expectedDeclaration"], "Expected.claim");
    assert_eq!(audit_req["subjectDeclaration"], "Captured.program");
    let retained = "capture/Captured.lean request.json capture.stdout capture.stderr \
                    authored/Spec.lean authored/Proof.lean generated/Expected.lean";
    for rel in retained.split_whitespace() {
        assert!(art1.join(rel).is_file(), "missing retained artifact {rel}");
    }

    let (v2, out2, err2, _) = run_verify_receipt(&staged, "r2", &req, "human", &[], false, 1);
    assert_eq!(v2.as_object().unwrap().get("artifacts"), Some(&serde_json::Value::Null));
    assert_eq!(v2["status"], "proof_failed");
    assert_eq!(v2["phase"], "audit");
    assert!(out2.contains("[FAIL] VERIFICATION FAILED (proof_failed in phase `audit`, exit 1)"));
    assert!(out2.contains("  Containment:") && !out2.contains("  Artifacts  :"));
    assert!(out2.contains("  Receipt    :"));
    for step in [
        "[1/6] Staging inputs and resolving request ... ok",
        "[2/6] Capturing Rust MIR (cap_audit) ... ok",
        "[3/6] Admitting Lean toolchain and locks ... ok",
        "[4/6] Checking specification preflight (1 module(s)) ... ok",
        "[5/6] Elaborating Lean modules (",
    ] {
        assert!(err2.contains(step), "missing {step:?} in:\n{err2}");
    }
    assert!(!err2.contains("[6/6] Auditing kernel replay and input bindings ... ok"));
}

#[test]
fn capture_failures_short_circuit_audit_stale_receipts_and_human_cards() {
    let (staged, mut bad_req, req) = stage_case(
        "anneal-cap-fail-order-",
        "cap_broken",
        b"pub fn broken( -> {}\n",
        b"broken syntax\n",
        b"broken syntax\n",
    );
    let (vc, _, err_c, art_c) = run_verify_receipt(&staged, "rc", &req, "json", &[], true, 2);
    let art_c = art_c.unwrap();
    assert_eq!(vc["status"], "compiler_failed");
    assert_eq!(vc["phase"], "capture");
    assert_eq!(vc["taint_reasons"], json!([]));
    assert!(vc.get("elaboration_sandbox").is_none());
    assert_eq!(vc["artifacts"], art_c.to_str().unwrap());
    assert!(err_c.contains("unclosed delimiter"));
    assert!(art_c.join("request.json").is_file());
    assert!(!fs::read(art_c.join("capture.stderr")).unwrap().is_empty());
    let absent_paths = "capture/Captured.lean capture/capture.json audit-request.json \
                        authored/Spec.lean generated/Expected.lean result.json";
    for absent in absent_paths.split_whitespace() {
        assert!(!art_c.join(absent).exists(), "{absent} must not exist on capture failure");
    }

    let extra = ["--allow-unstable-feature", "inline_const"];
    let (vh, out_h, err_h, _) = run_verify_receipt(&staged, "rh", &req, "human", &extra, true, 2);
    let taint = "unmodeled_unstable_features";
    assert_eq!(vh["status"], "compiler_failed");
    assert_eq!(vh["taint_reasons"], json!([taint]));
    assert!(out_h.contains(&format!(
        "[FAIL] VERIFICATION FAILED (compiler_failed in phase `capture`, exit 2)  \
         [TAINTED RUN: {taint}]"
    )));
    assert!(out_h.contains(&format!("  ! TAINT    : {taint} (--allow-unstable-feature)")));
    assert!(out_h.contains("  Artifacts  :") && out_h.contains("  Receipt    :"));
    assert!(!out_h.contains("  Containment:"));
    assert!(err_h.contains("WARNING: allowing unstable rustc features"));
    assert!(err_h.contains("[1/6] Staging inputs and resolving request ... ok"));
    assert!(!err_h.contains("[2/6] Capturing Rust MIR (cap_broken) ... ok"));

    bad_req["schema_version"] = json!(99);
    let bad_req_path = write_json_file(&staged.work_dir().join("bad_req.json"), &bad_req);
    let (vreq, _, _, _) = run_verify_receipt(&staged, "rreq", &bad_req_path, "json", &[], false, 1);
    assert_eq!(vreq["status"], "unsupported");
    assert_eq!(vreq["phase"], "request");
}
