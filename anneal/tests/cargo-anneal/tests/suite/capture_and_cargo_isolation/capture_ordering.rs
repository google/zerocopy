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
