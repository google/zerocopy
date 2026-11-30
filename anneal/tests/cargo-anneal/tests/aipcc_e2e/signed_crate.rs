// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bundled `Anneal.AiPcc` regression on a synthetic signed-integer crate.

use super::*;

const SIGNED_CRATE_LIB: &str = r#"#![no_std]

pub fn signed_branch_arith(x: i32) -> i32 {
    if x >= -100 {
        if x <= 100 {
            let y = (x + 10) - 5;
            let z = (y ^ !x) * 3;
            -z
        } else {
            100
        }
    } else {
        -100
    }
}

pub fn signed_isize_casts(x: isize, y: i8) -> usize {
    let shifted = (x << (y & 7)) >> 1;
    ((shifted + 1) as usize) ^ ((y as isize) as usize)
}
"#;

/// Proves a signed-integer (`i8`, `i32`, `isize`) crate end-to-end via bundled
/// `Anneal.AiPcc.MirPcc` with zero manual WP stepping.
#[test]
fn verifies_signed_integer_crate_via_bundled_aipcc() {
    let tools = Tools::discover();
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), SIGNED_CRATE_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), AIPCC_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), AIPCC_TWO_BODY_PROOF).unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "signed_aipcc_demo",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": {"kind": "crate"},
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });

    let (value, output) = run_request(&tools, dir.path(), "signed-aipcc-ok", &request);
    assert_untainted_receipt("signed-aipcc-ok", &value, &output, "crate_verified");
}

fn signed_req(rust_dir: &Path, lean_dir: &Path, scope: Value, spec: &str, thm: &str) -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "signed_aipcc_demo",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": scope,
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": spec,
            "theorem": thm,
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    })
}

const SINGLE_BODY_PROOF: &str = r#"module
prelude
public import Expected
import Anneal.AiPcc.MirPcc
namespace Proof
open Trusted.MirSemantics Anneal.MirWp Anneal.AiPcc
private theorem body0_verified :
    BodyVerified Captured.program 0 Captured.body_0 (Spec.specs.safety Captured.body_0.identity) :=
  AutoProve.bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩
  have hAll : BodiesVerified Captured.program Spec.specs 0 Captured.program.bodies :=
    ⟨body0_verified, True.intro⟩
  intro defId body found
  have hSub := bodiesVerified_getElem hAll defId body found
  rw [Nat.zero_add] at hSub
  exact hSub
end Proof
"#;

fn setup_signed_dirs(dir: &Path, proof: &str) -> (PathBuf, PathBuf) {
    let (rust_dir, lean_dir) = (dir.join("rust"), dir.join("lean"));
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), SIGNED_CRATE_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), AIPCC_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), proof).unwrap();
    (rust_dir, lean_dir)
}

#[test]
fn signed_crate_selected_unit_vs_crate_scope_and_receipt_schema() {
    let (tools, dir) = (Tools::discover(), TempDir::new().unwrap());
    let (rust_dir, lean_dir) = setup_signed_dirs(dir.path(), SINGLE_BODY_PROOF);

    // 1. Selected-unit scope succeeds cleanly with a single-body proof.
    let scope = json!({"kind": "selected_unit", "roots": ["signed_branch_arith"]});
    let req = signed_req(&rust_dir, &lean_dir, scope, "Spec.specs", "Proof.verify");
    let (val, out) = run_request(&tools, dir.path(), "unit-ok", &req);
    assert_untainted_receipt("unit-ok", &val, &out, "selected_unit_verified");
    assert_eq!(val["scope"]["kind"], "selected_unit");
    assert_eq!(val["scope"]["roots"], json!(["signed_branch_arith"]));
    assert_eq!(val["configuration"]["crate_name"], "signed_aipcc_demo");
    assert_eq!(val["configuration"]["edition"], "2021");
    assert_eq!(val["audit"]["canonicalRoot"], "Trusted.MirSemantics.UnitTheorem");
    assert!(val["selected"].as_array().is_some_and(|a| !a.is_empty()));
    assert_eq!(val["sources"][0]["relative_path"], "lib.rs");
    assert!(dir.path().join("artifacts-unit-ok/capture/capture.json").is_file());
    let expected =
        fs::read_to_string(dir.path().join("artifacts-unit-ok/generated/Expected.lean")).unwrap();
    assert!(expected.contains("_root_.Trusted.MirSemantics.UnitTheorem ("), "{expected}");

    // 2. Crate scope rejects the same single-body proof (requires both bodies).
    let crate_req =
        signed_req(&rust_dir, &lean_dir, json!({"kind": "crate"}), "Spec.specs", "Proof.verify");
    let (bad_val, bad_out) = run_request(&tools, dir.path(), "crate-partial", &crate_req);
    assert_eq!(bad_out.status.code(), Some(1), "{bad_val}");
    assert_eq!(bad_val["status"], "proof_failed", "{bad_val}");
    assert_eq!(bad_val["phase"], "audit", "{bad_val}");
    let detail = bad_val["detail"].as_str().unwrap_or_default();
    assert!(
        detail.contains("Application type mismatch") && detail.contains("Captured.body_1"),
        "{bad_val}"
    );
}

#[test]
fn signed_crate_rejects_bad_spec_theorem_scope_edition_and_sources() {
    const WRONG_TYPE_PROOF: &str = "module\nprelude\npublic import Expected\nnamespace Proof\n\
                                    public theorem verify : True := True.intro\nend Proof\n";
    let (tools, dir) = (Tools::discover(), TempDir::new().unwrap());
    let (rust_dir, lean_dir) = setup_signed_dirs(dir.path(), SINGLE_BODY_PROOF);
    let sel = json!({"kind": "selected_unit", "roots": ["signed_branch_arith"]});
    let base = signed_req(&rust_dir, &lean_dir, sel.clone(), "Spec.specs", "Proof.verify");
    let expect_rej =
        |slug: &str, req: &Value, code: i32, status: &str, phase: &str, detail_sub: &str| {
            let (v, o) = run_request(&tools, dir.path(), slug, req);
            assert_eq!(
                (o.status.code(), v["status"].as_str(), v["phase"].as_str()),
                (Some(code), Some(status), Some(phase)),
                "{slug}: {v}"
            );
            let detail = v["detail"].as_str().unwrap_or_default();
            assert!(
                detail.contains(detail_sub),
                "{slug}: expected detail containing {detail_sub:?}, got: {v}"
            );
        };

    // 1. Schema, scope, edition, identifier, and missing-source rejections.
    for (slug, ptr, val, code, st, ph, detail_sub) in [
        (
            "bad-ver",
            "/schema_version",
            json!(2),
            1,
            "unsupported",
            "request",
            "unsupported or empty compilation request",
        ),
        ("bad-kind", "/scope", json!({"kind": "bogus"}), 1, "unsupported", "request", "bogus"),
        (
            "crate-roots",
            "/scope",
            json!({"kind": "crate", "roots": ["signed_branch_arith"]}),
            1,
            "unsupported",
            "request",
            "unknown field `roots`",
        ),
        (
            "empty-roots",
            "/scope",
            json!({"kind": "selected_unit", "roots": []}),
            1,
            "unsupported",
            "request",
            "empty selected scope",
        ),
        (
            "missing-fn",
            "/scope",
            json!({"kind": "selected_unit", "roots": ["missing_fn"]}),
            1,
            "unsupported",
            "capture",
            "missing_fn",
        ),
        (
            "bad-spec-id",
            "/proof/specification",
            json!("Spec.bad-id"),
            1,
            "unsupported",
            "request",
            "invalid Lean declaration identifier",
        ),
        (
            "bad-thm-id",
            "/proof/theorem",
            json!("Proof.bad id"),
            1,
            "unsupported",
            "request",
            "invalid Lean declaration identifier",
        ),
        ("bad-edition", "/compilation/edition", json!("2099"), 2, "tool_failed", "capture", "2099"),
    ] {
        let mut r = base.clone();
        *r.pointer_mut(ptr).unwrap() = val;
        expect_rej(slug, &r, code, st, ph, detail_sub);
    }
    let mut r = base.clone();
    r["compilation"]["source_files"] = json!(["missing.rs"]);
    r["compilation"]["crate_root"] = json!("missing.rs");
    expect_rej("missing-src", &r, 2, "tool_failed", "inputs", "No such file");

    // 2. Wrong spec/theorem names fail against the otherwise-passing proof.
    let wrong_spec =
        signed_req(&rust_dir, &lean_dir, sel.clone(), "Spec.missing_spec", "Proof.verify");
    expect_rej("wrong-spec", &wrong_spec, 1, "proof_failed", "audit", "Spec.missing_spec");
    let wrong_thm =
        signed_req(&rust_dir, &lean_dir, sel.clone(), "Spec.specs", "Proof.missing_thm");
    expect_rej("wrong-thm", &wrong_thm, 1, "proof_failed", "audit", "Proof.missing_thm");

    // 3. Wrong-type proof fails audit specifically for mismatched theorem type.
    fs::write(lean_dir.join("Proof.lean"), WRONG_TYPE_PROOF).unwrap();
    let wrong_type = signed_req(&rust_dir, &lean_dir, sel, "Spec.specs", "Proof.verify");
    expect_rej(
        "wrong-type",
        &wrong_type,
        1,
        "proof_failed",
        "audit",
        "target theorem type differs from Expected",
    );
}
