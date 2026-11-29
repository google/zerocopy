// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end checks of explicit instantiation and required constants,
//! onboarding hints, long identity bodies, and the Profile v2 lint.

use super::*;

mod long_identity_bodies;
mod profile_v2_lint;

#[test]
fn explicit_instantiation_and_required_consts_verify_end_to_end() {
    let staged = new_workspace("anneal-mono-consts-").stage().unwrap();
    let work = staged.work_dir();
    let mut req = write_scalar_baseline(work);

    fs::write(
        work.join("rust/lib.rs"),
        "pub trait LayoutVal: Sized {\n\
             const VAL: usize = {\n\
                 assert!(core::mem::size_of::<Self>() > 0);\n\
                 core::mem::size_of::<Self>()\n\
             };\n\
         }\n\
         impl LayoutVal for u64 {}\n\
         impl LayoutVal for () {}\n\
         pub fn layout_val<T: LayoutVal>() -> usize {\n\
             const { assert!(core::mem::size_of::<T>() > 0); }\n\
             T::VAL\n\
         }\n",
    )
    .unwrap();
    fs::write(
        work.join("lean/Spec.lean"),
        lean_source(
            "import Trusted.MirSemantics",
            "namespace Spec\n\
             open Trusted.MirAst Trusted.MirSemantics\n\
             def expectedReturn : TerminalOut :=\n  \
               .returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 8⟩, ⟨[]⟩⟩\n\
             noncomputable def returnsEight (program : Program) : Prop :=\n  \
               let entry := entryProgForBody program 0\n  \
               let call : Query := { args := [] }\n  \
               SatisfiesPost entry call (fun outcome => outcome = expectedReturn) ∧\n    \
                 (¬ Diverges entry call) ∧ Behavior entry call expectedReturn\n\
             noncomputable def specs : Specs := ⟨fun _ _ => True, returnsEight⟩\n\
             end Spec",
        ),
    )
    .unwrap();
    fs::write(
        work.join("lean/Proof.lean"),
        lean_source(
            "import Expected\nimport Anneal.MirWp",
            "namespace Proof\n\
             open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\n\
             theorem execution :\n    \
               execProg (entryProgForBody Captured.program 0) 10 { args := [] }\n      \
                 (fun outcome => outcome = Spec.expectedReturn) := rfl\n\
             theorem totalCorrectness : Spec.returnsEight Captured.program := by\n  \
               have ⟨post, terminates, out, returned, result⟩ :=\n    \
                 wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)\n      \
                   { args := [] } 10 (fun outcome => outcome = Spec.expectedReturn)\n      \
                   (wpProg_of_execProg execution)\n  \
               exact ⟨post, terminates, result ▸ returned⟩\n\
             theorem verify : Expected.claim := by\n  \
               refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, totalCorrectness⟩\n  \
               intro id body found\n  \
               cases id with\n  \
               | zero =>\n      \
                 have same : Captured.program.bodies[0] = body := Option.some.inj found\n      \
                 subst body\n      \
                 refine ⟨found, rfl, ?_⟩\n      \
                 intro args valid _\n      \
                 cases args with\n      \
                 | nil => exact totalCorrectness.1.1\n      \
                 | cons _ _ => cases valid\n  \
               | succ id => cases found\n\
             end Proof",
        ),
    )
    .unwrap();

    req["scope"] = json!({
        "kind": "selected_unit",
        "roots": [],
        "instantiations": [{"path": "layout_val", "args": ["u64"]}]
    });
    let ok_path = write_json_file(&work.join("ok_req.json"), &req);
    let ok_res = run_verify_strs(&staged, &["--request", ok_path.to_str().unwrap()]);
    let ok_receipt = expect_verified(&ok_res, "selected_unit_verified", true);
    assert!(ok_receipt.taint_reasons.is_empty(), "{ok_receipt:?}");

    // Post-monomorphization `const { assert!(size_of::<()>() > 0) }` must fail
    // closed during capture.
    req["scope"] = json!({
        "kind": "selected_unit",
        "roots": [],
        "instantiations": [{"path": "layout_val", "args": ["()"]}]
    });
    let bad_path = write_json_file(&work.join("bad_req.json"), &req);
    let bad_res = run_verify_strs(&staged, &["--request", bad_path.to_str().unwrap()]);
    crate::helpers::expect_failed(&bad_res, 2, "compiler_failed", Some("capture"), "");
}

#[test]
fn onboarding_init_and_diagnostic_hints_e2e() {
    use std::ffi::OsStr;

    use anneal_testkit::assertions::assert_outcome_exit;

    use crate::helpers::{verify_invocation, with_host_cargo_env};

    let cli = workspace_tools().cli.as_deref().expect("workspace cli binary");
    let staged = new_workspace("anneal-ux-e2e-").stage().unwrap();
    let dir = staged.work_dir();

    // 1. `cargo anneal init --standalone` produces a directly verifiable
    //    example.
    let standalone = dir.join("hello");
    let init_out = Command::new(cli)
        .args(["init", "--standalone", "--proof-dir"])
        .arg(&standalone)
        .output()
        .unwrap();
    assert!(
        init_out.status.success(),
        "init --standalone failed:\n{}",
        String::from_utf8_lossy(&init_out.stderr)
    );
    let pass_inv =
        verify_invocation(&[OsStr::new("--request"), standalone.join("request.json").as_os_str()]);
    let pass_raw = staged.exec(&pass_inv).unwrap();
    assert_outcome_exit(&pass_raw.process, 0).unwrap();
    let pass_stdout = String::from_utf8_lossy(&pass_raw.process.stdout);
    let pass_receipt: Value = serde_json::from_str(&pass_stdout).unwrap();
    assert_eq!(pass_receipt["status"], "selected_unit_verified", "{pass_receipt}");
    assert_eq!(pass_receipt["taint_reasons"], json!([]), "{pass_receipt}");

    // 2. Cargo `init` + unmodified starter proof emits a concise Lean
    //    placeholder hint, `example` in `Spec.lean` emits a spec-preflight
    //    hint, and `take_ref` capture emits a nested-reference hint while
    //    preserving existing `detail` contracts.
    let krate = dir.join("crate_demo");
    fs::create_dir_all(krate.join("src")).unwrap();
    fs::create_dir_all(krate.join("empty_proof")).unwrap();
    fs::write(
        krate.join("Cargo.toml"),
        "[package]\nname = \"ux_demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(krate.join("src/lib.rs"), "pub fn zero() -> u64 { 0 }\n").unwrap();

    let manifest = krate.join("Cargo.toml");
    let empty_proof_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            krate.join("empty_proof").as_os_str(),
        ]),
    );
    let empty_proof_out = staged.exec(&empty_proof_inv).unwrap().process;
    assert_outcome_exit(&empty_proof_out, 1).unwrap();
    let empty_proof_receipt: Value = serde_json::from_slice(&empty_proof_out.stdout).unwrap();
    assert_eq!(empty_proof_receipt["phase"], "proof", "{empty_proof_receipt}");
    assert_eq!(
        empty_proof_receipt["detail"],
        "specification and theorem must have their declared source roles"
    );
    assert!(
        empty_proof_receipt["hint"].as_str().is_some_and(|h| h.contains("cargo anneal init")),
        "{empty_proof_receipt}"
    );

    let cargo_init = Command::new(cli).current_dir(&krate).arg("init").output().unwrap();
    assert!(cargo_init.status.success());

    let proof_dir = krate.join("proof");
    let hole_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            proof_dir.as_os_str(),
        ]),
    );
    let hole_out = staged.exec(&hole_inv).unwrap().process;
    assert_outcome_exit(&hole_out, 1).unwrap();
    let hole_receipt: Value = serde_json::from_slice(&hole_out.stdout).unwrap();
    assert_eq!(hole_receipt["status"], "proof_failed", "{hole_receipt}");
    assert!(hole_receipt.get("reason").is_none(), "{hole_receipt}");
    assert!(
        hole_receipt["hint"]
            .as_str()
            .is_some_and(|h| h.contains("Proof.lean:") && h.contains("Complete the remaining proof")),
        "{hole_receipt}"
    );

    let spec_path = krate.join("proof/Spec.lean");
    let orig_spec = fs::read_to_string(&spec_path).unwrap();
    fs::write(&spec_path, format!("{orig_spec}\nexample : True := trivial\n")).unwrap();
    let spec_out = staged.exec(&hole_inv).unwrap().process;
    assert_outcome_exit(&spec_out, 1).unwrap();
    let spec_receipt: Value = serde_json::from_slice(&spec_out.stdout).unwrap();
    assert!(
        spec_receipt["detail"].as_str().unwrap().contains("Lean.Parser.Command.example"),
        "{spec_receipt}"
    );
    assert!(
        spec_receipt["hint"].as_str().is_some_and(|h| h.contains("`example`")),
        "{spec_receipt}"
    );

    fs::write(krate.join("src/lib.rs"), "pub fn take_ref(x: &&u64) -> u64 { **x }\n").unwrap();
    let ref_out = staged.exec(&hole_inv).unwrap().process;
    assert_outcome_exit(&ref_out, 1).unwrap();
    let ref_receipt: Value = serde_json::from_slice(&ref_out.stdout).unwrap();
    assert_eq!(ref_receipt["phase"], "capture", "{ref_receipt}");
    assert!(
        ref_receipt["hint"]
            .as_str()
            .is_some_and(|h| h.contains("`take_ref`") && h.contains("references")),
        "{ref_receipt}"
    );
}
