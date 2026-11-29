// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Regression test verifying sharding transparency for unsharded
//! `module`-mode proofs.

use super::*;

#[test]
fn sharding_is_transparent_to_unsharded_module_mode_proofs() {
    let tools = workspace_tools();
    let cli = tools.cli.as_deref().expect("workspace cli binary");
    let _capture = tools.capture.as_deref().expect("workspace capture binary");

    let staged = new_workspace("anneal-sharded-transparent-mod-").stage().unwrap();
    let work = staged.work_dir();
    let crate_dir = work.join("crate");
    let proof_dir = work.join("proof");
    let manifest_path = crate_dir.join("Cargo.toml");

    fs::create_dir_all(crate_dir.join("src")).unwrap();
    fs::create_dir_all(&proof_dir).unwrap();
    fs::write(
        &manifest_path,
        "[package]\nname = \"sharded_transparent\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("src/lib.rs"),
        "pub fn f0() -> u64 { 0 }\npub fn f1() -> u64 { 1 }\npub fn f2() -> u64 { 2 }\n",
    )
    .unwrap();

    // Standard `module`-mode `Spec.lean` + `Proof.lean` without
    // `Proof/Shard_*.lean` (same layout as `cargo anneal init` and `01..04`
    // proofs) must verify cleanly when sharding activates
    // (`3 > --shard-min-bodies 2`).
    fs::write(
        proof_dir.join("Spec.lean"),
        lean_module_source(
            "public import Trusted.MirSemantics",
            concat!(
                "@[expose] public section\n\n",
                "namespace Spec\n",
                "open Trusted.MirAst Trusted.MirSemantics\n",
                "def specs : Specs where\n",
                "  safety := fun _ _ => True\n",
                "  property := fun p => p.bodies.length = 3\n",
                "end Spec\n\n",
                "end",
            ),
        ),
    )
    .unwrap();
    fs::write(
        proof_dir.join("Proof.lean"),
        lean_module_source(
            "public import Expected\nimport Anneal.MirWp",
            concat!(
                "namespace Proof\n",
                "open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\n",
                "private theorem wf_at (k : Nat)\n",
                "    (h : execProg (entryProgForBody Captured.program k) 2 { args := [] }\n",
                "      (fun _ => True)) :\n",
                "    WellFormed (entryProgForBody Captured.program k) { args := [] } :=\n",
                "  (wellFormed_and_spec_of_wp _ _ 2 _ (wpProg_of_execProg h)).1.1\n",
                "public theorem verify : Expected.claim := by\n",
                "  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩\n",
                "  intro id body found\n",
                "  match id with\n",
                "  | 0 =>\n",
                "    have same : Captured.program.bodies[0] = body := Option.some.inj found\n",
                "    subst body; refine ⟨found, rfl, fun args valid _ => ?_⟩\n",
                "    cases args with | nil => exact wf_at 0 trivial | cons _ _ => cases valid\n",
                "  | 1 =>\n",
                "    have same : Captured.program.bodies[1] = body := Option.some.inj found\n",
                "    subst body; refine ⟨found, rfl, fun args valid _ => ?_⟩\n",
                "    cases args with | nil => exact wf_at 1 trivial | cons _ _ => cases valid\n",
                "  | 2 =>\n",
                "    have same : Captured.program.bodies[2] = body := Option.some.inj found\n",
                "    subst body; refine ⟨found, rfl, fun args valid _ => ?_⟩\n",
                "    cases args with | nil => exact wf_at 2 trivial | cons _ _ => cases valid\n",
                "  | _ + 3 => cases found\n",
                "end Proof",
            ),
        ),
    )
    .unwrap();

    let artifacts_dir = work.join("transparent-artifacts");
    let inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest_path.as_os_str(),
            OsStr::new("--proof-dir"),
            proof_dir.as_os_str(),
            OsStr::new("--shard-min-bodies"),
            OsStr::new("2"),
            OsStr::new("--shard-max-bodies"),
            OsStr::new("2"),
            OsStr::new("--artifacts"),
            artifacts_dir.as_os_str(),
        ]),
    );
    let run = run_verify_inv(&staged, &inv);
    let ok = expect_verified(&run, "crate_verified", true);
    let shards_val = ok.shards.as_ref().expect("sharding must be active");
    assert_eq!(shards_val["total_bodies"], json!(3), "{shards_val}");
    assert_eq!(shards_val["total_shards"], json!(2), "{shards_val}");
    assert_eq!(shards_val["is_lean_module"], json!(true), "{shards_val}");

    let receipt_path = work.join("transparent_receipt.json");
    fs::write(&receipt_path, &run.process.stdout).unwrap();
    let inspect_out = Command::new(cli)
        .args([
            "inspect",
            receipt_path.to_str().unwrap(),
            "--verify-artifacts",
            artifacts_dir.to_str().unwrap(),
            "--require-exact-artifacts",
            "--unknown-fields",
            "deny",
        ])
        .output()
        .expect("run cargo anneal inspect on transparent sharded receipt");
    assert!(
        inspect_out.status.success(),
        "transparent sharded inspect failed: code={:?}\nstdout={}\nstderr={}",
        inspect_out.status.code(),
        String::from_utf8_lossy(&inspect_out.stdout),
        String::from_utf8_lossy(&inspect_out.stderr)
    );
}
