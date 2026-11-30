// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Regression tests verifying sharding transparency for unsharded
//! `module`-mode proofs, `shard-plan` CLI bounds/drift/symlink guards,
//! and retained-artifact tamper and sharded proof-failure rejection.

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
const SH2: [&str; 4] = ["--shard-min-bodies", "2", "--shard-max-bodies", "2"];

fn s(p: &Path) -> &str {
    p.to_str().unwrap()
}

fn sym(a: &Path, b: &Path) {
    std::os::unix::fs::symlink(a, b).unwrap();
}

fn wf(p: impl AsRef<Path>, b: impl AsRef<[u8]>) {
    fs::write(p, b).unwrap();
}

fn setup_pkg(w: &Path, len: &str, bad_pf: bool) -> (PathBuf, PathBuf) {
    let (cr, pd) = (w.join("crate"), w.join("proof"));
    fs::create_dir_all(cr.join("src")).and_then(|()| fs::create_dir_all(&pd)).unwrap();
    let arms: String = (0..3).map(|i| {
        let t = if i == 2 && bad_pf { "cases a".into() } else { format!("cases a with | nil => exact wf_at {i} trivial | cons _ _ => cases v") };
        format!("\n  | {i} => have h := Option.some.inj found; subst body; refine ⟨found, rfl, fun a v _ => ?_⟩; {t}")
    }).collect();
    let sp = format!(
        "@[expose] public section\nnamespace Spec\nopen Trusted.MirAst Trusted.MirSemantics\ndef specs : Specs where\n  safety := fun _ _ => True\n  property := fun p => p.bodies.length = {len}\nend Spec\nend"
    );
    let pr = format!(
        "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\nprivate theorem wf_at (k : Nat) (h : execProg (entryProgForBody Captured.program k) 2 {{ args := [] }} (fun _ => True)) : WellFormed (entryProgForBody Captured.program k) {{ args := [] }} := (wellFormed_and_spec_of_wp _ _ 2 _ (wpProg_of_execProg h)).1.1\npublic theorem verify : Expected.claim := by\n  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩\n  intro id body found\n  match id with{arms}\n  | _ + 3 => cases found\nend Proof"
    );
    let l = |n, h, b| wf(pd.join(n), lean_module_source(h, b));
    wf(cr.join("Cargo.toml"), "[package]\nname = \"s\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    wf(cr.join("src/lib.rs"), "pub fn a()->u64{0}\npub fn b()->u64{1}\npub fn c()->u64{2}\n");
    l("Spec.lean", "public import Trusted.MirSemantics", &sp);
    l("Proof.lean", "public import Expected\nimport Anneal.MirWp", &pr);
    (cr.join("Cargo.toml"), pd)
}

#[test]
fn rejects_invalid_shard_bounds_and_checks_shard_plan_threshold() {
    let t = workspace_tools();
    let (cli, cap, sys) = (t.cli.as_deref().unwrap(), t.capture.as_deref().unwrap(), s(&t.sysroot));
    let staged = new_workspace("anneal-shard-plan-").stage().unwrap();
    let w = staged.work_dir();
    let (m, _) = setup_pkg(w, "3", false);
    for f in ["--shard-max-bodies", "--shard-max-ast-nodes"] {
        let a = ["shard-plan", "--manifest-path", s(&m), f, "0"];
        let o = Command::new(cli).args(a).output().unwrap();
        let err = String::from_utf8_lossy(&o.stderr);
        assert!(o.status.code() == Some(2) && err.contains("at least 1"));
    }
    let b = ["shard-plan", "--capture", s(cap), "--sysroot", sys, "--manifest-path", s(&m)];
    let sp = |ex: &[&str]| {
        let a = [&b[..], ex].concat();
        let i = with_host_cargo_env(&staged, Invocation::new(cli, &a));
        staged.exec(&i).unwrap().process
    };
    let eq = sp(&["--shard-min-bodies", "3", "--shard-max-bodies", "2"]);
    eq.expect_code(0).unwrap();
    let ev: Value = serde_json::from_slice(&eq.stdout).unwrap();
    assert!(ev["sharded"] == false && ev["total_bodies"] == 3 && ev["total_shards"] == 0);
    let plan = w.join("plan.json");
    let sh = sp(&[&SH2[..], &["--write", s(&plan)]].concat());
    sh.expect_code(0).unwrap();
    let sv: Value = serde_json::from_slice(&sh.stdout).unwrap();
    assert!(sv["sharded"] == true && sv["total_shards"] == 2);
    sp(&[&SH2[..], &["--check", s(&plan)]].concat()).expect_code(0).unwrap();
    for (mn, mx, err) in [("2", "1", "expected 2, got 3"), ("3", "2", "expected true, got false")] {
        let d = sp(&["--shard-min-bodies", mn, "--shard-max-bodies", mx, "--check", s(&plan)]);
        d.expect_code(1).unwrap();
        assert!(String::from_utf8_lossy(&d.stderr).contains(err));
    }
    let orig_plan = fs::read(&plan).unwrap();
    let link = w.join("l");
    sym(&plan, &link);
    let sym_out = sp(&["--shard-min-bodies", "2", "--write", s(&link)]);
    sym_out.expect_code(2).unwrap();
    let sym_err = String::from_utf8_lossy(&sym_out.stderr);
    assert!(
        sym_err.contains("exists and is not a regular file"),
        "expected symlink guard diagnostic, got: {sym_err}"
    );
    assert!(fs::symlink_metadata(&link).unwrap().file_type().is_symlink());
    assert_eq!(fs::read(&plan).unwrap(), orig_plan);
}

#[test]
fn rejects_tampered_artifacts_and_enforces_eq_threshold_and_sharded_spec() {
    let cli = workspace_tools().cli.as_deref().unwrap();
    let staged = new_workspace("anneal-tamper-art-").stage().unwrap();
    let w = staged.work_dir();
    let (m, pd) = setup_pkg(w, "3", false);
    let rv = |ex: &[&str]| {
        let b = ["--manifest-path", s(&m), "--proof-dir", s(&pd)].map(OsStr::new);
        let i = ex.iter().fold(verify_invocation(&b), |i, a| i.arg(a));
        run_verify_inv(&staged, &with_host_cargo_env(&staged, i))
    };
    let insp = |r: &Path, d: &Path| {
        let a = ["inspect", s(r), "--verify-artifacts", s(d), "--require-exact-artifacts"];
        Command::new(cli).args(a).output().unwrap()
    };
    let insp_ok = |r: &Path, d: &Path| {
        let o = insp(r, d);
        assert_eq!(
            o.status.code(),
            Some(0),
            "expected inspect success for {}, got code={:?}\nstdout={}\nstderr={}",
            d.display(),
            o.status.code(),
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        );
    };
    let insp_err = |r: &Path, d: &Path, code: i32, needle: &str, label: &str| {
        let o = insp(r, d);
        let out = String::from_utf8_lossy(&o.stdout);
        let err = String::from_utf8_lossy(&o.stderr);
        assert_eq!(
            o.status.code(),
            Some(code),
            "{label}: expected exit {code}, got {:?}\nstdout={out}\nstderr={err}",
            o.status.code()
        );
        let stream = if code == 2 { &err } else { &out };
        assert!(
            stream.contains(needle),
            "{label}: expected `{needle}` in output\nstdout={out}\nstderr={err}"
        );
    };
    let (art_eq, art, rcpt) = (w.join("art_eq"), w.join("art"), w.join("r.json"));
    let r_eq = rv(&["--shard-min-bodies", "3", "--artifacts", s(&art_eq)]);
    assert!(expect_verified(&r_eq, "crate_verified", true).shards.is_none());
    wf(&rcpt, &r_eq.process.stdout);
    insp_ok(&rcpt, &art_eq);
    let run = rv(&[&SH2[..], &["--artifacts", s(&art)]].concat());
    assert!(expect_verified(&run, "crate_verified", true).shards.is_some());
    wf(&rcpt, &run.process.stdout);
    insp_ok(&rcpt, &art);
    let art_copy = w.join("art_copy");
    assert!(Command::new("cp").args(["-r", s(&art), s(&art_copy)]).status().unwrap().success());
    insp_ok(&rcpt, &art_copy);
    sym(&art, &w.join("l"));
    insp_err(
        &rcpt,
        &w.join("l"),
        2,
        "artifacts root must be a regular non-symlink directory",
        "symlink root",
    );
    let n = std::cell::Cell::new(0usize);
    let chk = |rel: &str, op: u8| {
        let c = w.join(format!("c-{}", n.replace(n.get() + 1)));
        assert!(Command::new("cp").args(["-r", s(&art), s(&c)]).status().unwrap().success());
        let (o, p) = (art.join(rel), c.join(rel));
        let needle = match op {
            0 => {
                wf(&p, b"-- bad");
                format!("artifact `{rel}` SHA-256 mismatch")
            }
            1 => {
                fs::remove_file(&p).unwrap();
                format!("artifact `{rel}` check failed:")
            }
            2 => {
                wf(&p, [fs::read(&o).unwrap(), b" ".to_vec()].concat());
                format!("artifact `{rel}` SHA-256 mismatch")
            }
            3 => {
                fs::remove_file(&p).map(|()| sym(&o, &p)).unwrap();
                format!("artifact `{rel}` check failed:")
            }
            _ => {
                fs::remove_dir_all(&p).map(|()| sym(&o, &p)).unwrap();
                format!("artifact intermediate dir `{rel}` check failed")
            }
        };
        insp_err(&rcpt, &c, 1, &needle, &format!("{rel} (op={op})"));
    };
    let c0 = |r| chk(r, 0);
    let _ = ["result.json", "request.json", "capture/capture.json", "authored/Proof.lean"].map(c0);
    let _ = ["capture/Captured/Shard_000.lean", "rust/src/lib.rs"].map(c0);
    let _ = ["result.json", "capture/capture_shards.json"].map(|r| chk(r, 1));
    chk("capture/Captured/Shard_000.lean", 1);
    chk("capture/capture_shards.json", 2);
    chk("capture/Captured/Shard_000.lean", 3);
    chk("capture", 4);
    setup_pkg(w, "99", false);
    expect_failed(&rv(&SH2), 1, "proof_failed", Some("audit"), "");
    setup_pkg(w, "3", true);
    expect_failed(&rv(&SH2), 1, "proof_failed", Some("audit"), "");
}
