// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Failure receipt, `--passive`, sorry-taint, and `--require-crate-scope`
//! checks.

use super::*;

pub(super) fn checks_passive_taint_and_scope(tmp: &tempfile::TempDir) -> (Value, PathBuf) {
    // Failure receipt without result.json: bare inspect fails closed (`exit 1`
    // per D1-A) while still rendering JSON, whereas `--passive` exits `0` and
    // must NOT report VerifiedLocal.
    let fail_json = json!({
        "schema_version": 3,
        "status": "proof_failed",
        "taint_reasons": [],
        "phase": "audit",
        "detail": "proof failed",
        "artifacts": "missing_dir"
    });
    let fail_path = tmp.path().join("fail.json");
    fs::write(&fail_path, serde_json::to_vec(&fail_json).unwrap()).unwrap();
    let empty_art = tmp.path().join("empty_art");
    fs::create_dir(&empty_art).unwrap();
    let fail_default = run_inspect(
        &[
            fail_path.to_str().unwrap(),
            "--verify-artifacts",
            empty_art.to_str().unwrap(),
            "--format",
            "json",
        ],
        None,
    );
    assert_eq!(fail_default.status.code(), Some(1));
    let fail_art = run_inspect(
        &[
            fail_path.to_str().unwrap(),
            "--verify-artifacts",
            empty_art.to_str().unwrap(),
            "--format",
            "json",
            "--passive",
        ],
        None,
    );
    assert_eq!(fail_art.status.code(), Some(0));
    let fail_art_out: Value = serde_json::from_slice(&fail_art.stdout).unwrap();
    assert_ne!(fail_art_out["profile"]["artifacts"]["kind"], "verified_local");

    // Bare inspect on sorry-tainted receipt fails closed (`exit 1`), whereas
    // `--passive` exits `0`.
    let (mut sorry_tainted, ..) = sample_receipt_bundle(&tmp.path().join("art_sorry"));
    sorry_tainted["status"] = json!("tainted_crate_verified");
    sorry_tainted["taint_reasons"] = json!(["sorry_in_proof"]);
    sorry_tainted["sorry_declarations"] = json!(["Proof.hole"]);
    sorry_tainted["audit"]["axioms"] = json!(["propext", "sorryAx"]);
    sorry_tainted["audit"]["sorryDeclarations"] = json!(["Proof.hole"]);
    let sorry_path = tmp.path().join("sorry_tainted.json");
    fs::write(&sorry_path, serde_json::to_vec(&sorry_tainted).unwrap()).unwrap();
    assert_eq!(run_inspect(&[sorry_path.to_str().unwrap()], None).status.code(), Some(1));
    assert_eq!(
        run_inspect(&[sorry_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(0)
    );
    assert_eq!(
        run_inspect(&[sorry_path.to_str().unwrap(), "--passive", "--check"], None).status.code(),
        Some(2)
    );

    // Clean `tainted_crate_verified` without `sorryAx`/`sorry_declarations`
    // (`unsandboxed_elaboration`) fails bare `inspect` (`exit 1`) strictly on
    // taint while passing under `--passive` (`exit 0`).
    let (mut unsandboxed, ..) = sample_receipt_bundle(&tmp.path().join("art_unsandboxed"));
    unsandboxed["status"] = json!("tainted_crate_verified");
    unsandboxed["taint_reasons"] = json!(["unsandboxed_elaboration"]);
    unsandboxed["elaboration_sandbox"] = json!("none");
    unsandboxed["deferred"] = json!(["hostile Lean elaborator effects"]);
    let unsandboxed_path = tmp.path().join("unsandboxed_tainted.json");
    fs::write(&unsandboxed_path, serde_json::to_vec(&unsandboxed).unwrap()).unwrap();
    let unsandboxed_bare = run_inspect(&[unsandboxed_path.to_str().unwrap()], None);
    assert_eq!(unsandboxed_bare.status.code(), Some(1));
    let unsandboxed_out = String::from_utf8_lossy(&unsandboxed_bare.stdout);
    assert!(
        unsandboxed_out.contains("receipt is tainted (unsandboxed_elaboration)"),
        "{unsandboxed_out}"
    );
    assert_eq!(
        run_inspect(&[unsandboxed_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(0)
    );

    // Untainted `selected_unit_verified` exits `0` by default and `1` with
    // `--require-crate-scope`.
    let (mut scoped, ..) = sample_receipt_bundle(&tmp.path().join("art_scoped"));
    scoped["status"] = json!("selected_unit_verified");
    scoped["scope"] = json!({ "kind": "selected_unit", "roots": ["demo::zero"] });
    scoped["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheorem");
    let scoped_path = tmp.path().join("scoped.json");
    fs::write(&scoped_path, serde_json::to_vec(&scoped).unwrap()).unwrap();
    assert_eq!(run_inspect(&[scoped_path.to_str().unwrap()], None).status.code(), Some(0));
    assert_eq!(
        run_inspect(&[scoped_path.to_str().unwrap(), "--require-crate-scope"], None).status.code(),
        Some(1)
    );

    (sorry_tainted, sorry_path)
}

fn wr(d: &Path, n: &str, v: &Value) -> String {
    let p = d.join(format!("{n}.json"));
    fs::write(&p, serde_json::to_vec(v).unwrap()).unwrap();
    p.into_os_string().into_string().unwrap()
}

fn mk(base: &Value, f: impl FnOnce(&mut Value)) -> Value {
    let mut v = base.clone();
    f(&mut v);
    v
}

fn ri(args: &[&str]) -> (Option<i32>, String) {
    let out = run_inspect(args, None);
    (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned())
}

fn dj(d: &Path, b: &Value, h: &Value, ex: &[&str], code: i32, tiers: &[(&str, &str)]) {
    let (bp, hp) = (wr(d, "b", b), wr(d, "h", h));
    let mut args = vec!["--diff", &bp, &hp, "--format", "json"];
    args.extend_from_slice(ex);
    let out = run_inspect(&args, None);
    let j: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(code), "{j}");
    assert!(j["base_invariant_violations"].is_null() && j["head_invariant_violations"].is_null());
    for &(f, t) in tiers {
        let got = j["changes"].as_array().unwrap().iter().find(|c| c["field"] == f);
        assert_eq!(got.and_then(|c| c["tier"].as_str()), Some(t), "{f}: {j}");
    }
}

#[test]
fn three_tier_diff_scope_containment_stage_and_axioms() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, (clean, ..), nr) =
        (tmp.path(), sample_receipt_bundle(&tmp.path().join("art")), &["--no-regressions"][..]);
    let ck = |b: &Value, h: &Value, c, f, t| dj(d, b, h, nr, c, &[(f, t)]);
    let u1 = mk(&clean, |v| {
        (v["status"], v["audit"]["canonicalRoot"]) =
            (json!("selected_unit_verified"), json!("Trusted.MirSemantics.UnitTheorem"));
        v["scope"] = json!({"kind": "selected_unit", "roots": ["demo::zero"]});
    });
    let u2 = mk(&u1, |v| v["scope"]["roots"] = json!(["demo::zero", "demo::one"]));
    ck(&clean, &u1, 1, "scope.kind", "tier_a");
    ck(&u1, &clean, 0, "scope.kind", "tier_b");
    ck(&u2, &u1, 1, "scope.roots", "tier_a");
    ck(&u1, &u2, 0, "scope.roots", "tier_b");
    let ll = mk(&clean, |v| v["elaboration_sandbox"] = json!("linux_landlock_seccomp"));
    ck(&clean, &ll, 0, "elaboration_sandbox", "tier_b");
    let (mut s2, mut s1) = (clean.clone(), clean.clone());
    (s2["assurance_stage"], s2["horizon"]) =
        (json!("stage2_hardened"), json!({"kind":"bounded","k":16}));
    (s1["assurance_stage"], s1["horizon"]) =
        (json!("stage1_audited"), json!({"kind":"bounded","k":8}));
    dj(d, &s2, &s1, nr, 1, &[("assurance_stage", "tier_a"), ("horizon", "tier_a")]);
    dj(d, &s1, &s2, nr, 0, &[("assurance_stage", "tier_b"), ("horizon", "tier_b")]);
    let fb = json!({"schema_version":3,"status":"proof_failed","taint_reasons":[],"phase":"audit","detail":"f","assurance_stage":"stage1_audited","horizon":{"kind":"unbounded"}});
    let mut fh = fb.clone();
    (fh["assurance_stage"], fh["horizon"]) =
        (json!("stage0_alpha"), json!({"kind":"bounded","k":4}));
    dj(d, &fb, &fh, nr, 1, &[("assurance_stage", "tier_a"), ("horizon", "tier_a")]);
    ck(&clean, &fb, 1, "status", "tier_a");
    ck(&fb, &clean, 0, "status", "tier_b");
    let axp = mk(&clean, |v| v["audit"]["axioms"] = json!(["propext"]));
    let apq = mk(&axp, |v| v["permitted_axioms"] = json!(["Quot.sound", "propext"]));
    let apo = mk(&axp, |v| v["permitted_axioms"] = json!(["propext"]));
    ck(&axp, &apo, 0, "permitted_axioms", "tier_b");
    ck(&apq, &apo, 0, "permitted_axioms", "tier_b");
    ck(&apo, &apq, 1, "permitted_axioms", "tier_a");
    ck(&apo, &axp, 1, "permitted_axioms", "tier_a");
    ck(&clean, &axp, 0, "audit.axioms", "tier_b");
    ck(&axp, &clean, 1, "audit.axioms", "tier_a");
}

#[test]
fn three_tier_diff_toolchain_shims_relation_and_spec_lock() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, (clean, ..), nr) =
        (tmp.path(), sample_receipt_bundle(&tmp.path().join("art")), &["--no-regressions"][..]);
    let ck = |b: &Value, h: &Value, c, f, t| dj(d, b, h, nr, c, &[(f, t)]);
    let mut tcm = clean.clone();
    tcm["toolchain_identity"]["sha256_locked"] = json!(["Trusted.MirAst", "Init.Core"]);
    tcm["toolchain_identity"]["sha256_recorded"] = json!(["Init.Extra"]);
    ck(&tcm, &clean, 1, "toolchain_identity.sha256_locked", "tier_a");
    ck(&tcm, &clean, 1, "toolchain_identity.sha256_recorded", "tier_b");
    let tcu = mk(&clean, |v| v["toolchain_identity"]["unhashed"] = json!(["sysroot"]));
    ck(&clean, &tcu, 1, "toolchain_identity.unhashed", "tier_a");
    ck(&tcu, &clean, 0, "toolchain_identity.unhashed", "tier_b");
    let s1 = json!({"id":"1","kind":"assumed_seam","commit":"c","status":"proved","guards":["g1"]});
    let s2 = json!({"id":"2","kind":"assumed_seam","commit":"c","status":"proved"});
    let (mut sa, mut sb) = (clean.clone(), clean.clone());
    (sa["tcb_shims"], sb["tcb_shims"]) = (json!([s1, s2]), json!([s1]));
    ck(&sa, &sb, 0, "tcb_shims", "tier_b");
    sb["tcb_shims"][0]["guards"] = json!(["g2"]);
    ck(&sa, &sb, 1, "tcb_shims", "tier_a");
    let mut rb = clean.clone();
    rb["model_system_relation"] = json!({"kind":"simulation","qualifier":"lock_step",
        "direction":"bidirectional","anchored_at":"mir_op",
        "licensed_claim_shapes":["forall_safety"],"unmodeled_downstream":["llvm"]});
    let mut rh = rb.clone();
    let r = &mut rh["model_system_relation"];
    (r["kind"], r["qualifier"]) = (json!("homomorphism"), json!("stutter"));
    r["unmodeled_downstream"] = json!(["llvm", "lld"]);
    ck(&rb, &rh, 1, "model_system_relation", "tier_a");
    let hex = "d".repeat(64);
    let sha = sha256_hex(&serde_json::to_vec_pretty(&[("Spec", &hex)]).unwrap());
    let mut sp = clean.clone();
    (sp["audit"]["sources"][2]["sourceSha256"], sp["sources"][0]["sha256"]) =
        (json!(hex), json!(hex));
    (sp["specification_manifest_sha256"], sp["audit"]["bindings"]["specificationManifestSha256"]) =
        (json!(sha), json!(sha));
    sp["audit"]["specificationClosure"] = json!([{"name": "Spec.one", "module": "Spec"}]);
    sp["selected"].as_array_mut().unwrap().push(json!({"def_id":2,"path":"d","body_index":1}));
    (sp["audit"]["replayedDeclarations"], sp["artifacts"]) = (json!(6), json!("ret"));
    let (sm, sc) = ("specification_manifest_sha256", "audit.specificationClosure");
    dj(d, &clean, &sp, nr, 0, &[(sm, "tier_b"), (sc, "tier_b"), ("sources", "tier_b")]);
    dj(d, &clean, &sp, nr, 0, &[("selected.count", "tier_c"), ("artifacts", "tier_c")]);
    ck(&clean, &sp, 0, "audit.replayedDeclarations", "tier_c");
    dj(d, &clean, &sp, &["--require-unchanged-specs"], 1, &[(sm, "tier_a"), (sc, "tier_a")]);
}

#[test]
fn three_tier_diff_formats_ledger_and_policy_gates() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, (clean, ..)) = (tmp.path(), sample_receipt_bundle(&tmp.path().join("art")));
    let (cp, lp) = (wr(d, "c", &clean), wr(d, "l", &json!(0)));
    fs::write(&lp, ri(&["--diff", &cp, &cp, "--format", "ledger"]).1).unwrap();
    assert_eq!(ri(&["--diff", &cp, &cp, "--compare-ledger", &lp]).0, Some(0));
    let mut h = clean.clone();
    (h["status"], h["taint_reasons"], h["elaboration_sandbox"]) =
        (json!("tainted_crate_verified"), json!(["unsandboxed_elaboration"]), json!("none"));
    h["deferred"] = json!(["hostile Lean elaborator effects"]);
    (h["timing_ms"]["total"], h["future_ext"]) = (json!(99), json!(1));
    let hp = wr(d, "h", &h);
    assert_eq!(ri(&["--diff", &cp, &hp, "--compare-ledger", &lp, "--passive"]).0, Some(1));
    let fmts = [("human", "[Tier A"), ("markdown", "Tier A (R"), ("ledger", "tier_c_metadata:")];
    for (f, a) in fmts {
        let (c, s) = ri(&["--diff", &cp, &hp, "--passive", "--full-digests", "--format", f]);
        assert!(c == Some(0) && s.contains(a), "{f}: {s}");
    }
    let ip = wr(d, "i", &mk(&clean, |v| v["request_sha256"] = json!("bad")));
    let errs = [("human", "INVALID"), ("markdown", "### Invariant"), ("ledger", "violations=")];
    for (f, n) in errs {
        let (c, s) = ri(&["--diff", &cp, &ip, "--passive", "--format", f]);
        assert_eq!((c, s.contains(n)), (Some(1), true));
    }
    assert!(ri(&[&hp, "--require-containment"]).1.contains("unsandboxed elaboration"));
    assert_eq!(ri(&[&cp, "--require-kernel-replay", "2"]).0, Some(1));
    assert_eq!(ri(&[&cp, "--allowed-axioms", "propext"]).0, Some(1));
}
