// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! S-3 GUTNS v3 provenance rendering and symlink/source-tamper rejection.

use super::*;

pub(super) fn checks_s3_gutns_and_source_tamper(
    tmp: &tempfile::TempDir,
    art_dir: &Path,
    clean_path: &Path,
) -> (String, Value) {
    // S-3 GUTNS v3 receipt + CorrespondenceProvenanceV3 reconciles cleanly
    // under strict `--unknown-fields deny` (`exit 0`, zero unrecognized fields)
    // and surfaces bounded/qualified assurance in `--format markdown`.
    let (mut s3_gutns, ..) = sample_receipt_bundle(&tmp.path().join("art_s3"));
    let h = "b".repeat(64);
    let cap_bin_sha = s3_gutns["capture_binary_sha256"].as_str().unwrap().to_owned();
    s3_gutns["assurance_stage"] = json!("stage0_alpha");
    s3_gutns["horizon"] = json!({"kind": "bounded", "k": 8});
    s3_gutns["permitted_axioms"] = json!(["Classical.choice", "Quot.sound", "propext"]);
    s3_gutns["tcb_shims"] = json!([{
        "id": "rustc_post_cleanup_capture",
        "kind": "capture_driver",
        "commit": "pinned-commit",
        "sha256": cap_bin_sha,
        "status": "assumed",
        "guards": ["mir_preserve_ub"]
    }]);
    s3_gutns["model_system_relation"] = json!({
        "kind": "simulation",
        "qualifier": "wf_stutter",
        "direction": "forward",
        "anchored_at": "post_cleanup_mir",
        "licensed_claim_shapes": ["forall_safety"],
        "unmodeled_downstream": ["rustc_mir_opt", "llvm_codegen"]
    });
    s3_gutns["correspondence_provenance"]["schema_version"] = json!(3);
    s3_gutns["correspondence_provenance"]["claim_kind"] = json!("exact_refines");
    s3_gutns["correspondence_provenance"]["permitted_axioms"] =
        json!(["Classical.choice", "Quot.sound", "propext"]);
    s3_gutns["correspondence_provenance"]["model_system_relation"] = json!({
        "kind": "simulation",
        "qualifier": "wf_stutter",
        "direction": "bidirectional",
        "licensed_claim_shapes": ["forall_safety"]
    });
    s3_gutns["correspondence_provenance"]["patched_files"] = json!([{
        "path": "foo.lean",
        "upstream_sha256": cap_bin_sha,
        "patched_sha256": h
    }]);
    s3_gutns["correspondence_provenance"]["tcb_shims"] = json!([{
        "id": "lean-miri:foo.lean",
        "kind": "upstream_bugfix_patch",
        "sha256": h,
        "status": "assumed"
    }]);
    s3_gutns["correspondence_provenance"]["taint_reasons"] =
        json!(["vendor_upstream_patches_present"]);
    s3_gutns["correspondence_provenance"]["qualifiers"] = json!({
        "choice_total": true,
        "assumed_seams": [],
        "scope_kind": "full_gate"
    });
    let s3_path = tmp.path().join("s3_gutns.json");
    fs::write(&s3_path, serde_json::to_vec(&s3_gutns).unwrap()).unwrap();
    let s3_out = run_inspect(
        &[s3_path.to_str().unwrap(), "--unknown-fields", "deny", "--format", "markdown"],
        None,
    );
    assert_eq!(
        s3_out.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&s3_out.stdout),
        String::from_utf8_lossy(&s3_out.stderr)
    );
    let s3_md = String::from_utf8(s3_out.stdout).unwrap();
    assert!(s3_md.contains("QUALIFIED ASSURANCE"), "{s3_md}");
    assert!(s3_md.contains("bounded(k=8)"), "{s3_md}");
    assert!(s3_md.contains("stage0_alpha"), "{s3_md}");
    assert!(s3_md.contains("rustc_post_cleanup_capture"), "{s3_md}");
    assert!(s3_md.contains("lean-miri:foo.lean"), "{s3_md}");
    assert!(s3_md.contains("Provenance Relation"), "{s3_md}");
    let s3_human_out = run_inspect(&[s3_path.to_str().unwrap(), "--unknown-fields", "deny"], None);
    assert_eq!(s3_human_out.status.code(), Some(0));
    let s3_human = String::from_utf8(s3_human_out.stdout).unwrap();
    assert!(s3_human.contains("[QUALIFIED]"), "{s3_human}");
    assert!(s3_human.contains("qualified_assurance:"), "{s3_human}");
    assert!(s3_human.contains("anchor=post_cleanup_mir"), "{s3_human}");
    assert!(s3_human.contains("unmodeled=[rustc_mir_opt,llvm_codegen]"), "{s3_human}");
    assert!(s3_human.contains("scope:full_gate"), "{s3_human}");

    // Valid un-symlinked bundle passes `--verify-artifacts` (`exit 0`), while
    // replacing intermediate `rust` dir with a symlink must be rejected.
    let outside = tmp.path().join("outside");
    fs::create_dir_all(outside.join("src")).unwrap();
    fs::write(outside.join("src/lib.rs"), b"pub fn zero() -> u32 { 0 }\n").unwrap();
    let sym_art = tmp.path().join("sym_artifacts");
    let _ = sample_receipt_bundle(&sym_art);
    let sym_ok = run_inspect(
        &[clean_path.to_str().unwrap(), "--verify-artifacts", sym_art.to_str().unwrap()],
        None,
    );
    assert_eq!(
        sym_ok.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&sym_ok.stdout),
        String::from_utf8_lossy(&sym_ok.stderr)
    );
    fs::remove_dir_all(sym_art.join("rust")).unwrap();
    symlink(&outside, sym_art.join("rust")).unwrap();
    let sym_fail = run_inspect(
        &[clean_path.to_str().unwrap(), "--verify-artifacts", sym_art.to_str().unwrap()],
        None,
    );
    assert_eq!(sym_fail.status.code(), Some(1));
    let sym_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&sym_fail.stdout),
        String::from_utf8_lossy(&sym_fail.stderr)
    );
    assert!(
        sym_combined.contains("artifact intermediate dir `rust` check failed in `rust/src/lib.rs`"),
        "{sym_combined}"
    );

    // Tampered source digest fails verification.
    fs::write(art_dir.join("rust/src/lib.rs"), b"pub fn zero() -> u32 { 1 }\n").unwrap();
    let tamper_fail = run_inspect(
        &[clean_path.to_str().unwrap(), "--verify-artifacts", art_dir.to_str().unwrap()],
        None,
    );
    assert_eq!(tamper_fail.status.code(), Some(1));

    (cap_bin_sha, s3_gutns)
}

fn chk_i(a: &[&str], rc: i32, pat: &str) -> String {
    let o = run_inspect(a, None);
    let s = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    assert_eq!((o.status.code(), s.contains(pat)), (Some(rc), true), "{a:?}: {s}");
    s
}
fn wr_chk(p: &Path, v: &Value, a: &[&str], rc: i32, pat: &str) -> String {
    fs::write(p, serde_json::to_vec(v).unwrap()).unwrap();
    chk_i(a, rc, pat)
}
fn tamper(va: &[&str], p: &Path, b: &[u8], pat: &str) {
    let o = fs::read(p).unwrap();
    fs::write(p, b).unwrap();
    chk_i(va, 1, pat);
    fs::write(p, o).unwrap();
}

#[test]
fn retained_artifact_directory_tamper_missing_and_symlink_checks() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, g) = (tmp.path(), tmp.path().join("art"));
    let (mut clean, ..) = sample_receipt_bundle(&g);
    let (r, sym) = (d.join("c.json"), d.join("sym_root"));
    let (s, a, ds) = (r.to_str().unwrap(), g.to_str().unwrap(), d.to_str().unwrap());
    let va = [s, "--verify-artifacts", a];
    let ja = [s, "--verify-artifacts", a, "--format", "json"];
    wr_chk(&r, &clean, &ja, 0, "\"checked_files\": 8");
    symlink(&g, &sym).unwrap();
    chk_i(&[s, "--verify-artifacts", sym.to_str().unwrap()], 2, "non-symlink directory");
    for (rel, content, pat) in [
        ("authored/Spec.lean", b"-- bad\n".as_slice(), "specification manifest SHA-256"),
        ("anneal/trusted/lean/Trusted/MirSemantics.lean", b"-- m", "MirSemantics.lean"),
        ("capture/Captured.lean", b"-- c", "Captured.lean"),
        ("generated/Expected.lean", b"-- e", "Expected.lean"),
        ("request.json", b"{}", "request.json"),
    ] {
        tamper(&va, &g.join(rel), content, pat);
    }
    fs::remove_file(g.join("capture/capture.json")).unwrap();
    chk_i(&va, 1, "capture/capture.json");
    clean["audit"]["sources"].as_array_mut().unwrap().retain(|e| e["role"] != "expected");
    wr_chk(&r, &clean, &va, 1, "missing required");
    clean["audit"]["sources"] = json!([]);
    wr_chk(&r, &clean, &va, 1, "omits audit.sources");
    let fl = json!({"schema_version":3,"status":"tool_failed","taint_reasons":[],"phase":"p","detail":"d"});
    wr_chk(&r, &fl, &[s, "--verify-artifacts", ds, "--passive"], 0, "tool_failed");
    chk_i(&[s, "--verify-artifacts", ds, "--require-exact-artifacts"], 1, "missing retained");
}

#[test]
fn retained_exact_result_json_and_sharded_fallback_parity() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, g) = (tmp.path(), tmp.path().join("art"));
    let (mut sh, ..) = sample_receipt_bundle(&g);
    let (sp, rp) = (d.join("std.json"), g.join("result.json"));
    let (ss, a) = (sp.to_str().unwrap(), g.to_str().unwrap());
    fs::write(&rp, serde_json::to_vec(&sh).unwrap()).unwrap();
    sh["artifacts"] = json!(a);
    let ex = [ss, "--verify-artifacts", a, "--require-exact-artifacts"];
    wr_chk(&sp, &sh, &ex, 0, "crate_verified");
    sh.as_object_mut().unwrap().remove("artifacts");
    sh["timing_ms"]["total"] = json!(99);
    wr_chk(&rp, &sh, &ex, 1, "result.json");
    let (s0, s1) = ("capture/Shard_000.lean", "generated/Proof/IdTree.lean");
    fs::create_dir_all(g.join("generated/Proof")).unwrap();
    fs::write(g.join(s0), b"-- x\n").unwrap();
    fs::write(g.join(s1), b"-- x\n").unwrap();
    let hx = sha256_hex(b"-- x\n");
    let mf = json!({"schema_version":1,"scope":"crate","total_bodies":1,"total_sccs":1,"cyclic_sccs":0,"total_shards":1,"is_lean_module":true,"id_tree_sha256":hx,"shards":[{"shard_idx":0,"capture_module":"Shard_000","proof_module":"Proof.Shard_000","capture_sha256":hx,"num_bodies":1,"ast_nodes":1,"has_cycle":false,"oversized_scc":false,"scc_ids":[0],"callee_shards":[],"global_def_id_range":[0,0],"identities":["z"]}]});
    let mf_b = serde_json::to_vec(&mf).unwrap();
    fs::write(g.join("capture/capture_shards.json"), &mf_b).unwrap();
    sh["capture_shards_sha256"] = json!(sha256_hex(&mf_b));
    sh["shards"] = mf;
    let va = [ss, "--verify-artifacts", a];
    wr_chk(&sp, &sh, &va, 1, "Artifacts Check: PASS (11 files");
    tamper(&va, &g.join(s0), b"-- bad", "Shard_000.lean` SHA-256");
    tamper(&va, &g.join(s1), b"-- bad", "IdTree.lean` SHA-256");
    for (raw, pat) in [(b"{bad".as_slice(), "not valid strict JSON"), (b"{}", "differ from")] {
        fs::write(g.join("capture/capture_shards.json"), raw).unwrap();
        sh["capture_shards_sha256"] = json!(sha256_hex(raw));
        wr_chk(&sp, &sh, &va, 1, pat);
    }
}

#[test]
fn s3_gutns_stage_horizon_axioms_and_qualifiers_diff() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, (mut b, ..)) = (tmp.path(), sample_receipt_bundle(&tmp.path().join("art")));
    let (bp, hp) = (d.join("b.json"), d.join("h.json"));
    let (bs, hs) = (bp.to_str().unwrap(), hp.to_str().unwrap());
    for (k, val, pat) in [
        ("assurance_stage", json!("stage9"), "assurance_stage"),
        ("horizon", json!({"kind": "unbounded", "k": 1}), "must omit `k`"),
        ("horizon", json!({"kind": "bogus"}), "horizon.kind"),
        ("permitted_axioms", json!([]), "must not be empty"),
    ] {
        let mut v = b.clone();
        v[k] = val;
        wr_chk(&bp, &v, &[bs, "--passive"], 1, pat);
    }
    b["assurance_stage"] = json!("stage1_audited");
    b["horizon"] = json!({"kind": "unbounded"});
    let mut h = b.clone();
    let s1 = r#"{"schema_version":3,"claim_kind":"exact_refines","permitted_axioms":["propext"],"patched_files":[],"tcb_shims":[],"taint_reasons":[],"model_system_relation":{"kind":"simulation","qualifier":"wf_stutter","direction":"bidirectional","licensed_claim_shapes":["forall_safety"]},"qualifiers":{"choice_total":true,"assumed_seams":[],"scope_kind":"full_gate"}}"#;
    let s2 = r#"{"schema_version":3,"patched_files":[],"claim_kind":"sound_refines","permitted_axioms":["Classical.choice","propext"],"taint_reasons":["assumed_seams_present","choice_total_false"],"model_system_relation":{"kind":"simulation","qualifier":"wf_stutter","direction":"forward","licensed_claim_shapes":["forall_safety"]},"qualifiers":{"choice_total":false,"assumed_seams":["sx"],"scope_kind":"partial_gate"},"tcb_shims":[{"id":"sx","kind":"assumed_seam","commit":"c","status":"assumed"}]}"#;
    for (v, s) in [(&mut b, s1), (&mut h, s2)] {
        let m = serde_json::from_str::<serde_json::Map<String, Value>>(s).unwrap();
        v["correspondence_provenance"].as_object_mut().unwrap().extend(m);
    }
    let md = wr_chk(&bp, &b, &[bs, "--format", "markdown"], 0, "unbounded");
    assert!(!md.contains("QUALIFIED ASSURANCE"));
    let da = ["--diff", bs, hs, "--no-regressions", "--format", "json"];
    let js: Value = serde_json::from_str(&wr_chk(&hp, &h, &da, 1, "tier_a")).unwrap();
    let cs = js["changes"].as_array().unwrap();
    let ks = "claim_kind,taint_reasons,qualifiers,tcb_shims,model_system_relation,permitted_axioms";
    for k in ks.split(',') {
        let f = format!("correspondence_provenance.{k}");
        assert!(cs.iter().any(|c| c["tier"] == "tier_a" && c["field"] == f), "{k}");
    }
}
