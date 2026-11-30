// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Spec-warning regressions/envelopes, orphan seams, and `minirust_upstream`
//! provenance checks for `artifacts_and_three_tier_diff`.

use super::*;

/// Verifies spec-warning regressions/envelopes, orphan seams, and missing
/// `minirust_upstream` provenance rejection.
pub(super) fn check_spec_warnings_and_provenance(
    tmp: &tempfile::TempDir,
    clean: &Value,
    clean_path: &Path,
    cap_bin_sha: String,
    s3_gutns: Value,
) {
    let mut head_warn = clean.clone();
    let warn_entries = json!([{
        "code": "unsatisfiable_safety",
        "declaration": "Spec.bad",
        "message": "ensures is unsatisfiable"
    }]);
    head_warn["spec_warnings"] = warn_entries.clone();
    head_warn["audit"]["specWarnings"] = warn_entries.clone();
    let head_warn_path = tmp.path().join("head_warn.json");
    fs::write(&head_warn_path, serde_json::to_vec(&head_warn).unwrap()).unwrap();
    let warn_reg_out = run_inspect(
        &[
            "--diff",
            clean_path.to_str().unwrap(),
            head_warn_path.to_str().unwrap(),
            "--no-regressions",
        ],
        None,
    );
    assert_eq!(warn_reg_out.status.code(), Some(1));
    let warn_reg_stdout = String::from_utf8_lossy(&warn_reg_out.stdout);
    assert!(warn_reg_stdout.contains("REGRESSIONS DETECTED"), "{warn_reg_stdout}");
    assert!(!warn_reg_stdout.contains("INVALID ENVELOPE(S)"), "{warn_reg_stdout}");

    // Stripped top-level `spec_warnings` vs `audit.specWarnings`, malformed
    // `audit.specWarnings`, and extra keys inside `audit.specWarnings` fail
    // closed.
    let mut stripped_warn = clean.clone();
    stripped_warn["audit"]["specWarnings"] = warn_entries.clone();
    let stripped_warn_path = tmp.path().join("stripped_warn.json");
    fs::write(&stripped_warn_path, serde_json::to_vec(&stripped_warn).unwrap()).unwrap();
    let stripped_out = run_inspect(&[stripped_warn_path.to_str().unwrap(), "--passive"], None);
    assert_eq!(stripped_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&stripped_out.stdout).contains("differs from `audit.specWarnings`")
    );
    let mut extra_audit_warn = clean.clone();
    extra_audit_warn["spec_warnings"] = warn_entries;
    extra_audit_warn["audit"]["specWarnings"] = json!([{
        "code": "unsatisfiable_safety",
        "declaration": "Spec.bad",
        "message": "ensures is unsatisfiable",
        "extra_audit_key": true
    }]);
    let extra_audit_warn_path = tmp.path().join("extra_audit_warn.json");
    fs::write(&extra_audit_warn_path, serde_json::to_vec(&extra_audit_warn).unwrap()).unwrap();
    assert_eq!(
        run_inspect(&[extra_audit_warn_path.to_str().unwrap(), "--unknown-fields", "deny"], None)
            .status
            .code(),
        Some(2)
    );
    let mut bad_audit_warn = clean.clone();
    bad_audit_warn["audit"]["specWarnings"] = json!("not-an-array");
    let bad_audit_warn_path = tmp.path().join("bad_audit_warn.json");
    fs::write(&bad_audit_warn_path, serde_json::to_vec(&bad_audit_warn).unwrap()).unwrap();
    assert_eq!(run_inspect(&[bad_audit_warn_path.to_str().unwrap()], None).status.code(), Some(2));

    let mut orphan_seam = s3_gutns.clone();
    orphan_seam["correspondence_provenance"]["tcb_shims"].as_array_mut().unwrap().push(json!({
        "id": "orphan_seam",
        "kind": "assumed_seam",
        "sha256": cap_bin_sha,
        "status": "assumed"
    }));
    let orphan_seam_path = tmp.path().join("orphan_seam.json");
    fs::write(&orphan_seam_path, serde_json::to_vec(&orphan_seam).unwrap()).unwrap();
    assert_eq!(
        run_inspect(&[orphan_seam_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(1)
    );

    // Omitting `minirust_upstream` on an applicable Profile v1 receipt fails
    // closed operationally (exit 2).
    let mut missing_minirust = clean.clone();
    missing_minirust["correspondence_provenance"]
        .as_object_mut()
        .unwrap()
        .remove("minirust_upstream");
    let missing_minirust_path = tmp.path().join("missing_minirust.json");
    fs::write(&missing_minirust_path, serde_json::to_vec(&missing_minirust).unwrap()).unwrap();
    let missing_minirust_out = run_inspect(&[missing_minirust_path.to_str().unwrap()], None);
    assert_eq!(missing_minirust_out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&missing_minirust_out.stderr)
            .contains("/correspondence_provenance/minirust_upstream"),
        "{}",
        String::from_utf8_lossy(&missing_minirust_out.stderr)
    );
}

fn wr(p: &Path, v: &Value) {
    fs::write(p, serde_json::to_vec(v).unwrap()).unwrap();
}

fn chk_rc(args: &[&str], rc: i32, out_k: &str, err_k: &str) {
    let out = run_inspect(args, None);
    let (so, se) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.status.code(), Some(rc), "stdout={so}\nstderr={se}");
    assert!(so.contains(out_k) && se.contains(err_k), "so={so}\nse={se}");
}

fn chk_p(p: &Path, ps: &str, v: &Value, k: &str) {
    wr(p, v);
    chk_rc(&[ps, "--passive", "--format=json"], 1, k, "");
}

fn mk_w(code: &str, decl: &str, msg: &str) -> Value {
    json!({"code": code, "declaration": decl, "message": msg})
}

fn mk_v3(clean: &Value) -> Value {
    let mut r = clean.clone();
    let patch: serde_json::Map<String, Value> = serde_json::from_str(
        r#"{"schema_version":3,"claim_kind":"exact_refines","permitted_axioms":["Classical.choice","Quot.sound","propext"],"model_system_relation":{"kind":"simulation","qualifier":"wf_stutter","direction":"bidirectional","licensed_claim_shapes":["forall_safety"]},"patched_files":[],"tcb_shims":[],"taint_reasons":[],"qualifiers":{"choice_total":true,"assumed_seams":[],"scope_kind":"full_gate"}}"#,
    ).unwrap();
    r["correspondence_provenance"].as_object_mut().unwrap().extend(patch);
    r
}

#[test]
fn spec_warnings_envelope_direction_fields_order_and_render() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let p = tmp.path().join("r.json");
    let ps = p.to_str().unwrap();
    let (w1, w2) =
        (mk_w("unsatisfiable_safety", "Spec.a", "m1"), mk_w("vacuous_post", "Spec.b", "m2"));
    let (mut t, mut re, mut ec, mut eb) = (clean.clone(), clean.clone(), clean.clone(), clean);
    t["spec_warnings"] = json!([w1]);
    re["spec_warnings"] = json!([w1, w2]);
    re["audit"]["specWarnings"] = json!([w2, w1]);
    ec["spec_warnings"] = json!([mk_w("", "Spec.a", "m1")]);
    eb["spec_warnings"] = json!([{"code":"c","declaration":"Spec.a","message":"m","body":""}]);
    for (v, k) in [
        (&t, "top-level `spec_warnings` differs from `audit.specWarnings`"),
        (&re, "differs from `audit.specWarnings`"),
        (&ec, "spec_warnings[0] contains empty required field"),
        (&eb, "spec_warnings[0].body must not be empty"),
    ] {
        chk_p(&p, ps, v, k);
    }
    t["audit"]["specWarnings"] = json!([w1]);
    wr(&p, &t);
    chk_rc(&[ps, "--passive"], 0, "[unsatisfiable_safety] Spec.a: m1", "");
    chk_rc(&[ps, "--passive", "--format=ledger"], 0, "counts.spec_warnings=1", "");
    t["spec_warnings"][0]["extra"] = json!(1);
    wr(&p, &t);
    chk_rc(&[ps, "--unknown-fields=deny"], 2, "", "extra");
    t["spec_warnings"][0].as_object_mut().unwrap().remove("message");
    wr(&p, &t);
    chk_rc(&[ps], 2, "", "spec_warnings/0/message");
}

#[test]
fn spec_warnings_three_tier_diff_retains_retires_and_introduces() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let (bp, hp) = (tmp.path().join("b.json"), tmp.path().join("h.json"));
    let (bps, hps) = (bp.to_str().unwrap(), hp.to_str().unwrap());
    let chk_d = |rc, f, k| chk_rc(&["--diff", bps, hps, "--no-regressions", f], rc, k, "");
    let (w1, w2) =
        (mk_w("unsatisfiable_safety", "Spec.a", "m1"), mk_w("vacuous_post", "Spec.b", "m2"));
    let mut bw = clean.clone();
    bw["spec_warnings"] = json!([w1]);
    bw["audit"]["specWarnings"] = json!([w1]);
    wr(&bp, &bw);
    wr(&hp, &bw);
    chk_d(0, "--format=json", "\"changes\": []");
    chk_d(0, "--format=json", "\"has_regressions\": false");
    wr(&hp, &clean);
    let ret = "tier_b_trusted: spec_warnings (unsatisfiable_safety:Spec.a -> <none>) [head retired anti-vacuity warning(s)]";
    chk_d(0, "--format=ledger", ret);
    bw["spec_warnings"] = json!([w1, w2]);
    bw["audit"]["specWarnings"] = json!([w1, w2]);
    wr(&hp, &bw);
    chk_d(1, "--format=ledger", "tier_a_regression: spec_warnings");
    chk_d(1, "--format=json", "head introduced or increased anti-vacuity warning(s)");
}

#[test]
fn correspondence_provenance_orphan_seam_and_tcb_shim_mismatch_diagnostics() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let base = mk_v3(&clean);
    let (p, h, h2) = (tmp.path().join("v3.json"), "a".repeat(64), "b".repeat(64));
    let ps = p.to_str().unwrap();
    let (mut orph, mut ms, mut bs, mut bh) = (base.clone(), base.clone(), base.clone(), base);
    let c = "correspondence_provenance";
    orph[c]["tcb_shims"] =
        json!([{"id":"orphan_seam","kind":"assumed_seam","sha256":h,"status":"assumed"}]);
    ms[c]["qualifiers"]["assumed_seams"] = json!(["missing_seam"]);
    bs[c]["tcb_shims"] = json!([{"id":"s1","kind":"assumed_seam","status":"proved"}]);
    bs[c]["qualifiers"]["assumed_seams"] = json!(["s1"]);
    bh[c]["patched_files"] = json!([{"path":"foo.lean","upstream_sha256":h,"patched_sha256":h2}]);
    bh[c]["tcb_shims"] = json!([{"id":"lean-miri:foo.lean","kind":"upstream_bugfix_patch","sha256":h,"status":"assumed"}]);
    for (v, k) in [
        (&orph, "tcb_shims assumed_seam `orphan_seam` is absent from qualifiers.assumed_seams"),
        (&ms, "qualifiers.assumed_seams entry `missing_seam` is missing from tcb_shims"),
        (&bs, "correspondence_provenance.tcb_shims `s1` must have kind `assumed_seam`"),
        (&bh, "sha256 disagrees with patched_files.patched_sha256"),
        (&bh, "vendor_upstream_patches_present"),
    ] {
        chk_p(&p, ps, v, k);
    }
}

#[test]
fn minirust_upstream_validation_and_provenance_diff_tiers() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let (p, hp) = (tmp.path().join("mr.json"), tmp.path().join("h.json"));
    let (ps, hps) = (p.to_str().unwrap(), hp.to_str().unwrap());
    let chk_m = |f: fn(&mut Value), k: &str| {
        let mut r = clean.clone();
        f(&mut r["correspondence_provenance"]["minirust_upstream"]);
        chk_p(&p, ps, &r, k);
    };
    chk_m(|m| m["file_count"] = json!(2), "file_count (2) disagrees with files length (1)");
    chk_m(|m| m["files"] = json!({" README.md": "f".repeat(64)}), "must be trimmed and non-empty");
    chk_m(|m| m["files"]["README.md"] = json!("ABCD"), "64-character SHA-256 hex digest");
    chk_m(|m| m["upstream_repository"] = json!(" "), "upstream_repository must be trimmed");

    let mut hd = clean.clone();
    let pairs = [
        ("upstream_pin_sha256", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"),
        ("upstream_repository", "https://example.invalid/repo"),
        ("upstream_commit", "deadbeef"),
        ("upstream_lean_toolchain", "leanprover/lean4:v4.35.0"),
        ("build_lean_toolchain", "leanprover/lean4:v4.35.0"),
    ];
    for (k, v) in pairs {
        hd["correspondence_provenance"][k] = json!(v);
    }
    wr(&p, &clean);
    wr(&hp, &hd);
    let out = run_inspect(&["--diff", ps, hps, "--no-regressions", "--format=ledger"], None);
    assert_eq!(out.status.code(), Some(0));
    let so = String::from_utf8_lossy(&out.stdout);
    for (k, _) in pairs {
        assert!(so.contains(&format!("tier_b_trusted: correspondence_provenance.{k} ")), "{so}");
    }
}
