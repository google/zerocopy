// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The decoupled correspondence provenance sentinel.

use super::*;

#[test]
fn decoupled_correspondence_provenance_sentinel_is_exact() {
    let tmp = tempfile::tempdir().unwrap();
    let (mut base, _, _, _, _) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    let record_path = tmp.path().join("record.json");
    fs::write(&record_path, serde_json::to_vec(&base).unwrap()).unwrap();
    base["correspondence_provenance"] = json!({
        "applicable": false,
        "reason": cargo_anneal::bundle::DECOUPLED_CORRESPONDENCE_PROVENANCE_REASON,
    });
    let base_path = tmp.path().join("decoupled.json");
    fs::write(&base_path, serde_json::to_vec(&base).unwrap()).unwrap();

    // The exact sentinel stands in for pinned Profile v1 provenance, even
    // under `--unknown-fields deny`.
    let ok = run_inspect(&[base_path.to_str().unwrap(), "--unknown-fields", "deny"], None);
    assert_eq!(ok.status.code(), Some(0), "{}", String::from_utf8_lossy(&ok.stderr));

    // Every renderer surfaces the sentinel's reason and qualifies the success,
    // since no Pass 2 record binds the model the receipt relied on.
    let reason = cargo_anneal::bundle::DECOUPLED_CORRESPONDENCE_PROVENANCE_REASON;
    let render = |format: &str| {
        let out = run_inspect(&[base_path.to_str().unwrap(), "--format", format], None);
        assert_eq!(out.status.code(), Some(0), "{format}: {out:?}");
        String::from_utf8(out.stdout).unwrap()
    };
    let human = render("human");
    assert!(human.contains(" [QUALIFIED]\n"), "{human}");
    assert!(human.contains("correspondence=inapplicable"), "{human}");
    assert!(human.contains(&format!("  correspondence: inapplicable ({reason})\n")), "{human}");
    let md = render("markdown");
    assert!(md.contains("**QUALIFIED ASSURANCE:**"), "{md}");
    assert!(md.contains("`correspondence=inapplicable`"), "{md}");
    assert!(
        md.contains(&format!("| Correspondence Provenance | not applicable: `{reason}` |")),
        "{md}"
    );
    let ledger = render("ledger");
    assert!(ledger.contains("correspondence_provenance.applicable=false\n"), "{ledger}");
    assert!(ledger.contains(&format!("correspondence_provenance.reason={reason}\n")), "{ledger}");
    let json_out = render("json");
    let parsed: Value = serde_json::from_str(&json_out).unwrap();
    assert_eq!(parsed["receipt"]["correspondence_applicable"], false, "{json_out}");
    assert_eq!(parsed["receipt"]["correspondence_inapplicable_reason"], reason, "{json_out}");

    // Replacing an applicable record with the sentinel is a `--no-regressions`
    // failure; the reverse is not.
    let diff = |b: &std::path::Path, h: &std::path::Path| {
        run_inspect(&["--diff", b.to_str().unwrap(), h.to_str().unwrap(), "--no-regressions"], None)
    };
    let lost = diff(&record_path, &base_path);
    assert_eq!(lost.status.code(), Some(1), "{lost:?}");
    assert!(
        String::from_utf8_lossy(&lost.stdout).contains("correspondence_provenance.applicable"),
        "{lost:?}"
    );
    let gained = diff(&base_path, &record_path);
    assert_eq!(gained.status.code(), Some(0), "{gained:?}");

    // Any other `applicable: false` reason on a pinned Profile v1 receipt is
    // an envelope violation.
    let mut altered = base;
    altered["correspondence_provenance"]["reason"] = json!(format!(
        "{} (altered)",
        cargo_anneal::bundle::DECOUPLED_CORRESPONDENCE_PROVENANCE_REASON
    ));
    let altered_path = tmp.path().join("altered.json");
    fs::write(&altered_path, serde_json::to_vec(&altered).unwrap()).unwrap();
    let bad = run_inspect(&[altered_path.to_str().unwrap(), "--passive"], None);
    assert_eq!(bad.status.code(), Some(1), "{bad:?}");
    assert!(
        String::from_utf8_lossy(&bad.stdout)
            .contains("correspondence_provenance must omit `applicable: false`"),
        "{bad:?}"
    );
}

fn check_pv(dir: &Path, base: &Value, cases: &[(bool, &str, fn(&mut Value))]) {
    let p = dir.join("in.json");
    for &(deny, needle, f) in cases {
        let mut v = base.clone();
        f(&mut v["correspondence_provenance"]);
        fs::write(&p, serde_json::to_vec(&v).unwrap()).unwrap();
        let a = if deny {
            vec![p.to_str().unwrap(), "--unknown-fields", "deny"]
        } else {
            vec![p.to_str().unwrap(), "--passive"]
        };
        let out = run_inspect(&a, None);
        assert_eq!(out.status.code(), Some(if deny { 2 } else { 1 }), "{needle}: {out:?}");
        let txt = String::from_utf8_lossy(if deny { &out.stderr } else { &out.stdout });
        assert!(txt.contains(needle), "{needle}: {txt}");
    }
}

fn with_v3(base: &Value, partial: bool) -> Value {
    let mut out = base.clone();
    let p = out["correspondence_provenance"].as_object_mut().unwrap();
    let patch: serde_json::Map<String, Value> = serde_json::from_str(concat!(
        r#"{"schema_version":3,"claim_kind":"exact_refines","permitted_axioms":["Classical.choice","Quot.sound","propext"],"#,
        r#""model_system_relation":{"kind":"simulation","qualifier":"wf_stutter","direction":"bidirectional","#,
        r#""anchored_at":"lean_spec","licensed_claim_shapes":["forall_safety"],"unmodeled_downstream":["rustc_mir_opt"]},"#,
        r#""patched_files":[],"tcb_shims":[],"taint_reasons":[],"qualifiers":{"choice_total":true,"assumed_seams":[],"scope_kind":"full_gate"}}"#,
    ))
    .unwrap();
    p.extend(patch);
    if partial {
        let pp: serde_json::Map<String, Value> = serde_json::from_str(concat!(
            r#"{"patched_files":[{"path":"s.lean","upstream_sha256":"ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff","#,
            r#""patched_sha256":"ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"}],"tcb_shims":["#,
            r#"{"id":"lean-miri:s.lean","kind":"upstream_bugfix_patch","status":"assumed","sha256":"#,
            r#""ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"},{"id":"seam1","kind":"assumed_seam","#,
            r#""status":"assumed","sha256":"ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"}],"#,
            r#""taint_reasons":["assumed_seams_present","choice_total_false","vendor_upstream_patches_present"],"#,
            r#""qualifiers":{"choice_total":false,"assumed_seams":["seam1"],"scope_kind":"partial_gate"}}"#,
        ))
        .unwrap();
        p.extend(pp);
    }
    out
}

#[test]
fn correspondence_provenance_enforces_applicability_digests_minirust_and_unknown_fields() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (mut base, _, _, _, _) = sample_receipt_bundle(&d.join("art"));
    check_pv(
        d,
        &base,
        &[
            (false, "omit it when applicable", |c| *c = json!({"applicable": true, "reason": "x"})),
            (false, "reason", |c| *c = json!({"applicable": false, "reason": "  "})),
            (false, "expected 1 or 3", |c| c["schema_version"] = json!(2)),
            (false, "SHA-256", |c| c["upstream_pin_sha256"] = json!("bad")),
            (false, "files length", |c| c["minirust_upstream"]["file_count"] = json!(2)),
            (false, "files length", |c| {
                let m = &mut c["minirust_upstream"];
                (m["file_count"], m["files"]) = (json!(0), json!({}));
            }),
            (false, "trimmed", |c| {
                c["minirust_upstream"]["files"] = json!({" a ": "f".repeat(64)})
            }),
            (false, "SHA-256", |c| c["minirust_upstream"]["files"] = json!({"a": "nope"})),
            (false, "upstream_repository", |c| {
                c["minirust_upstream"]["upstream_repository"] = json!(" ")
            }),
            (true, "extra_v1", |c| c["extra_v1"] = json!(1)),
            (true, "extra_mr", |c| c["minirust_upstream"]["extra_mr"] = json!(1)),
        ],
    );
    let mut dec = base.clone();
    dec["correspondence_provenance"] = json!({
        "applicable": false, "reason": cargo_anneal::bundle::DECOUPLED_CORRESPONDENCE_PROVENANCE_REASON
    });
    check_pv(d, &dec, &[(true, "extra_d", |c| c["extra_d"] = json!(1))]);
    base["taint_reasons"] = json!(["unpinned_lean"]);
    let u: &[(bool, &str, fn(&mut Value))] =
        &[(false, "applicable == false", |c| *c = json!({"applicable": true, "reason": "x"}))];
    check_pv(d, &base, u);
}

#[test]
fn correspondence_provenance_v3_validates_cross_checks_and_renders_all_formats() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (base, _, _, _, _) = sample_receipt_bundle(&d.join("art"));
    let v3 = with_v3(&base, true);
    let p = d.join("v3.json");
    fs::write(&p, serde_json::to_vec(&v3).unwrap()).unwrap();
    let fmt_out = |f: &str| {
        let out =
            run_inspect(&[p.to_str().unwrap(), "--format", f, "--unknown-fields", "deny"], None);
        assert_eq!(out.status.code(), Some(0), "{f}: {out:?}");
        String::from_utf8(out.stdout).unwrap()
    };
    let h = fmt_out("human");
    assert!(h.contains("tcb_shims=non_empty") && h.contains("provenance=qualified"), "{h}");
    assert!(h.contains("claim=exact_refines, axioms=[Classical.choice,Quot.sound,propext]"), "{h}");
    assert!(
        h.contains("assumed_seams_present,choice_total_false,vendor_upstream_patches_present"),
        "{h}"
    );
    assert!(h.contains("qualifiers=(choice_total:false,scope:partial_gate,seams:[seam1])"), "{h}");
    let (md, l) = (fmt_out("markdown"), fmt_out("ledger"));
    assert!(md.contains("| Correspondence Provenance | `v3` (`exact_refines`) |"), "{md}");
    assert!(md.contains("| Provenance Qualifiers | `choice_total=false, scope=partial_gate, assumed_seams=[seam1]` |"), "{md}");
    assert!(l.contains("correspondence_provenance.schema_version=3\n"), "{l}");
    assert!(l.contains("correspondence_provenance.qualifiers=choice_total:false,scope:partial_gate,seams:[seam1]\n"), "{l}");

    check_pv(
        d,
        &v3,
        &[
            (false, "claim_kind", |c| c["claim_kind"] = json!("approx")),
            (false, "duplicate", |c| {
                c["patched_files"] = json!([c["patched_files"][0], c["patched_files"][0]])
            }),
            (false, "patched_files entry", |c| c["tcb_shims"] = json!([])),
            (false, "disagrees", |c| c["tcb_shims"][0]["sha256"] = json!("a".repeat(64))),
            (false, "no matching patched_files", |c| c["patched_files"] = json!([])),
            (false, "assumed_seams entry `seam1` is missing from tcb_shims", |c| {
                c["tcb_shims"].as_array_mut().unwrap().pop();
            }),
            (false, "taint_reasons", |c| c["taint_reasons"] = json!([])),
        ],
    );
}

#[test]
fn correspondence_provenance_diff_classifies_tier_a_and_tier_b_changes() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (v1_a, _, _, _, _) = sample_receipt_bundle(&d.join("art"));
    let mut v1_b = v1_a.clone();
    let p1 = &mut v1_b["correspondence_provenance"];
    (p1["upstream_commit"], p1["upstream_pin_sha256"]) = (json!("deadbeef"), json!("a".repeat(64)));
    (p1["sysroot_foundation_manifest_sha256"], p1["minirust_upstream"]["upstream_commit"]) =
        (json!("b".repeat(64)), json!("12345678"));
    let (v3_c, mut v3_q) = (with_v3(&v1_a, false), with_v3(&v1_a, true));
    v3_q["correspondence_provenance"]["claim_kind"] = json!("sound_refines");
    v3_q["correspondence_provenance"]["model_system_relation"]["direction"] = json!("forward");
    let (pa, pb) = (d.join("a.json"), d.join("b.json"));
    let run_d = |b: &Value, h: &Value, code: i32, tier: &str, fs: &[&str]| {
        fs::write(&pa, serde_json::to_vec(b).unwrap()).unwrap();
        fs::write(&pb, serde_json::to_vec(h).unwrap()).unwrap();
        let a = [pa.to_str().unwrap(), pb.to_str().unwrap()];
        let out =
            run_inspect(&["--diff", a[0], a[1], "--format", "json", "--no-regressions"], None);
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        assert!(out.stderr.is_empty(), "{out:?}");
        let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert!(parsed.get("base_invariant_violations").is_none(), "{parsed}");
        assert!(parsed.get("head_invariant_violations").is_none(), "{parsed}");
        assert_eq!(parsed["has_regressions"], json!(code == 1), "{parsed}");
        let ch = parsed["changes"].as_array().unwrap();
        for f in fs {
            let k = format!("correspondence_provenance{f}");
            assert!(ch.iter().any(|c| c["field"] == k && c["tier"] == tier), "{k}: {parsed}");
        }
    };
    let b1 =
        &[".upstream_pin_sha256", ".sysroot_foundation_manifest_sha256", ".upstream_commit", ""];
    let a1 = &[".claim_kind", ".tcb_shims", ".taint_reasons", ".qualifiers"];
    run_d(&v1_a, &v1_b, 0, "tier_b", b1);
    run_d(&v3_c, &v3_q, 1, "tier_a", a1);
    run_d(&v1_a, &v3_c, 0, "tier_b", &[".schema_version"]);
}
