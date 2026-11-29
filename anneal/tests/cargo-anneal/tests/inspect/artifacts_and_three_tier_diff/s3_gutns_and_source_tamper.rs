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
