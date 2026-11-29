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
