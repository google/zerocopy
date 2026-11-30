// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Assertion helpers for [`VerifyReceipt`], [`CaptureStatus`], [`AuditReport`],
//! and [`ProcessOutcome`].

use serde_json::Value;

use super::{
    AuditReport, CaptureFailureStatus, CaptureStatus, CaptureSuccessStatus, VerifyFailureReceipt,
    VerifyReceipt, VerifySuccessReceipt,
};
use crate::{
    TestResult,
    process::{ProcessOutcome, Termination},
};

/// Assert normal process termination with `expected_code`.
pub fn assert_outcome_exit(outcome: &ProcessOutcome, expected_code: i32) -> TestResult {
    match outcome.termination {
        Termination::Exited(status) if status.code() == Some(expected_code) => Ok(()),
        _ => Err(format!(
            "expected exit code {expected_code}: {}",
            outcome.describe()
        )),
    }
}

/// Assert a Schema v3 verification receipt succeeded cleanly with zero taint
/// and kernel replay enabled.
pub fn assert_verified_untainted(receipt: &VerifyReceipt) -> TestResult<&VerifySuccessReceipt> {
    let VerifyReceipt::Verified(v) = receipt else {
        return Err(format!("expected verified receipt, got {receipt:?}"));
    };
    if v.schema_version != 3 {
        return Err(format!(
            "expected receipt schema_version 3, got {}",
            v.schema_version
        ));
    }
    if !v.taint_reasons.is_empty() {
        return Err(format!(
            "expected untainted receipt, got taint_reasons={:?}",
            v.taint_reasons
        ));
    }
    if !matches!(
        v.status.as_str(),
        "crate_verified" | "selected_unit_verified"
    ) {
        return Err(format!(
            "expected untainted verified status, got {:?}",
            v.status
        ));
    }
    if v.audit.get("replay").and_then(Value::as_bool) != Some(true) {
        return Err(format!("expected audit.replay == true, got {}", v.audit));
    }
    Ok(v)
}

/// Assert a Schema v3 verification receipt rejected with `expected_status`,
/// optional `expected_phase`, and `detail_substr`.
pub fn assert_rejected<'a>(
    receipt: &'a VerifyReceipt,
    expected_status: &str,
    expected_phase: Option<&str>,
    detail_substr: &str,
) -> TestResult<&'a VerifyFailureReceipt> {
    let VerifyReceipt::Failed(f) = receipt else {
        return Err(format!(
            "expected rejection status {expected_status:?}, got verified receipt: {receipt:?}"
        ));
    };
    if f.schema_version != 3 {
        return Err(format!(
            "expected receipt schema_version 3, got {}",
            f.schema_version
        ));
    }
    if f.status != expected_status {
        return Err(format!(
            "expected rejection status {expected_status:?}, got {:?} ({})",
            f.status, f.detail
        ));
    }
    if expected_status == "proof_failed" && f.reason.is_some() {
        return Err(format!(
            "refusing to credit resource-limit `proof_failed` (reason={:?}) as a proof \
             rejection: {}",
            f.reason, f.detail
        ));
    }
    if let Some(phase) = expected_phase
        && f.phase != phase
    {
        return Err(format!(
            "expected rejection phase {phase:?}, got {:?} ({})",
            f.phase, f.detail
        ));
    }
    if !f.detail.contains(detail_substr) {
        return Err(format!(
            "expected rejection detail containing {detail_substr:?}, got {:?}",
            f.detail
        ));
    }
    Ok(f)
}

/// Assert `CaptureStatus` succeeded and captured at least `min_selected` roots.
pub fn assert_captured(
    status: &CaptureStatus,
    min_selected: usize,
) -> TestResult<&CaptureSuccessStatus> {
    let CaptureStatus::Captured(c) = status else {
        return Err(format!("expected captured status, got {status:?}"));
    };
    if c.selected_count < min_selected {
        return Err(format!(
            "expected at least {min_selected} selected items, got {}",
            c.selected_count
        ));
    }
    Ok(c)
}

/// Assert `CaptureStatus` failed with `expected_status` and diagnostic text
/// containing `diag_substr`.
pub fn assert_capture_rejected<'a>(
    status: &'a CaptureStatus,
    expected_status: &str,
    diag_substr: &str,
) -> TestResult<&'a CaptureFailureStatus> {
    let CaptureStatus::Failed(f) = status else {
        return Err(format!(
            "expected capture failure {expected_status:?}, got captured: {status:?}"
        ));
    };
    if f.status != expected_status {
        return Err(format!(
            "expected capture failure status {expected_status:?}, got {:?} ({:?})",
            f.status, f.diagnostics
        ));
    }
    let joined = f.diagnostics.join("\n");
    if !joined.contains(diag_substr) && !serde_json::to_string(&f.unsupported).unwrap_or_default().contains(diag_substr) {
        return Err(format!(
            "expected capture diagnostic containing {diag_substr:?}, got diagnostics={:?} unsupported={:?}",
            f.diagnostics, f.unsupported
        ));
    }
    Ok(f)
}

/// Assert `AuditReport` kernel-replayed at least `min_kernel_decls` and uses
/// only axioms from `allowed_axioms`.
pub fn assert_audit_passed(
    report: &AuditReport,
    min_kernel_decls: u64,
    allowed_axioms: &[&str],
) -> TestResult {
    if !report.replay {
        return Err("expected audit report replay == true".into());
    }
    if report.kernel_declarations < min_kernel_decls {
        return Err(format!(
            "expected at least {min_kernel_decls} kernel declarations, got {}",
            report.kernel_declarations
        ));
    }
    for ax in &report.axioms {
        if !allowed_axioms.contains(&ax.as_str()) {
            return Err(format!(
                "audit report used disallowed axiom {ax:?} (allowed: {allowed_axioms:?})"
            ));
        }
    }
    Ok(())
}
