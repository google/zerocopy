// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Typed receipt/verdict parsing and assertion helpers for Anneal tools.

use std::collections::BTreeMap;
use std::path::PathBuf;

use serde::Deserialize;
use serde_json::Value;

use crate::TestResult;

/// Phase latency breakdown in `cargo-anneal verify` receipts.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct TimingMs {
    pub capture: u64,
    pub proof_and_audit: u64,
    pub total: u64,
}

/// Typed representation of a passing `cargo-anneal verify` Schema v3 receipt.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerifySuccessReceipt {
    pub schema_version: u32,
    pub status: String,
    pub taint_reasons: Vec<String>,
    pub elaboration_sandbox: Option<String>,
    pub experimental: bool,
    pub candidate_features: Vec<String>,
    pub request_sha256: String,
    pub capture_sha256: String,
    pub capture_binary_sha256: String,
    pub toolchain_identity: Value,
    pub model_manifest_sha256: String,
    pub specification_manifest_sha256: String,
    pub correspondence_provenance: Value,
    pub scope: Value,
    pub selected: Value,
    pub census: Value,
    pub sources: Value,
    pub configuration: Value,
    pub audit: Value,
    pub timing_ms: TimingMs,
    pub assumptions: Vec<String>,
    pub deferred: Vec<String>,
    #[serde(default)]
    pub excluded_items: Option<Vec<Value>>,
    #[serde(default)]
    pub unpinned_lean: Option<Value>,
    #[serde(default)]
    pub spec_warnings: Vec<Value>,
    #[serde(default)]
    pub sorry_declarations: Option<Vec<Value>>,
    #[serde(default)]
    pub capture_shards_sha256: Option<String>,
    #[serde(default)]
    pub spec_closure_sha256: Option<String>,
    #[serde(default)]
    pub shards: Option<Value>,
    #[serde(default)]
    pub artifacts: Option<String>,
}

/// Typed representation of a failing `cargo-anneal verify` Schema v3 receipt.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerifyFailureReceipt {
    pub schema_version: u32,
    pub taint_reasons: Vec<String>,
    #[serde(default)]
    pub elaboration_sandbox: Option<String>,
    pub status: String,
    pub phase: String,
    #[serde(default)]
    pub reason: Option<String>,
    pub detail: String,
    #[serde(default)]
    pub hint: Option<String>,
    #[serde(default)]
    pub artifacts: Option<Option<String>>,
}

/// Parsed `cargo-anneal verify` JSON receipt (Schema v3).
#[derive(Clone, Debug)]
pub enum VerifyReceipt {
    Verified(Box<VerifySuccessReceipt>),
    Failed(VerifyFailureReceipt),
}

impl VerifyReceipt {
    /// Parse raw JSON stdout emitted by `cargo-anneal verify`.
    pub fn from_json_slice(bytes: &[u8]) -> TestResult<Self> {
        let raw: Value = serde_json::from_slice(bytes)
            .map_err(|error| format!("parse verify receipt JSON: {error}"))?;
        let status = raw
            .get("status")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("verify receipt missing string `status`: {raw}"))?;
        match status {
            "crate_verified"
            | "selected_unit_verified"
            | "tainted_crate_verified"
            | "tainted_selected_unit_verified" => {
                let parsed: VerifySuccessReceipt = serde_json::from_value(raw)
                    .map_err(|error| format!("strict parse verified receipt: {error}"))?;
                Ok(Self::Verified(Box::new(parsed)))
            }
            "unsupported" | "proof_failed" | "tool_failed" | "compiler_failed" => {
                let parsed: VerifyFailureReceipt = serde_json::from_value(raw)
                    .map_err(|error| format!("strict parse failure receipt: {error}"))?;
                Ok(Self::Failed(parsed))
            }
            other => Err(format!("unrecognized verify receipt status {other:?}")),
        }
    }

    pub fn schema_version(&self) -> u32 {
        match self {
            Self::Verified(v) => v.schema_version,
            Self::Failed(f) => f.schema_version,
        }
    }

    pub fn status(&self) -> &str {
        match self {
            Self::Verified(v) => &v.status,
            Self::Failed(f) => &f.status,
        }
    }

    pub fn taint_reasons(&self) -> &[String] {
        match self {
            Self::Verified(v) => &v.taint_reasons,
            Self::Failed(f) => &f.taint_reasons,
        }
    }
}

/// Passing `anneal-rustc-capture capture` status payload.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaptureSuccessStatus {
    pub status: String,
    pub capture: PathBuf,
    pub lean: PathBuf,
    pub selected_count: usize,
    pub census_count: usize,
    pub source_count: usize,
    #[serde(default)]
    pub capture_shards: Option<PathBuf>,
    #[serde(default)]
    pub shard_count: Option<usize>,
}

/// Failing `anneal-rustc-capture capture` status payload.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaptureFailureStatus {
    pub status: String,
    pub diagnostics: Vec<String>,
    pub unsupported: Vec<Value>,
}

/// Parsed `anneal-rustc-capture capture` JSON status output.
#[derive(Clone, Debug)]
pub enum CaptureStatus {
    Captured(CaptureSuccessStatus),
    Failed(CaptureFailureStatus),
}

impl CaptureStatus {
    /// Parse raw JSON stdout emitted by `anneal-rustc-capture capture`.
    pub fn from_json_slice(bytes: &[u8]) -> TestResult<Self> {
        let raw: Value = serde_json::from_slice(bytes)
            .map_err(|error| format!("parse capture status JSON: {error}"))?;
        let status = raw
            .get("status")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("capture status missing string `status`: {raw}"))?;
        match status {
            "captured" => {
                let parsed: CaptureSuccessStatus = serde_json::from_value(raw)
                    .map_err(|error| format!("strict parse capture success: {error}"))?;
                Ok(Self::Captured(parsed))
            }
            "unsupported" | "compiler_failed" | "tool_failed" => {
                let parsed: CaptureFailureStatus = serde_json::from_value(raw)
                    .map_err(|error| format!("strict parse capture failure: {error}"))?;
                Ok(Self::Failed(parsed))
            }
            other => Err(format!("unrecognized capture status {other:?}")),
        }
    }

    pub fn status(&self) -> &str {
        match self {
            Self::Captured(c) => &c.status,
            Self::Failed(f) => &f.status,
        }
    }
}

/// Typed representation of `anneal-audit --json` output across Pass 1 and
/// optional Pass 2 correspondence verification.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditReport {
    pub graph: BTreeMap<String, Vec<Value>>,
    pub declarations: Vec<Value>,
    #[serde(rename = "kernelDeclarations")]
    pub kernel_declarations: u64,
    #[serde(rename = "replayedDeclarations")]
    pub replayed_declarations: u64,
    #[serde(rename = "checkedAlternateProofs")]
    pub checked_alternate_proofs: u64,
    #[serde(rename = "compilerOnlyNames")]
    pub compiler_only_names: u64,
    #[serde(rename = "reachableDeclarations")]
    pub reachable_declarations: u64,
    pub axioms: Vec<String>,
    pub replay: bool,
    pub toolchain: String,
    pub guarantee: String,
    #[serde(rename = "vettedModules")]
    pub vetted_modules: Vec<String>,
    #[serde(rename = "candidateFeatures")]
    pub candidate_features: BTreeMap<String, Vec<String>>,
    #[serde(default, rename = "miriReplay")]
    pub miri_replay: Option<bool>,
    #[serde(default, rename = "miriReplayedDeclarations")]
    pub miri_replayed_declarations: Option<u64>,
    #[serde(default, rename = "miriClosureReachableDeclarations")]
    pub miri_closure_reachable_declarations: Option<u64>,
    #[serde(default, rename = "miriClosureAxioms")]
    pub miri_closure_axioms: Option<Vec<String>>,
    #[serde(default, rename = "miriCommit")]
    pub miri_commit: Option<String>,
    #[serde(default, rename = "miriClosureModules")]
    pub miri_closure_modules: Option<u64>,
    #[serde(default, rename = "correspondenceReplay")]
    pub correspondence_replay: Option<bool>,
    #[serde(default, rename = "correspondenceDeclarations")]
    pub correspondence_declarations: Option<u64>,
    #[serde(default, rename = "correspondenceReplayedDeclarations")]
    pub correspondence_replayed_declarations: Option<u64>,
    #[serde(default, rename = "correspondenceReachableDeclarations")]
    pub correspondence_reachable_declarations: Option<u64>,
    #[serde(default, rename = "correspondenceAxioms")]
    pub correspondence_axioms: Option<Vec<String>>,
}

impl AuditReport {
    /// Parse JSON stdout emitted by `anneal-audit --json`.
    pub fn from_json_slice(bytes: &[u8]) -> TestResult<Self> {
        serde_json::from_slice(bytes)
            .map_err(|error| format!("strict parse anneal-audit JSON report: {error}"))
    }
}

mod checks;
pub use self::checks::*;

#[cfg(test)]
mod tests;
