// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-known-bugs/v1` and `anneal-known-bug/v1` export envelope for
//! `--known-bugs-out`.

use std::{fmt::Write as _, path::Path};

use serde::{Deserialize, Serialize};

use super::{
    ALPHA_BANNER_DEFAULT, BuildFreshness, TelemetryContext, derive_freshness_from_report_and_ctx,
    is_40_hex_sha, is_valid_git_commit_sha, validate_freshness_and_exit_code,
    validate_registry_repo_binding, validate_report_accounting,
};
use crate::{
    DifferentialReport,
    dedup::{BugRegistry, KnownBugRecord, dialect_key_for_mode},
    shrink::atomic_write_text,
};

/// Export envelope for `--known-bugs-out`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct KnownBugsExport {
    pub schema: String,
    pub alpha_notice: String,
    pub repo: String,
    pub branch: String,
    pub commit_sha: String,
    pub dialect_key: String,
    pub build_freshness: String,
    pub build_exit_code: i64,
    pub provisional_count: usize,
    pub known_bugs: Vec<KnownBugRecord>,
}

impl KnownBugsExport {
    pub fn from_report_and_registry(
        report: &DifferentialReport,
        registry: &BugRegistry,
        ctx: &TelemetryContext,
    ) -> Result<Self, String> {
        validate_report_accounting(report)?;
        let (derived_freshness, derived_exit_code) =
            derive_freshness_from_report_and_ctx(report, ctx);
        let freshness = ctx.build_freshness_override.unwrap_or(derived_freshness);
        let exit_code = ctx.build_exit_code_override.unwrap_or(derived_exit_code);
        validate_registry_repo_binding(registry, &ctx.repo)?;
        let known_bugs = registry.to_known_bug_records()?;
        let export = Self {
            schema: "anneal-known-bugs/v1".to_string(),
            alpha_notice: ALPHA_BANNER_DEFAULT.to_string(),
            repo: ctx.repo.clone(),
            branch: ctx.branch.clone(),
            commit_sha: ctx.commit_sha.clone(),
            dialect_key: dialect_key_for_mode(report.lean_mode, ctx.profile_v2).to_string(),
            build_freshness: freshness.as_str().to_string(),
            build_exit_code: exit_code,
            provisional_count: registry.provisional_cases.len(),
            known_bugs,
        };
        export.validate()?;
        Ok(export)
    }

    /// Enforce every structural and lifecycle invariant on this export envelope
    /// and every embedded [`KnownBugRecord`].
    pub fn validate(&self) -> Result<(), String> {
        if self.schema != "anneal-known-bugs/v1" {
            return Err(format!("unexpected known-bugs schema {:?}", self.schema));
        }
        if self.alpha_notice != ALPHA_BANNER_DEFAULT {
            return Err(format!(
                "known_bugs_export alpha_notice must equal `{ALPHA_BANNER_DEFAULT}`, got {:?}",
                self.alpha_notice
            ));
        }
        if self.repo.trim().is_empty() || self.dialect_key.trim().is_empty() {
            return Err("known_bugs_export repo and dialect_key must be non-empty".to_string());
        }
        if !is_40_hex_sha(&self.commit_sha) {
            return Err(format!(
                "known_bugs_export commit_sha must be a 40-character hexadecimal Git SHA, got {:?}",
                self.commit_sha
            ));
        }
        let freshness = validate_freshness_and_exit_code(
            &self.build_freshness,
            self.build_exit_code,
            "known_bugs_export",
        )?;
        if freshness == BuildFreshness::VerifiedAtHead && !is_valid_git_commit_sha(&self.commit_sha)
        {
            return Err(
                "known_bugs_export commit_sha cannot be all-zero when build_freshness=verified_at_head"
                    .to_string(),
            );
        }
        let mut seen_bug_ids = std::collections::BTreeSet::new();
        for row in &self.known_bugs {
            row.validate()?;
            if freshness == BuildFreshness::VerifiedAtHead
                && !is_valid_git_commit_sha(&row.introduced_sha)
            {
                return Err(format!(
                    "known bug {} introduced_sha cannot be all-zero when build_freshness=verified_at_head",
                    row.bug_id
                ));
            }
            if !seen_bug_ids.insert(row.bug_id.as_str()) {
                return Err(format!(
                    "known_bugs_export contains duplicate bug_id {:?}",
                    row.bug_id
                ));
            }
            if row.repo != self.repo {
                return Err(format!(
                    "known bug {} has repo {:?} outside envelope repo {:?}",
                    row.bug_id, row.repo, self.repo
                ));
            }
            if row.dialect_key != self.dialect_key {
                return Err(format!(
                    "known bug {} has dialect_key {:?} outside envelope dialect_key {:?}",
                    row.bug_id, row.dialect_key, self.dialect_key
                ));
            }
        }
        Ok(())
    }

    /// Write either NDJSON (`anneal-known-bug/v1` rows with envelope
    /// provenance fields, or an `anneal-known-bugs/v1` summary line when
    /// `known_bugs` is empty) when `path` ends with `.jsonl` / `.ndjson`, or
    /// pretty JSON otherwise.
    pub fn write_to_path(&self, path: &Path) -> Result<(), String> {
        self.validate()?;
        let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
        if ext.eq_ignore_ascii_case("jsonl") || ext.eq_ignore_ascii_case("ndjson") {
            let mut body = String::new();
            if self.known_bugs.is_empty() {
                let line = serde_json::to_string(self)
                    .map_err(|e| format!("serialize known-bugs empty NDJSON summary: {e}"))?;
                let _ = writeln!(body, "{line}");
            } else {
                #[derive(Serialize)]
                struct KnownBugNdjsonRow<'a> {
                    #[serde(flatten)]
                    record: &'a KnownBugRecord,
                    alpha_notice: &'a str,
                    commit_sha: &'a str,
                    build_freshness: &'a str,
                    build_exit_code: i64,
                    provisional_count: usize,
                }
                for row in &self.known_bugs {
                    let wrapped = KnownBugNdjsonRow {
                        record: row,
                        alpha_notice: &self.alpha_notice,
                        commit_sha: &self.commit_sha,
                        build_freshness: &self.build_freshness,
                        build_exit_code: self.build_exit_code,
                        provisional_count: self.provisional_count,
                    };
                    let line = serde_json::to_string(&wrapped)
                        .map_err(|e| format!("serialize known-bug NDJSON row: {e}"))?;
                    let _ = writeln!(body, "{line}");
                }
            }
            atomic_write_text(path, &body)
        } else {
            let body = serde_json::to_string_pretty(self)
                .map_err(|e| format!("serialize known-bugs JSON: {e}"))?;
            atomic_write_text(path, &format!("{body}\n"))
        }
    }
}
