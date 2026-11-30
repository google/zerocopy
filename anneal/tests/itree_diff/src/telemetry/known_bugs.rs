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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean_trace_runner::LeanTraceMode;

    fn base_export() -> KnownBugsExport {
        let s = concat!(
            r#"{"schema":"anneal-known-bugs/v1","alpha_notice":"","repo":"google/zerocopy","branch":"main","#,
            r#""commit_sha":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","dialect_key":"mir_v1_itree","provisional_count":0,"#,
            r#""build_freshness":"verified_at_head","build_exit_code":0,"known_bugs":[{"schema_version":"anneal-known-bug/v1","#,
            r#""repo":"google/zerocopy","bug_id":"b1","branch_scope":"main","exposed_on_main":true,"dialect_key":"#,
            r#""mir_v1_itree","source":"itree_diff_fuzzer","status":"open","severity":"P0","summary":"s","tracking_url":"","#,
            r#""witness_polarity":"unsound_accept","repro_case_id":"c0","fixed_sha":"","introduced_sha":"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"}]}"#,
        );
        let mut e: KnownBugsExport = serde_json::from_str(s).unwrap();
        e.alpha_notice = ALPHA_BANNER_DEFAULT.into();
        e
    }

    #[test]
    fn known_bugs_export_validate_rejects_every_invalid_invariant() {
        let base = base_export();
        let mut o = base.clone();
        (o.commit_sha, o.build_freshness, o.build_exit_code) =
            ("0".repeat(40), "not_run".into(), 2);
        assert!(base.validate().is_ok() && o.validate().is_ok());
        macro_rules! bad { ($($f:expr),*) => { $({ let mut x = base.clone();
            let g: fn(&mut KnownBugsExport) = $f; g(&mut x); assert!(x.validate().is_err()); })* }; }
        bad! {
        |x| { x.known_bugs.clear(); x.repo = " ".into(); }, |x| x.alpha_notice = "w".into(),
        |x| { x.known_bugs.clear(); x.dialect_key.clear(); }, |x| x.schema = "w".into(),
        |x| (x.build_freshness, x.build_exit_code, x.commit_sha) = ("not_run".into(), 2, "z".repeat(40)),
        |x| x.build_exit_code = 2, |x| x.commit_sha = "0".repeat(40), |x| x.known_bugs.push(x.known_bugs[0].clone()),
        |x| x.known_bugs[0].introduced_sha = "0".repeat(40), |x| x.known_bugs[0].repo = "x".into(),
        |x| x.known_bugs[0].dialect_key = "d".into(), |x| x.known_bugs[0].schema_version = "b".into() };
    }

    #[test]
    fn known_bugs_export_write_to_path_formats_json_and_ndjson() {
        let (dir, mut exp) = (tempfile::tempdir().unwrap(), base_export());
        let p = |n| dir.path().join(n);
        exp.write_to_path(&p("b.json")).unwrap();
        let raw = std::fs::read_to_string(p("b.json")).unwrap();
        assert!(raw.ends_with('\n') && raw.lines().count() > 5);
        assert_eq!(serde_json::from_str::<KnownBugsExport>(&raw).unwrap(), exp);
        exp.provisional_count = 3;
        exp.known_bugs.push(KnownBugRecord { bug_id: "b2".into(), ..exp.known_bugs[0].clone() });
        exp.write_to_path(&p("b.NDJSON")).unwrap();
        let r = std::fs::read_to_string(p("b.NDJSON")).unwrap();
        let nd: Vec<serde_json::Value> =
            r.lines().map(|l| serde_json::from_str(l).unwrap()).collect();
        let n1 = &nd[1];
        assert!(nd.len() == 2 && nd[0]["bug_id"] == "b1" && n1["bug_id"] == "b2");
        assert!(n1["alpha_notice"] == ALPHA_BANNER_DEFAULT && n1["commit_sha"] == exp.commit_sha);
        assert!(n1["build_freshness"] == "verified_at_head" && n1["provisional_count"] == 3);
        assert_eq!(n1["build_exit_code"], 0);
        exp.known_bugs.clear();
        exp.write_to_path(&p("e.jsonl")).unwrap();
        let s = std::fs::read_to_string(p("e.jsonl")).unwrap();
        let mut bad: KnownBugsExport = serde_json::from_str(&s).unwrap();
        assert_eq!((s.lines().count(), &bad), (1, &exp));
        bad.schema = "bad".into();
        assert!(bad.write_to_path(&p("x.json")).is_err() && !p("x.json").exists());
    }

    #[test]
    fn from_report_and_registry_handles_overrides_and_rejections() {
        let mut ctx: TelemetryContext = serde_json::from_str(concat!(
            r#"{"repo":"google/zerocopy","branch":"main","branch_scope":"main","exposed_on_main":"#,
            r#"true,"commit_sha":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","commit_unix_ts":1,"#,
            r#""environment_profile":"u","source_url":"","profile_v2":true}"#,
        ))
        .unwrap();
        let mut reg = BugRegistry::new("google/zerocopy");
        let pf = r#"{"case_id":"","verdict":"","reason":"","commit_sha":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}"#;
        reg.provisional_cases.push(serde_json::from_str(pf).unwrap());
        let m = LeanTraceMode::CompositionalITree;
        let mut rep = DifferentialReport::from_cases("a", true, true, "u", m, vec![], vec![]);
        let g = |r: &_, c: &_| KnownBugsExport::from_report_and_registry(r, &reg, c);
        let d = g(&rep, &ctx).unwrap();
        assert!(d.build_freshness == "not_run" && d.build_exit_code == 2);
        assert!(d.dialect_key == "mir_v2_tree_borrows" && d.provisional_count == 1);
        (ctx.build_freshness_override, ctx.build_exit_code_override) =
            (Some(BuildFreshness::VerifiedAtHead), Some(0));
        let ov = g(&rep, &ctx).unwrap();
        assert!(ov.build_freshness == "verified_at_head" && ov.build_exit_code == 0);
        rep.counts.total = 9;
        assert!(g(&rep, &ctx).is_err());
        rep.counts.total = 0;
        ctx.repo = "other/repo".into();
        assert!(g(&rep, &ctx).is_err());
        (ctx.repo, ctx.commit_sha) = ("google/zerocopy".into(), "bad".into());
        assert!(g(&rep, &ctx).is_err());
    }
}
