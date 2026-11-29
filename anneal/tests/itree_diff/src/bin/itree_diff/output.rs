// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Summary printing, JSON report writing, and telemetry export for
//! `itree-diff`.

use super::*;

pub(super) fn write_outputs_and_exit_code(
    args: &CliArgs,
    combined: &DifferentialReport,
    pre_run_telemetry_ctx: Option<TelemetryContext>,
    validated_repo_override: Option<String>,
    validated_branch_override: Option<String>,
) -> ExitCode {
    if combined.counts.total == 0 {
        eprintln!("error: differential run executed 0 test cases");
        return ExitCode::from(2);
    }

    println!(
        "itree-diff summary: total={} agree={} degraded_no_miri={} degraded_no_lean={} conservative={} undeclared_ub={} disclosed_gap={} unsound_p0={} tool_error={} expectation_mismatches={} metamorphic={}/{} metamorphic_skipped={} miri={} mir_eval={}",
        combined.counts.total,
        combined.counts.agree,
        combined.counts.degraded_no_miri,
        combined.counts.degraded_no_lean,
        combined.counts.conservative_over_approx,
        combined.counts.undeclared_ub_fault,
        combined.counts.disclosed_gap_artifact,
        combined.counts.unsound_accept,
        combined.counts.tool_error,
        combined.counts.expectation_mismatches,
        combined.counts.metamorphic_passed,
        combined.counts.metamorphic_checked,
        combined.counts.metamorphic_skipped,
        combined.miri_status,
        combined.mir_eval_status,
    );
    for c in &combined.cases {
        println!("  [{}] {} ({:?})", c.verdict.label(), c.case_id, c.category);
        if c.verdict.is_critical_failure() {
            eprintln!("    FAILURE: {}", c.verdict);
        }
        if let Some(violation) = &c.expectation_violation {
            eprintln!("    FAILURE (expectation mismatch): {violation}");
        }
    }

    if let Some(path) = &args.json_report {
        match serde_json::to_string_pretty(&combined) {
            Ok(json) => {
                if let Err(e) = fs::write(path, json) {
                    eprintln!("error: write JSON report {}: {e}", path.display());
                    return ExitCode::from(2);
                }
            }
            Err(e) => {
                eprintln!("error: serialize JSON report: {e}");
                return ExitCode::from(2);
            }
        }
    }

    if let Some(mut ctx) = pre_run_telemetry_ctx {
        if let Some(repo) = validated_repo_override {
            ctx.repo = repo;
        }
        if let Some(branch) = validated_branch_override {
            apply_branch_override(&mut ctx, branch);
        }
        if let Some(profile) = &args.env_profile {
            ctx.environment_profile = profile.clone();
        }

        let dialect_key = dialect_key_for_mode(combined.lean_mode, ctx.profile_v2);
        let mut registry = BugRegistry::new(&ctx.repo);
        record_report_telemetry_witnesses(
            &mut registry,
            &combined.cases,
            &combined.witnesses,
            &ctx.branch_scope,
            ctx.exposed_on_main,
            dialect_key,
            &ctx.commit_sha,
        );

        if let Some(path) = &args.semantics_detail_out {
            let rec =
                match SemanticDetailRecord::from_report_and_registry(combined, &registry, &ctx) {
                    Ok(r) => r,
                    Err(e) => {
                        eprintln!("error: build semantics-detail telemetry: {e}");
                        return ExitCode::from(2);
                    }
                };
            if let Err(e) = rec.write_jsonl(path) {
                eprintln!("error: write semantics-detail JSONL {}: {e}", path.display());
                return ExitCode::from(2);
            }
        }
        if let Some(path) = &args.known_bugs_out {
            let export = match KnownBugsExport::from_report_and_registry(combined, &registry, &ctx)
            {
                Ok(ex) => ex,
                Err(e) => {
                    eprintln!("error: build known-bugs export: {e}");
                    return ExitCode::from(2);
                }
            };
            if let Err(e) = export.write_to_path(path) {
                eprintln!("error: write known-bugs export {}: {e}", path.display());
                return ExitCode::from(2);
            }
        }
    }

    if combined.has_critical_failures() { ExitCode::from(1) } else { ExitCode::SUCCESS }
}

#[cfg(test)]
mod tests {
    use anneal_itree_diff::{
        CaseReport, fuzzer::*, lean_trace_runner::LeanTraceMode::CompositionalITree, outcome::*,
        rustc_runner::*, shrink::*, spec::*,
    };

    use super::*;

    fn auth(a: &str, outcome: TerminalOutcome) -> AuthorityRunResult {
        AuthorityRunResult {
            authority: a.into(),
            outcome,
            spine: Default::default(),
            caller_frame_law: CallerFrameLaw::all_satisfied(),
            entry_mem_digest: None,
            post_only_mem_digest: false,
            elapsed_ms: 1,
            raw_diagnostics: String::new(),
            tool_error: None,
        }
    }

    #[test]
    fn write_outputs_covers_guards_overrides_and_errors() {
        let md = compute_boundary_mem_digest(&[]);
        let ret = TerminalOutcome::Returned { ret: TraceVal::u32(7), mem_digest: md };
        let ub = TerminalOutcome::FaultUb { detail: "out-of-bounds".into() };
        let v = TraceVerdict::UnsoundAccept { detail: "miri detected UB while lean ok".into() };
        let c = CaseReport {
            case_id: "c0".into(),
            category: CaseCategory::FuzzGenerated,
            expected_class: ExpectedCaseClass::Agree,
            verdict: v.clone(),
            expectation_violation: None,
            rustc_dual: RustcDualResult::skipped_for_ub("ub"),
            miri: Some(auth("miri", ub)),
            lean: Some(auth("lean-compositional-itree", ret)),
            lean_strict_probe: None,
            mir_eval: None,
            metamorphic: None,
        };
        let mut p = generate_fuzz_batch(0xFEED_1234, 1).pop().unwrap();
        p.steps.clear();
        let s = shrink_fuzz_program(&p, |cand| cand == &p);
        let ws = vec![WitnessArtifact::from_shrink("c0", v.clone(), v, s)];
        let (lc, cs) = (CompositionalITree, vec![c]);
        let fail = DifferentialReport::from_cases("a", true, true, "u", lc, cs, ws);
        let (mut pass, mut empty) = (fail.clone(), fail.clone());
        pass.counts.unsound_accept = 0;
        empty.counts.total = 0;
        let call = |a: CliArgs, r, ctx, rp: Option<&str>, br: Option<&str>| {
            let (rp, br) = (rp.map(str::to_string), br.map(str::to_string));
            write_outputs_and_exit_code(&a, r, ctx, rp, br)
        };
        let t = tempfile::tempdir().unwrap();
        let (d, out) = (t.path(), t.path().join("r.json"));
        let os = out.to_str().unwrap();
        for (r, want, exists) in [
            (&empty, ExitCode::from(2), false),
            (&pass, ExitCode::SUCCESS, true),
            (&fail, ExitCode::from(1), true),
        ] {
            let a = CliArgs::parse_from(["itree-diff", "--json-report", os]);
            assert_eq!((call(a, r, None, None, None), out.exists()), (want, exists));
        }
        let (det, kb) = (d.join("d"), d.join("k"));
        let mut a = CliArgs::parse_from(["itree-diff", "--env-profile=ci-smoke"]);
        a.semantics_detail_out = Some(det.clone());
        a.known_bugs_out = Some(kb.clone());
        let (ctx, ok) = (Some(TelemetryContext::discover(d)), ExitCode::from(1));
        assert_eq!(call(a, &fail, ctx, Some("acme/fork"), Some("main")), ok);
        let [dv, kv] = [&det, &kb].map(|p| {
            let s = fs::read_to_string(p).unwrap();
            serde_json::from_str::<serde_json::Value>(s.trim()).unwrap()
        });
        assert_eq!(dv["environment_profile"], "ci-smoke");
        for v in [&dv, &kv] {
            assert_eq!((&v["repo"], &v["branch"]), (&"acme/fork".into(), &"main".into()));
            assert_eq!(v["known_bugs"][0]["branch_scope"], "main");
            assert_eq!(v["known_bugs"][0]["exposed_on_main"], true);
        }
        let ds = d.to_str().unwrap();
        for flag in ["--json-report", "--semantics-detail-out", "--known-bugs-out"] {
            let bad = CliArgs::parse_from(["itree-diff", flag, ds]);
            let rc = call(bad, &fail, Some(TelemetryContext::discover(d)), None, None);
            assert_eq!(rc, ExitCode::from(2));
        }
    }
}
