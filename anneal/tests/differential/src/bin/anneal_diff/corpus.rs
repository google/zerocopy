// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Implementation of the `anneal-diff run` corpus subcommand.

use std::{path::PathBuf, process::ExitCode};

use anneal_differential_tests::{RunOptions, default_manifest_path, run_differential_suite};

use super::{next_arg, usage};

pub(super) fn run_corpus_subcommand(args: &[String]) -> Result<ExitCode, String> {
    let mut manifest_path: Option<PathBuf> = None;
    let mut capture_bin: Option<PathBuf> = None;
    let mut mir_eval_bin: Option<PathBuf> = None;
    let mut cache_root: Option<PathBuf> = None;
    let mut json_out = false;
    let mut self_check_oracle = false;

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" => {
                manifest_path = Some(PathBuf::from(next_arg(args, &mut i, "--manifest")?));
            }
            "--capture-bin" => {
                capture_bin = Some(PathBuf::from(next_arg(args, &mut i, "--capture-bin")?));
            }
            "--mir-eval-bin" => {
                mir_eval_bin = Some(PathBuf::from(next_arg(args, &mut i, "--mir-eval-bin")?));
            }
            "--cache-root" => {
                cache_root = Some(PathBuf::from(next_arg(args, &mut i, "--cache-root")?));
            }
            "--json" => json_out = true,
            "--self-check-oracle" => self_check_oracle = true,
            "--help" | "-h" => {
                println!("{}", usage());
                return Ok(ExitCode::SUCCESS);
            }
            other => return Err(format!("unknown flag {other:?}\n\n{}", usage())),
        }
        i += 1;
    }

    let resolved_manifest = match manifest_path {
        Some(p) => p,
        None => default_manifest_path()?,
    };
    let opts = RunOptions {
        manifest_path: resolved_manifest,
        capture_bin,
        mir_eval_bin,
        self_check_oracle,
        cache_root,
    };

    let report = run_differential_suite(&opts)?;
    let passed = report.is_passing();

    if json_out {
        let serialized = serde_json::to_string_pretty(&report)
            .map_err(|e| format!("serialize differential report: {e}"))?;
        println!("{serialized}");
    } else {
        println!(
            "{} | dialect={} | legs={}",
            report.alpha_notice,
            report.mir_dialect,
            report.legs.join(",")
        );
        for case in &report.cases {
            println!(
                "  [{:>4}] {:<36} -> {} (kernel={})",
                if case.verdict.is_ok() { "PASS" } else { "FAIL" },
                case.id,
                case.verdict.label(),
                case.kernel_checked
            );
            if !case.verdict.is_ok() {
                println!("         detail: {:?}", case.verdict);
            }
        }
        println!(
            "Summary: compared={} pass={} ub={} conservative={} kernel_pass={} kernel_ub={} red_flags_passed={}",
            report.metrics.compared_count,
            report.metrics.pass_agreed_count,
            report.metrics.ub_agreed_count,
            report.metrics.conservative_unsupported_count,
            report.metrics.kernel_checked_pass_count,
            report.metrics.kernel_checked_ub_count,
            report.red_flags_passed
        );
        if let Some(err) = &report.red_flag_error {
            println!("RED FLAG ERROR: {err}");
        }
        if let Some(m) = &report.mutant_check {
            println!(
                "Mutant self-check: killed={}/{} ({:.1}%)",
                m.killed_mutants, m.total_mutants, m.killed_pct
            );
            for r in &m.results {
                println!(
                    "  [{:>4}] {} -> {} (expected {})",
                    if r.killed { "KILL" } else { "MISS" },
                    r.mutant_id,
                    r.actual_verdict,
                    r.expected_kill_verdict
                );
            }
            for p in &m.synthetic_lean_probes {
                println!(
                    "  [{:>4}] synthetic:{} -> {} (expected {})",
                    if p.passed { "PASS" } else { "FAIL" },
                    p.probe_id,
                    p.actual_verdict,
                    p.expected_kill_verdict
                );
            }
        }
    }

    Ok(if passed { ExitCode::SUCCESS } else { ExitCode::FAILURE })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(items: &[&str]) -> Vec<String> {
        items.iter().map(|v| (*v).to_owned()).collect()
    }

    #[test]
    fn help_flags_exit_successfully_even_after_valid_flags() {
        for case in [
            &["run", "--help"][..],
            &["run", "-h"],
            &["run", "--json", "--self-check-oracle", "--help"],
            &["run", "--json", "--self-check-oracle", "-h"],
        ] {
            let code = run_corpus_subcommand(&s(case)).expect("help should succeed");
            assert_eq!(
                format!("{code:?}"),
                format!("{:?}", ExitCode::SUCCESS),
                "unexpected exit code for {case:?}"
            );
        }
    }

    #[test]
    fn unknown_flag_and_missing_flag_values_return_usage_errors() {
        let unknown = run_corpus_subcommand(&s(&["run", "--bogus"])).unwrap_err();
        assert!(unknown.contains("unknown flag \"--bogus\""), "{unknown}");
        assert!(unknown.contains(usage()), "{unknown}");

        for flag in ["--manifest", "--capture-bin", "--mir-eval-bin", "--cache-root"] {
            let err = run_corpus_subcommand(&s(&["run", flag])).unwrap_err();
            assert!(err.contains(flag), "missing flag name {flag} in: {err}");
            assert!(err.contains("missing argument"), "unexpected err for {flag}: {err}");
        }
    }

    #[test]
    fn explicit_manifest_and_all_flags_override_default_manifest_path() {
        let args = s(&[
            "run",
            "--manifest",
            "/nonexistent/manifest.toml",
            "--capture-bin",
            "/nonexistent/capture",
            "--mir-eval-bin",
            "/nonexistent/mir-eval",
            "--cache-root",
            "/nonexistent/cache",
            "--json",
            "--self-check-oracle",
        ]);
        let err = run_corpus_subcommand(&args).unwrap_err();
        assert!(err.contains("/nonexistent/manifest.toml"), "unexpected err: {err}");
    }
}
