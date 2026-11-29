// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Implementation of the `anneal-diff fuzz` campaign subcommand.

use std::{path::PathBuf, process::ExitCode};

use anneal_differential_tests::fuzz::{
    FuzzOptions, is_shrinkable_case, run_fuzz_campaign, validate_fuzz_options,
};

use super::{next_arg, resolve_and_validate_out_path, usage, write_out_report_no_symlinks};

pub(super) fn run_fuzz_subcommand(args: &[String]) -> Result<ExitCode, String> {
    let mut opts = FuzzOptions::default();
    let mut json_out = false;
    let mut out_path: Option<PathBuf> = None;

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--seed" => {
                let raw = next_arg(args, &mut i, "--seed")?;
                opts.seed = raw.parse().map_err(|e| format!("invalid --seed {raw:?}: {e}"))?;
            }
            "--cases" => {
                let raw = next_arg(args, &mut i, "--cases")?;
                opts.cases = raw.parse().map_err(|e| format!("invalid --cases {raw:?}: {e}"))?;
            }
            "--max-stmts" => {
                let raw = next_arg(args, &mut i, "--max-stmts")?;
                let val: usize =
                    raw.parse().map_err(|e| format!("invalid --max-stmts {raw:?}: {e}"))?;
                if !(1..=20).contains(&val) {
                    return Err(format!("--max-stmts must be in 1..=20, got {val}"));
                }
                opts.max_stmts = val;
            }
            "--ub-ratio" => {
                let raw = next_arg(args, &mut i, "--ub-ratio")?;
                let val: f64 =
                    raw.parse().map_err(|e| format!("invalid --ub-ratio {raw:?}: {e}"))?;
                if !val.is_finite() || !(0.0..=0.85).contains(&val) {
                    return Err(format!("--ub-ratio must be in 0.0..=0.85, got {val}"));
                }
                opts.ub_ratio = val;
            }
            "--shrink" => opts.shrink = true,
            "--no-shrink" => opts.shrink = false,
            "--rustc" => opts.run_rustc = true,
            "--no-rustc" => opts.run_rustc = false,
            "--capture-bin" => {
                opts.capture_bin = Some(PathBuf::from(next_arg(args, &mut i, "--capture-bin")?));
            }
            "--mir-eval-bin" => {
                opts.mir_eval_bin = Some(PathBuf::from(next_arg(args, &mut i, "--mir-eval-bin")?));
            }
            "--mir-eval-manifest" => {
                opts.mir_eval_manifest =
                    Some(PathBuf::from(next_arg(args, &mut i, "--mir-eval-manifest")?));
            }
            "--cache-root" => {
                opts.cache_root = Some(PathBuf::from(next_arg(args, &mut i, "--cache-root")?));
            }
            "--min-admission-rate" => {
                let raw = next_arg(args, &mut i, "--min-admission-rate")?;
                opts.min_admission_rate = raw
                    .parse()
                    .map_err(|e| format!("invalid --min-admission-rate {raw:?}: {e}"))?;
            }
            "--fuel" => {
                let raw = next_arg(args, &mut i, "--fuel")?;
                opts.fuel = raw.parse().map_err(|e| format!("invalid --fuel {raw:?}: {e}"))?;
            }
            "--json" => json_out = true,
            "--out" => {
                out_path = Some(PathBuf::from(next_arg(args, &mut i, "--out")?));
            }
            "--help" | "-h" => {
                println!("{}", usage());
                return Ok(ExitCode::SUCCESS);
            }
            other => return Err(format!("unknown flag {other:?}\n\n{}", usage())),
        }
        i += 1;
    }

    let _ = validate_fuzz_options(&opts)?;

    let validated_out = out_path.as_deref().map(resolve_and_validate_out_path).transpose()?;

    let report = run_fuzz_campaign(&opts)?;
    let passed = report.is_passing();
    let serialized =
        serde_json::to_string_pretty(&report).map_err(|e| format!("serialize fuzz report: {e}"))?;

    if let Some(p) = &validated_out {
        write_out_report_no_symlinks(p, format!("{serialized}\n").as_bytes())?;
    }

    if json_out {
        println!("{serialized}");
    } else {
        let m = &report.metrics;
        println!(
            "{} | fuzz seed={} | dialect={} | legs={}",
            report.alpha_notice,
            report.seed,
            report.mir_dialect,
            report.legs.join(",")
        );
        println!(
            "Summary: total={} bi_fault_equiv={} (ub_agreed={}) conservative={} spurious_ub={} admitted_ub={} unsound={} authority_disagree={} admission={}/{} ({:.1}%) move_reinit={} rustc_ok={} rustc_ignored_ub={} elapsed={:.2}s",
            m.total_cases,
            m.bi_fault_equiv_count,
            m.ub_probes_agreed_count,
            m.conservative_over_approx_count,
            m.spurious_lean_ub_count,
            m.admitted_authority_ub_count,
            m.unsound_accept_count,
            m.authority_disagreement_count,
            m.admitted_cases,
            m.admission_eligible_cases,
            m.admission_rate * 100.0,
            m.move_reinit_exercised_count,
            m.rustc_agreed_count,
            m.rustc_ignored_ub_count,
            m.wall_clock_sec
        );
        if !m.disclosed_gaps.is_empty() {
            println!("Disclosed gaps: {:?}", m.disclosed_gaps);
        }
        for case in
            report.cases.iter().filter(|c| is_shrinkable_case(c.category, &c.miri, &c.evaluation))
        {
            println!(
                "  [FAIL] {} ({:?}) -> {}: {}",
                case.case_id,
                case.category,
                case.evaluation.agreement.as_str(),
                case.evaluation.detail
            );
            if let Some(st) = &case.shrink_trace {
                println!(
                    "         shrunk: {} -> {} nodes (1-minimal={}, evals={})",
                    st.original_nodes, st.shrunk_nodes, st.converged_1_minimal, st.steps_evaluated
                );
                println!("         minimized_args: {:?}", st.minimized_args);
            }
        }
        if let Some(err) = &report.gate_error {
            println!("GATE ERROR: {err}");
        }
    }

    Ok(if passed { ExitCode::SUCCESS } else { ExitCode::FAILURE })
}
